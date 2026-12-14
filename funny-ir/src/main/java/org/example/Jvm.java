package org.example;

import java.io.ByteArrayOutputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.example.Analysis.RegAlloc;
import org.example.IR.*;
import org.example.IR.Instr.Op;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Arrays;
import java.util.Set;
import java.util.concurrent.Callable;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.ThreadFactory;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import org.example.IRGen.Pipeline;
import org.example.Interpreters.Exec;

public final class Jvm {
    private Jvm() {}

    public static final String ARR = "ImmutableIntArray";
    public static final String ARR_DESC = "L" + ARR + ";";

    public static String desc(IrType t) { return t == IrType.INT ? "I" : ARR_DESC; }

    public static String retDesc(List<Reg> rets) {
        if (rets.isEmpty()) return "V";
        if (rets.size() == 1) return desc(rets.get(0).type);
        return allInt(rets) ? "[I" : "[Ljava/lang/Object;";
    }

    public static String methodDesc(IRFunction f) {
        StringBuilder sb = new StringBuilder("(");
        for (Reg p : f.params) sb.append(desc(p.type));
        return sb.append(")").append(retDesc(f.returns)).toString();
    }

    private static boolean allInt(List<Reg> rs) {
        for (Reg r : rs) if (r.type != IrType.INT) return false;
        return true;
    }

    static final class Pool {
        final ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        final DataOutputStream out = new DataOutputStream(bytes);
        final Map<String, Integer> index = new HashMap<String, Integer>();
        int count = 1;

        int add(String key, int slots, IoWriter w) {
            Integer i = index.get(key);
            if (i != null) return i;
            try { w.write(out); } catch (IOException e) { throw new IllegalStateException(e); }
            int r = count;
            count += slots;
            index.put(key, r);
            return r;
        }
        interface IoWriter { void write(DataOutputStream o) throws IOException; }

        int utf8(final String s) { return add("U" + s, 1, new IoWriter() { public void write(DataOutputStream o) throws IOException { o.writeByte(1); o.writeUTF(s); } }); }
        int integer(final int v) { return add("I" + v, 1, new IoWriter() { public void write(DataOutputStream o) throws IOException { o.writeByte(3); o.writeInt(v); } }); }
        int cls(String name) { final int n = utf8(name); return add("C" + name, 1, new IoWriter() { public void write(DataOutputStream o) throws IOException { o.writeByte(7); o.writeShort(n); } }); }
        int string(String s) { final int n = utf8(s); return add("S" + s, 1, new IoWriter() { public void write(DataOutputStream o) throws IOException { o.writeByte(8); o.writeShort(n); } }); }
        int nameType(String name, String d) {
            final int n = utf8(name), t = utf8(d);
            return add("N" + name + ":" + d, 1, new IoWriter() { public void write(DataOutputStream o) throws IOException { o.writeByte(12); o.writeShort(n); o.writeShort(t); } });
        }
        int field(String owner, String name, String d) {
            final int c = cls(owner), nt = nameType(name, d);
            return add("F" + owner + "." + name + ":" + d, 1, new IoWriter() { public void write(DataOutputStream o) throws IOException { o.writeByte(9); o.writeShort(c); o.writeShort(nt); } });
        }
        int method(String owner, String name, String d) {
            final int c = cls(owner), nt = nameType(name, d);
            return add("M" + owner + "." + name + ":" + d, 1, new IoWriter() { public void write(DataOutputStream o) throws IOException { o.writeByte(10); o.writeShort(c); o.writeShort(nt); } });
        }
    }

    static final class Code {
        final Pool cp;
        String className;
        final ByteArrayOutputStream buf = new ByteArrayOutputStream();
        final Map<String, Integer> labelPos = new HashMap<String, Integer>();
        final List<Object[]> fixups = new ArrayList<Object[]>();
        int depth, maxStack, maxLocals;

        Code(Pool cp) { this.cp = cp; }

        int pos() { return buf.size(); }
        void u1(int b) { buf.write(b); }
        void u2(int v) { buf.write(v >> 8); buf.write(v); }
        void stack(int delta) { depth += delta; if (depth > maxStack) maxStack = depth; if (depth < 0) throw new IllegalStateException("stack underflow"); }

        void label(String l) { labelPos.put(l, pos()); depth = 0; }

        void iconst(int v) {
            if (v >= -1 && v <= 5) u1(3 + v);
            else if (v >= -128 && v <= 127) { u1(0x10); u1(v); }
            else if (v >= -32768 && v <= 32767) { u1(0x11); u2(v); }
            else { int i = cp.integer(v); if (i < 256) { u1(0x12); u1(i); } else { u1(0x13); u2(i); } }
            stack(1);
        }

        private void local(int shortBase, int op, int slot) {
            if (slot <= 3) u1(shortBase + slot);
            else if (slot <= 255) { u1(op); u1(slot); }
            else { u1(0xc4); u1(op); u2(slot); }
        }
        void iload(int s) { local(0x1a, 0x15, s); stack(1); }
        void aload(int s) { local(0x2a, 0x19, s); stack(1); }
        void istore(int s) { local(0x3b, 0x36, s); stack(-1); }
        void astore(int s) { local(0x4b, 0x3a, s); stack(-1); }

        void op(int opcode, int delta) { u1(opcode); stack(delta); }
        void invoke(int opcode, String owner, String name, String d, int delta) { u1(opcode); u2(cp.method(owner, name, d)); stack(delta); }

        void jump(int opcode, String target, int delta) {
            int at = pos();
            u1(opcode);
            fixups.add(new Object[]{pos(), at, target});
            u2(0);
            stack(delta);
        }

        byte[] finish() {
            byte[] code = buf.toByteArray();
            for (Object[] f : fixups) {
                int operand = (Integer) f[0], at = (Integer) f[1];
                Integer target = labelPos.get((String) f[2]);
                if (target == null) throw new IllegalStateException("undefined label " + f[2]);
                int off = target - at;
                if (off < -32768 || off > 32767) throw new IllegalStateException("method too large for 16-bit branch");
                code[operand] = (byte) (off >> 8);
                code[operand + 1] = (byte) off;
            }
            return code;
        }
    }

    public static final class Options {
        public boolean regAlloc;
        public String className = "FunnyProgram";
    }

    public static byte[] compile(IRProgram prog, Options opt) {
        try {
            Pool cp = new Pool();
            int thisIdx = cp.cls(opt.className), superIdx = cp.cls("java/lang/Object");
            List<byte[]> methods = new ArrayList<byte[]>();
            for (IRFunction f : prog.functions.values()) methods.add(method(cp, prog, f, opt));

            ByteArrayOutputStream bo = new ByteArrayOutputStream();
            DataOutputStream o = new DataOutputStream(bo);

            o.writeInt(0xCAFEBABE);
            o.writeShort(0);
            o.writeShort(49);
            o.writeShort(cp.count);
            cp.out.flush();
            o.write(cp.bytes.toByteArray());
            o.writeShort(0x0001 | 0x0010 | 0x0020);
            o.writeShort(thisIdx);
            o.writeShort(superIdx);
            o.writeShort(0);
            o.writeShort(0);
            o.writeShort(methods.size());
            for (byte[] m : methods) o.write(m);
            o.writeShort(0);
            return bo.toByteArray();
        } catch (IOException e) {
            throw new IllegalStateException(e);
        }
    }

    private static byte[] method(Pool cp, IRProgram prog, IRFunction f, Options opt) throws IOException {
        Map<Reg, Integer> slot = new LinkedHashMap<Reg, Integer>();
        List<IrType> slotTypes = new ArrayList<IrType>();
        for (Reg p : f.params) { slot.put(p, slotTypes.size()); slotTypes.add(p.type); }
        int paramSlots = slotTypes.size();

        List<Reg> all = new ArrayList<Reg>(f.returns);
        all.addAll(f.locals);
        all.addAll(f.temps());
        for (Block b : f.blocks) for (Instr in : b.instrs) { all.addAll(in.dsts); all.addAll(in.uses()); }

        if (opt.regAlloc) {
            RegAlloc.Allocation al = RegAlloc.allocate(f);
            Map<String, Integer> byClass = new HashMap<String, Integer>();
            for (Reg p : f.params) {
                Integer c = al.color.get(p);
                if (c != null) byClass.put(p.type + "#" + c, slot.get(p));
            }
            for (Reg r : all) {
                if (slot.containsKey(r)) continue;
                Integer c = al.color.get(r);
                String key = c == null ? "own#" + r.name : r.type + "#" + c;
                Integer s = byClass.get(key);
                if (s == null) { s = slotTypes.size(); slotTypes.add(r.type); byClass.put(key, s); }
                slot.put(r, s);
            }
        } else {
            for (Reg r : all) if (!slot.containsKey(r)) { slot.put(r, slotTypes.size()); slotTypes.add(r.type); }
        }
        int scratch = slotTypes.size();
        int nLocals = scratch + 1;

        Code c = new Code(cp);
        c.className = opt.className;
        c.maxLocals = nLocals;
        for (int s = paramSlots; s <= scratch; s++) {
            if (s < slotTypes.size() && slotTypes.get(s) == IrType.INT) { c.iconst(0); c.istore(s); }
            else { emptyArray(c); c.astore(s); }
        }

        for (int bi = 0; bi < f.blocks.size(); bi++) {
            Block b = f.blocks.get(bi);
            String next = bi + 1 < f.blocks.size() ? f.blocks.get(bi + 1).label : null;
            c.label(b.label);
            for (Instr in : b.instrs) emit(c, prog, f, in, slot, scratch, next);
        }

        byte[] code = c.finish();
        c.maxLocals = nLocals;
        ByteArrayOutputStream bo = new ByteArrayOutputStream();
        DataOutputStream o = new DataOutputStream(bo);
        o.writeShort(0x0001 | 0x0008);
        o.writeShort(cp.utf8(f.name));
        o.writeShort(cp.utf8(methodDesc(f)));
        o.writeShort(1);
        o.writeShort(cp.utf8("Code"));
        o.writeInt(12 + code.length);
        o.writeShort(c.maxStack);
        o.writeShort(c.maxLocals);
        o.writeInt(code.length);
        o.write(code);
        o.writeShort(0);
        o.writeShort(0);
        return bo.toByteArray();
    }

    private static void emptyArray(Code c) {
        c.u1(0xb2);
        c.u2(c.cp.field(ARR, "EMPTY", ARR_DESC));
        c.stack(1);
    }

    private static void load(Code c, Operand o, Map<Reg, Integer> slot) {
        if (o instanceof Const) c.iconst(((Const) o).value);
        else {
            Reg r = (Reg) o;
            if (r.type == IrType.INT) c.iload(slot.get(r)); else c.aload(slot.get(r));
        }
    }

    private static void store(Code c, Reg r, Map<Reg, Integer> slot) {
        if (r.type == IrType.INT) c.istore(slot.get(r)); else c.astore(slot.get(r));
    }

    private static void emit(Code c, IRProgram prog, IRFunction f, Instr in, Map<Reg, Integer> slot, int scratch, String next) {
        switch (in.op) {
            case MOV:
                load(c, in.arg(0), slot); store(c, in.dst(), slot); break;
            case ADD: case SUB: case MUL: case DIV:
                load(c, in.arg(0), slot); load(c, in.arg(1), slot);
                c.op(in.op == Op.ADD ? 0x60 : in.op == Op.SUB ? 0x64 : in.op == Op.MUL ? 0x68 : 0x6c, -1);
                store(c, in.dst(), slot); break;
            case NEG:
                load(c, in.arg(0), slot); c.op(0x74, 0); store(c, in.dst(), slot); break;
            case ALOAD:
                load(c, in.arg(0), slot); load(c, in.arg(1), slot);
                c.invoke(0xb6, ARR, "get", "(I)I", -1); store(c, in.dst(), slot); break;
            case ASET:
                load(c, in.arg(0), slot); load(c, in.arg(1), slot); load(c, in.arg(2), slot);
                c.invoke(0xb6, ARR, "set", "(II)" + ARR_DESC, -2); store(c, in.dst(), slot); break;
            case ALEN:
                load(c, in.arg(0), slot); c.invoke(0xb6, ARR, "length", "()I", 0); store(c, in.dst(), slot); break;
            case CALL: {
                IRFunction callee = prog.functions.get(in.text);
                for (Operand a : in.args) load(c, a, slot);
                int n = callee.params.size();
                String rd = retDesc(callee.returns);
                c.invoke(0xb8, c.className, callee.name, methodDesc(callee), (rd.equals("V") ? 0 : 1) - n);
                List<Reg> rets = callee.returns;
                if (rets.size() == 1) store(c, in.dsts.get(0), slot);
                else if (rets.size() > 1) {
                    c.astore(scratch);
                    boolean ints = allInt(rets);
                    for (int i = 0; i < rets.size(); i++) {
                        c.aload(scratch); c.iconst(i);
                        if (ints) c.op(0x2e, -1);
                        else {
                            c.op(0x32, -1);
                            if (rets.get(i).type == IrType.INT) {
                                c.u1(0xc0); c.u2(c.cp.cls("java/lang/Integer"));
                                c.invoke(0xb6, "java/lang/Integer", "intValue", "()I", 0);
                            } else { c.u1(0xc0); c.u2(c.cp.cls(ARR)); }
                        }
                        store(c, in.dsts.get(i), slot);
                    }
                }
                break;
            }
            case JMP:
                if (!in.targets.get(0).equals(next)) c.jump(0xa7, in.targets.get(0), 0);
                break;
            case BR: {
                String t = in.targets.get(0), e = in.targets.get(1);
                Instr.Rel rel = in.rel;
                load(c, in.arg(0), slot); load(c, in.arg(1), slot);
                if (t.equals(next) && !e.equals(next)) {
                    c.jump(ifcmp(negate(rel)), e, -2);
                } else {
                    c.jump(ifcmp(rel), t, -2);
                    if (!e.equals(next)) c.jump(0xa7, e, 0);
                }
                break;
            }
            case RET: {
                List<Reg> rets = f.returns;
                if (rets.isEmpty()) { c.u1(0xb1); break; }
                if (rets.size() == 1) {
                    load(c, in.arg(0), slot);
                    c.op(rets.get(0).type == IrType.INT ? 0xac : 0xb0, -1);
                    break;
                }
                boolean ints = allInt(rets);
                c.iconst(rets.size());
                if (ints) { c.u1(0xbc); c.u1(10); }
                else { c.u1(0xbd); c.u2(c.cp.cls("java/lang/Object")); }
                for (int i = 0; i < rets.size(); i++) {
                    c.op(0x59, 1); c.iconst(i);
                    load(c, in.arg(i), slot);
                    if (ints) c.op(0x4f, -3);
                    else {
                        if (rets.get(i).type == IrType.INT) c.invoke(0xb8, "java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;", 0);
                        c.op(0x53, -3);
                    }
                }
                c.op(0xb0, -1);
                break;
            }
            case TRAP:
                c.u1(0xbb); c.u2(c.cp.cls("java/lang/AssertionError")); c.stack(1);
                c.op(0x59, 1);
                c.u1(0x12);
                int si = c.cp.string(in.text);
                if (si > 255) throw new IllegalStateException("constant pool index overflow");
                c.u1(si); c.stack(1);
                c.invoke(0xb7, "java/lang/AssertionError", "<init>", "(Ljava/lang/Object;)V", -2);
                c.op(0xbf, -1);
                break;
            default:
                throw new IllegalStateException("unsupported op " + in.op);
        }
    }

    private static int ifcmp(Instr.Rel r) {
        switch (r) {
            case EQ: return 0x9f; case NE: return 0xa0; case LT: return 0xa1;
            case GE: return 0xa2; case GT: return 0xa3; default: return 0xa4;
        }
    }

    private static Instr.Rel negate(Instr.Rel r) {
        switch (r) {
            case EQ: return Instr.Rel.NE; case NE: return Instr.Rel.EQ; case LT: return Instr.Rel.GE;
            case GE: return Instr.Rel.LT; case GT: return Instr.Rel.LE; default: return Instr.Rel.GT;
        }
    }

    public static void main(String[] args) throws Exception { FunnyCompiler.main(args); }

    public static final class FunnyCompiler {
        private FunnyCompiler() {}

        public static final class Options {
            public Set<Optimizer.Pass> passes = Optimizer.all();
            public boolean asserts = true;
            public boolean regAlloc = false;
            public String className = "FunnyProgram";
        }

        public static final class Compiled {
            public final Pipeline pipeline;
            public final IRProgram optimized;
            public final byte[] classBytes;
            public final String className;
            Compiled(Pipeline p, IRProgram o, byte[] b, String n) { pipeline = p; optimized = o; classBytes = b; className = n; }
        }

        public static Compiled compile(String src, Options o) throws Pipeline.FrontendError {
            Pipeline p = Pipeline.build(src, o.asserts);
            IRProgram opt = p.ir.copy();
            Optimizer.optimize(opt, o.passes);
            Jvm.Options jo = new Jvm.Options();
            jo.regAlloc = o.regAlloc;
            jo.className = o.className;
            return new Compiled(p, opt, Jvm.compile(opt, jo), o.className);
        }

        private static final class Loader extends ClassLoader {
            Loader() { super(FunnyCompiler.class.getClassLoader()); }
            Class<?> define(String name, byte[] b) { return defineClass(name, b, 0, b.length); }
        }

        public static Class<?> load(Compiled c) { return new Loader().define(c.className, c.classBytes); }

        public static Exec.Result run(Class<?> cls, final IRFunction sig, final List<Object> args, long timeoutMs) {
            final Method m = findMethod(cls, sig);
            ExecutorService ex = Executors.newSingleThreadExecutor(new ThreadFactory() {
                public Thread newThread(Runnable r) { Thread t = new Thread(null, r, "funny", 64L << 20); t.setDaemon(true); return t; }
            });
            try {
                Future<Object> fut = ex.submit(new Callable<Object>() {
                    public Object call() throws Exception {
                        Object[] a = new Object[args.size()];
                        for (int i = 0; i < a.length; i++) {
                            Object v = args.get(i);
                            a[i] = v instanceof int[] ? wrap((int[]) v) : v;
                        }
                        return m.invoke(null, a);
                    }
                });
                Object r = fut.get(timeoutMs, TimeUnit.MILLISECONDS);
                return Exec.ok(unpack(sig, r), 0);
            } catch (TimeoutException e) {
                return Exec.fail(new Interpreters.ExecError("step limit", true), 0);
            } catch (java.util.concurrent.ExecutionException e) {
                Throwable t = e.getCause();
                if (t instanceof InvocationTargetException) t = t.getCause();
                return Exec.fail(new Interpreters.ExecError(describe(t), t instanceof StackOverflowError), 0);
            } catch (InterruptedException e) {
                throw new IllegalStateException(e);
            } finally {
                ex.shutdownNow();
            }
        }

        public static String describe(Throwable t) {
            if (t instanceof ArithmeticException) return "division by zero";
            if (t instanceof ArrayIndexOutOfBoundsException) return "index out of bounds";
            if (t instanceof AssertionError) return String.valueOf(t.getMessage());
            if (t instanceof StackOverflowError) return "step limit";
            return t.toString();
        }

        private static Method findMethod(Class<?> cls, IRFunction sig) {
            for (Method m : cls.getDeclaredMethods())
                if (m.getName().equals(sig.name) && m.getParameterTypes().length == sig.params.size()) return m;
            throw new IllegalArgumentException("no method " + sig.name);
        }

        private static List<Object> unpack(IRFunction sig, Object r) {
            List<Object> out = new ArrayList<Object>();
            List<Reg> rets = sig.returns;
            if (rets.isEmpty()) return out;
            if (rets.size() == 1) { out.add(norm(r)); return out; }
            if (r instanceof int[]) { for (int v : (int[]) r) out.add(v); }
            else for (Object v : (Object[]) r) out.add(norm(v));
            return out;
        }

        private static Object norm(Object v) { return v != null && v.getClass() == arrayClass() ? unwrap(v) : v; }

        private static Class<?> arrCls;
        public static Class<?> arrayClass() {
            try { if (arrCls == null) arrCls = Class.forName("ImmutableIntArray"); return arrCls; }
            catch (ClassNotFoundException e) { throw new IllegalStateException("класс ImmutableIntArray (пакет по умолчанию) не найден в classpath", e); }
        }
        public static Object wrap(int[] v) { return invoke(null, "of", new Class<?>[]{int[].class}, (Object) v); }
        public static int[] unwrap(Object o) { return (int[]) invoke(o, "toArray", new Class<?>[0]); }
        public static Object empty() {
            try { return arrayClass().getField("EMPTY").get(null); } catch (Exception e) { throw new IllegalStateException(e); }
        }

        public static Object invoke(Object o, String name, Class<?>[] types, Object... args) {
            try { return arrayClass().getMethod(name, types).invoke(o, args); }
            catch (java.lang.reflect.InvocationTargetException e) {
                if (e.getCause() instanceof RuntimeException) throw (RuntimeException) e.getCause();
                throw new IllegalStateException(e.getCause());
            } catch (Exception e) { throw new IllegalStateException(e); }
        }

        public static void main(String[] args) throws Exception {
            System.exit(cli(args, System.out, System.err));
        }

        static final String USAGE = "usage: java org.example.Jvm <file.funny> [-o dir] [--class Name] [--no-opt | --opt список] [--regalloc] [--no-asserts] [--ir]\n"
                + "                                 [--run функция арг...] [--expect результат]\n"
                + "  -o dir      куда писать .class (по умолчанию out), имя класса по умолчанию = имя файла\n"
                + "  --run f ... вызвать функцию f в JVM из записанного .class; массивы в аргументах: [1,2,3]\n"
                + "  --expect    ожидаемый результат, например \"[610]\" или \"error: division by zero\"\n"
                + "коды выхода: 0 успех, 1 ошибки компиляции, 2 неверные аргументы, 3 исключение при --run, 4 результат != --expect";

        public static int cli(String[] args, java.io.PrintStream out, java.io.PrintStream err) throws Exception {
            Options o = new Options();
            String file = null, outDir = "out", runFn = null, expect = null, cls = null;
            List<String> runArgs = new ArrayList<String>();
            boolean dumpIr = false;
            for (int i = 0; i < args.length; i++) {
                String a = args[i];
                if (a.equals("--no-opt")) o.passes = Optimizer.none();
                else if (a.equals("--opt")) o.passes = Optimizer.parse(args[++i]);
                else if (a.equals("--regalloc")) o.regAlloc = true;
                else if (a.equals("--no-asserts")) o.asserts = false;
                else if (a.equals("--class")) cls = args[++i];
                else if (a.equals("-o")) outDir = args[++i];
                else if (a.equals("--ir")) dumpIr = true;
                else if (a.equals("--expect")) expect = args[++i];
                else if (a.equals("--run")) {
                    runFn = args[++i];
                    while (i + 1 < args.length && !args[i + 1].startsWith("--") && !args[i + 1].equals("-o")) runArgs.add(args[++i]);
                } else file = a;
            }
            if (file == null) { err.println(USAGE); return 2; }
            if (cls == null) {
                String base = Paths.get(file).getFileName().toString();
                int dot = base.lastIndexOf('.');
                cls = (dot > 0 ? base.substring(0, dot) : base).replaceAll("[^A-Za-z0-9_$]", "_");
                if (cls.isEmpty() || Character.isDigit(cls.charAt(0))) cls = "F" + cls;
            }
            o.className = cls;
            String src = new String(Files.readAllBytes(Paths.get(file)), StandardCharsets.UTF_8);
            Compiled c;
            try {
                c = compile(src, o);
            } catch (Pipeline.FrontendError e) {
                for (org.example.funny.parser.Diagnostic d : e.diagnostics) err.println(file + ":" + d);
                return 1;
            }
            if (dumpIr) out.println(IR.IRPrinter.text(c.optimized));
            Path p = Paths.get(outDir, c.className + ".class");
            if (p.getParent() != null) Files.createDirectories(p.getParent());
            Files.write(p, c.classBytes);
            out.println("written " + p + " (" + c.classBytes.length + " bytes)");
            if (runFn == null) return 0;

            IRFunction sig = c.optimized.get(runFn);
            if (sig == null) { err.println("no function " + runFn); return 2; }
            if (sig.params.size() != runArgs.size()) { err.println(runFn + " expects " + sig.params.size() + " arguments, got " + runArgs.size()); return 2; }
            List<Object> vals = new ArrayList<Object>();
            for (int i = 0; i < runArgs.size(); i++) {
                Object v = parseArg(runArgs.get(i));
                if ((v instanceof int[]) != (sig.params.get(i).type == IrType.ARRAY)) { err.println("argument " + (i + 1) + " has the wrong type"); return 2; }
                vals.add(v);
            }

            Class<?> k = new Loader().define(c.className, Files.readAllBytes(p));
            Exec.Result r = run(k, sig, vals, 10000);
            String text = r.toString();
            out.println(text);
            if (expect != null) {
                boolean same = text.replaceAll("\\s+", "").equals(expect.replaceAll("\\s+", ""));
                if (!same) { err.println("expected " + expect + ", got " + text); return 4; }
                return 0;
            }
            return r.error != null ? 3 : 0;
        }

        static Object parseArg(String s) {
            s = s.trim();
            if (s.startsWith("[")) {
                String in = s.substring(1, s.length() - 1).trim();
                if (in.isEmpty()) return new int[0];
                String[] ps = in.split(",");
                int[] r = new int[ps.length];
                for (int i = 0; i < r.length; i++) r[i] = Integer.parseInt(ps[i].trim());
                return r;
            }
            return Integer.valueOf(s);
        }
    }
}
