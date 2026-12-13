package org.example;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import org.example.Type;
import org.example.funny.parser.Node;
import org.example.Analysis.*;
import org.example.IR.*;
import org.example.IRGen.*;
import org.example.Interpreters.*;
import org.example.Optimizer.*;

public final class Interpreters {
    private Interpreters() {}

    public static final class Exec {
        private Exec() {}

        public static final class Result {
            public final List<Object> values;
            public final String error;
            public final boolean stepLimit;
            public final long steps;
            Result(List<Object> v, String e, boolean sl, long steps) {
                values = v;
                error = e;
                stepLimit = sl;
                this.steps = steps;
            }

            public boolean sameAs(Result o) {
                if ((error == null) != (o.error == null)) return false;
                if (error != null) return error.equals(o.error);
                if (values.size() != o.values.size()) return false;
                for (int i = 0; i < values.size(); i++) {
                    Object a = values.get(i), b = o.values.get(i);
                    if (a instanceof int[] && b instanceof int[]) {
                        if (!Arrays.equals((int[]) a, (int[]) b)) return false;
                    }
                    else if (!a.equals(b)) return false;
                }
                return true;
            }

            @Override public String toString() {
                if (error != null) return "error: " + error;
                List<String> s = new ArrayList<String>();
                for (Object v : values) s.add(v instanceof int[] ? Arrays.toString((int[]) v) : String.valueOf(v));
                return s.toString();
            }
        }

        public static Result ok(List<Object> v, long steps) {
            return new Result(v, null, false, steps);
        }
        public static Result fail(ExecError e, long steps) {
            return new Result(null, e.getMessage(), e.stepLimit, steps);
        }

        public static Object copyVal(Object v) {
            return v instanceof int[] ? ((int[]) v).clone() : v;
        }

        public static int div(int a, int b) {
            if (b == 0) throw new ExecError("division by zero");
            return a / b;
        }

        public static int[] set(int[] a, int i, int v) {
            if (i < 0) throw new ExecError("index out of bounds");
            int[] r = java.util.Arrays.copyOf(a, Math.max(a.length, i + 1));
            r[i] = v;
            return r;
        }

        public static int at(int[] arr, int i) {
            if (i < 0 || i >= arr.length) throw new ExecError("index out of bounds");
            return arr[i];
        }
    }

    public static final class ExecError extends RuntimeException {
        public final boolean stepLimit;
        public ExecError(String msg) {
            this(msg, false);
        }
        public ExecError(String msg, boolean stepLimit) {
            super(msg, null, false, false);
            this.stepLimit = stepLimit;
        }
    }

    public static final class IRInterpreter {
        private final IRProgram prog;
        private final long limit;
        private long steps;

        public IRInterpreter(IRProgram prog, long stepLimit) {
            this.prog = prog;
            this.limit = stepLimit;
        }

        public Exec.Result run(String func, List<Object> args) {
            steps = 0;
            try {
                return Exec.ok(call(prog.functions.get(func), args), steps);
            } catch (ExecError e) {
                return Exec.fail(e, steps);
            } catch (StackOverflowError e) {
                return Exec.fail(new ExecError("step limit", true), steps);
            }
        }

        private int intOf(Operand o, Map<String, Object> env) {
            if (o instanceof Const) return ((Const) o).value;
            Object v = env.get(((Reg) o).name);
            return v == null ? 0 : (Integer) v;
        }

        private int[] arrOf(Operand o, Map<String, Object> env) {
            Object v = env.get(((Reg) o).name);
            return v == null ? new int[0] : (int[]) v;
        }

        private List<Object> call(IRFunction f, List<Object> args) {
            Map<String, Object> env = new HashMap<String, Object>();
            for (int i = 0; i < f.params.size(); i++) env.put(f.params.get(i).name, Exec.copyVal(args.get(i)));
            Block b = f.entry();
            while (true) {
                for (Instr in : b.instrs) {
                    if (++steps > limit) throw new ExecError("step limit", true);
                    switch (in.op) {
                        case MOV: env.put(in.dst().name, valOf(in.arg(0), env)); break;
                        case ADD: env.put(in.dst().name, intOf(in.arg(0), env) + intOf(in.arg(1), env)); break;
                        case SUB: env.put(in.dst().name, intOf(in.arg(0), env) - intOf(in.arg(1), env)); break;
                        case MUL: env.put(in.dst().name, intOf(in.arg(0), env) * intOf(in.arg(1), env)); break;
                        case DIV: env.put(in.dst().name, Exec.div(intOf(in.arg(0), env), intOf(in.arg(1), env))); break;
                        case NEG: env.put(in.dst().name, -intOf(in.arg(0), env)); break;
                        case ALOAD: {
                            int[] a = arrOf(in.arg(0), env);
                            env.put(in.dst().name, Exec.at(a, intOf(in.arg(1), env)));
                            break;
                        }
                        case ASET: {
                            int[] a = arrOf(in.arg(0), env);
                            env.put(in.dst().name, Exec.set(a, intOf(in.arg(1), env), intOf(in.arg(2), env)));
                            break;
                        }
                        case ALEN: env.put(in.dst().name, arrOf(in.arg(0), env).length); break;
                        case CALL: {
                            List<Object> as = new ArrayList<Object>();
                            for (Operand o : in.args) as.add(o instanceof Const ? (Object) ((Const) o).value : Exec.copyVal(valOf(o, env)));
                            IRFunction g = prog.functions.get(in.text);
                            List<Object> rs = call(g, as);
                            for (int i = 0; i < in.dsts.size(); i++) env.put(in.dsts.get(i).name, rs.get(i));
                            break;
                        }
                        case BR: {
                            boolean c = in.rel.eval(intOf(in.arg(0), env), intOf(in.arg(1), env));
                            b = f.block(in.targets.get(c ? 0 : 1));
                            break;
                        }
                        case JMP: b = f.block(in.targets.get(0)); break;
                        case RET: {
                            List<Object> rs = new ArrayList<Object>();
                            for (Operand o : in.args) rs.add(valOf(o, env));
                            return rs;
                        }
                        case TRAP: throw new ExecError(in.text);
                        default: throw new IllegalStateException(in.op.toString());
                    }
                }
            }
        }

        private Object valOf(Operand o, Map<String, Object> env) {
            if (o instanceof Const) return ((Const) o).value;
            Reg r = (Reg) o;
            Object v = env.get(r.name);
            if (v == null) return r.type == IrType.INT ? (Object) 0 : new int[0];
            return v;
        }
    }

    public static final class AstInterpreter {
        private final Map<String, Node> funcs = new HashMap<String, Node>();
        private final Map<Node, Type> types;
        private final boolean asserts;
        private final long limit;
        private long steps;

        public AstInterpreter(Node program, Map<Node, Type> types, boolean asserts, long stepLimit) {
            this.types = types;
            this.asserts = asserts;
            this.limit = stepLimit;
            for (Node k : program.kids) if (k.kind.equals("Function") && !funcs.containsKey(k.value)) funcs.put(k.value, k);
        }

        private static final class Ret extends RuntimeException {
            final List<Object> vals;
            Ret(List<Object> v) {
                super(null, null, false, false);
                vals = v;
            }
        }

        public Exec.Result run(String func, List<Object> args) {
            steps = 0;
            try {
                return Exec.ok(call(funcs.get(func), args), steps);
            } catch (ExecError e) {
                return Exec.fail(e, steps);
            } catch (StackOverflowError e) {
                return Exec.fail(new ExecError("step limit", true), steps);
            }
        }

        private static Node kid(Node n, String kind) {
            for (Node k : n.kids) if (k.kind.equals(kind)) return k;
            return null;
        }

        private List<Object> call(Node f, List<Object> args) {
            Map<String, Object> env = new HashMap<String, Object>();
            List<Node> ps = kid(f, "Params").kids;
            for (int i = 0; i < ps.size(); i++) env.put(ps.get(i).value, Exec.copyVal(args.get(i)));
            for (Node r : kid(f, "Returns").kids) env.put(r.value, types.get(r) == Type.INT_ARRAY ? null : (Object) 0);
            Node uses = kid(f, "Uses");
            if (uses != null) for (Node u : uses.kids) env.put(u.value, types.get(u) == Type.INT_ARRAY ? null : (Object) 0);
            try {
                stmt(kid(f, "Body").kids.get(0), env);
            } catch (Ret r) {
                return r.vals;
            }
            List<Object> out = new ArrayList<Object>();
            for (Node r : kid(f, "Returns").kids) {
                Object v = env.get(r.value);
                out.add(v == null ? new int[0] : v);
            }
            return out;
        }

        private void tick() {
            if (++steps > limit) throw new ExecError("step limit", true);
        }

        private void stmt(Node s, Map<String, Object> env) {
            tick();
            switch (s.kind) {
                case "Block": for (Node k : s.kids) stmt(k, env); break;
                case "Assign": env.put(s.kids.get(0).value, Exec.copyVal(expr(s.kids.get(1), env))); break;
                case "ArrayAssign": {
                    Node t = s.kids.get(0);
                    String name = t.kids.get(0).value;
                    int[] a = arr(env.get(name));
                    int i = (Integer) expr(t.kids.get(1), env);
                    int v = (Integer) expr(s.kids.get(1), env);
                    env.put(name, Exec.set(a, i, v));
                    break;
                }
                case "TupleAssign": {
                    List<Object> rs = callNode(s.kids.get(1), env);
                    List<Node> ts = s.kids.get(0).kids;
                    for (int i = 0; i < ts.size(); i++) env.put(ts.get(i).value, rs.get(i));
                    break;
                }
                case "If": {
                    if (cond(s.kids.get(0), env)) stmt(s.kids.get(1).kids.get(0), env);
                    else if (s.kids.size() > 2) stmt(s.kids.get(2).kids.get(0), env);
                    break;
                }
                case "While": {
                    Node body = s.kids.get(s.kids.size() - 1);
                    while (cond(s.kids.get(0), env)) { tick(); stmt(body.kids.get(0), env); }
                    break;
                }
                case "Assert": {
                    if (asserts && executable(s.kids.get(0)) && !cond(s.kids.get(0), env))
                        throw new ExecError("assertion failed at " + s.line + ":" + s.col);
                    break;
                }
                case "Assume": break;
                default: throw new IllegalStateException(s.kind);
            }
        }

        private static int[] arr(Object o) {
            return o == null ? new int[0] : (int[]) o;
        }

        private static boolean executable(Node c) {
            switch (c.kind) {
                case "Bool": case "Compare": return true;
                case "Not": return executable(c.kids.get(0));
                case "And": case "Or": case "Implies": return executable(c.kids.get(0)) && executable(c.kids.get(1));
                default: return false;
            }
        }

        private boolean cond(Node c, Map<String, Object> env) {
            switch (c.kind) {
                case "Bool": return c.value.equals("true");
                case "Compare": {
                    int l = (Integer) expr(c.kids.get(0), env);
                    int r = (Integer) expr(c.kids.get(1), env);
                    return Instr.Rel.of(c.value).eval(l, r);
                }
                case "Not": return !cond(c.kids.get(0), env);
                case "And": return cond(c.kids.get(0), env) && cond(c.kids.get(1), env);
                case "Or": return cond(c.kids.get(0), env) || cond(c.kids.get(1), env);
                case "Implies": return !cond(c.kids.get(0), env) || cond(c.kids.get(1), env);
                default: throw new IllegalStateException("condition is not executable: " + c.kind);
            }
        }

        private List<Object> callNode(Node c, Map<String, Object> env) {
            List<Object> as = new ArrayList<Object>();
            for (Node a : c.kids) as.add(Exec.copyVal(expr(a, env)));
            tick();
            return call(funcs.get(c.value), as);
        }

        private Object expr(Node e, Map<String, Object> env) {
            switch (e.kind) {
                case "Num": return new BigInteger(e.value).intValue();
                case "Var": {
                    Object v = env.get(e.value);
                    if (v == null && types.get(e) == Type.INT_ARRAY) return new int[0];
                    return v;
                }
                case "Binary": {
                    int l = (Integer) expr(e.kids.get(0), env);
                    int r = (Integer) expr(e.kids.get(1), env);
                    switch (e.value) {
                        case "+": return l + r;
                        case "-": return l - r;
                        case "*": return l * r;
                        default: return Exec.div(l, r);
                    }
                }
                case "Unary": return -(Integer) expr(e.kids.get(0), env);
                case "Index": {
                    int[] a = arr(expr(e.kids.get(0), env));
                    return Exec.at(a, (Integer) expr(e.kids.get(1), env));
                }
                case "Call": {
                    if (e.value.equals("length")) return arr(expr(e.kids.get(0), env)).length;
                    return callNode(e, env).get(0);
                }
                default: throw new IllegalStateException(e.kind);
            }
        }
    }
}
