package org.example;

import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.example.Analysis.*;
import org.example.IR.*;
import org.example.IRGen.*;
import org.example.Interpreters.*;
import org.example.Optimizer.*;

public final class IR {
    private IR() {}

    public interface Operand {
    }

    public static final class Const implements Operand {
        public final int value;

        public Const(int value) { this.value = value; }

        @Override public boolean equals(Object o) {
            return o instanceof Const && ((Const) o).value == value;
        }
        @Override public int hashCode() {
            return value;
        }
        @Override public String toString() {
            return Integer.toString(value);
        }
    }

    public static final class Reg implements Operand {
        public enum Kind { PARAM, RETURN, LOCAL, TEMP }

        public final String name;
        public final IrType type;
        public final Kind kind;

        public Reg(String name, IrType type, Kind kind) {
            this.name = name;
            this.type = type;
            this.kind = kind;
        }

        public boolean isTemp() {
            return kind == Kind.TEMP;
        }

        @Override public boolean equals(Object o) {
            return o instanceof Reg && ((Reg) o).name.equals(name);
        }
        @Override public int hashCode() { return name.hashCode(); }
        @Override public String toString() { return name; }
    }

    public enum IrType {
        INT("int"), ARRAY("int[]");

        public final String text;
        IrType(String text) {
            this.text = text;
        }
        @Override public String toString() {
            return text;
        }
    }

    public static final class Instr {
        public enum Op { MOV, ADD, SUB, MUL, DIV, NEG, ALOAD, ASTORE, ALEN, ACOPY, CALL, BR, JMP, RET, TRAP }

        public enum Rel {
            EQ("=="), NE("!="), LT("<"), LE("<="), GT(">"), GE(">=");

            public final String text;
            Rel(String text) { this.text = text; }

            public boolean eval(int a, int b) {
                switch (this) {
                    case EQ: return a == b;
                    case NE: return a != b;
                    case LT: return a < b;
                    case LE: return a <= b;
                    case GT: return a > b;
                    default: return a >= b;
                }
            }
            public static Rel of(String s) {
                for (Rel r : values()) if (r.text.equals(s)) return r;
                throw new IllegalArgumentException("unknown relation " + s);
            }
        }

        public final Op op;
        public final List<Reg> dsts;
        public final List<Operand> args;
        public final List<String> targets;
        public final Rel rel;
        public final String text;
        public final int line, col;

        private Instr(Op op, List<Reg> dsts, List<Operand> args, List<String> targets, Rel rel, String text, int line, int col) {
            this.op = op;
            this.dsts = Collections.unmodifiableList(new ArrayList<Reg>(dsts));
            this.args = Collections.unmodifiableList(new ArrayList<Operand>(args));
            this.targets = Collections.unmodifiableList(new ArrayList<String>(targets));
            this.rel = rel;
            this.text = text;
            this.line = line;
            this.col = col;
        }

        private static final List<Reg> NO_REGS = Collections.<Reg>emptyList();
        private static final List<Operand> NO_ARGS = Collections.<Operand>emptyList();
        private static final List<String> NO_LABELS = Collections.<String>emptyList();

        public static Instr mov(Reg d, Operand a) {
            return new Instr(Op.MOV, one(d), oneA(a), NO_LABELS, null, null, 0, 0);
        }
        public static Instr bin(Op op, Reg d, Operand a, Operand b) {
            if (op != Op.ADD && op != Op.SUB && op != Op.MUL && op != Op.DIV) throw new IllegalArgumentException(op.toString());
            return new Instr(op, one(d), twoA(a, b), NO_LABELS, null, null, 0, 0);
        }
        public static Instr neg(Reg d, Operand a) {
            return new Instr(Op.NEG, one(d), oneA(a), NO_LABELS, null, null, 0, 0);
        }
        public static Instr aload(Reg d, Reg arr, Operand idx) {
            return new Instr(Op.ALOAD, one(d), twoA(arr, idx), NO_LABELS, null, null, 0, 0);
        }
        public static Instr astore(Reg arr, Operand idx, Operand val) {
            List<Operand> as = new ArrayList<Operand>(); as.add(arr); as.add(idx); as.add(val);
            return new Instr(Op.ASTORE, NO_REGS, as, NO_LABELS, null, null, 0, 0);
        }
        public static Instr alen(Reg d, Reg arr) {
            return new Instr(Op.ALEN, one(d), oneA(arr), NO_LABELS, null, null, 0, 0);
        }
        public static Instr acopy(Reg d, Reg src) {
            return new Instr(Op.ACOPY, one(d), oneA(src), NO_LABELS, null, null, 0, 0);
        }
        public static Instr call(List<Reg> ds, String callee, List<Operand> args) {
            return new Instr(Op.CALL, ds, args, NO_LABELS, null, callee, 0, 0);
        }
        public static Instr br(Rel rel, Operand a, Operand b, String t, String f) {
            List<String> ts = new ArrayList<String>(); ts.add(t); ts.add(f);
            return new Instr(Op.BR, NO_REGS, twoA(a, b), ts, rel, null, 0, 0);
        }
        public static Instr jmp(String target) {
            List<String> ts = new ArrayList<String>(); ts.add(target);
            return new Instr(Op.JMP, NO_REGS, NO_ARGS, ts, null, null, 0, 0);
        }
        public static Instr ret(List<Operand> vals) {
            return new Instr(Op.RET, NO_REGS, vals, NO_LABELS, null, null, 0, 0);
        }
        public static Instr trap(String msg) {
            return new Instr(Op.TRAP, NO_REGS, NO_ARGS, NO_LABELS, null, msg, 0, 0);
        }

        private static List<Reg> one(Reg d) {
            List<Reg> l = new ArrayList<Reg>(); l.add(d);
            return l;
        }
        private static List<Operand> oneA(Operand a) {
            List<Operand> l = new ArrayList<Operand>(); l.add(a);
            return l;
        }
        private static List<Operand> twoA(Operand a, Operand b) {
            List<Operand> l = new ArrayList<Operand>(); l.add(a); l.add(b);
            return l;
        }

        public Instr at(int line, int col) {
            return new Instr(op, dsts, args, targets, rel, text, line, col);
        }
        public Instr withArgs(List<Operand> newArgs) {
            return new Instr(op, dsts, newArgs, targets, rel, text, line, col);
        }
        public Instr withTargets(List<String> newTargets) {
            return new Instr(op, dsts, args, newTargets, rel, text, line, col);
        }
        public Instr replaceWith(Instr other) {
            return other.at(line, col);
        }

        public boolean isTerminator() {
            return op == Op.BR || op == Op.JMP || op == Op.RET || op == Op.TRAP;
        }

        public List<Reg> uses() {
            List<Reg> r = new ArrayList<Reg>();
            for (Operand a : args) if (a instanceof Reg) r.add((Reg) a);
            return r;
        }

        public Reg dst() {
            return dsts.isEmpty() ? null : dsts.get(0);
        }
        public Operand arg(int i) {
            return args.get(i);
        }

        @Override public String toString() {
            return IRPrinter.format(this);
        }
    }

    public static final class Block {
        public final String label;
        public List<Instr> instrs = new ArrayList<Instr>();
        public final List<Block> succs = new ArrayList<Block>();
        public final List<Block> preds = new ArrayList<Block>();

        public Block(String label) {
            this.label = label;
        }

        public Instr terminator() {
            return instrs.isEmpty() ? null : instrs.get(instrs.size() - 1);
        }
        public boolean isTerminated() {
            Instr t = terminator();
            return t != null && t.isTerminator();
        }

        @Override public String toString() {
            return label;
        }
    }

    public static final class IRFunction {
        public final String name;
        public final List<Reg> params = new ArrayList<Reg>();
        public final List<Reg> returns = new ArrayList<Reg>();
        public final List<Reg> locals = new ArrayList<Reg>();
        public List<Block> blocks = new ArrayList<Block>();

        public IRFunction(String name) {
            this.name = name;
        }

        public Block entry() {
            return blocks.get(0);
        }

        public Block block(String label) {
            for (Block b : blocks) if (b.label.equals(label)) return b;
            throw new IllegalStateException("no block " + label + " in " + name);
        }

        public List<Reg> temps() {
            Set<Reg> s = new LinkedHashSet<Reg>();
            for (Block b : blocks) {
                for (Instr in : b.instrs) {
                    for (Reg d : in.dsts) if (d.isTemp()) s.add(d);
                    for (Reg u : in.uses()) if (u.isTemp()) s.add(u);
                }
            }
            return new ArrayList<Reg>(s);
        }

        public int instrCount() {
            int n = 0;
            for (Block b : blocks) n += b.instrs.size();
            return n;
        }

        public IRFunction copy() {
            IRFunction f = new IRFunction(name);
            f.params.addAll(params);
            f.returns.addAll(returns);
            f.locals.addAll(locals);
            for (Block b : blocks) {
                Block nb = new Block(b.label);
                nb.instrs.addAll(b.instrs);
                f.blocks.add(nb);
            }
            Cfg.rebuildEdges(f);
            return f;
        }
    }

    public static final class IRProgram {
        public final Map<String, IRFunction> functions = new LinkedHashMap<String, IRFunction>();

        public IRFunction get(String name) {
            return functions.get(name);
        }
        public List<IRFunction> list() {
            return new ArrayList<IRFunction>(functions.values());
        }

        public IRProgram copy() {
            IRProgram p = new IRProgram();
            for (IRFunction f : functions.values()) p.functions.put(f.name, f.copy());
            return p;
        }
    }

    public static final class IRPrinter {
        private IRPrinter() {}

        public static String format(Instr in) {
            switch (in.op) {
                case MOV:    return in.dst() + " = " + in.arg(0);
                case ADD:    return in.dst() + " = " + in.arg(0) + " + " + in.arg(1);
                case SUB:    return in.dst() + " = " + in.arg(0) + " - " + in.arg(1);
                case MUL:    return in.dst() + " = " + in.arg(0) + " * " + in.arg(1);
                case DIV:    return in.dst() + " = " + in.arg(0) + " / " + in.arg(1);
                case NEG:    return in.dst() + " = -" + in.arg(0);
                case ALOAD:  return in.dst() + " = " + in.arg(0) + "[" + in.arg(1) + "]";
                case ASTORE: return in.arg(0) + "[" + in.arg(1) + "] = " + in.arg(2);
                case ALEN:   return in.dst() + " = len " + in.arg(0);
                case ACOPY:  return in.dst() + " = copy " + in.arg(0);
                case CALL:   return join(in.dsts) + " = call " + in.text + "(" + join(in.args) + ")";
                case BR:     return "br " + in.arg(0) + " " + in.rel.text + " " + in.arg(1) + ", " + in.targets.get(0) + ", " + in.targets.get(1);
                case JMP:    return "jmp " + in.targets.get(0);
                case RET:    return in.args.isEmpty() ? "ret" : "ret " + join(in.args);
                default:     return "trap \"" + in.text + "\"";
            }
        }

        private static String join(List<?> xs) {
            StringBuilder sb = new StringBuilder();
            for (int i = 0; i < xs.size(); i++) {
                if (i > 0) sb.append(", ");
                sb.append(xs.get(i));
            }
            return sb.toString();
        }

        private static String decls(List<Reg> rs) {
            StringBuilder sb = new StringBuilder();
            for (int i = 0; i < rs.size(); i++) {
                if (i > 0) sb.append(", ");
                sb.append(rs.get(i).name).append(": ").append(rs.get(i).type);
            }
            return sb.toString();
        }

        public static String text(IRFunction f) {
            StringBuilder sb = new StringBuilder();
            sb.append("func ").append(f.name).append("(").append(decls(f.params)).append(") -> (").append(decls(f.returns)).append(")\n");
            if (!f.locals.isEmpty()) sb.append("  locals: ").append(decls(f.locals)).append('\n');
            List<Reg> temps = f.temps();
            if (!temps.isEmpty()) sb.append("  temps:  ").append(decls(temps)).append('\n');
            for (Block b : f.blocks) {
                sb.append("  ").append(b.label).append(":\n");
                for (Instr in : b.instrs) sb.append("    ").append(format(in)).append('\n');
            }
            return sb.toString();
        }

        public static String text(IRProgram p) {
            StringBuilder sb = new StringBuilder();
            boolean first = true;
            for (IRFunction f : p.functions.values()) {
                if (!first) sb.append('\n');
                first = false;
                sb.append(text(f));
            }
            return sb.toString();
        }

        private static String q(String s) {
            StringBuilder sb = new StringBuilder("\"");
            for (char c : s.toCharArray()) {
                switch (c) {
                    case '"':  sb.append("\\\""); break;
                    case '\\': sb.append("\\\\"); break;
                    case '\n': sb.append("\\n"); break;
                    default:
                        if (c < 0x20) sb.append(String.format("\\u%04x", (int) c)); else sb.append(c);
                }
            }
            return sb.append('"').toString();
        }

        private static String operandJson(Operand o) {
            return o instanceof Const ? Integer.toString(((Const) o).value) : q(o.toString());
        }

        private static String regsJson(List<Reg> rs) {
            StringBuilder sb = new StringBuilder("[");
            for (int i = 0; i < rs.size(); i++) {
                if (i > 0) sb.append(", ");
                sb.append("{\"name\": ").append(q(rs.get(i).name)).append(", \"type\": ").append(q(rs.get(i).type.text)).append("}");
            }
            return sb.append("]").toString();
        }

        public static String instrJson(Instr in) {
            StringBuilder sb = new StringBuilder("{\"op\": ").append(q(in.op.toString()));
            if (!in.dsts.isEmpty()) {
                sb.append(", \"dsts\": [");
                for (int i = 0; i < in.dsts.size(); i++) sb.append(i > 0 ? ", " : "").append(q(in.dsts.get(i).name));
                sb.append("]");
            }
            if (!in.args.isEmpty()) {
                sb.append(", \"args\": [");
                for (int i = 0; i < in.args.size(); i++) sb.append(i > 0 ? ", " : "").append(operandJson(in.args.get(i)));
                sb.append("]");
            }
            if (in.rel != null) sb.append(", \"rel\": ").append(q(in.rel.text));
            if (!in.targets.isEmpty()) {
                sb.append(", \"targets\": [");
                for (int i = 0; i < in.targets.size(); i++) sb.append(i > 0 ? ", " : "").append(q(in.targets.get(i)));
                sb.append("]");
            }
            if (in.text != null) sb.append(in.op == Instr.Op.CALL ? ", \"callee\": " : ", \"msg\": ").append(q(in.text));
            if (in.line > 0) sb.append(", \"line\": ").append(in.line).append(", \"col\": ").append(in.col);
            return sb.append("}").toString();
        }

        public static String json(IRFunction f, RegAlloc.Allocation alloc) {
            StringBuilder sb = new StringBuilder();
            sb.append("    {\"name\": ").append(q(f.name)).append(",\n");
            sb.append("     \"params\": ").append(regsJson(f.params)).append(",\n");
            sb.append("     \"returns\": ").append(regsJson(f.returns)).append(",\n");
            sb.append("     \"locals\": ").append(regsJson(f.locals)).append(",\n");
            sb.append("     \"temps\": ").append(regsJson(f.temps())).append(",\n");
            if (alloc != null) sb.append("     \"allocation\": ").append(alloc.toJson()).append(",\n");
            sb.append("     \"blocks\": [\n");
            for (int i = 0; i < f.blocks.size(); i++) {
                Block b = f.blocks.get(i);
                sb.append("       {\"label\": ").append(q(b.label)).append(", \"succs\": [");
                for (int j = 0; j < b.succs.size(); j++) sb.append(j > 0 ? ", " : "").append(q(b.succs.get(j).label));
                sb.append("], \"instrs\": [\n");
                for (int j = 0; j < b.instrs.size(); j++) {
                    sb.append("         ").append(instrJson(b.instrs.get(j))).append(j + 1 < b.instrs.size() ? ",\n" : "\n");
                }
                sb.append("       ]}").append(i + 1 < f.blocks.size() ? ",\n" : "\n");
            }
            sb.append("     ]}");
            return sb.toString();
        }

        public static String json(IRProgram p, Map<String, RegAlloc.Allocation> allocs) {
            StringBuilder sb = new StringBuilder("{\"functions\": [\n");
            int i = 0, n = p.functions.size();
            for (IRFunction f : p.functions.values()) {
                sb.append(json(f, allocs == null ? null : allocs.get(f.name)));
                sb.append(++i < n ? ",\n" : "\n");
            }
            return sb.append("]}\n").toString();
        }
    }
}
