package org.example;

import java.util.ArrayList;
import java.util.EnumMap;
import java.util.EnumSet;
import java.util.HashMap;
import java.util.HashSet;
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

public final class Optimizer {
    private Optimizer() {}

    public enum Pass {
        CONST("const"), COPY("copy"), ALGEBRA("algebra"), CSE("cse"), DCE("dce"), CFG("cfg");
        public final String key;
        Pass(String key) { this.key = key; }
    }

    public static Set<Pass> all() {
        return EnumSet.allOf(Pass.class);
    }
    public static Set<Pass> none() {
        return EnumSet.noneOf(Pass.class);
    }

    public static Set<Pass> parse(String list) {
        if (list.equals("all")) return all();
        Set<Pass> s = none();
        if (list.equals("none") || list.isEmpty()) return s;
        for (String part : list.split(",")) {
            boolean found = false;
            for (Pass p : Pass.values()) {
                if (p.key.equals(part.trim())) { s.add(p); found = true; }
            }
            if (!found) throw new IllegalArgumentException("unknown optimization '" + part + "' (known: const,copy,algebra,cse,dce,cfg)");
        }
        return s;
    }

    public static final class Stats {
        public int iterations;
        public final Map<Pass, Integer> changes = new EnumMap<Pass, Integer>(Pass.class);
        int total() {
            int t = 0; for (int v : changes.values()) t += v;
            return t;
        }
        void add(Pass p, int n) {
            Integer old = changes.get(p);
            changes.put(p, (old == null ? 0 : old) + n);
        }
    }

    public static Map<String, Stats> optimize(IRProgram p, Set<Pass> passes) {
        Map<String, Stats> res = new LinkedHashMap<String, Stats>();
        for (IRFunction f : p.functions.values()) res.put(f.name, optimize(f, passes));
        return res;
    }

    public static Stats optimize(IRFunction f, Set<Pass> passes) {
        Stats st = new Stats();
        Cfg.rebuildEdges(f);
        for (int iter = 0; iter < 30; iter++) {
            int before = st.total();
            if (passes.contains(Pass.CONST))   {
                st.add(Pass.CONST, constProp(f));
                Cfg.rebuildEdges(f);
            }
            if (passes.contains(Pass.COPY))    st.add(Pass.COPY, copyProp(f));
            if (passes.contains(Pass.ALGEBRA)) {
                st.add(Pass.ALGEBRA, algebra(f));
                Cfg.rebuildEdges(f);
            }
            if (passes.contains(Pass.CSE))     st.add(Pass.CSE, cse(f));
            if (passes.contains(Pass.DCE))     st.add(Pass.DCE, dce(f));
            if (passes.contains(Pass.CFG))     st.add(Pass.CFG, Cfg.cleanup(f));
            st.iterations = iter + 1;
            if (st.total() == before) break;
        }
        return st;
    }

    private static Instr substConsts(Instr in, Map<Reg, Integer> known) {
        if (known.isEmpty()) return in;
        List<Operand> na = null;
        for (int i = 0; i < in.args.size(); i++) {
            Operand a = in.args.get(i);
            if (a instanceof Reg) {
                Integer c = known.get(a);
                if (c != null) {
                    if (na == null) na = new ArrayList<Operand>(in.args);
                    na.set(i, new Const(c));
                }
            }
        }
        return na == null ? in : in.withArgs(na);
    }

    static boolean isConst(Operand o) {
        return o instanceof Const;
    }
    static boolean isC(Operand o, int v) {
        return o instanceof Const && ((Const) o).value == v;
    }
    static int val(Operand o) {
        return ((Const) o).value;
    }

    private static Instr fold(Instr in) {
        switch (in.op) {
            case ADD:
                if (isConst(in.arg(0)) && isConst(in.arg(1))) return in.replaceWith(Instr.mov(in.dst(), new Const(val(in.arg(0)) + val(in.arg(1)))));
                break;
            case SUB:
                if (isConst(in.arg(0)) && isConst(in.arg(1))) return in.replaceWith(Instr.mov(in.dst(), new Const(val(in.arg(0)) - val(in.arg(1)))));
                break;
            case MUL:
                if (isConst(in.arg(0)) && isConst(in.arg(1))) return in.replaceWith(Instr.mov(in.dst(), new Const(val(in.arg(0)) * val(in.arg(1)))));
                break;
            case DIV:
                if (isConst(in.arg(0)) && isConst(in.arg(1)) && val(in.arg(1)) != 0)
                    return in.replaceWith(Instr.mov(in.dst(), new Const(val(in.arg(0)) / val(in.arg(1)))));
                break;
            case NEG:
                if (isConst(in.arg(0))) return in.replaceWith(Instr.mov(in.dst(), new Const(-val(in.arg(0)))));
                break;
            case BR:
                if (isConst(in.arg(0)) && isConst(in.arg(1)))
                    return in.replaceWith(Instr.jmp(in.rel.eval(val(in.arg(0)), val(in.arg(1))) ? in.targets.get(0) : in.targets.get(1)));
                break;
            default:
                break;
        }
        return in;
    }

    static int constProp(IRFunction f) {
        int changes = 0;
        for (Block b : f.blocks) {
            Map<Reg, Integer> known = new HashMap<Reg, Integer>();
            List<Instr> out = new ArrayList<Instr>();
            for (Instr orig : b.instrs) {
                Instr cur = substConsts(orig, known);
                if (cur != orig) changes++;
                Instr folded = fold(cur);
                if (folded != cur) changes++;
                cur = folded;
                for (Reg d : cur.dsts) known.remove(d);
                if (cur.op == Instr.Op.MOV && isConst(cur.arg(0))) known.put(cur.dst(), val(cur.arg(0)));
                out.add(cur);
            }
            b.instrs = out;
        }
        return changes;
    }

    static int copyProp(IRFunction f) {
        int changes = 0;
        for (Block b : f.blocks) {
            Map<Reg, Reg> copies = new HashMap<Reg, Reg>();
            List<Instr> out = new ArrayList<Instr>();
            for (Instr orig : b.instrs) {
                Instr cur = orig;
                if (!copies.isEmpty()) {
                    List<Operand> na = null;
                    for (int i = 0; i < cur.args.size(); i++) {
                        Operand a = cur.args.get(i);
                        if (a instanceof Reg && copies.containsKey(a)) {
                            if (na == null) na = new ArrayList<Operand>(cur.args);
                            na.set(i, copies.get(a));
                        }
                    }
                    if (na != null) {
                        cur = cur.withArgs(na);
                        changes++;
                    }
                }
                for (Reg d : cur.dsts) {
                    copies.remove(d);
                    List<Reg> stale = new ArrayList<Reg>();
                    for (Map.Entry<Reg, Reg> e : copies.entrySet()) if (e.getValue().equals(d)) stale.add(e.getKey());
                    for (Reg r : stale) copies.remove(r);
                }
                if (cur.op == Instr.Op.MOV && cur.arg(0) instanceof Reg && !cur.arg(0).equals(cur.dst())) {
                    copies.put(cur.dst(), (Reg) cur.arg(0));
                }
                out.add(cur);
            }
            b.instrs = out;
        }
        return changes;
    }

    private static Instr simplify(Instr in) {
        Reg d = in.dst();
        Operand a = in.args.isEmpty() ? null : in.arg(0);
        Operand b = in.args.size() > 1 ? in.arg(1) : null;
        Instr r = in;
        switch (in.op) {
            case ADD:
                if (isC(a, 0)) r = Instr.mov(d, b);
                else if (isC(b, 0)) r = Instr.mov(d, a);
                break;
            case SUB:
                if (isC(b, 0)) r = Instr.mov(d, a);
                else if (a instanceof Reg && a.equals(b)) r = Instr.mov(d, new Const(0));
                else if (isC(a, 0)) r = Instr.neg(d, b);
                break;
            case MUL:
                if (isC(a, 0) || isC(b, 0)) r = Instr.mov(d, new Const(0));
                else if (isC(a, 1)) r = Instr.mov(d, b);
                else if (isC(b, 1)) r = Instr.mov(d, a);
                else if (isC(a, -1)) r = Instr.neg(d, b);
                else if (isC(b, -1)) r = Instr.neg(d, a);
                else if (isC(a, 2)) r = Instr.bin(Instr.Op.ADD, d, b, b);
                else if (isC(b, 2)) r = Instr.bin(Instr.Op.ADD, d, a, a);
                break;
            case DIV:
                if (isC(b, 1)) r = Instr.mov(d, a);
                else if (isC(b, -1)) r = Instr.neg(d, a);
                else if (isC(a, 0) && isConst(b) && val(b) != 0) r = Instr.mov(d, new Const(0));
                break;
            case BR:
                if (a instanceof Reg && a.equals(b)) {
                    boolean t = in.rel == Instr.Rel.EQ || in.rel == Instr.Rel.LE || in.rel == Instr.Rel.GE;
                    r = Instr.jmp(t ? in.targets.get(0) : in.targets.get(1));
                }
                break;
            default:
                break;
        }
        if (r != in) r = in.replaceWith(r);
        if (r.op == Instr.Op.MOV && r.arg(0).equals(r.dst())) return null;
        return r;
    }

    static int algebra(IRFunction f) {
        int changes = 0;
        for (Block b : f.blocks) {
            List<Instr> out = new ArrayList<Instr>();
            for (Instr in : b.instrs) {
                Instr r = simplify(in);
                if (r != in) changes++;
                if (r != null) out.add(r);
            }
            b.instrs = out;
        }
        return changes;
    }

    private static final class Avail {
        final Reg holder;
        final Set<Reg> deps;
        final boolean isLoad;
        Avail(Reg holder, Set<Reg> deps, boolean isLoad) {
            this.holder = holder;
            this.deps = deps;
            this.isLoad = isLoad;
        }
    }

    private static String cseKey(Instr in) {
        switch (in.op) {
            case ADD:
            case MUL: {
                String x = in.arg(0).toString(), y = in.arg(1).toString();
                return in.op + (x.compareTo(y) <= 0 ? " " + x + " " + y : " " + y + " " + x);
            }
            case SUB:
            case DIV:
            case ALOAD:
                return in.op + " " + in.arg(0) + " " + in.arg(1);
            case NEG:
            case ALEN:
                return in.op + " " + in.arg(0);
            default:
                return null;
        }
    }

    static int cse(IRFunction f) {
        int changes = 0;
        for (Block b : f.blocks) {
            Map<String, Avail> avail = new HashMap<String, Avail>();
            List<Instr> out = new ArrayList<Instr>();
            for (Instr orig : b.instrs) {
                Instr cur = orig;
                String key = cseKey(cur);
                if (key != null && avail.containsKey(key)) {
                    cur = cur.replaceWith(Instr.mov(cur.dst(), avail.get(key).holder));
                    changes++;
                    key = null;
                }
                if (cur.op == Instr.Op.ASTORE) {
                    Reg arr = (Reg) cur.arg(0);
                    List<String> stale = new ArrayList<String>();
                    for (Map.Entry<String, Avail> e : avail.entrySet()) if (e.getValue().isLoad && e.getValue().deps.contains(arr)) stale.add(e.getKey());
                    for (String k : stale) avail.remove(k);
                }
                for (Reg d : cur.dsts) {
                    List<String> stale = new ArrayList<String>();
                    for (Map.Entry<String, Avail> e : avail.entrySet())
                        if (e.getValue().holder.equals(d) || e.getValue().deps.contains(d)) stale.add(e.getKey());
                    for (String k : stale) avail.remove(k);
                }
                if (key != null) {
                    Set<Reg> deps = new HashSet<Reg>(cur.uses());
                    if (!deps.contains(cur.dst())) avail.put(key, new Avail(cur.dst(), deps, cur.op == Instr.Op.ALOAD));
                }
                out.add(cur);
            }
            b.instrs = out;
        }
        return changes;
    }

    private static boolean removable(Instr in) {
        switch (in.op) {
            case MOV: case ADD: case SUB: case MUL: case NEG: case ALEN: case ACOPY:
                return true;
            case DIV:
                return isConst(in.arg(1)) && val(in.arg(1)) != 0;
            default:
                return false;
        }
    }

    static int dce(IRFunction f) {
        Cfg.rebuildEdges(f);
        Liveness lv = Liveness.compute(f);
        int removed = 0;
        for (Block b : f.blocks) {
            Set<Reg> live = new HashSet<Reg>(lv.out.get(b));
            List<Instr> keptRev = new ArrayList<Instr>();
            for (int i = b.instrs.size() - 1; i >= 0; i--) {
                Instr in = b.instrs.get(i);
                boolean dead = removable(in);
                if (dead) for (Reg d : in.dsts) if (live.contains(d)) {
                    dead = false; break;
                }
                if (dead) { removed++; continue; }
                live.removeAll(in.dsts);
                live.addAll(in.uses());
                keptRev.add(in);
            }
            List<Instr> kept = new ArrayList<Instr>();
            for (int i = keptRev.size() - 1; i >= 0; i--) kept.add(keptRev.get(i));
            b.instrs = kept;
        }
        return removed;
    }

    public static final class Cfg {
        private Cfg() {}

        public static void rebuildEdges(IRFunction f) {
            Map<String, Block> byLabel = new HashMap<String, Block>();
            for (Block b : f.blocks) {
                byLabel.put(b.label, b);
                b.succs.clear();
                b.preds.clear();
            }
            for (Block b : f.blocks) {
                Instr t = b.terminator();
                if (t == null || !t.isTerminator()) throw new IllegalStateException("block " + b.label + " in " + f.name + " has no terminator");
                for (String l : t.targets) {
                    Block s = byLabel.get(l);
                    if (s == null) throw new IllegalStateException("unknown label " + l + " in " + f.name);
                    if (!b.succs.contains(s)) {
                        b.succs.add(s);
                        s.preds.add(b);
                    }
                }
            }
        }

        public static Set<Block> reachable(IRFunction f) {
            Set<Block> seen = new LinkedHashSet<Block>();
            List<Block> stack = new ArrayList<Block>();
            stack.add(f.entry());
            while (!stack.isEmpty()) {
                Block b = stack.remove(stack.size() - 1);
                if (!seen.add(b)) continue;
                stack.addAll(b.succs);
            }
            return seen;
        }

        public static int removeUnreachable(IRFunction f) {
            rebuildEdges(f);
            Set<Block> live = reachable(f);
            List<Block> kept = new ArrayList<Block>();
            for (Block b : f.blocks) if (live.contains(b)) kept.add(b);
            int removed = f.blocks.size() - kept.size();
            if (removed > 0) {
                f.blocks = kept;
                rebuildEdges(f);
            }
            return removed;
        }

        public static int simplifyBranches(IRFunction f) {
            int n = 0;
            for (Block b : f.blocks) {
                Instr t = b.terminator();
                if (t.op == Instr.Op.BR && t.targets.get(0).equals(t.targets.get(1))) {
                    b.instrs.set(b.instrs.size() - 1, t.replaceWith(Instr.jmp(t.targets.get(0))));
                    n++;
                }
            }
            if (n > 0) rebuildEdges(f);
            return n;
        }

        public static int threadJumps(IRFunction f) {
            rebuildEdges(f);
            Map<String, Block> byLabel = new HashMap<String, Block>();
            for (Block b : f.blocks) byLabel.put(b.label, b);
            int n = 0;
            for (Block b : f.blocks) {
                Instr t = b.terminator();
                List<String> targets = new ArrayList<String>(t.targets);
                boolean changed = false;
                for (int i = 0; i < targets.size(); i++) {
                    String dest = resolve(targets.get(i), byLabel, f.entry());
                    if (!dest.equals(targets.get(i))) {
                        targets.set(i, dest);
                        changed = true;
                    }
                }
                if (changed) {
                    b.instrs.set(b.instrs.size() - 1, t.withTargets(targets));
                    n++;
                }
            }
            if (n > 0) rebuildEdges(f);
            return n;
        }

        private static String resolve(String label, Map<String, Block> byLabel, Block entry) {
            Set<String> seen = new HashSet<String>();
            String cur = label;
            while (seen.add(cur)) {
                Block b = byLabel.get(cur);
                if (b == entry || b.instrs.size() != 1 || b.instrs.get(0).op != Instr.Op.JMP) return cur;
                cur = b.instrs.get(0).targets.get(0);
            }
            return label;
        }

        public static int mergeBlocks(IRFunction f) {
            int merged = 0;
            boolean again = true;
            while (again) {
                again = false;
                rebuildEdges(f);
                for (Block b : f.blocks) {
                    Instr t = b.terminator();
                    if (t.op != Instr.Op.JMP) continue;
                    Block c = f.block(t.targets.get(0));
                    if (c == b || c == f.entry() || c.preds.size() != 1) continue;
                    b.instrs.remove(b.instrs.size() - 1);
                    b.instrs.addAll(c.instrs);
                    f.blocks.remove(c);
                    merged++;
                    again = true;
                    break;
                }
            }
            rebuildEdges(f);
            return merged;
        }

        public static int cleanup(IRFunction f) {
            int total = 0;
            int step;
            do {
                step = simplifyBranches(f) + threadJumps(f) + removeUnreachable(f) + mergeBlocks(f);
                total += step;
            } while (step > 0);
            return total;
        }

        private static String esc(String s) {
            return s.replace("\\", "\\\\").replace("\"", "\\\"").replace("<", "\\<").replace(">", "\\>")
                    .replace("{", "\\{").replace("}", "\\}").replace("|", "\\|");
        }

        public static String toDot(IRFunction f) {
            rebuildEdges(f);
            StringBuilder sb = new StringBuilder("digraph \"cfg_" + f.name + "\" {\n");
            sb.append("  node [shape=record, fontname=\"Courier\", fontsize=10];\n");
            for (Block b : f.blocks) {
                sb.append("  ").append(b.label).append(" [label=\"").append(b.label).append(":\\l");
                for (Instr in : b.instrs) sb.append(esc(IRPrinter.format(in))).append("\\l");
                sb.append("\"];\n");
            }
            for (Block b : f.blocks) {
                Instr t = b.terminator();
                if (t.op == Instr.Op.BR) {
                    sb.append("  ").append(b.label).append(" -> ").append(t.targets.get(0)).append(" [label=\"T\"];\n");
                    sb.append("  ").append(b.label).append(" -> ").append(t.targets.get(1)).append(" [label=\"F\"];\n");
                } else if (t.op == Instr.Op.JMP) {
                    sb.append("  ").append(b.label).append(" -> ").append(t.targets.get(0)).append(";\n");
                }
            }
            return sb.append("}\n").toString();
        }
    }
}
