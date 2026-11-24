package org.example;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.EnumSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import org.example.Analysis.*;
import org.example.IR.*;
import org.example.IRGen.*;
import org.example.Interpreters.*;
import org.example.Optimizer.*;

public final class IrTests {
    static int passed = 0, failed = 0;

    static void check(String name, boolean ok) {
        if (ok) passed++;
        else { failed++; System.out.println("FAIL: " + name); }
    }

    static Pipeline build(String src) {
        try { return Pipeline.build(src, true); }
        catch (Pipeline.FrontendError e) { throw new RuntimeException(e.getMessage() + "\n" + src); }
    }

    static String optText(String src, Set<Optimizer.Pass> passes) {
        Pipeline p = build(src);
        IRProgram o = p.ir.copy();
        Optimizer.optimize(o, passes);
        return IRPrinter.text(o);
    }

    static Set<Optimizer.Pass> only(Optimizer.Pass... ps) {
        Set<Optimizer.Pass> s = Optimizer.none();
        s.addAll(Arrays.asList(ps));
        return s;
    }

    static List<Object> args(Object... a) {
        return new ArrayList<Object>(Arrays.asList(a));
    }

    static void checkStructure(String name, IRProgram prog) {
        for (IRFunction f : prog.functions.values()) {
            Set<String> labels = new HashSet<String>();
            for (Block b : f.blocks) {
                check(name + ": unique label " + b.label, labels.add(b.label));
                check(name + ": terminated " + b.label, b.isTerminated());
                for (int i = 0; i < b.instrs.size() - 1; i++) check(name + ": no terminator in the middle of " + b.label, !b.instrs.get(i).isTerminator());
            }
            Cfg.rebuildEdges(f);
            for (Block b : f.blocks) {
                for (Block s : b.succs) check(name + ": pred/succ symmetry", s.preds.contains(b));
                for (Block s : b.preds) check(name + ": succ/pred symmetry", s.succs.contains(b));
            }
        }
    }

    static void checkColoring(String name, IRFunction f) {
        RegAlloc.Allocation a = RegAlloc.allocate(f);
        boolean proper = true;
        for (Map.Entry<Reg, java.util.Set<Reg>> e : a.graph.entrySet())
            for (Reg o : e.getValue())
                if (e.getKey().type == o.type && a.color.get(e.getKey()).equals(a.color.get(o))) proper = false;
        check(name + ": proper coloring of " + f.name, proper);
        boolean paramsOk = true;
        for (int i = 0; i < f.params.size(); i++)
            for (int j = i + 1; j < f.params.size(); j++)
                if (f.params.get(i).type == f.params.get(j).type && a.color.get(f.params.get(i)).equals(a.color.get(f.params.get(j)))) paramsOk = false;
        check(name + ": params have distinct slots in " + f.name, paramsOk);
        check(name + ": colors <= nodes in " + f.name, a.colors() <= Math.max(1, a.graph.size()));
    }

    static int diffChecks = 0;

    static void differential(String name, String src, String fn, List<List<Object>> inputs) {
        Pipeline p = build(src);
        checkStructure(name, p.ir);
        List<Set<Optimizer.Pass>> configs = new ArrayList<Set<Optimizer.Pass>>();
        configs.add(Optimizer.all());
        configs.add(Optimizer.none());
        for (Optimizer.Pass ps : Optimizer.Pass.values()) {
            configs.add(only(ps));
            Set<Optimizer.Pass> without = Optimizer.all();
            without.remove(ps);
            configs.add(without);
        }
        for (Set<Optimizer.Pass> cfg : configs) {
            IRProgram o = p.ir.copy();
            Optimizer.optimize(o, cfg);
            checkStructure(name + " " + cfg, o);
            for (IRFunction f : o.functions.values()) checkColoring(name + " " + cfg, f);
            for (List<Object> in : inputs) {
                Exec.Result ref = new AstInterpreter(p.ast, p.types, true, 200000).run(fn, in);
                Exec.Result r0 = new IRInterpreter(p.ir, 200000).run(fn, in);
                Exec.Result r1 = new IRInterpreter(o, 200000).run(fn, in);
                if (ref.stepLimit || r0.stepLimit || r1.stepLimit) continue;
                diffChecks++;
                boolean ok = ref.sameAs(r0) && r0.sameAs(r1);
                if (!ok) {
                    System.out.println("  AST=" + ref + " IR=" + r0 + " OPT" + cfg + "=" + r1 + " input=" + render(in));
                    System.out.println(IRPrinter.text(o));
                }
                check(name + " " + cfg + " input " + render(in), ok);
            }
        }
    }

    static String render(List<Object> in) {
        StringBuilder sb = new StringBuilder("(");
        for (Object o : in) sb.append(o instanceof int[] ? Arrays.toString((int[]) o) : o).append(' ');
        return sb.append(")").toString();
    }

    static final String SUM_LOOP =
            "sum(n: int) returns s: int uses i { s = 0; i = 1; while (i <= n) { s = s + i * i; i = i + 1; } }";

    static final String FACT_FIB =
            "fact(n: int) returns r: int { if (n <= 1) { r = 1; } else { r = n * fact(n - 1); } }\n"
                    + "fib(n: int) returns r: int uses a, b, t, i { a = 0; b = 1; i = 0; while (i < n) { t = a + b; a = b; b = t; i = i + 1; } r = a; }";

    static final String ARRAYS =
            "sumArr(v: int[]) returns s: int uses i { s = 0; i = 0; while (i < length(v)) { s = s + v[i]; i = i + 1; } }\n"
                    + "bump(v: int[]) returns w: int[] uses i { w = v; i = 0; while (i < length(w)) { w[i] = w[i] + 1; i = i + 1; } }\n"
                    + "swap2(v: int[]) returns w: int[] uses t { w = v; t = w[0]; w[0] = w[1]; w[1] = t; }\n"
                    + "main(v: int[]) returns r: int, w: int[] { w = bump(v); r = sumArr(w) + sumArr(v); }";

    static final String BRANCHES =
            "classify(x: int, y: int) returns r: int {\n"
                    + "  if (x < 0 and y < 0 or x == y) { r = 1; } else { if (not (x > y)) { r = 2; } else { r = 3 * 2 - 6 + x * 0; } }\n"
                    + "}\n"
                    + "minmax(a: int, b: int) returns lo: int, hi: int { if (a < b) { lo = a; hi = b; } else { lo = b; hi = a; } }\n"
                    + "use(a: int, b: int) returns r: int uses p, q { p, q = minmax(a, b); r = q - p; }";

    static final String TRAPS =
            "div(a: int, b: int) returns r: int { r = a / b; }\n"
                    + "dead(a: int) returns r: int uses t { t = a / 0; r = 1; }\n"
                    + "oob(v: int[], i: int) returns r: int { r = v[i]; }\n"
                    + "asrt(x: int) returns r: int { assert x > 0; r = x * 2; }";

    static final String CSE_SRC =
            "f(a: int, b: int, v: int[]) returns r: int uses x, y { x = (a + b) * (b + a); y = (a + b) * (a + b); r = x - y + v[0] + v[0]; }";

    static final String OVERFLOW =
            "big(a: int) returns r: int { r = 2147483647 + a; r = r * 65536 * 65536 + 4294967296 - 1; }\n"
                    + "negate(a: int) returns r: int { r = -a; r = r / (0 - 1); }";

    static List<List<Object>> ints1() {
        List<List<Object>> l = new ArrayList<List<Object>>();
        for (int v : new int[]{-3, -1, 0, 1, 2, 5, 10, 2147483647, -2147483648}) l.add(args(v));
        return l;
    }

    static List<List<Object>> ints2() {
        List<List<Object>> l = new ArrayList<List<Object>>();
        int[] vs = {-4, -1, 0, 1, 3, 7, Integer.MIN_VALUE};
        for (int a : vs) for (int b : vs) l.add(args(a, b));
        return l;
    }

    static List<List<Object>> arrs() {
        List<List<Object>> l = new ArrayList<List<Object>>();
        l.add(args((Object) new int[]{}));
        l.add(args((Object) new int[]{5}));
        l.add(args((Object) new int[]{1, 2, 3}));
        l.add(args((Object) new int[]{-7, 0, 9, 4}));
        return l;
    }

    static void testPrograms() {
        differential("sum", SUM_LOOP, "sum", ints1());
        differential("fact", FACT_FIB, "fact", ints1());
        differential("fib", FACT_FIB, "fib", ints1());
        differential("sumArr", ARRAYS, "sumArr", arrs());
        differential("bump", ARRAYS, "bump", arrs());
        differential("swap2", ARRAYS, "swap2", arrs());
        differential("main", ARRAYS, "main", arrs());
        differential("classify", BRANCHES, "classify", ints2());
        differential("use", BRANCHES, "use", ints2());
        differential("div", TRAPS, "div", ints2());
        differential("dead", TRAPS, "dead", ints1());
        List<List<Object>> oob = new ArrayList<List<Object>>();
        for (List<Object> a : arrs()) for (int i = -1; i < 5; i++) oob.add(args(a.get(0), i));
        differential("oob", TRAPS, "oob", oob);
        differential("asrt", TRAPS, "asrt", ints1());
        List<List<Object>> cse = new ArrayList<List<Object>>();
        for (List<Object> a : arrs()) cse.add(args(3, 4, a.get(0)));
        differential("cse", CSE_SRC, "f", cse);
        differential("big", OVERFLOW, "big", ints1());
        differential("negate", OVERFLOW, "negate", ints1());
    }

    static void testPasses() {
        String text;

        text = optText("f() returns r: int uses a, b { a = 2 + 3; b = a * 4; r = b - 1; }", only(Optimizer.Pass.CONST));
        check("const: folded to 19", text.contains("r = 19"));
        check("const: no multiplication left", !text.contains("*"));

        text = optText("f() returns r: int { r = 2 + 3; }", Optimizer.none());
        check("const off: addition stays", text.contains("2 + 3"));

        text = optText("f() returns r: int { if (1 < 2) { r = 10; } else { r = 20; } }", only(Optimizer.Pass.CONST, Optimizer.Pass.CFG, Optimizer.Pass.DCE));
        check("branch folded: no br", !text.contains("br "));
        check("branch folded: dead arm removed", !text.contains("r = 20"));

        text = optText("f() returns r: int { r = 1 / 0; }", Optimizer.all());
        check("div by zero is kept", text.contains("/ 0"));

        text = optText("f(x: int) returns r: int { r = x + 0; r = r * 1; }", only(Optimizer.Pass.ALGEBRA));
        check("algebra: x+0 and x*1 removed", !text.contains("+ 0") && !text.contains("* 1"));
        text = optText("f(x: int) returns r: int { r = x * 2; }", only(Optimizer.Pass.ALGEBRA));
        check("algebra: x*2 -> x+x", text.contains("x + x"));
        text = optText("f(x: int) returns r: int { r = x - x; }", only(Optimizer.Pass.ALGEBRA));
        check("algebra: x-x -> 0", text.contains("r = 0"));
        text = optText("f(x: int) returns r: int { r = x * 0; }", only(Optimizer.Pass.ALGEBRA));
        check("algebra: x*0 -> 0", text.contains("r = 0"));
        text = optText("f(x: int) returns r: int { r = x / 1; }", only(Optimizer.Pass.ALGEBRA));
        check("algebra: x/1 -> x", !text.contains("/"));
        text = optText("f(x: int) returns r: int { r = 0 - x; }", only(Optimizer.Pass.ALGEBRA));
        check("algebra: 0-x -> -x", text.contains("-x"));
        text = optText("f(x: int) returns r: int { r = 0 / x; }", only(Optimizer.Pass.ALGEBRA));
        check("algebra: 0/x is NOT simplified (x may be 0)", text.contains("0 / x"));

        text = optText("f(x: int) returns r: int uses a, b { a = x; b = a; r = b + b; }", only(Optimizer.Pass.COPY));
        check("copy: uses replaced with x", text.contains("r = x + x"));

        text = optText("f(a: int, b: int) returns r: int uses x, y { x = a + b; y = b + a; r = x * y; }", only(Optimizer.Pass.CSE));
        check("cse: commutative duplicate replaced", text.contains("y = x"));
        text = optText("f(a: int, b: int) returns r: int uses x, y, t { t = a; x = t + b; t = 5; y = t + b; r = x * y; }", only(Optimizer.Pass.CSE));
        check("cse: not applied after operand redefinition", !text.contains("y = x"));
        text = optText("f(v: int[], i: int) returns r: int uses t, w { w = v; r = w[i]; w[i] = 7; t = w[i]; r = r + t; }", only(Optimizer.Pass.CSE));
        check("cse: array store invalidates loads", !text.contains("t = r"));
        text = optText("f(v: int[], i: int) returns r: int uses t { r = v[i]; t = v[i]; r = r + t; }", only(Optimizer.Pass.CSE));
        check("cse: repeated load reused", text.contains("t = r"));

        text = optText("f(x: int) returns r: int uses d { d = x * 3; d = d + 1; r = x; }", only(Optimizer.Pass.DCE));
        check("dce: dead chain removed", !text.contains("d ="));
        text = optText("f(x: int) returns r: int uses d { d = x / 0; r = x; }", only(Optimizer.Pass.DCE));
        check("dce: trapping division kept", text.contains("/ 0"));
        text = optText("f(v: int[], i: int) returns r: int uses d { d = v[i]; r = 1; }", only(Optimizer.Pass.DCE));
        check("dce: possibly out-of-bounds load kept", text.contains("v[i]"));
        text = optText("f(x: int) returns r: int uses d { d = x + 1; if (x > 0) { r = d; } else { r = 0; } }", only(Optimizer.Pass.DCE));
        check("dce: value live across blocks kept", text.contains("d = x + 1"));

        String src = "f(x: int) returns r: int { if (x > 0) { r = 1; } else { r = 2; } }";
        Pipeline p = build(src);
        IRProgram o = p.ir.copy();
        Optimizer.optimize(o, only(Optimizer.Pass.CFG));
        check("cfg: blocks merged or removed", o.functions.get("f").blocks.size() <= p.ir.functions.get("f").blocks.size());

        text = optText("f() returns r: int uses a, b, c { a = 1; b = a + 1; c = b * 3; r = c - a; }", Optimizer.all());
        check("all: chain folds to 5", text.contains("ret 5"));
        check("all: only needed instructions remain", text.split("\n").length < 10);

        for (String s : new String[]{SUM_LOOP, FACT_FIB, ARRAYS, BRANCHES, TRAPS, CSE_SRC, OVERFLOW}) {
            Pipeline q = build(s);
            IRProgram oo = q.ir.copy();
            Optimizer.optimize(oo, Optimizer.all());
            for (String fn : q.ir.functions.keySet()) {
                check("metrics: instrs not increased in " + fn, oo.functions.get(fn).instrCount() <= q.ir.functions.get(fn).instrCount());
                check("metrics: temps not increased in " + fn, oo.functions.get(fn).temps().size() <= q.ir.functions.get(fn).temps().size());
            }
        }
    }

    static void testGeneration() {
        Pipeline p = build(SUM_LOOP);
        IRFunction f = p.ir.functions.get("sum");
        check("gen: loop has back edge", hasBackEdge(f));
        check("gen: ends in ret", f.blocks.get(f.blocks.size() - 1).terminator().op == Instr.Op.RET);
        check("gen: text mentions br and jmp", IRPrinter.text(p.ir).contains("br ") && IRPrinter.text(p.ir).contains("jmp "));

        p = build("f(a: int[]) returns r: int, b: int[] { b = a; r = length(a); b[0] = 1; }");
        String t = IRPrinter.text(p.ir);
        check("gen: array assignment copies", t.contains("copy a"));
        check("gen: length -> len", t.contains("len a"));
        check("gen: astore", t.contains("b[0] = 1"));

        p = build("g() returns x: int, y: int { x = 1; y = 2; }\nf() returns r: int uses a, b { a, b = g(); r = a + b; }");
        t = IRPrinter.text(p.ir);
        check("gen: multi-return call", t.contains("a, b = call g()"));
        check("gen: ret with two values", IRPrinter.text(p.ir).contains("ret x, y"));

        p = build("f(a: int[], i: int) returns r: int { if (i < length(a) and a[i] > 0) { r = 1; } else { r = 0; } }");
        for (int i = -1; i < 4; i++) {
            Exec.Result r = new IRInterpreter(p.ir, 1000).run("f", args(new int[]{1, -1, 5}, i));
            check("gen: short-circuit and, i=" + i, r.error == null || i < 0);
        }
        Exec.Result r = new IRInterpreter(p.ir, 1000).run("f", args(new int[]{1, 2}, 7));
        check("gen: short-circuit prevents out-of-bounds", r.error == null && r.values.get(0).equals(0));

        String js = IRPrinter.json(p.ir, RegAlloc.allocate(p.ir));
        check("json: has functions and allocation", js.contains("\"functions\"") && js.contains("\"allocation\"") && js.contains("\"blocks\""));
        check("json: balanced braces", count(js, '{') == count(js, '}') && count(js, '[') == count(js, ']'));
        check("dot: cfg", Cfg.toDot(p.ir.functions.get("f")).startsWith("digraph"));
        check("dot: conflicts", RegAlloc.allocate(p.ir.functions.get("f")).toDot("f").startsWith("graph"));

        p = build("f() returns r: int { r = 4294967297; }");
        check("gen: literal modulo 2^32", new IRInterpreter(p.ir, 100).run("f", args()).values.get(0).equals(1));

        try {
            Pipeline q = Pipeline.build("f(x: int) returns r: int { assert x > 0; r = x; }", false);
            check("gen: no-asserts has no trap", !IRPrinter.text(q.ir).contains("trap"));
        } catch (Exception e) { check("gen: no-asserts build", false); }
        check("gen: asserts on has trap", IRPrinter.text(build("f(x: int) returns r: int { assert x > 0; r = x; }").ir).contains("trap"));
    }

    static int count(String s, char c) {
        int n = 0;
        for (char x : s.toCharArray()) if (x == c) n++;
        return n;
    }

    static boolean hasBackEdge(IRFunction f) {
        Map<String, Integer> idx = new HashMap<String, Integer>();
        for (int i = 0; i < f.blocks.size(); i++) idx.put(f.blocks.get(i).label, i);
        for (int i = 0; i < f.blocks.size(); i++)
            for (Block s : f.blocks.get(i).succs) if (idx.get(s.label) <= i) return true;
        return false;
    }

    static void testAllocation() {
        Pipeline p = build("f(a: int, b: int) returns r: int uses x, y, z { x = a + b; y = a - b; z = x * y; r = z + a; }");
        RegAlloc.Allocation al = RegAlloc.allocate(p.ir.functions.get("f"));
        check("alloc: a and b interfere", al.graph.get(reg(p.ir, "f", "a")).contains(reg(p.ir, "f", "b")));
        check("alloc: x and y interfere", al.graph.get(reg(p.ir, "f", "x")).contains(reg(p.ir, "f", "y")));
        check("alloc: y and r do not interfere", !al.graph.get(reg(p.ir, "f", "y")).contains(reg(p.ir, "f", "r")));

        p = build("f(a: int) returns r: int { r = (a + 1) * (a + 2); }");
        al = RegAlloc.allocate(p.ir.functions.get("f"));
        check("alloc: colors fewer than registers", al.colors() < al.graph.size());

        p = build("f(v: int[], a: int) returns r: int { r = v[0] + a; }");
        al = RegAlloc.allocate(p.ir.functions.get("f"));
        check("alloc: separate pools", al.intColors >= 1 && al.arrayColors == 1);

        p = build("f(n: int) returns r: int uses i { i = 0; r = 0; while (i < n) { r = r + i; i = i + 1; } }");
        IRFunction f = p.ir.functions.get("f");
        Liveness lv = Liveness.compute(f);
        Block header = null;
        for (Block b : f.blocks) if (b.terminator().op == Instr.Op.BR) header = b;
        check("liveness: n, i, r live at loop header", lv.in.get(header).size() == 3);
        checkColoring("alloc loop", f);

        p = build(SUM_LOOP);
        IRProgram o = p.ir.copy();
        Optimizer.optimize(o, Optimizer.all());
        check("alloc: colors not increased by optimization", RegAlloc.allocate(o.functions.get("sum")).colors() <= RegAlloc.allocate(p.ir.functions.get("sum")).colors());
    }

    static Reg reg(IRProgram p, String fn, String name) {
        IRFunction f = p.functions.get(fn);
        List<Reg> all = new ArrayList<Reg>(f.params);
        all.addAll(f.returns);
        all.addAll(f.locals);
        for (Reg r : all) if (r.name.equals(name)) return r;
        throw new IllegalArgumentException(name);
    }

    static final class Gen {
        final Random rnd;
        final StringBuilder sb = new StringBuilder();
        int depth;
        Gen(long seed) { rnd = new Random(seed); }

        String leaf() {
            switch (rnd.nextInt(8)) {
                case 0: return "a";
                case 1: return "b";
                case 2: return "x";
                case 3: return "y";
                case 4: return "z";
                case 5: return String.valueOf(new int[]{0, 1, 2, 3, 7, 10}[rnd.nextInt(6)]);
                case 6: return "w[" + rnd.nextInt(4) + "]";
                default: return "length(w)";
            }
        }

        String expr(int d) {
            if (d == 0 || rnd.nextInt(4) == 0) return leaf();
            switch (rnd.nextInt(7)) {
                case 0: return "(" + expr(d - 1) + " + " + expr(d - 1) + ")";
                case 1: return "(" + expr(d - 1) + " - " + expr(d - 1) + ")";
                case 2: return "(" + expr(d - 1) + " * " + expr(d - 1) + ")";
                case 3: return "(" + expr(d - 1) + " / " + leaf() + ")";
                case 4: return "-" + leaf();
                case 5: return "h(" + expr(d - 1) + ", " + expr(d - 1) + ")";
                default: return "(" + expr(d - 1) + " + " + expr(d - 1) + ")";
            }
        }

        String cmp() {
            String[] ops = {"==", "!=", "<", "<=", ">", ">="};
            return expr(2) + " " + ops[rnd.nextInt(6)] + " " + expr(1);
        }

        String cond(int d) {
            if (d == 0 || rnd.nextInt(2) == 0) return cmp();
            switch (rnd.nextInt(3)) {
                case 0: return "(" + cond(d - 1) + ") and (" + cond(d - 1) + ")";
                case 1: return "(" + cond(d - 1) + ") or (" + cond(d - 1) + ")";
                default: return "not (" + cond(d - 1) + ")";
            }
        }

        void stmts(int n, int loopDepth) {
            for (int i = 0; i < n; i++) stmt(loopDepth);
        }

        void stmt(int loopDepth) {
            depth++;
            int k = rnd.nextInt(depth > 3 ? 4 : 8);
            String[] vars = {"x", "y", "z"};
            switch (k) {
                case 0: case 1: case 2:
                    sb.append(vars[rnd.nextInt(3)]).append(" = ").append(expr(3)).append(";\n");
                    break;
                case 3:
                    sb.append("w[").append(rnd.nextInt(4)).append("] = ").append(expr(2)).append(";\n");
                    break;
                case 4:
                    sb.append("if (").append(cond(2)).append(") {\n");
                    stmts(1 + rnd.nextInt(3), loopDepth);
                    if (rnd.nextBoolean()) { sb.append("} else {\n"); stmts(1 + rnd.nextInt(3), loopDepth); }
                    sb.append("}\n");
                    break;
                case 5:
                    if (loopDepth < 2) {
                        String c = "c" + loopDepth;
                        sb.append(c).append(" = 0;\nwhile (").append(c).append(" < ").append(1 + rnd.nextInt(4)).append(") {\n");
                        stmts(1 + rnd.nextInt(3), loopDepth + 1);
                        sb.append(c).append(" = ").append(c).append(" + 1;\n}\n");
                    } else sb.append("x = ").append(expr(2)).append(";\n");
                    break;
                case 6:
                    sb.append("y, z = two(").append(expr(2)).append(", ").append(expr(2)).append(");\n");
                    break;
                default:
                    sb.append("assert ").append(cmp()).append(";\n");
                    break;
            }
            depth--;
        }

        String program() {
            sb.append("h(p: int, q: int) returns r: int { r = p * 2 + q - 0; }\n");
            sb.append("two(p: int, q: int) returns r: int, s: int { r = p + q; s = p - q * 1; }\n");
            sb.append("main(a: int, b: int, v: int[]) returns r: int, s: int uses x, y, z, c0, c1, w {\n");
            sb.append("w = v; x = 0; y = 0; z = 0; c0 = 0; c1 = 0;\n");
            stmts(3 + rnd.nextInt(6), 0);
            sb.append("r = x + y; s = z + w[0];\n}\n");
            return sb.toString();
        }
    }

    static void testFuzz(int programs) {
        int built = 0, skipped = 0;
        for (int seed = 1; seed <= programs; seed++) {
            Gen g = new Gen(seed);
            String src = g.program();
            Pipeline p;
            try { p = Pipeline.build(src, true); }
            catch (Pipeline.FrontendError e) {
                skipped++;
                if (skipped <= 3) System.out.println("fuzz: skipped seed " + seed + ": " + e.getMessage());
                continue;
            }
            built++;
            IRProgram o = p.ir.copy();
            Optimizer.optimize(o, Optimizer.all());
            IRProgram o2 = p.ir.copy();
            Optimizer.optimize(o2, only(Optimizer.Pass.CONST, Optimizer.Pass.DCE));
            checkStructure("fuzz " + seed, o);
            for (IRFunction f : o.functions.values()) checkColoring("fuzz " + seed, f);
            Random in = new Random(seed * 31L);
            for (int t = 0; t < 12; t++) {
                int[] v = new int[in.nextInt(5)];
                for (int i = 0; i < v.length; i++) v[i] = in.nextInt(21) - 10;
                List<Object> a = args(in.nextInt(15) - 7, in.nextInt(15) - 7, v);
                Exec.Result ref = new AstInterpreter(p.ast, p.types, true, 100000).run("main", a);
                Exec.Result r0 = new IRInterpreter(p.ir, 100000).run("main", a);
                Exec.Result r1 = new IRInterpreter(o, 100000).run("main", a);
                Exec.Result r2 = new IRInterpreter(o2, 100000).run("main", a);
                if (ref.stepLimit || r0.stepLimit || r1.stepLimit || r2.stepLimit) continue;
                diffChecks++;
                boolean ok = ref.sameAs(r0) && r0.sameAs(r1) && r0.sameAs(r2);
                if (!ok) System.out.println("fuzz seed " + seed + ": AST=" + ref + " IR=" + r0 + " OPT=" + r1 + " OPT2=" + r2 + " in=" + render(a) + "\n" + src);
                check("fuzz seed " + seed + " input " + t, ok);
            }
        }
        System.out.println("fuzz: " + built + " programs built, " + skipped + " skipped");
        check("fuzz: most generated programs are valid", built >= programs * 0.8);
    }

    public static void main(String[] args) {
        int fuzz = args.length > 0 ? Integer.parseInt(args[0]) : 400;
        testGeneration();
        testPasses();
        testAllocation();
        testPrograms();
        testFuzz(fuzz);
        System.out.println("differential comparisons: " + diffChecks);
        System.out.println("passed=" + passed + " failed=" + failed);
        if (failed > 0) System.exit(1);
    }
}
