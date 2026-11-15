package org.example;

import org.example.funny.lexer.Lexer;
import org.example.funny.parser.Diagnostic;
import org.example.funny.parser.Node;
import org.example.funny.parser.Parser;

import org.example.funny.lexer.Token;
import java.util.*;

public final class SemanticTests {
    static int passed = 0, failed = 0;

    public static void main(String[] args) {
        positives();
        negatives();
        positives2();
        negatives2();
        annotations();
        System.out.println("\npassed=" + passed + " failed=" + failed);
        System.exit(failed == 0 ? 0 : 1);
    }

    static void ok(String name, String src) {
        Parser p = new Parser(Lexer.lex(src));
        Node ast = p.parseProgram();
        if (!p.diagnostics().isEmpty()) {
            fail(name + " (parse failed)", p.diagnostics().toString());
            return;
        }
        SemanticAnalyzer sem = new SemanticAnalyzer();
        sem.analyze(ast);
        List<Diagnostic> d = sem.diagnostics();
        check(name, d.isEmpty(), "expected no errors, got: " + d);
    }

    static void err(String name, String src, int line, int col, String msgPart) {
        Parser p = new Parser(Lexer.lex(src));
        Node ast = p.parseProgram();
        if (!p.diagnostics().isEmpty()) {
            fail(name + " (parse failed)", p.diagnostics().toString());
            return;
        }
        SemanticAnalyzer sem = new SemanticAnalyzer();
        sem.analyze(ast);
        List<Diagnostic> d = sem.diagnostics();
        boolean match = d.stream().anyMatch(diag ->
                diag.line == line && diag.col == col && diag.message.contains(msgPart));
        check(name, match, "expected error at " + line + ":" + col + " containing '" + msgPart + "', got: " + d);
    }

    static void positives() {
        ok("pos: arithmetic and control flow",
                "max(a: int, b: int) returns m: int {\n" +
                        "  if (a >= b) m = a; else m = b;\n" +
                        "  while (m < 100) invariant m >= a { m = m + 1; }\n" +
                        "}");

        ok("pos: arrays and length",
                "sumFirst(arr: int[]) returns s: int uses n: int {\n" +
                        "  n = length(arr);\n" +
                        "  if (n > 0) s = arr[0]; else s = 0;\n" +
                        "}");

        ok("pos: array element update",
                "setZero(a: int[], i: int) returns r: int[] uses tmp: int[] {\n" +
                        "  tmp = a;\n" +
                        "  tmp[i] = 0;\n" +
                        "  r = tmp;\n" +
                        "}");

        ok("pos: recursion and function calls",
                "fact(n: int) returns f: int {\n" +
                        "  if (n <= 1) f = 1; else f = n * fact(n - 1);\n" +
                        "}");

        ok("pos: type inference for local vars",
                "inferTest(a: int, arr: int[]) returns r: int uses x, y {\n" +
                        "  x = a + 10;\n" +
                        "  y = arr;\n" +
                        "  r = x + y[0];\n" +
                        "}");

        ok("pos: predicates and quantifiers",
                "sorted(a: int[]) => forall (i: int | i >= 0)\n" +
                        "check(a: int[]) requires sorted(a) returns r: int ensures r == 0 {\n" +
                        "  assert exists (k: int | k == 0);\n" +
                        "  r = 0;\n" +
                        "}");
    }

    static void negatives() {
        err("neg: undeclared variable",
                "f() returns r: int {\n" +
                        "  r = x + 1;\n" +
                        "}",
                2, 7, "undeclared variable 'x'");

        err("neg: duplicate variable in uses",
                "f(a: int) returns r: int uses a: int {\n" +
                        "  r = a;\n" +
                        "}",
                1, 31, "redefinition");

        err("neg: duplicate function",
                "f() returns r: int r = 1;\n" +
                        "f() returns r: int r = 2;",
                2, 1, "redefinition");

        err("neg: assign to read-only parameter",
                "f(a: int) returns r: int {\n" +
                        "  a = 5;\n" +
                        "  r = a;\n" +
                        "}",
                2, 3, "read-only");

        err("neg: type mismatch in assignment",
                "f(arr: int[]) returns r: int {\n" +
                        "  r = arr;\n" +
                        "}",
                2, 5, "type mismatch");

        err("neg: array in binary arithmetic",
                "f(a: int[], b: int[]) returns r: int {\n" +
                        "  r = a + b;\n" +
                        "}",
                2, 9, "requires int");

        err("neg: indexing int variable",
                "f(a: int) returns r: int {\n" +
                        "  r = a[0];\n" +
                        "}",
                2, 8, "int[]");

        err("neg: array index is array",
                "f(a: int[], i: int[]) returns r: int {\n" +
                        "  r = a[i];\n" +
                        "}",
                2, 8, "must be int");

        err("neg: wrong argument count",
                "g(x: int) returns y: int y = x;\n" +
                        "f() returns r: int {\n" +
                        "  r = g(1, 2);\n" +
                        "}",
                3, 7, "expects 1 arguments, got 2");

        err("neg: wrong argument type",
                "g(x: int) returns y: int y = x;\n" +
                        "f(a: int[]) returns r: int {\n" +
                        "  r = g(a);\n" +
                        "}",
                3, 9, "type mismatch");

       String multiErrSrc =
                "f(p: int) returns r: int {\n" +
                        "  p = 10;\n" +
                        "  r = unknownVar;\n" +
                        "}";
        Parser p = new Parser(Lexer.lex(multiErrSrc));
        Node ast = p.parseProgram();
        SemanticAnalyzer sem = new SemanticAnalyzer();
        sem.analyze(ast);
        check("neg: collects multiple errors",
                sem.diagnostics().size() >= 2,
                "expected >= 2 errors, got: " + sem.diagnostics());
    }


    static SemanticAnalyzer analyzeSrc(String name, String src) {
        Parser p = new Parser(Lexer.lex(src));
        Node ast = p.parseProgram();
        if (!p.diagnostics().isEmpty()) {
            fail(name + " (parse failed)", p.diagnostics().toString());
            return null;
        }
        SemanticAnalyzer sem = new SemanticAnalyzer();
        sem.analyze(ast);
        lastAst = ast;
        return sem;
    }
    static Node lastAst;

    static int[] at(String src, String needle, int delta) {
        int idx = src.indexOf(needle);
        if (idx < 0) throw new IllegalArgumentException("needle not found: " + needle);
        idx += delta;
        int line = 1, col = 1;
        for (int i = 0; i < idx; i++) {
            if (src.charAt(i) == '\n') { line++; col = 1; } else col++;
        }
        return new int[]{line, col};
    }

    static void errOnly(String name, String src, String needle, int delta, String msgPart) {
        SemanticAnalyzer sem = analyzeSrc(name, src);
        if (sem == null) return;
        int[] pos = at(src, needle, delta);
        List<Diagnostic> d = sem.diagnostics();
        boolean ok = d.size() == 1 && d.get(0).line == pos[0] && d.get(0).col == pos[1]
                && d.get(0).message.contains(msgPart);
        check(name, ok, "expected exactly one error at " + pos[0] + ":" + pos[1] + " containing '" + msgPart + "', got: " + d);
    }

    static void errCount(String name, String src, int count, String... fragments) {
        SemanticAnalyzer sem = analyzeSrc(name, src);
        if (sem == null) return;
        List<Diagnostic> d = sem.diagnostics();
        boolean ok = d.size() == count;
        for (String f : fragments) {
            boolean found = false;
            for (Diagnostic x : d) if (x.message.contains(f)) found = true;
            ok &= found;
        }
        check(name, ok, "expected " + count + " errors incl. " + Arrays.toString(fragments) + ", got: " + d);
    }

    static Node find(Node n, String kind) {
        if (n.kind.equals(kind)) return n;
        for (Node k : n.kids) { Node r = find(k, kind); if (r != null) return r; }
        return null;
    }

    static void positives2() {
        ok("pos: spec example a[0] = 42 infers int[]",
                "f() returns r: int uses a { a[0] = 42; r = a[0]; }");

        ok("pos: tuple assignment with inferred locals",
                "two() returns x: int, y: int { x = 1; y = 2; }\n" +
                        "f() returns r: int uses p, q { p, q = two(); r = p + q; }");

        ok("pos: call before definition and nested calls",
                "main() returns r: int { r = inc(add(3, 4)); }\n" +
                        "add(a: int, b: int) returns r: int { r = a + b; }\n" +
                        "inc(x: int) returns y: int { y = x + 1; }");

        ok("pos: mutual recursion",
                "isEven(n: int) returns r: int { if (n == 0) r = 1; else r = isOdd(n - 1); }\n" +
                        "isOdd(n: int) returns r: int { if (n == 0) r = 0; else r = isEven(n - 1); }");

        ok("pos: formulas, requires/ensures, invariant, quantifiers",
                "sorted(a: int[]) => forall (i: int | 0 <= i and i < length(a) - 1 -> a[i] <= a[i + 1])\n" +
                        "count(a: int[]) requires sorted(a) returns n: int ensures n >= 0 uses i {\n" +
                        "  n = 0; i = 0;\n" +
                        "  while (i < length(a)) invariant i >= 0 and n >= 0 { n = n + 1; i = i + 1; }\n" +
                        "  assert forall (k: int | k > n -> k > 0);\n" +
                        "}");

        ok("pos: local array inferred from parameter copy",
                "f(a: int[]) returns r: int uses c { c = a; c[0] = 1; r = c[0]; }");

        ok("pos: return array updated in place",
                "setFirst(a: int[], v: int) returns b: int[] { b = a; b[0] = v; }");

        ok("pos: arithmetic and boolean operators",
                "f(a: int, b: int) returns r: int {\n" +
                        "  if (not (a < b) and (a != 0 or b >= 1) -> a > -b) r = -a * (b - 1) / 2; else r = 0;\n" +
                        "}");

        ok("pos: function returning array",
                "id(a: int[]) returns b: int[] b = a;\n" +
                        "f(a: int[]) returns r: int uses c { c = id(a); r = length(c); }");

        ok("pos: same quantifier name in sibling scopes",
                "f(a: int[]) returns r: int { assert forall (i: int | i > 0) and exists (i: int | i < 0); r = 0; }");
    }

    static void negatives2() {
        errOnly("neg: assignment to undeclared variable",
                "f() returns r: int { zzz = 5; r = 1; }", "zzz", 0, "undeclared variable 'zzz'");
        errOnly("neg: undeclared variable does not cascade",
                "f() returns r: int { r = x + 1; }", "x +", 0, "undeclared variable 'x'");
        errOnly("neg: undeclared function (foo)",
                "f() returns r: int r = foo(1, 2);", "foo", 0, "undeclared function 'foo'");
        errOnly("neg: redefinition with different signature does not crash",
                "f(a: int) returns r: int r = a;\n" +
                        "f(a: int, b: int) returns r: int r = a + b;", "f(a: int, b", 0, "redefinition of function");
        errOnly("neg: redefining built-in length",
                "length(a: int[]) returns r: int r = 0;", "length", 0, "built-in");
        errOnly("neg: function and formula share a namespace",
                "g(a: int) => a > 0\ng() returns r: int r = 1;", "g()", 0, "redefinition");
        errOnly("neg: duplicate parameter",
                "f(a: int, a: int) returns r: int r = a;", "a: int) returns", 0, "redefinition of symbol 'a'");
        errOnly("neg: return name clashes with parameter",
                "f(a: int) returns a: int { }", "a: int {", 0, "redefinition of symbol 'a'");
        errOnly("neg: local name clashes with return value",
                "f() returns r: int uses r: int { r = 1; }", "r: int {", 0, "redefinition of symbol 'r'");
        errOnly("neg: quantifier variable shadows parameter",
                "f(i: int) returns r: int { assert forall (i: int | i > 0); r = 0; }", "i: int | ", 0, "redefinition of symbol 'i'");
        errOnly("neg: nested quantifiers with the same name",
                "f() returns r: int { assert forall (i: int | exists (i: int | i > 0)); r = 0; }", "i: int | i", 0, "redefinition of symbol 'i'");
        errOnly("neg: variable used outside of block assignment scope (never declared)",
                "f() returns r: int { { q = 1; } r = 1; }", "q =", 0, "undeclared variable 'q'");
        errOnly("neg: requires uses a return value (not visible)",
                "f(a: int) requires r > 0 returns r: int r = a;", "r > 0", 0, "not visible");
        errOnly("neg: ensures uses a local variable (not visible)",
                "f(a: int) returns r: int ensures t > 0 uses t: int { t = 1; r = a; }", "t >", 0, "not visible");
        errOnly("neg: unknown variable in requires",
                "f(a: int) requires nosuch > 0 returns r: int r = a;", "nosuch", 0, "undeclared variable 'nosuch'");
        errOnly("neg: unknown variable in ensures",
                "f(a: int) returns r: int ensures zz == 1 r = a;", "zz", 0, "undeclared variable 'zz'");
        errOnly("neg: unknown variable in formula body",
                "g(a: int) => qq > a", "qq", 0, "undeclared variable 'qq'");

        errOnly("neg: assign to array parameter element",
                "f(a: int[]) returns r: int { a[0] = 1; r = 0; }", "a[0]", 0, "read-only parameter 'a'");

        errOnly("neg: too few arguments (add(1))",
                "add(a: int, b: int) returns r: int { r = a + b; }\n" +
                        "main() returns r: int { r = add(1); }", "add(1)", 0, "expects 2 arguments, got 1");
        errOnly("neg: too many arguments",
                "add(a: int, b: int) returns r: int { r = a + b; }\n" +
                        "main() returns r: int { r = add(1, 2, 3); }", "add(1, 2, 3)", 0, "expects 2 arguments, got 3");
        errOnly("neg: length() without arguments",
                "f() returns r: int r = length();", "length()", 0, "expects 1 arguments, got 0");
        errOnly("neg: length of int",
                "f(a: int) returns r: int r = length(a);", "a);", 0, "type mismatch: expected int[], got int");
        errOnly("neg: array passed where int expected",
                "add(a: int, b: int) returns r: int r = a + b;\n" +
                        "f(c: int[]) returns r: int r = add(c, 1);", "c, 1", 0, "argument 1 type mismatch");
        errCount("neg: arguments are still checked when the arity is wrong",
                "g(x: int) returns y: int y = x;\n" +
                        "f() returns r: int r = g(1, zz);", 2, "expects 1 arguments, got 2", "undeclared variable 'zz'");

        errOnly("neg: multi-value function in an expression",
                "two() returns x: int, y: int { x = 1; y = 2; }\n" +
                        "f() returns r: int r = two() + 1;", "two() + 1", 0, "returns 2 values and cannot be used in an expression");
        errOnly("neg: tuple target count mismatch",
                "two() returns x: int, y: int { x = 1; y = 2; }\n" +
                        "f() returns r: int uses p: int, q: int, s: int { p, q, s = two(); r = 1; }", "s = two", 2, "returns 2 values but 3 variables");
        errOnly("neg: tuple assignment to unknown variable",
                "two() returns x: int, y: int { x = 1; y = 2; }\n" +
                        "f() returns r: int uses p: int { p, nonexist = two(); r = p; }", "nonexist", 0, "undeclared variable 'nonexist'");
        errOnly("neg: tuple assignment to parameter",
                "two() returns x: int, y: int { x = 1; y = 2; }\n" +
                        "f(a: int) returns r: int uses q: int { a, q = two(); r = q; }", "a, q", 0, "read-only parameter 'a'");
        errOnly("neg: tuple target type mismatch",
                "pair(a: int[]) returns x: int, y: int[] { x = 1; y = a; }\n" +
                        "f(c: int[]) returns r: int uses p: int, q: int { p, q = pair(c); r = p; }", "p, q = pair", 5,
                "type mismatch in assignment to 'q': expected int, got int[]");
        errOnly("neg: same variable twice in a tuple assignment",
                "two() returns x: int, y: int { x = 1; y = 2; }\n" +
                        "f() returns r: int uses p: int { p, p = two(); r = p; }", "p = two", 0, "appears twice");
        errOnly("neg: tuple assignment from an undeclared function",
                "f() returns r: int uses p: int, q: int { p, q = nope(); r = p; }", "nope", 0, "undeclared function 'nope'");

        errOnly("neg: unknown formula in requires",
                "f(a: int[]) requires unknownFormula(a) returns r: int r = 0;", "unknownFormula", 0, "undeclared formula");
        errOnly("neg: formula used as a function in an expression",
                "pos(a: int) => a > 0\nf() returns r: int r = pos(1);", "pos(1)", 0, "is a formula, not a function");
        errOnly("neg: function used as a formula in a predicate",
                "add(a: int, b: int) returns r: int r = a + b;\n" +
                        "f() returns r: int { assert add(1, 2); r = 0; }", "add(1, 2)", 0, "is a function, not a formula");
        errOnly("neg: formula arity",
                "pos(a: int) => a > 0\nf() returns r: int { assert pos(1, 2); r = 0; }", "pos(1, 2)", 0, "formula 'pos' expects 1 arguments, got 2");
        errOnly("neg: formula argument type",
                "pos(a: int) => a > 0\nf(c: int[]) returns r: int { assert pos(c); r = 0; }", "c)", 0, "argument 1 type mismatch");
        errOnly("neg: duplicate formula",
                "pos(a: int) => a > 0\npos(a: int) => a > 1", "pos(a: int) => a > 1", 0, "redefinition");

        errOnly("neg: comparing arrays",
                "f(a: int[], b: int[]) returns r: int { if (a == b) r = 1; else r = 0; }", "==", 0, "requires int operands");
        errOnly("neg: unary minus on an array",
                "f(a: int[]) returns r: int { r = -a; }", "-a", 0, "unary '-' requires int");
        errOnly("neg: array assigned to int variable",
                "f(a: int[]) returns r: int uses n: int { n = a; r = 0; }", "n = a", 2, "expected int, got int[]");
        errOnly("neg: int assigned to array variable",
                "f() returns b: int[] { b = 5; }", "= 5", 0, "expected int[], got int");
        errOnly("neg: array element assigned an array",
                "f(c: int[]) returns r: int uses b: int[] { b = c; b[0] = c; r = 1; }", "b[0] = c", 5, "array element assignment: expected int, got int[]");
        errOnly("neg: nested array update a[i][j] = v",
                "f() returns r: int uses b: int[] { b[0] = 1; b[0][1] = 2; r = 1; }", "b[0][1]", 4, "nested array element assignment");
        errOnly("neg: indexing an int local",
                "f() returns r: int uses n: int { n = 1; r = n[0]; }", "n[0]", 1, "indexing requires int[]");
        errOnly("neg: array index is not int in an update",
                "f(i: int[]) returns r: int uses b: int[] { b[i] = 1; r = 1; }", "b[i]", 1, "array index must be int");

        // ---- вывод типов локальных (бонус) ----
        errOnly("neg: local never assigned: type cannot be inferred",
                "f() returns r: int uses t { r = 1; }", "t {", 0, "cannot infer type of local variable 't'");
        errOnly("neg: contradictory inference (int then int[])",
                "f(a: int[]) returns r: int uses x { x = 1; x = a; r = 0; }", "x = a", 2, "was inferred from first assignment");
        errOnly("neg: annotated local read before assignment",
                "f() returns r: int uses n: int { r = n; }", "n;", 0, "uninitialized");

        errCount("neg: three independent errors are all reported",
                "f(p: int) returns r: int uses t: int {\n" +
                        "  p = 1;\n" +
                        "  r = unknownVar;\n" +
                        "  t = foo(1);\n" +
                        "}", 3, "read-only", "undeclared variable 'unknownVar'", "undeclared function 'foo'");
        errCount("neg: errors in several functions and a formula",
                "g(a: int) => b > 0\n" +
                        "f() returns r: int r = zz;\n" +
                        "h() returns r: int r = h(1);", 3, "undeclared variable 'b'", "undeclared variable 'zz'", "expects 0 arguments, got 1");

        SemanticAnalyzer sem = analyzeSrc("sorted", "f() returns r: int {\n r = a;\n r = b;\n}\ng() returns r: int r = c;");
        boolean sorted = sem != null;
        if (sem != null) {
            List<Diagnostic> d = sem.diagnostics();
            for (int i = 1; i < d.size(); i++) {
                if (d.get(i - 1).line > d.get(i).line) sorted = false;
            }
            check("neg: diagnostics are sorted by position", sorted && d.size() == 3, d.toString());
        }
    }

    static void annotations() {
        String src = "sum(a: int[]) returns s: int uses i {\n" +
                "  s = 0; i = 0;\n" +
                "  while (i < length(a)) invariant i >= 0 { s = s + a[i]; i = i + 1; }\n" +
                "  assert forall (k: int | k > s -> k > 0);\n" +
                "}\n" +
                "pos(a: int) => a > 0\n" +
                "g() returns r: int { assert pos(1) and not (r == 0); r = -1; }";
        SemanticAnalyzer sem = analyzeSrc("annotations", src);
        if (sem == null) return;
        Node mainAst = lastAst;
        check("ann: program is well-typed", sem.diagnostics().isEmpty(), sem.diagnostics().toString());

        Set<String> exprKinds = new HashSet<>(Arrays.asList("Num", "Var", "Binary", "Unary", "Index", "Call",
                "Compare", "And", "Or", "Not", "Implies", "Bool", "Forall", "Exists", "FormulaRef"));
        List<String> missing = new ArrayList<>();
        collectUntyped(mainAst, sem.getNodeTypes(), exprKinds, missing);
        check("ann: every expression/condition node has a type", missing.isEmpty(), "untyped nodes: " + missing);

        Node bin = find(mainAst, "Binary");
        check("ann: arithmetic node is int", bin != null && sem.getNodeTypes().get(bin) == Type.INT,
                String.valueOf(bin == null ? null : sem.getNodeTypes().get(bin)));
        Node cmp = find(mainAst, "Compare");
        check("ann: comparison node is bool", cmp != null && sem.getNodeTypes().get(cmp) == Type.BOOL,
                String.valueOf(cmp == null ? null : sem.getNodeTypes().get(cmp)));
        Node fn = find(mainAst, "Function");
        check("ann: function node carries its signature",
                fn != null && "(int[]) -> (int)".equals(String.valueOf(sem.getNodeTypes().get(fn))),
                String.valueOf(fn == null ? null : sem.getNodeTypes().get(fn)));

        SemanticAnalyzer inf = analyzeSrc("inference annotations",
                "f(a: int[]) returns r: int uses x, c { x = 5; c = a; r = x + c[0]; }");
        if (inf == null) return;
        Node uses = find(lastAst, "Uses");
        Node x = uses.kids.get(0), c = uses.kids.get(1);
        check("ann: inferred int for x", inf.getNodeTypes().get(x) == Type.INT && inf.getInferredNodes().contains(x),
                String.valueOf(inf.getNodeTypes().get(x)));
        check("ann: inferred int[] for c", inf.getNodeTypes().get(c) == Type.INT_ARRAY && inf.getInferredNodes().contains(c),
                String.valueOf(inf.getNodeTypes().get(c)));
        check("ann: symbol table report lists the inference origin",
                inf.symbolTableReport().contains("type inferred from first assignment"), inf.symbolTableReport());

        AnnotatedPrinter pr = new AnnotatedPrinter(sem.getNodeTypes(), sem.getInferredNodes(), false);
        String text = pr.toText(mainAst);
        check("ann: text output shows types", text.contains("Binary +  : int") && text.contains("Compare <  : bool"), text);
        String json = pr.toJson(mainAst);
        check("ann: JSON output shows types", json.contains("\"kind\": \"Binary\", \"value\": \"+\", \"type\": \"int\""), json);
    }

    static void collectUntyped(Node n, Map<Node, Type> types, Set<String> kinds, List<String> out) {
        if (kinds.contains(n.kind)) {
            Type t = types.get(n);
            if (t == null || Type.isError(t)) out.add(n.kind + "@" + n.line + ":" + n.col);
        }
        for (Node k : n.kids) collectUntyped(k, types, kinds, out);
    }

    static void check(String name, boolean cond, String info) {
        if (cond) {
            passed++;
            System.out.println("PASS  " + name);
        } else {
            fail(name, info);
        }
    }

    static void fail(String name, String info) {
        failed++;
        System.out.println("FAIL  " + name + "\n      " + info);
    }
}