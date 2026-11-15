package org.example.funny.parser;

import org.example.funny.lexer.*;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.stream.Stream;

public final class ParserTests {
    static int failed = 0, passed = 0;

    public static void main(String[] args) throws Exception {
        boolean update = Arrays.asList(args).contains("--update");
        Path dir = Paths.get(args.length > 0 && !args[args.length - 1].startsWith("--")
                ? args[args.length - 1] : findGoldenDir());
        golden(dir, update);
        negatives();
        fuzz(dir);
        System.out.println("\npassed=" + passed + " failed=" + failed);
        System.exit(failed == 0 ? 0 : 1);
    }

    static void golden(Path dir, boolean update) throws IOException {
        try (Stream<Path> s = Files.list(dir)) {
            for (Path f : (Iterable<Path>) s.filter(x -> x.toString().endsWith(".funny")).sorted()::iterator) {
                String src = readFile(f);
                Parser p = new Parser(Lexer.lex(src));
                String ast = p.parseProgram().toText(false);
                Path snap = Paths.get(f.toString().replace(".funny", ".ast"));
                if (update) Files.write(snap, ast.getBytes(StandardCharsets.UTF_8));
                check(f.getFileName() + ": no errors", p.diagnostics().isEmpty(), p.diagnostics().toString());
                String exp = Files.exists(snap) ? readFile(snap) : "<no snapshot>";
                check(f.getFileName() + ": AST == snapshot", exp.equals(ast), "AST differs from " + snap);
            }
        }
    }

    static void neg(String name, String src, int line, int col, String msgPart) {
        Parser p = new Parser(Lexer.lex(src));
        p.parseProgram();
        List<Diagnostic> d = p.diagnostics();
        boolean ok = !d.isEmpty() && d.get(0).line == line && d.get(0).col == col
                && d.get(0).message.contains(msgPart);
        check("neg " + name, ok, "expected " + line + ":" + col + " '" + msgPart + "', got " + d);
    }

    static void negatives() {
        neg("empty input", "", 1, 1, "empty input");
        neg("only comment", "// nothing\n", 2, 1, "empty input");
        neg("unclosed paren in params", "f(a: int returns r: int r = 1;", 1, 10, "expected ')'");
        neg("unclosed paren in cond", "f() returns r: int { if (r < 1 r = 1; }", 1, 32, "expected ')'");
        neg("unclosed block", "f() returns r: int {\n r = 1;\n", 3, 1, "expected '}'");
        neg("extra token after function", "f() returns r: int r = 1;\n}", 2, 1, "function or formula name");
        neg("extra token in expr", "f() returns r: int r = 1 2;", 1, 26, "expected ';'");
        neg("wrong operator (=) in cond", "f() returns r: int if (r = 1) r = 2;", 1, 26, "comparison operator");
        neg("wrong operator (==) in assign", "f() returns r: int r == 1;", 1, 22, "expected '='");
        neg("missing operand", "f() returns r: int r = 1 + ;", 1, 28, "expected expression");
        neg("missing returns", "f() r = 1;", 1, 5, "expected 'returns'");
        neg("bad type", "f(a: bool) returns r: int r = 1;", 1, 6, "type");
        neg("tuple needs call", "f() returns a: int, b: int a, b = 1;", 1, 35, "function call");
        neg("quantifier in condition", "f() returns r: int if (forall (i: int | i > 0)) r = 1;", 1, 24, "only in predicates");
        neg("illegal character", "f() returns r: int r = 1 # 2;", 1, 26, "illegal character");

        Parser p = new Parser(Lexer.lex(
                "f() returns r: int {\n r = ;\n r = 1 +;\n r = 2;\n}\ng() returns r: int r = 1;"));
        Node ast = p.parseProgram();
        check("recovery: 2 errors in block", p.diagnostics().size() == 2, p.diagnostics().toString());
        check("recovery: g() parsed", ast.kids.size() == 2 && ast.kids.get(1).kind.equals("Function"), ast.toText(false));
        p = new Parser(Lexer.lex("f( returns r: int r = 1;\ng() returns r: int r = 1;"));
        ast = p.parseProgram();
        check("recovery: top-level resync", ast.kids.get(ast.kids.size() - 1).kind.equals("Function")
                && ast.kids.get(ast.kids.size() - 1).value.equals("g"), ast.toText(false));
    }

    static void fuzz(Path dir) throws Exception {
        List<List<Token>> seeds = new ArrayList<>();
        try (Stream<Path> s = Files.list(dir)) {
            for (Path f : (Iterable<Path>) s.filter(x -> x.toString().endsWith(".funny"))::iterator)
                seeds.add(Lexer.lex(readFile(f)));
        }
        Random rnd = new Random(42);
        TokenType[] all = TokenType.values();
        final int N = 20000;
        Thread t = new Thread(() -> {
            for (int it = 0; it < N; it++) {
                List<Token> ts = new ArrayList<>(seeds.get(rnd.nextInt(seeds.size())));
                int muts = 1 + rnd.nextInt(4);
                for (int m = 0; m < muts && ts.size() > 1; m++) {
                    int i = rnd.nextInt(ts.size() - 1);
                    switch (rnd.nextInt(3)) {
                        case 0: ts.remove(i); break;
                        case 1: { TokenType tp = all[rnd.nextInt(all.length)];
                                  if (tp == TokenType.EOF) tp = TokenType.IDENTIFIER;
                                  ts.add(i, new Token(tp, "x", 1, 1)); break; }
                        default: ts.set(i, new Token(TokenType.RPAREN, ")", 1, 1));
                    }
                }
                new Parser(ts).parseProgram();
            }
        });
        final Throwable[] crash = new Throwable[1];
        t.setUncaughtExceptionHandler((th, e) -> crash[0] = e);
        t.setDaemon(true);
        t.start();
        t.join(60_000);
        check("fuzz " + N + " mutated inputs terminate without crash", !t.isAlive() && crash[0] == null,
                t.isAlive() ? "TIMEOUT (possible infinite loop)" : String.valueOf(crash[0]));
    }

    static String readFile(Path p) throws IOException {
        return new String(Files.readAllBytes(p), StandardCharsets.UTF_8);
    }

    static void check(String name, boolean ok, String info) {
        if (ok) {
            passed++;
            System.out.println("PASS  " + name);
        }
        else    {
            failed++;
            System.out.println("FAIL  " + name + "\n      " + info);
        }
    }

    static String findGoldenDir() {
        String[] candidates = {"tests/golden", "funny-parser/tests/golden"};
        for (String c : candidates) if (Files.isDirectory(Paths.get(c))) return c;
        throw new IllegalStateException("tests/golden not found; cwd = " + Paths.get("").toAbsolutePath());
    }
}
