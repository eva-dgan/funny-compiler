package org.example;

import org.example.funny.lexer.Lexer;
import org.example.funny.lexer.Token;
import org.example.funny.parser.Diagnostic;
import org.example.funny.parser.Node;
import org.example.funny.parser.Parser;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.List;

public final class AnalyzerMain {
    public static void main(String[] args) throws IOException {
        boolean json = false, pos = false, symbols = false, noAst = false;
        String file = null;
        for (String a : args) {
            if (a.equals("--json")) json = true;
            else if (a.equals("--pos")) pos = true;
            else if (a.equals("--symbols")) symbols = true;
            else if (a.equals("--no-ast")) noAst = true;
            else file = a;
        }
        if (file == null) {
            System.err.println("Usage: java org.example.AnalyzerMain [--json] [--pos] [--symbols] [--no-ast] <source.funny>");
            System.exit(1);
        }

        String src = new String(Files.readAllBytes(Paths.get(file)), StandardCharsets.UTF_8);

        List<Token> tokens = Lexer.lex(src);

        Parser parser = new Parser(tokens);
        Node ast = parser.parseProgram();

        if (!parser.diagnostics().isEmpty()) {
            System.err.println("Parser errors found (semantic analysis skipped):");
            for (Diagnostic d : parser.diagnostics()) {
                System.err.println(file + ":" + d);
            }
            System.exit(1);
        }

        SemanticAnalyzer analyzer = new SemanticAnalyzer();
        analyzer.analyze(ast);

        if (symbols) {
            System.out.print(analyzer.symbolTableReport());
            System.out.println();
        }
        if (!noAst) {
            AnnotatedPrinter printer = new AnnotatedPrinter(analyzer.getNodeTypes(), analyzer.getInferredNodes(), pos);
            System.out.print(json ? printer.toJson(ast) : printer.toText(ast));
        }

        List<Diagnostic> semDiagnostics = analyzer.diagnostics();
        if (!semDiagnostics.isEmpty()) {
            System.err.println("Semantic errors found:");
            for (Diagnostic d : semDiagnostics) {
                System.err.println(file + ":" + d);
            }
            System.exit(1);
        }
        System.err.println("OK: semantic analysis passed");
    }
}
