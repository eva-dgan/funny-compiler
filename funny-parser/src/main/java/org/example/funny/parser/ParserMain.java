package org.example.funny.parser;

import org.example.funny.lexer.*;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.List;

public final class ParserMain {
    // читает все в массив
    private static byte[] readAll(java.io.InputStream in) throws IOException {
        java.io.ByteArrayOutputStream out = new java.io.ByteArrayOutputStream();
        byte[] buf = new byte[8192];
        int n;
        while ((n = in.read(buf)) > 0) out.write(buf, 0, n);
        return out.toByteArray();
    }

    public static void main(String[] args) throws IOException {
        boolean pos = false;
        String file = null;
        for (String a : args) {
            if (a.equals("--pos")) pos = true;
            else file = a;
        }
        byte[] data = file == null ? readAll(System.in) : Files.readAllBytes(Paths.get(file));
        String src = new String(data, StandardCharsets.UTF_8);

        List<Token> tokens = Lexer.lex(src);
        Parser parser = new Parser(tokens);
        Node ast = parser.parseProgram();

        System.out.print(ast.toText(pos));
        for (Diagnostic d : parser.diagnostics())
            System.err.println((file == null ? "<stdin>" : file) + ":" + d);
        System.exit(parser.diagnostics().isEmpty() ? 0 : 1);
    }
}
