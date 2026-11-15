package org.example.funny.lexer;

import java.io.IOException;
import java.io.Reader;
import java.util.ArrayList;
import java.util.List;

public final class Lexer {
    private Lexer() {}

    public static List<Token> lex(String src) {
        return lex(new java.io.StringReader(src));
    }

    public static List<Token> lex(Reader in) {
        FunnyLexer lexer = new FunnyLexer(in);
        List<Token> out = new ArrayList<>();
        try {
            while (true) {
                try {
                    TokenType t = lexer.yylex();
                    if (t == null)
                        break;
                    out.add(new Token(t, lexer.yytext(), lexer.getLine(), lexer.getColumn()));
                } catch (RuntimeException illegalChar) {
                    out.add(new Token(TokenType.ERROR, lexer.yytext(), lexer.getLine(), lexer.getColumn()));
                }
            }
            out.add(new Token(TokenType.EOF, "", lexer.getLine(), lexer.getColumn()));
        } catch (IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
        return out;
    }
}
