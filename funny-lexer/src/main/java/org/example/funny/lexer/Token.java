package org.example.funny.lexer;

public final class Token {
    public final TokenType type;
    public final String text;
    public final int line;
    public final int col;

    public Token(TokenType type, String text, int line, int col) {
        this.type = type;
        this.text = text;
        this.line = line;
        this.col = col;
    }

    public String describe() {
        switch (type) {
            case EOF:   return "end of input";
            case ERROR: return "illegal character '" + text + "'";
            default:    return "'" + text + "'";
        }
    }

    @Override public String toString() { return type + "(" + text + ")@" + line + ":" + col; }
}
