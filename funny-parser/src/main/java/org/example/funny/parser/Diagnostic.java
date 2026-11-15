package org.example.funny.parser;

// сообщение об ошибке с позицией
public final class Diagnostic {
    public final int line, col;
    public final String message;

    public Diagnostic(int line, int col, String message) {
        this.line = line; this.col = col; this.message = message;
    }

    @Override public String toString() { return line + ":" + col + ": error: " + message; }
}
