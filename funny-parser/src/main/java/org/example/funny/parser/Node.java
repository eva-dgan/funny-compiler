package org.example.funny.parser;

import org.example.funny.lexer.Token;

import java.util.ArrayList;
import java.util.List;

// универсальный узел AST
public final class Node {
    public final String kind;
    public final String value;
    public final int line, col;
    public final List<Node> kids = new ArrayList<>();

    public Node(String kind, String value, Token at) {
        this.kind = kind;
        this.value = value;
        this.line = at.line;
        this.col = at.col;
    }

    public Node add(Node child) {
        kids.add(child);
        return this;
    }

    // текстовое представление дерева
    public String toText(boolean withPos) {
        StringBuilder sb = new StringBuilder();
        text(sb, 0, withPos);
        return sb.toString();
    }

    private void text(StringBuilder sb, int depth, boolean withPos) {
        for (int i = 0; i < depth; i++) sb.append("  ");
        sb.append(kind);
        if (value != null) sb.append(' ').append(value);
        if (withPos) sb.append("  @").append(line).append(':').append(col);
        sb.append('\n');
        for (Node k : kids) k.text(sb, depth + 1, withPos);
    }

}
