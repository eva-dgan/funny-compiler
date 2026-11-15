package org.example;

import org.example.funny.parser.Node;

import java.util.Map;
import java.util.Set;

public final class AnnotatedPrinter {
    private final Map<Node, Type> types;
    private final Set<Node> inferred;
    private final boolean withPos;

    public AnnotatedPrinter(Map<Node, Type> types, Set<Node> inferred, boolean withPos) {
        this.types = types;
        this.inferred = inferred;
        this.withPos = withPos;
    }

    public String toText(Node root) {
        StringBuilder sb = new StringBuilder();
        text(root, 0, sb);
        return sb.toString();
    }

    private void text(Node n, int depth, StringBuilder sb) {
        for (int i = 0; i < depth; i++) sb.append("  ");
        sb.append(n.kind);
        if (n.value != null) sb.append(' ').append(n.value);
        Type t = types.get(n);
        if (t != null) {
            sb.append("  : ").append(t);
            if (inferred.contains(n)) sb.append(" (inferred)");
        }
        if (withPos) sb.append("  @").append(n.line).append(':').append(n.col);
        sb.append('\n');
        for (Node k : n.kids) text(k, depth + 1, sb);
    }

    public String toJson(Node root) {
        StringBuilder sb = new StringBuilder();
        json(root, 0, sb);
        return sb.append('\n').toString();
    }

    private void json(Node n, int depth, StringBuilder sb) {
        StringBuilder padSb = new StringBuilder();
        for (int i = 0; i < depth; i++) padSb.append("  ");
        String pad = padSb.toString();
        sb.append(pad).append("{\"kind\": ").append(q(n.kind));
        if (n.value != null) sb.append(", \"value\": ").append(q(n.value));
        Type t = types.get(n);
        if (t != null) {
            sb.append(", \"type\": ").append(q(t.name()));
            if (inferred.contains(n)) sb.append(", \"inferred\": true");
        }
        sb.append(", \"line\": ").append(n.line).append(", \"col\": ").append(n.col);
        if (!n.kids.isEmpty()) {
            sb.append(", \"children\": [\n");
            for (int i = 0; i < n.kids.size(); i++) {
                json(n.kids.get(i), depth + 1, sb);
                sb.append(i + 1 < n.kids.size() ? ",\n" : "\n");
            }
            sb.append(pad).append("]");
        }
        sb.append("}");
    }

    private static String q(String s) {
        StringBuilder sb = new StringBuilder("\"");
        for (char c : s.toCharArray()) {
            switch (c) {
                case '"':  sb.append("\\\""); break;
                case '\\': sb.append("\\\\"); break;
                case '\n': sb.append("\\n"); break;
                case '\t': sb.append("\\t"); break;
                default:
                    if (c < 0x20) sb.append(String.format("\\u%04x", (int) c)); else sb.append(c);
            }
        }
        return sb.append('"').toString();
    }
}
