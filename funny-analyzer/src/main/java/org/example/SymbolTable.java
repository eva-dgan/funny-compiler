package org.example;

import org.example.funny.lexer.Token;
import org.example.funny.parser.Diagnostic;
import java.util.*;

public final class SymbolTable {
    public enum Kind {
        PARAM("parameter"), RETURN("return value"), LOCAL("local variable"), QUANT("quantifier variable");
        public final String label;
        Kind(String label) { this.label = label; }
    }

    public static final class Symbol {
        public final String name;
        public Type type;
        public final boolean isReadOnly;
        public final Token declaredAt;
        public final Kind kind;
        public boolean isInitialized = false;
        public boolean inferred = false;
        public String origin = null;

        public Symbol(String name, Type type, boolean isReadOnly, Kind kind, Token declaredAt) {
            this.name = name;
            this.type = type;
            this.isReadOnly = isReadOnly;
            this.kind = kind;
            this.declaredAt = declaredAt;
        }
    }

    private final SymbolTable parent;
    private final Map<String, Symbol> symbols = new LinkedHashMap<>();

    public SymbolTable(SymbolTable parent) {
        this.parent = parent;
    }

    public boolean define(String name, Type type, boolean isReadOnly, Kind kind, Token at, List<Diagnostic> diagnostics) {
        Symbol prev = lookup(name);
        if (prev != null) {
            diagnostics.add(new Diagnostic(at.line, at.col, "redefinition of symbol '" + name
                    + "' (previously declared as " + prev.kind.label + " at "
                    + prev.declaredAt.line + ":" + prev.declaredAt.col + ")"));
            return false;
        }
        symbols.put(name, new Symbol(name, type, isReadOnly, kind, at));
        return true;
    }

    public Symbol lookup(String name) {
        Symbol s = symbols.get(name);
        if (s != null) return s;
        return parent != null ? parent.lookup(name) : null;
    }

    public Symbol lookupLocal(String name) {
        return symbols.get(name);
    }

    public Collection<Symbol> symbols() {
        return symbols.values();
    }
}
