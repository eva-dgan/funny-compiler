package org.example;

import java.util.List;

public abstract class Type {
    public static final Type INT = new BasicType("int");
    public static final Type INT_ARRAY = new BasicType("int[]");
    public static final Type BOOL = new BasicType("bool");
    public static final Type UNKNOWN = new BasicType("<unknown>");
    public static final Type ERROR = new BasicType("<error>");

    public abstract String name();

    public boolean isInt() {
        return this == INT;
    }
    public boolean isArray() {
        return this == INT_ARRAY;
    }

    public static boolean isError(Type t) {
        return t == null || t == ERROR || t == UNKNOWN;
    }

    public static boolean compatible(Type a, Type b) {
        return isError(a) || isError(b) || a.equals(b);
    }

    public static Type tuple(List<Type> types) {
        StringBuilder sb = new StringBuilder("(");
        for (int i = 0; i < types.size(); i++) {
            if (i > 0) sb.append(", ");
            sb.append(types.get(i).name());
        }
        return new BasicType(sb.append(")").toString());
    }

    @Override
    public boolean equals(Object obj) {
        if (this == obj) return true;
        if (!(obj instanceof Type)) return false;
        return name().equals(((Type) obj).name());
    }

    @Override
    public int hashCode() {
        return name().hashCode();
    }

    @Override
    public String toString() {
        return name();
    }

    private static final class BasicType extends Type {
        private final String n;
        BasicType(String n) {
            this.n = n;
        }
        @Override public String name() {
            return n;
        }
    }

    public static final class FuncType extends Type {
        public final java.util.List<Type> paramTypes;
        public final java.util.List<Type> returnTypes;

        public FuncType(java.util.List<Type> paramTypes, java.util.List<Type> returnTypes) {
            this.paramTypes = paramTypes;
            this.returnTypes = returnTypes;
        }

        @Override
        public String name() {
            StringBuilder sb = new StringBuilder("(");
            for (int i = 0; i < paramTypes.size(); i++) {
                sb.append(paramTypes.get(i).name());
                if (i < paramTypes.size() - 1) sb.append(", ");
            }
            sb.append(") -> (");
            for (int i = 0; i < returnTypes.size(); i++) {
                sb.append(returnTypes.get(i).name());
                if (i < returnTypes.size() - 1) sb.append(", ");
            }
            sb.append(")");
            return sb.toString();
        }
    }
}
