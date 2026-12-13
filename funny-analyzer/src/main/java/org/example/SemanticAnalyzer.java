package org.example;

import org.example.funny.lexer.Token;
import org.example.funny.lexer.TokenType;
import org.example.funny.parser.Diagnostic;
import org.example.funny.parser.Node;

import java.util.*;

public final class SemanticAnalyzer {
    private final List<Diagnostic> diagnostics = new ArrayList<>();
    private final Map<String, Type.FuncType> functions = new HashMap<>();
    private final Map<String, List<Type>> formulas = new HashMap<>();
    private final Map<String, Node> declaredAt = new HashMap<>();
    private final Map<Node, Type.FuncType> signatures = new IdentityHashMap<>();
    private final Map<Node, Type> nodeTypes = new IdentityHashMap<>();
    private final Set<Node> inferredNodes = Collections.newSetFromMap(new IdentityHashMap<Node, Boolean>());
    private final StringBuilder symbolReport = new StringBuilder();

    private Map<String, SymbolTable.Symbol> functionVars = new HashMap<>();
    private int predicateDepth = 0;

    public List<Diagnostic> diagnostics() {
        return diagnostics;
    }
    public Map<Node, Type> getNodeTypes() {
        return nodeTypes;
    }
    public Set<Node> getInferredNodes() {
        return inferredNodes;
    }
    public String symbolTableReport() {
        return symbolReport.toString();
    }

    private void error(Node n, String msg) {
        diagnostics.add(new Diagnostic(n.line, n.col, msg));
    }

    private static Node kid(Node n, String kind) {
        for (Node k : n.kids) if (k.kind.equals(kind)) return k;
        return null;
    }

    public void analyze(Node program) {
        functions.put("length", new Type.FuncType(Collections.singletonList(Type.INT_ARRAY), Collections.singletonList(Type.INT)));
        declaredAt.put("length", null);

        for (Node kid : program.kids) {
            if (kid.kind.equals("Function")) {
                registerFunction(kid);
            } else if (kid.kind.equals("Formula")) {
                registerFormula(kid);
            }
        }

        for (Node kid : program.kids) {
            if (kid.kind.equals("Function")) {
                analyzeFunction(kid);
            } else if (kid.kind.equals("Formula")) {
                analyzeFormula(kid);
            }
        }

        Collections.sort(diagnostics, new Comparator<Diagnostic>() {
            @Override public int compare(Diagnostic a, Diagnostic b) {
                return a.line != b.line ? Integer.compare(a.line, b.line) : Integer.compare(a.col, b.col);
            }
        });
    }

    private boolean nameIsFree(Node n) {
        String name = n.value;
        if (functions.containsKey(name) || formulas.containsKey(name)) {
            Node prev = declaredAt.get(name);
            String where = prev == null ? " (built-in)" : " (previously defined at " + prev.line + ":" + prev.col + ")";
            error(n, "redefinition of function or formula '" + name + "'" + where);
            return false;
        }
        declaredAt.put(name, n);
        return true;
    }

    private List<Type> typesOf(Node listNode) {
        List<Type> types = new ArrayList<>();
        if (listNode != null) {
            for (Node p : listNode.kids) {
                types.add(parseTypeNode(p.kids.isEmpty() ? null : p.kids.get(0)));
            }
        }
        return types;
    }

    private void registerFunction(Node f) {
        Type.FuncType ft = new Type.FuncType(typesOf(kid(f, "Params")), typesOf(kid(f, "Returns")));
        signatures.put(f, ft);
        nodeTypes.put(f, ft);
        if (nameIsFree(f)) {
            functions.put(f.value, ft);
        }
    }

    private void registerFormula(Node form) {
        List<Type> paramTypes = typesOf(kid(form, "Params"));
        nodeTypes.put(form, new Type.FuncType(paramTypes, Collections.singletonList(Type.BOOL)));
        if (nameIsFree(form)) {
            formulas.put(form.value, paramTypes);
        }
    }

    private Type parseTypeNode(Node typeNode) {
        if (typeNode == null) return Type.UNKNOWN;
        String val = typeNode.value;
        if ("int".equals(val)) return Type.INT;
        if ("int[]".equals(val)) return Type.INT_ARRAY;
        return Type.UNKNOWN;
    }

    private SymbolTable.Symbol declareVar(Node vd, SymbolTable scope, SymbolTable.Kind kind, Type type, boolean readOnly) {
        Token at = new Token(TokenType.IDENTIFIER, vd.value, vd.line, vd.col);
        if (!scope.define(vd.value, type, readOnly, kind, at, diagnostics)) return null;
        SymbolTable.Symbol s = scope.lookupLocal(vd.value);
        s.isInitialized = kind == SymbolTable.Kind.PARAM || kind == SymbolTable.Kind.QUANT
                || Type.INT_ARRAY.equals(type);
        functionVars.put(vd.value, s);
        if (type != null) nodeTypes.put(vd, type);
        return s;
    }

    private void analyzeFunction(Node f) {
        Type.FuncType ft = signatures.get(f);
        SymbolTable paramScope = new SymbolTable(null);
        SymbolTable retScope = new SymbolTable(paramScope);
        SymbolTable bodyScope = new SymbolTable(retScope);
        functionVars = new HashMap<>();

        Node paramsNode = kid(f, "Params");
        for (int i = 0; i < paramsNode.kids.size(); i++) {
            declareVar(paramsNode.kids.get(i), paramScope, SymbolTable.Kind.PARAM, ft.paramTypes.get(i), true);
        }

        Node returnsNode = kid(f, "Returns");
        if (returnsNode != null) {
            for (int i = 0; i < returnsNode.kids.size(); i++) {
                declareVar(returnsNode.kids.get(i), retScope, SymbolTable.Kind.RETURN, ft.returnTypes.get(i), false);
            }
        }

        List<Node> localNodes = new ArrayList<>();
        List<SymbolTable.Symbol> localSyms = new ArrayList<>();
        Node usesNode = kid(f, "Uses");
        if (usesNode != null) {
            for (Node u : usesNode.kids) {
                Type t = u.kids.isEmpty() ? null : parseTypeNode(u.kids.get(0));
                SymbolTable.Symbol s = declareVar(u, bodyScope, SymbolTable.Kind.LOCAL, t, false);
                if (s != null) {
                    localNodes.add(u);
                    localSyms.add(s);
                }
            }
        }

        Node req = kid(f, "Requires");
        if (req != null) analyzePredicate(req.kids.get(0), paramScope);

        Node ens = kid(f, "Ensures");
        if (ens != null) analyzePredicate(ens.kids.get(0), retScope);

        Node body = kid(f, "Body");
        if (body != null) analyzeStatement(body.kids.get(0), bodyScope, ft.returnTypes);

        for (int i = 0; i < localSyms.size(); i++) {
            SymbolTable.Symbol s = localSyms.get(i);
            Node n = localNodes.get(i);
            if (s.type == null) {
                error(n, "cannot infer type of local variable '" + s.name
                        + "': it is never assigned; add a type annotation (" + s.name + ": int) or assign it a value");
                s.type = Type.ERROR;
            }
            nodeTypes.put(n, s.type);
            if (s.inferred) inferredNodes.add(n);
        }

        reportFunction(f, ft, paramScope, retScope, bodyScope);
    }

    private void analyzeFormula(Node form) {
        SymbolTable scope = new SymbolTable(null);
        functionVars = new HashMap<>();
        Node paramsNode = kid(form, "Params");
        List<Type> pts = typesOf(paramsNode);
        for (int i = 0; i < paramsNode.kids.size(); i++) {
            declareVar(paramsNode.kids.get(i), scope, SymbolTable.Kind.PARAM, pts.get(i), true);
        }
        analyzePredicate(form.kids.get(1), scope);

        symbolReport.append("Formula ").append(form.value).append(nodeTypes.get(form)).append('\n');
        appendSymbols(scope);
    }

    private void reportFunction(Node f, Type.FuncType ft, SymbolTable... scopes) {
        symbolReport.append("Function ").append(f.value).append(ft).append('\n');
        for (SymbolTable s : scopes) appendSymbols(s);
    }

    private void appendSymbols(SymbolTable scope) {
        for (SymbolTable.Symbol s : scope.symbols()) {
            symbolReport.append(String.format("  %-8s %-16s %-6s declared at %d:%d%s%n",
                    s.name, s.kind.label, s.type, s.declaredAt.line, s.declaredAt.col,
                    s.inferred ? "  (type inferred from " + s.origin + ")" : ""));
        }
    }

    private SymbolTable.Symbol lookupVar(Node n, SymbolTable scope) {
        SymbolTable.Symbol s = scope.lookup(n.value);
        if (s != null) return s;
        if (functionVars.containsKey(n.value)) {
            error(n, "variable '" + n.value + "' is not visible here: requires may use only parameters, "
                    + "ensures may use parameters and return values");
        } else {
            error(n, "undeclared variable '" + n.value + "'");
        }
        return null;
    }

    private void assignTo(SymbolTable.Symbol sym, Type rt, Node varNode, Node stmt) {
        if (sym.isReadOnly) {
            error(varNode, "cannot assign to read-only " + sym.kind.label + " '" + sym.name + "'");
            return;
        }
        if (sym.type == null) {
            if (Type.isError(rt)) {
                sym.type = Type.ERROR;
            } else {
                sym.type = rt;
                sym.inferred = true;
                sym.origin = "first assignment at " + stmt.line + ":" + stmt.col;
            }
        } else if (!Type.compatible(sym.type, rt)) {
            error(stmt, "type mismatch in assignment to '" + sym.name + "': expected " + sym.type + ", got " + rt
                    + (sym.inferred ? " (type of '" + sym.name + "' was inferred from " + sym.origin + ")" : ""));
        }
        sym.isInitialized = true;
        nodeTypes.put(varNode, sym.type);
    }

    private void analyzeStatement(Node stmt, SymbolTable scope, List<Type> funcReturns) {
        if (stmt == null) return;
        switch (stmt.kind) {
            case "Block": {
                SymbolTable innerScope = new SymbolTable(scope);
                for (Node s : stmt.kids) {
                    analyzeStatement(s, innerScope, funcReturns);
                }
                break;
            }
            case "Assign": {
                Node varNode = stmt.kids.get(0);
                Node rhsNode = stmt.kids.get(1);

                Type rhsType = analyzeExpr(rhsNode, scope);
                SymbolTable.Symbol sym = lookupVar(varNode, scope);
                if (sym != null) {
                    assignTo(sym, rhsType, varNode, stmt);
                } else {
                    nodeTypes.put(varNode, Type.ERROR);
                }
                break;
            }
            case "ArrayAssign": {
                Node target = stmt.kids.get(0);
                Node rhs = stmt.kids.get(1);
                Node base = target.kids.get(0);
                Node idx = target.kids.get(1);

                Type idxType = analyzeExpr(idx, scope);
                if (!Type.compatible(idxType, Type.INT)) {
                    error(target, "array index must be int, got " + idxType);
                }
                Type rhsType = analyzeExpr(rhs, scope);
                if (!Type.compatible(rhsType, Type.INT)) {
                    error(stmt, "type mismatch in array element assignment: expected int, got " + rhsType);
                }
                nodeTypes.put(target, Type.INT);

                if (base.kind.equals("Index")) {
                    error(target, "nested array element assignment is not supported: Funny has only int and int[] (no int[][])");
                    nodeTypes.put(base, Type.ERROR);
                    break;
                }
                SymbolTable.Symbol sym = lookupVar(base, scope);
                if (sym == null) {
                    nodeTypes.put(base, Type.ERROR);
                    break;
                }
                if (sym.isReadOnly) {
                    error(base, "cannot assign to element of read-only " + sym.kind.label + " '" + sym.name
                            + "' (copy it into a local array first)");
                } else if (sym.type == null) {
                    sym.type = Type.INT_ARRAY;
                    sym.inferred = true;
                    sym.origin = "array element assignment at " + stmt.line + ":" + stmt.col;
                    sym.isInitialized = true;
                } else if (!Type.isError(sym.type) && sym.type != Type.INT_ARRAY) {
                    error(target, "indexing requires int[] array, got " + sym.type);
                } else {
                    sym.isInitialized = true;
                }
                nodeTypes.put(base, sym.type == null ? Type.ERROR : sym.type);
                break;
            }
            case "TupleAssign": {
                Node targets = stmt.kids.get(0);
                Node call = stmt.kids.get(1);
                Type.FuncType ft = resolveCall(call, scope);

                List<Node> ts = targets.kids;
                if (ft != null) {
                    nodeTypes.put(call, Type.tuple(ft.returnTypes));
                    if (ft.returnTypes.size() != ts.size()) {
                        error(stmt, "function '" + call.value + "' returns " + ft.returnTypes.size()
                                + " values but " + ts.size() + " variables are assigned");
                    }
                } else {
                    nodeTypes.put(call, Type.ERROR);
                }
                Set<String> seen = new HashSet<>();
                for (int i = 0; i < ts.size(); i++) {
                    Node t = ts.get(i);
                    if (!seen.add(t.value)) {
                        error(t, "variable '" + t.value + "' appears twice in the same tuple assignment");
                    }
                    SymbolTable.Symbol sym = lookupVar(t, scope);
                    if (sym == null) {
                        nodeTypes.put(t, Type.ERROR);
                        continue;
                    }
                    Type rt = (ft != null && i < ft.returnTypes.size()) ? ft.returnTypes.get(i) : Type.ERROR;
                    assignTo(sym, rt, t, stmt);
                }
                break;
            }
            case "If": {
                analyzeBool(stmt.kids.get(0), scope);
                analyzeStatement(stmt.kids.get(1).kids.get(0), scope, funcReturns);
                if (stmt.kids.size() > 2) {
                    analyzeStatement(stmt.kids.get(2).kids.get(0), scope, funcReturns);
                }
                break;
            }
            case "While": {
                analyzeBool(stmt.kids.get(0), scope);
                for (int i = 1; i < stmt.kids.size(); i++) {
                    Node part = stmt.kids.get(i);
                    if (part.kind.equals("Invariant")) {
                        analyzePredicate(part.kids.get(0), scope);
                    } else {
                        analyzeStatement(part.kids.get(0), scope, funcReturns);
                    }
                }
                break;
            }
            case "Assert":
            case "Assume": {
                analyzePredicate(stmt.kids.get(0), scope);
                break;
            }
            default:
                break;
        }
    }

    private Type analyzeExpr(Node expr, SymbolTable scope) {
        if (expr == null) return Type.ERROR;
        Type t;
        switch (expr.kind) {
            case "Num":
                t = Type.INT;
                break;
            case "Var": {
                SymbolTable.Symbol sym = lookupVar(expr, scope);
                if (sym == null) {
                    t = Type.ERROR;
                } else if (sym.type == null) {
                    if (predicateDepth == 0) {
                        error(expr, "use of potentially uninitialized variable '" + expr.value + "'");
                    } else {
                        error(expr, "cannot infer type of '" + expr.value + "' here: no assignment before this use gives it a type");
                    }
                    t = Type.ERROR;
                } else {
                    if (!sym.isInitialized && predicateDepth == 0) {
                        error(expr, "use of potentially uninitialized variable '" + expr.value + "'");
                    }
                    t = sym.type;
                }
                break;
            }
            case "Binary": {
                Type l = analyzeExpr(expr.kids.get(0), scope);
                Type r = analyzeExpr(expr.kids.get(1), scope);
                boolean bad = (!Type.isError(l) && l != Type.INT) || (!Type.isError(r) && r != Type.INT);
                if (bad) {
                    error(expr, "binary operator '" + expr.value + "' requires int operands, got " + l + " and " + r);
                }
                t = Type.INT;
                break;
            }
            case "Unary": {
                Type sub = analyzeExpr(expr.kids.get(0), scope);
                if (!Type.isError(sub) && sub != Type.INT) {
                    error(expr, "unary '-' requires int operand, got " + sub);
                }
                t = Type.INT;
                break;
            }

            case "Index": {
                Type arr = analyzeExpr(expr.kids.get(0), scope);
                Type idx = analyzeExpr(expr.kids.get(1), scope);
                if (!Type.isError(arr) && arr != Type.INT_ARRAY) {
                    error(expr, "indexing requires int[] array, got " + arr);
                }
                if (!Type.isError(idx) && idx != Type.INT) {
                    error(expr, "array index must be int, got " + idx);
                }
                t = Type.INT;
                break;
            }
            case "Call": {
                Type.FuncType ft = resolveCall(expr, scope);
                if (ft == null) {
                    t = Type.ERROR;
                } else if (ft.returnTypes.size() != 1) {
                    error(expr, "function '" + expr.value + "' returns " + ft.returnTypes.size()
                            + " values and cannot be used in an expression; use a tuple assignment (a, b = " + expr.value + "(...);)");
                    t = Type.ERROR;
                } else {
                    t = ft.returnTypes.get(0);
                }
                break;
            }
            default:
                t = Type.UNKNOWN;
        }
        nodeTypes.put(expr, t);
        return t;
    }

    private Type.FuncType resolveCall(Node call, SymbolTable scope) {
        String fname = call.value;
        Type.FuncType ft = functions.get(fname);
        if (ft == null) {
            if (formulas.containsKey(fname)) {
                error(call, "'" + fname + "' is a formula, not a function; formulas can only be used in predicates");
            } else {
                error(call, "undeclared function '" + fname + "'");
            }
            for (Node arg : call.kids) analyzeExpr(arg, scope);
            return null;
        }
        if (call.kids.size() != ft.paramTypes.size()) {
            error(call, "function '" + fname + "' expects " + ft.paramTypes.size() + " arguments, got " + call.kids.size());
        }
        for (int i = 0; i < call.kids.size(); i++) {
            Type argT = analyzeExpr(call.kids.get(i), scope);
            if (i < ft.paramTypes.size() && !Type.compatible(argT, ft.paramTypes.get(i))) {
                error(call.kids.get(i), "argument " + (i + 1) + " type mismatch: expected " + ft.paramTypes.get(i) + ", got " + argT);
            }
        }
        return ft;
    }

    private void analyzePredicate(Node pred, SymbolTable scope) {
        predicateDepth++;
        analyzeBool(pred, scope);
        predicateDepth--;
    }

    private Type analyzeBool(Node n, SymbolTable scope) {
        if (n == null) return Type.ERROR;
        Type t = Type.BOOL;
        switch (n.kind) {
            case "Bool":
                break;
            case "Compare": {
                Type l = analyzeExpr(n.kids.get(0), scope);
                Type r = analyzeExpr(n.kids.get(1), scope);
                boolean bad = (!Type.isError(l) && l != Type.INT) || (!Type.isError(r) && r != Type.INT);
                if (bad) {
                    error(n, "comparison '" + n.value + "' requires int operands, got " + l + " and " + r);
                }
                break;
            }
            case "And":
            case "Or":
            case "Implies":
                analyzeBool(n.kids.get(0), scope);
                analyzeBool(n.kids.get(1), scope);
                break;
            case "Not":
                analyzeBool(n.kids.get(0), scope);
                break;
            case "Forall":
            case "Exists": {
                SymbolTable qScope = new SymbolTable(scope);
                Node varDef = n.kids.get(0);
                Type vt = parseTypeNode(varDef.kids.isEmpty() ? null : varDef.kids.get(0));
                Token at = new Token(TokenType.IDENTIFIER, varDef.value, varDef.line, varDef.col);
                if (qScope.define(varDef.value, vt, true, SymbolTable.Kind.QUANT, at, diagnostics)) {
                    qScope.lookupLocal(varDef.value).isInitialized = true;
                }
                nodeTypes.put(varDef, vt);
                analyzeBool(n.kids.get(1), qScope);
                break;
            }
            case "FormulaRef": {
                List<Type> params = formulas.get(n.value);
                if (params == null) {
                    if (functions.containsKey(n.value)) {
                        error(n, "'" + n.value + "' is a function, not a formula; compare its result instead (e.g. " + n.value + "(...) > 0)");
                    } else {
                        error(n, "undeclared formula '" + n.value + "'");
                    }
                    for (Node arg : n.kids) analyzeExpr(arg, scope);
                    break;
                }
                if (n.kids.size() != params.size()) {
                    error(n, "formula '" + n.value + "' expects " + params.size() + " arguments, got " + n.kids.size());
                }
                for (int i = 0; i < n.kids.size(); i++) {
                    Type argT = analyzeExpr(n.kids.get(i), scope);
                    if (i < params.size() && !Type.compatible(argT, params.get(i))) {
                        error(n.kids.get(i), "argument " + (i + 1) + " type mismatch: expected " + params.get(i) + ", got " + argT);
                    }
                }
                break;
            }
            default: {
                Type et = analyzeExpr(n, scope);
                if (!Type.isError(et)) {
                    error(n, "expected a condition, got an expression of type " + et);
                }
                t = Type.ERROR;
            }
        }
        nodeTypes.put(n, t);
        return t;
    }
}
