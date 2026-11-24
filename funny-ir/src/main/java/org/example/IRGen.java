package org.example;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.example.SemanticAnalyzer;
import org.example.Type;
import org.example.funny.lexer.Lexer;
import org.example.funny.lexer.Token;
import org.example.funny.parser.Diagnostic;
import org.example.funny.parser.Node;
import org.example.funny.parser.Parser;
import org.example.Analysis.*;
import org.example.IR.*;
import org.example.IRGen.*;
import org.example.Interpreters.*;
import org.example.Optimizer.*;

public final class IRGen {
    private final Map<Node, Type> types;
    private final boolean asserts;
    private final Map<String, Node> funcNodes = new HashMap<String, Node>();

    private IRFunction fn;
    private Block cur;
    private Map<String, Reg> regs;
    private int tempCount, labelCount;

    private IRGen(Map<Node, Type> types, boolean asserts) {
        this.types = types;
        this.asserts = asserts;
    }

    public static IRProgram generate(Node program, Map<Node, Type> types, boolean asserts) {
        return new IRGen(types, asserts).run(program);
    }

    private IRProgram run(Node program) {
        for (Node k : program.kids) {
            if (k.kind.equals("Function") && !funcNodes.containsKey(k.value)) funcNodes.put(k.value, k);
        }
        IRProgram p = new IRProgram();
        for (Node k : program.kids) {
            if (k.kind.equals("Function")) p.functions.put(k.value, genFunction(k));
        }
        return p;
    }

    private static IrType irType(Type t) {
        return t == Type.INT_ARRAY ? IrType.ARRAY : IrType.INT;
    }

    private static Node kid(Node n, String kind) {
        for (Node k : n.kids) if (k.kind.equals(kind)) return k;
        return null;
    }

    private IRFunction genFunction(Node f) {
        fn = new IRFunction(f.value);
        regs = new LinkedHashMap<String, Reg>();
        tempCount = 0;
        labelCount = 0;
        cur = null;

        for (Node p : kid(f, "Params").kids) declare(p, Reg.Kind.PARAM, fn.params);
        for (Node r : kid(f, "Returns").kids) declare(r, Reg.Kind.RETURN, fn.returns);
        Node uses = kid(f, "Uses");
        if (uses != null) for (Node u : uses.kids) declare(u, Reg.Kind.LOCAL, fn.locals);

        startBlock(newLabel());
        genStmt(kid(f, "Body").kids.get(0));
        if (!cur.isTerminated()) {
            List<Operand> rets = new ArrayList<Operand>();
            rets.addAll(fn.returns);
            emit(Instr.ret(rets), null);
        }
        Cfg.rebuildEdges(fn);
        return fn;
    }

    private void declare(Node vd, Reg.Kind kind, List<Reg> into) {
        Type t = types.get(vd);
        Reg r = new Reg(vd.value, irType(t), kind);
        regs.put(vd.value, r);
        into.add(r);
    }

    private String newLabel() {
        return "L" + labelCount++;
    }

    private Reg newTemp(IrType t) {
        return new Reg("%t" + tempCount++, t, Reg.Kind.TEMP);
    }

    private void startBlock(String label) {
        Block b = new Block(label);
        if (cur != null && !cur.isTerminated()) cur.instrs.add(Instr.jmp(label));
        fn.blocks.add(b);
        cur = b;
    }

    private void emit(Instr in, Node at) {
        if (cur.isTerminated()) startBlock(newLabel());
        cur.instrs.add(at != null ? in.at(at.line, at.col) : in);
    }

    private void genStmt(Node s) {
        switch (s.kind) {
            case "Block":
                for (Node k : s.kids) genStmt(k);
                break;
            case "Assign": {
                Reg x = regs.get(s.kids.get(0).value);
                genExpr(s.kids.get(1), x);
                break;
            }
            case "ArrayAssign": {
                Node target = s.kids.get(0);
                Reg arr = regs.get(target.kids.get(0).value);
                Operand idx = genExpr(target.kids.get(1), null);
                Operand val = genExpr(s.kids.get(1), null);
                emit(Instr.astore(arr, idx, val), s);
                break;
            }
            case "TupleAssign": {
                List<Reg> dsts = new ArrayList<Reg>();
                for (Node t : s.kids.get(0).kids) dsts.add(regs.get(t.value));
                genCall(s.kids.get(1), dsts);
                break;
            }
            case "If": genIf(s); break;
            case "While": genWhile(s); break;
            case "Assert": {
                Node pred = s.kids.get(0);
                if (asserts && executable(pred)) {
                    String ok = newLabel(), bad = newLabel();
                    genCond(pred, ok, bad);
                    startBlock(bad);
                    emit(Instr.trap("assertion failed at " + s.line + ":" + s.col), s);
                    startBlock(ok);
                }
                break;
            }
            case "Assume":
                break;
            default:
                throw new IllegalStateException("unexpected statement " + s.kind);
        }
    }

    private void genIf(Node s) {
        boolean hasElse = s.kids.size() > 2;
        String lt = newLabel();
        String le = hasElse ? newLabel() : null;
        String lend = newLabel();
        genCond(s.kids.get(0), lt, hasElse ? le : lend);
        startBlock(lt);
        genStmt(s.kids.get(1).kids.get(0));
        if (hasElse) {
            if (!cur.isTerminated()) emit(Instr.jmp(lend), null);
            startBlock(le);
            genStmt(s.kids.get(2).kids.get(0));
        }
        startBlock(lend);
    }

    private void genWhile(Node s) {
        String lc = newLabel(), lb = newLabel(), lx = newLabel();
        startBlock(lc);
        genCond(s.kids.get(0), lb, lx);
        startBlock(lb);
        Node body = s.kids.get(s.kids.size() - 1);
        genStmt(body.kids.get(0));
        if (!cur.isTerminated()) emit(Instr.jmp(lc), null);
        startBlock(lx);
    }

    private static boolean executable(Node c) {
        switch (c.kind) {
            case "Bool":
            case "Compare":
                return true;
            case "Not":
                return executable(c.kids.get(0));
            case "And":
            case "Or":
            case "Implies":
                return executable(c.kids.get(0)) && executable(c.kids.get(1));
            default:
                return false;
        }
    }

    private void genCond(Node c, String t, String f) {
        switch (c.kind) {
            case "Bool":
                emit(Instr.jmp(c.value.equals("true") ? t : f), c);
                break;
            case "Compare": {
                Operand l = genExpr(c.kids.get(0), null);
                Operand r = genExpr(c.kids.get(1), null);
                emit(Instr.br(Instr.Rel.of(c.value), l, r, t, f), c);
                break;
            }
            case "And": {
                String mid = newLabel();
                genCond(c.kids.get(0), mid, f);
                startBlock(mid);
                genCond(c.kids.get(1), t, f);
                break;
            }
            case "Or": {
                String mid = newLabel();
                genCond(c.kids.get(0), t, mid);
                startBlock(mid);
                genCond(c.kids.get(1), t, f);
                break;
            }
            case "Not":
                genCond(c.kids.get(0), f, t);
                break;
            case "Implies": {
                String mid = newLabel();
                genCond(c.kids.get(0), mid, t);
                startBlock(mid);
                genCond(c.kids.get(1), t, f);
                break;
            }
            default:
                throw new IllegalStateException("condition is not executable: " + c.kind);
        }
    }

    private Operand genExpr(Node e, Reg dst) {
        switch (e.kind) {
            case "Num": {
                Const c = new Const(new BigInteger(e.value).intValue());
                if (dst == null) return c;
                emit(Instr.mov(dst, c), e);
                return dst;
            }
            case "Var": {
                Reg r = regs.get(e.value);
                if (dst == null) return r;
                emit(r.type == IrType.ARRAY ? Instr.acopy(dst, r) : Instr.mov(dst, r), e);
                return dst;
            }
            case "Binary": {
                Operand l = genExpr(e.kids.get(0), null);
                Operand r = genExpr(e.kids.get(1), null);
                Reg d = dst != null ? dst : newTemp(IrType.INT);
                emit(Instr.bin(opOf(e.value), d, l, r), e);
                return d;
            }
            case "Unary": {
                Operand a = genExpr(e.kids.get(0), null);
                Reg d = dst != null ? dst : newTemp(IrType.INT);
                emit(Instr.neg(d, a), e);
                return d;
            }
            case "Index": {
                Reg arr = (Reg) genExpr(e.kids.get(0), null);
                Operand idx = genExpr(e.kids.get(1), null);
                Reg d = dst != null ? dst : newTemp(IrType.INT);
                emit(Instr.aload(d, arr, idx), e);
                return d;
            }
            case "Call": {
                if (e.value.equals("length")) {
                    Reg arr = (Reg) genExpr(e.kids.get(0), null);
                    Reg d = dst != null ? dst : newTemp(IrType.INT);
                    emit(Instr.alen(d, arr), e);
                    return d;
                }
                Type.FuncType ft = (Type.FuncType) types.get(funcNodes.get(e.value));
                Reg d = dst != null ? dst : newTemp(irType(ft.returnTypes.get(0)));
                List<Reg> ds = new ArrayList<Reg>();
                ds.add(d);
                genCall(e, ds);
                return d;
            }
            default:
                throw new IllegalStateException("unexpected expression " + e.kind);
        }
    }

    private void genCall(Node call, List<Reg> dsts) {
        List<Operand> args = new ArrayList<Operand>();
        for (Node a : call.kids) args.add(genExpr(a, null));
        emit(Instr.call(dsts, call.value, args), call);
    }

    private static Instr.Op opOf(String s) {
        switch (s) {
            case "+": return Instr.Op.ADD;
            case "-": return Instr.Op.SUB;
            case "*": return Instr.Op.MUL;
            default:  return Instr.Op.DIV;
        }
    }

    public static final class Pipeline {
        public final Node ast;
        public final Map<Node, Type> types;
        public final IRProgram ir;

        private Pipeline(Node ast, Map<Node, Type> types, IRProgram ir) {
            this.ast = ast;
            this.types = types;
            this.ir = ir;
        }

        public static final class FrontendError extends Exception {
            public final List<Diagnostic> diagnostics;
            public FrontendError(String stage, List<Diagnostic> d) {
                super(stage + " errors: " + d);
                diagnostics = d;
            }
        }

        public static Pipeline build(String src, boolean asserts) throws FrontendError {
            List<Token> tokens = Lexer.lex(src);
            Parser parser = new Parser(tokens);
            Node ast = parser.parseProgram();
            if (!parser.diagnostics().isEmpty()) throw new FrontendError("parser", parser.diagnostics());
            SemanticAnalyzer sa = new SemanticAnalyzer();
            sa.analyze(ast);
            if (!sa.diagnostics().isEmpty()) throw new FrontendError("semantic", sa.diagnostics());
            return new Pipeline(ast, sa.getNodeTypes(), IRGen.generate(ast, sa.getNodeTypes(), asserts));
        }
    }
}
