package org.example.funny.parser;

import java.util.ArrayList;
import java.util.List;

import org.example.funny.lexer.Token;
import org.example.funny.lexer.TokenType;

import static org.example.funny.lexer.TokenType.*;

public final class Parser {

    // внутреннее исключения
    private static final class ParseError extends RuntimeException {
        final Token at;
        ParseError(Token at, String msg) { super(msg, null, false, false); this.at = at; }
    }

    private final List<Token> toks;                 // копия списка токенов (чтобы гарантированно добавить EOF)
    private int p = 0;                             // курсор
    private final List<Diagnostic> diagnostics = new ArrayList<>();

    public Parser(List<Token> tokens) {
        this.toks = new ArrayList<>(tokens);
        // гарантия EOF в конце
        if (toks.isEmpty() || toks.get(toks.size() - 1).type != EOF) {
            Token last = toks.isEmpty() ? new Token(EOF, "", 1, 1) : toks.get(toks.size() - 1);
            toks.add(new Token(EOF, "", last.line, last.col + Math.max(1, last.text.length())));
        }
    }

    public List<Diagnostic> diagnostics() { return diagnostics; }

    // возвращает текущий токен
    private Token cur() {
        return toks.get(p);
    }
    // заглядывание вперёд на k позиций
    private TokenType la(int k) {
        return toks.get(Math.min(p + k, toks.size() - 1)).type;
    }

    // совпадает ли тип текущего токена с t
    private boolean at(TokenType t) {
        return cur().type == t;
    }

    // съежает текущий токен
    private Token next() {
        Token t = cur();
        if (t.type != EOF) p++;
        return t;
    }

    // если текущий токен t, съесть его и вернуть true
    private boolean accept(TokenType t) {
        if (at(t)) {
            p++;
            return true;
        }
        return false;
    }

    // обязательно съедает, иначе ошибка
    private Token expect(TokenType t, String what) {
        if (at(t)) return toks.get(p++);
        throw new ParseError(cur(), "expected " + what + " but found " + cur().describe());
    }

    // создает исключение
    private ParseError err(Token at, String msg) {
        return new ParseError(at, msg);
    }

    // диагностика ошибки
    private void report(ParseError e) {
        diagnostics.add(new Diagnostic(e.at.line, e.at.col, e.getMessage()));
    }

    // Создаёт узел AST Node с заданным типом, значением и позицией из токена.
    private static Node n(String kind, String value, Token at) {
        return new Node(kind, value, at);
    }

    // точка входа
    public Node parseProgram() {
        // создание корня
        Node prog = n("Program", null, cur());
        if (at(EOF)) {
            diagnostics.add(new Diagnostic(cur().line, cur().col,
                    "empty input: expected at least one function or formula"));
            return prog;
        }
        while (!at(EOF)) {
            int start = p;            // запоминаем позицию
            try {
                prog.add(parseTopLevel());   // пытаемся рахзобрать одно определение
            } catch (ParseError e) {
                report(e);
                prog.add(n("Error", e.getMessage(), e.at)); // заглушка
                syncTop(start);
            }
        }
        return prog;
    }

    // восстановление посл ошибки, пропускаем токены до безопасного места
    private void syncTop(int start) {
        if (p == start && !at(EOF)) p++;
        while (!at(EOF)) {
            if (p > 0 && (at(FUNCTION) || (at(IDENTIFIER) && la(1) == LPAREN))) {
                TokenType prev = toks.get(p - 1).type;
                if (prev == SEMICOLON || prev == RBRACE) return;
            }
            p++;
        }
    }

    //разбирает функцию или формулу
    private Node parseTopLevel() {
        accept(FUNCTION);
        Token name = expect(IDENTIFIER, "function or formula name");
        expect(LPAREN, "'('");
        Node params = n("Params", null, cur());
        if (!at(RPAREN)) {
            do { params.add(parseVarDef(true)); } while (accept(COMMA));
        }
        expect(RPAREN, "')'");

        if (at(FAT_ARROW)) {
            next();
            Node f = n("Formula", name.text, name);
            f.add(params).add(parsePredicate());
            return f;
        }
        return parseFunctionRest(name, params);
    }

    // разбирает тело функции
    private Node parseFunctionRest(Token name, Node params) {
        Node f = n("Function", name.text, name);
        f.add(params);
        if (at(REQUIRES)) {
            Token t = next();
            f.add(n("Requires", null, t).add(parsePredicate()));
        }
        Token rt = expect(RETURNS, "'returns'");
        Node rets = n("Returns", null, rt);
        do { rets.add(parseVarDef(true)); } while (accept(COMMA));
        f.add(rets);
        if (at(ENSURES)) {
            Token t = next();
            f.add(n("Ensures", null, t).add(parsePredicate()));
        }
        if (at(USES)) {
            Token t = next();
            Node uses = n("Uses", null, t);
            do { uses.add(parseVarDef(false)); } while (accept(COMMA));
            f.add(uses);
        }
        f.add(n("Body", null, cur()).add(parseStatement()));
        return f;
    }

    // разбирает объявление перменной
    private Node parseVarDef(boolean typeRequired) {
        Token id = expect(IDENTIFIER, "identifier");
        Node v = n("VarDef", id.text, id);
        if (typeRequired || at(COLON)) {
            expect(COLON, "':'");
            v.add(parseType());
        }
        return v;
    }

    // разбирает тип переменной
    private Node parseType() {
        Token t = expect(INT, "type 'int' or 'int[]'");
        if (accept(LBRACKET)) {
            expect(RBRACKET, "']' (array type is 'int[]')");
            return n("Type", "int[]", t);
        }
        return n("Type", "int", t);
    }

    // разбор операторов
    private Node parseStatement() {
        Token t = cur();
        switch (t.type) {
            case LBRACE: return parseBlock();
            case IF: {
                next();
                expect(LPAREN, "'(' after 'if'");
                Node c = parseCondition();
                expect(RPAREN, "')' after condition");
                Node node = n("If", null, t);
                node.add(c).add(n("Then", null, cur()).add(parseStatement()));
                if (at(ELSE)) {
                    Token e = next();
                    node.add(n("Else", null, e).add(parseStatement()));
                }
                return node;
            }
            case WHILE: {
                next();
                expect(LPAREN, "'(' after 'while'");
                Node c = parseCondition();
                expect(RPAREN, "')' after condition");
                Node node = n("While", null, t);
                node.add(c);
                if (at(INVARIANT)) {
                    Token i = next();
                    node.add(n("Invariant", null, i).add(parsePredicate()));
                }
                node.add(n("Body", null, cur()).add(parseStatement()));
                return node;
            }
            case ASSERT: {
                next();
                Node node = n("Assert", null, t).add(parsePredicate());
                expect(SEMICOLON, "';' after assert");
                return node;
            }
            case ASSUME: {
                next();
                Node node = n("Assume", null, t).add(parsePredicate());
                expect(SEMICOLON, "';' after assume");
                return node;
            }
            case IDENTIFIER: return parseAssignment();
            default:
                throw err(t, "expected statement but found " + t.describe());
        }
    }

    // разбор блока оператора
    private Node parseBlock() {
        Token lb = expect(LBRACE, "'{'");
        Node b = n("Block", null, lb);
        while (!at(RBRACE) && !at(EOF)) {
            int start = p;
            try {
                b.add(parseStatement());
            } catch (ParseError e) {
                report(e);
                b.add(n("Error", e.getMessage(), e.at));
                syncStmt(start);
            }
        }
        if (!accept(RBRACE)) {
            throw err(cur(), "expected '}' to close block opened at " + lb.line + ":" + lb.col
                    + " but found " + cur().describe());
        }
        return b;
    }

    //восстановление после ошибки внутри блока
    private void syncStmt(int start) {
        if (p == start && !at(EOF)) p++;
        while (!at(EOF)) {
            TokenType t = cur().type;
            if (t == SEMICOLON) { p++; return; }
            if (t == RBRACE || t == IF || t == WHILE || t == ASSERT || t == ASSUME) return;
            if (t == IDENTIFIER && la(1) == ASSIGN && p > start) return;
            p++;
        }
    }

    // разбирает все вилы присваивания
    private Node parseAssignment() {
        Token id = next();
        Node var = n("Var", id.text, id);

        if (at(COMMA)) {
            Node targets = n("Targets", null, id).add(var);
            while (accept(COMMA)) {
                Token v = expect(IDENTIFIER, "variable name");
                targets.add(n("Var", v.text, v));
            }
            Token eq = expect(ASSIGN, "'='");
            Token rhsTok = cur();
            Node rhs = parseExpr();
            if (!rhs.kind.equals("Call"))
                throw err(rhsTok, "tuple assignment requires a function call on the right-hand side");
            expect(SEMICOLON, "';' after assignment");
            return n("TupleAssign", null, eq).add(targets).add(rhs);
        }

        if (at(LBRACKET)) {
            Node target = var;
            while (at(LBRACKET)) {
                Token lb = next();
                Node idx = parseExpr();
                expect(RBRACKET, "']'");
                target = n("Index", null, lb).add(target).add(idx);
            }
            Token eq = expect(ASSIGN, "'=' in array element assignment");
            Node rhs = parseExpr();
            expect(SEMICOLON, "';' after assignment");
            return n("ArrayAssign", null, eq).add(target).add(rhs);
        }

        Token eq = expect(ASSIGN, "'=' (or '[' / ',') after variable name");
        Node rhs = parseExpr();
        expect(SEMICOLON, "';' after assignment");
        return n("Assign", null, eq).add(var).add(rhs);
    }

    // разюирает + -
    private Node parseExpr() {
        Node l = parseTerm();
        while (at(PLUS) || at(MINUS)) {
            Token op = next();
            l = n("Binary", op.text, op).add(l).add(parseTerm());
        }
        return l;
    }

    // разбирает * /
    private Node parseTerm() {
        Node l = parseUnary();
        while (at(MUL) || at(DIV)) {
            Token op = next();
            l = n("Binary", op.text, op).add(l).add(parseUnary());
        }
        return l;
    }

    // разбирает унарный -
    private Node parseUnary() {
        if (at(MINUS)) {
            Token op = next();
            return n("Unary", "-", op).add(parseUnary());
        }
        return parsePrimary();
    }

    // разбирает атомы
    private Node parsePrimary() {
        Token t = cur();
        switch (t.type) {
            case NUMBER:
                next();
                return n("Num", t.text, t);
            case IDENTIFIER: {
                next();
                if (at(LPAREN)) {
                    next();
                    Node call = n("Call", t.text, t);
                    if (!at(RPAREN)) {
                        do { call.add(parseExpr()); } while (accept(COMMA));
                    }
                    expect(RPAREN, "')' after call arguments");
                    return call;
                }
                Node e = n("Var", t.text, t);
                while (at(LBRACKET)) {
                    Token lb = next();
                    Node idx = parseExpr();
                    expect(RBRACKET, "']'");
                    e = n("Index", null, lb).add(e).add(idx);
                }
                return e;
            }
            case LPAREN: {
                next();
                Node e = parseExpr();
                expect(RPAREN, "')'");
                return e;
            }
            default:
                throw err(t, "expected expression but found " + t.describe());
        }
    }

    // для if while
    private Node parseCondition() {
        return parseImplies(false);
    }
    // для предикатов
    private Node parsePredicate() {
        return parseImplies(true);
    }

    // разбор импликации
    private Node parseImplies(boolean pred) {
        Node l = parseOr(pred);
        if (at(THIN_ARROW)) {
            Token op = next();
            return n("Implies", null, op).add(l).add(parseImplies(pred));
        }
        return l;
    }

    // логическое или
    private Node parseOr(boolean pred) {
        Node l = parseAnd(pred);
        while (at(OR)) {
            Token op = next();
            l = n("Or", null, op).add(l).add(parseAnd(pred));
        }
        return l;
    }

    // логическое и
    private Node parseAnd(boolean pred) {
        Node l = parseNot(pred);
        while (at(AND)) {
            Token op = next();
            l = n("And", null, op).add(l).add(parseNot(pred));
        }
        return l;
    }

    // отрицание
    private Node parseNot(boolean pred) {
        if (at(NOT)) {
            Token op = next();
            return n("Not", null, op).add(parseNot(pred));
        }
        return parseBoolAtom(pred);
    }

    // атом логического выражения
    private Node parseBoolAtom(boolean pred) {
        Token t = cur();
        switch (t.type) {
            case TRUE:  next(); return n("Bool", "true", t);
            case FALSE: next(); return n("Bool", "false", t);
            case FORALL:
            case EXISTS: {
                if (!pred) throw err(t, "quantifiers are allowed only in predicates, not in conditions");
                next();
                expect(LPAREN, "'(' after quantifier");
                Node v = parseVarDef(true);
                expect(PIPE, "'|' after quantified variable");
                Node body = parseImplies(true);
                expect(RPAREN, "')' to close quantifier");
                return n(t.type == FORALL ? "Forall" : "Exists", null, t).add(v).add(body);
            }
            case LPAREN:
                if (operatorAfterGroup(p)) return parseComparison();
                next();
                Node inner = parseImplies(pred);
                expect(RPAREN, "')'");
                return inner;
            case IDENTIFIER:
                if (pred && la(1) == LPAREN && !operatorAfterGroup(p + 1)) return parseFormulaRef();
                return parseComparison();
            case NUMBER:
            case MINUS:
                return parseComparison();
            default:
                throw err(t, "expected " + (pred ? "predicate" : "condition") + " but found " + t.describe());
        }
    }

    // формула в предикате
    private Node parseFormulaRef() {
        Token id = next();
        expect(LPAREN, "'('");
        Node ref = n("FormulaRef", id.text, id);
        if (!at(RPAREN)) {
            do { ref.add(parseExpr()); } while (accept(COMMA));
        }
        expect(RPAREN, "')' after formula arguments");
        return ref;
    }

    // сравнение
    private Node parseComparison() {
        Node l = parseExpr();
        Token op = cur();
        if (!isRelOp(op.type)) {
            throw err(op, "expected comparison operator (==, !=, <, <=, >, >=) but found " + op.describe());
        }
        next();
        Node r = parseExpr();
        return n("Compare", op.text, op).add(l).add(r);
    }

    // является ли сравнением
    private static boolean isRelOp(TokenType t) {
        return t == EQ || t == NEQ || t == GE || t == LE || t == GT || t == LT;
    }

    // нахождение парных скобок для различения группы и вырадения


    private boolean operatorAfterGroup(int lparen) {
        int depth = 0, i = lparen;
        for (; i < toks.size(); i++) {
            TokenType t = toks.get(i).type;
            if (t == LPAREN) depth++;
            else if (t == RPAREN && --depth == 0) break;
            else if (t == EOF) return false;
        }
        if (i + 1 >= toks.size()) return false;
        TokenType nx = toks.get(i + 1).type;
        return isRelOp(nx) || nx == PLUS || nx == MINUS || nx == MUL || nx == DIV;
    }
}
