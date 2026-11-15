package org.example.funny.lexer;

import java.io.IOException;

%%

%class FunnyLexer
%public
%unicode
%line
%column
%type TokenType

%{
    public int getLine() {
        return yyline + 1;
    }
    public int getColumn() {
        return yycolumn + 1;
    }
%}

LineTerminator = \r|\n|\r\n
Whitespace     = {LineTerminator} | [ \t\f]
Identifier     = [a-zA-Z][a-zA-Z0-9]*
Number         = [0-9]+
Comment        = "//" [^\r\n]* {LineTerminator}?

%%

{Whitespace}   { /* Пропускаем пробельные символы */ }
{Comment}      { /* Пропускаем комментарии */ }

// Ключевые слова
"function"     { return TokenType.FUNCTION; }
"requires"     { return TokenType.REQUIRES; }
"returns"      { return TokenType.RETURNS; }
"ensures"      { return TokenType.ENSURES; }
"uses"         { return TokenType.USES; }
"int"          { return TokenType.INT; }
"if"           { return TokenType.IF; }
"else"         { return TokenType.ELSE; }
"while"        { return TokenType.WHILE; }
"invariant"    { return TokenType.INVARIANT; }
"assert"       { return TokenType.ASSERT; }
"assume"       { return TokenType.ASSUME; }
"true"         { return TokenType.TRUE; }
"false"        { return TokenType.FALSE; }
"not"          { return TokenType.NOT; }
"and"          { return TokenType.AND; }
"or"           { return TokenType.OR; }
"forall"       { return TokenType.FORALL; }
"exists"       { return TokenType.EXISTS; }

"=>"           { return TokenType.FAT_ARROW; }
"->"           { return TokenType.THIN_ARROW; }
"=="           { return TokenType.EQ; }
"!="           { return TokenType.NEQ; }
">="           { return TokenType.GE; }
"<="           { return TokenType.LE; }

"("            { return TokenType.LPAREN; }
")"            { return TokenType.RPAREN; }
"{"            { return TokenType.LBRACE; }
"}"            { return TokenType.RBRACE; }
"["            { return TokenType.LBRACKET; }
"]"            { return TokenType.RBRACKET; }
","            { return TokenType.COMMA; }
":"            { return TokenType.COLON; }
";"            { return TokenType.SEMICOLON; }
"="            { return TokenType.ASSIGN; }
"+"            { return TokenType.PLUS; }
"-"            { return TokenType.MINUS; }
"*"            { return TokenType.MUL; }
"/"            { return TokenType.DIV; }
">"            { return TokenType.GT; }
"<"            { return TokenType.LT; }
"|"            { return TokenType.PIPE; }

{Identifier}   { return TokenType.IDENTIFIER; }
{Number}       { return TokenType.NUMBER; }

[^]            { throw new RuntimeException("Недопустимый символ \"" + yytext() + "\" в строке " + (yyline + 1) + ", колонке " + (yycolumn + 1)); }