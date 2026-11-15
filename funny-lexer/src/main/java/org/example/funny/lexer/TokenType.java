package org.example.funny.lexer;

public enum TokenType {
    // Ключевые слова
    FUNCTION, REQUIRES, RETURNS, ENSURES, USES,
    INT, IF, ELSE, WHILE, INVARIANT, ASSERT, ASSUME,
    TRUE, FALSE, NOT, AND, OR, FORALL, EXISTS,

    // Идентификаторы и литералы
    IDENTIFIER, NUMBER,

    // Знаки операций и разделители
    LPAREN, RPAREN,         // ( )
    LBRACE, RBRACE,         // { }
    LBRACKET, RBRACKET,     // [ ]
    COMMA, COLON, SEMICOLON,// , : ;
    ASSIGN,                 // =
    FAT_ARROW,              // =>
    THIN_ARROW,             // ->
    PLUS, MINUS, MUL, DIV,  // + - * /
    EQ, NEQ,                // == !=
    GE, LE, GT, LT,         // >= <= > <
    PIPE,                   // |

    EOF,                    // Конец файла
    ERROR                   // Недопустимый символ
    
}