package org.example.funny.lexer;

import java.io.StringReader;

public class LexerMain {

    private static void runTest(String testName, String input) {
        System.out.println("Tест: " + testName);
        System.out.println("Входная строка: " + repr(input));

        FunnyLexer lexer = new FunnyLexer(new StringReader(input));
        try {
            TokenType token;
            while ((token = lexer.yylex()) != null) {
                System.out.println("  Токен: " + token + " \t(текст: \"" + lexer.yytext() + "\")");
            }
        } catch (Exception e) {
            System.out.println("  [ОШИБКА/ЛОВУШКА]: " + e.getMessage());
        }
        System.out.println();
    }

    private static String repr(String s) {
        return s.replace("\n", "\\n")
                .replace("\r", "\\r")
                .replace("\t", "\\t");
    }

    public static void main(String[] args) {
        System.out.println("Запуск тестов\n");
        runTest("Пустая строка", "");
        runTest("Пробелы и табуляции", "   \t \r\n   ");
        runTest("Числа (0, 00, 01)", "0 00 01");
        runTest("Идентификаторы и подчеркивания", "myVar _variable var_name");
        runTest("Ключевые слова", "function returns while if else assert assume invariant length forall exists");
        runTest("Скобки и разделители", "()[]{},;");
        runTest("Арифметические операторы и знаки сравнения", "+ - * / == != <= >= < > = => ->");
        runTest("Комментарии", "x = 5; // Это комментарий до конца строки\ny = 10;");
        runTest("Недопустимый символ (кириллица)", "x = 10; привет");
    }
}