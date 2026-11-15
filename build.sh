#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"
what=${1:-all}
JAVAC="javac"; command -v javac >/dev/null || JAVAC="java -m jdk.compiler/com.sun.tools.javac.Main"

lexer() {
  if [ "$1" = "--regen" ]; then
    java -jar jflex-1_6_1.jar -d funny-lexer/src/main/java/org/example/funny/lexer funny-lexer/src/main/jflex/funny.flex
  fi
  mkdir -p funny-lexer/target/classes
  $JAVAC -encoding UTF-8 -d funny-lexer/target/classes funny-lexer/src/main/java/org/example/funny/lexer/*.java
}
parser() {
  mkdir -p funny-parser/target/classes
  $JAVAC -encoding UTF-8 -cp funny-lexer/target/classes -d funny-parser/target/classes \
    funny-parser/src/main/java/org/example/funny/parser/*.java
}
case "$what" in
  lexer)  lexer "$2" ;;
  parser) lexer; parser ;;
  all)    lexer "$2"; parser ;;
esac
echo "OK"
