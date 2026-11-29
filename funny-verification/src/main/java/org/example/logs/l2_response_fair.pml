/* HW5. Модель «запрос — ответ» из практики 9 (часть Б).
 *
 *   s0 {idle} -> s1
 *   s1 {req}  -> s1, s2
 *   s2 {ack}  -> s0
 *   s3 {error}-> s3          (недостижимо из s0)
 *
 * Начальное состояние s0. Справедливость не вводится.
 * Компиляция с -DFIXED удаляет переход s1 -> s1 (исправленная модель).
 *
 * prev — вспомогательная («историческая») переменная: состояние перед последним шагом.
 * Нужна, чтобы выразить «ответ только после запроса» формулой LTL без операторов прошлого.
 */
mtype = { s0, s1, s2, s3 };

mtype state = s0;
mtype prev  = s0;

#define idle   (state == s0)
#define req    (state == s1)
#define ack    (state == s2)
#define error  (state == s3)
#define prev_req (prev == s1)

active proctype Model() {
    do
    :: atomic { state == s0 -> prev = state; state = s1 }
#ifndef FIXED
    :: atomic { state == s1 -> prev = state; state = s1 }
#endif
    :: atomic { state == s1 -> prev = state; state = s2 }
    :: atomic { state == s2 -> prev = state; state = s0 }
    :: atomic { state == s3 -> prev = state; state = s3 }
    od
}

/* ---------- безопасность ---------- */
/* S1: ошибка недостижима: AG !error */
/* S2: ответ приходит только после запроса */
/* S3: после ответа система возвращается в idle */
/* S4: после idle всегда идёт запрос */

/* ---------- живость ---------- */
/* L1: каждый запрос когда-нибудь получает ответ (response) */
/* L2: то же при допущении справедливости: ack происходит бесконечно часто */

/* ---------- «свидетельства» для экзистенциальных свойств ---------- */
/* W1: EF ack  — нарушение [] !ack есть путь к ack (свидетельство) */
/* W2: EF error — ожидается, что [] !error выполняется, т.е. пути к error нет */
ltl l2_response_fair   { ([] <> ack) -> [] (req -> <> ack) }
