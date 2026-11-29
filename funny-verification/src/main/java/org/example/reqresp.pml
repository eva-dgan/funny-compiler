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


ltl s1_no_error        { [] !error }
ltl s2_ack_after_req   { [] (ack -> prev_req) }
ltl s3_ack_then_idle   { [] (ack -> X idle) }
ltl s4_idle_then_req   { [] (idle -> X req) }

ltl l1_response        { [] (req -> <> ack) }
ltl l2_response_fair   { ([] <> ack) -> [] (req -> <> ack) }

ltl w1_ef_ack          { [] !ack }
ltl w2_ef_error        { [] !error }
