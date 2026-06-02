---------------------------- MODULE HW3 ----------------------------
EXTENDS Naturals, Sequences, TLC

(***************************************************************************)
(* Part (a): AF                                                            *)
(*   If r has a "count" field  -> increment it by 1                       *)
(*   Otherwise                 -> add "count" field with value 0          *)
(***************************************************************************)

AF(r) == IF "count" \in DOMAIN r
         THEN [r EXCEPT !["count"] = r["count"] + 1]
         ELSE r @@ ("count" :> 0)

(***************************************************************************)
(* Part (b): Reverse                                                       *)
(*   Map position i to element at position Len(s)-i+1.                    *)
(*   Works on the empty sequence: 1..0 = {}, giving <<>>.                 *)
(***************************************************************************)

Reverse(s) == [i \in 1..Len(s) |-> s[Len(s) - i + 1]]

(***************************************************************************)
(* Part (c): Sum                                                            *)
(*   Recursive function whose domain is Seq(Nat).                         *)
(*   Sum[<<>>] = 0.                                                        *)
(***************************************************************************)

Sum[s \in Seq(Nat)] == IF s = <<>> THEN 0 ELSE Head(s) + Sum[Tail(s)]

(***************************************************************************)
(* TLC Tests — evaluated as ASSUME statements at startup.                  *)
(* TLC reports an error if any ASSUME evaluates to FALSE.                  *)
(***************************************************************************)

\* --- AF tests ---
ASSUME AF([a |-> 1])["count"] = 0               \* no count -> adds 0
ASSUME AF([a |-> 1, count |-> 3])["count"] = 4  \* has count -> increments
ASSUME AF([a |-> 1])["a"] = 1                    \* other fields unchanged
ASSUME AF([x |-> "hello", count |-> 0])["count"] = 1

\* --- Reverse tests ---
ASSUME Reverse(<<>>) = <<>>                      \* empty sequence
ASSUME Reverse(<<1, 2, 3>>) = <<3, 2, 1>>
ASSUME Reverse(<<42>>) = <<42>>                  \* singleton
ASSUME Reverse(<<1, 2>>) = <<2, 1>>

\* --- Sum tests ---
ASSUME Sum[<<>>] = 0                             \* empty sequence
ASSUME Sum[<<5>>] = 5
ASSUME Sum[<<1, 2, 3>>] = 6
ASSUME Sum[<<0, 0, 0>>] = 0

(***************************************************************************)
(* Trivial spec — required so TLC has a state machine to run.             *)
(* The real work is in the ASSUME tests above.                             *)
(***************************************************************************)

vars == <<>>
Init == TRUE
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

=============================================================================
