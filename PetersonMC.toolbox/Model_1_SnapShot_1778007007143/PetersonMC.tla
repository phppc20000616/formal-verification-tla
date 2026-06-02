---------------------------- MODULE PetersonMC ----------------------------
(***************************************************************************)
(*  Peterson's 2-process mutual exclusion algorithm — TLC model-check ver. *)
(*  PC labels are all strings to avoid TLC type-comparison errors.         *)
(*                                                                         *)
(*  Algorithm (process i, other = 1-i):                                    *)
(*    ncs : non-critical section (want to enter)                           *)
(*    a   : flag[i] := TRUE                                                *)
(*    b   : victim := i                                                    *)
(*    c   : await ~flag[other] \/ victim # i  (busy-wait)                 *)
(*    cs  : critical section                                               *)
(*    d   : flag[i] := FALSE, go back to ncs                              *)
(***************************************************************************)
EXTENDS Naturals

Procs == {0, 1}

VARIABLES pc, flag, victim

vars == <<pc, flag, victim>>

Other(i) == IF i = 0 THEN 1 ELSE 0

TypeOK ==
    /\ pc     \in [Procs -> {"ncs", "a", "b", "c", "cs", "d"}]
    /\ flag   \in [Procs -> BOOLEAN]
    /\ victim \in Procs

Init ==
    /\ pc     = [i \in Procs |-> "ncs"]
    /\ flag   = [i \in Procs |-> FALSE]
    /\ victim \in Procs

\* ncs -> a : decide to enter (non-deterministic entry into trying region)
Sncs(i) ==
    /\ pc[i] = "ncs"
    /\ pc'   = [pc EXCEPT ![i] = "a"]
    /\ UNCHANGED <<flag, victim>>

\* a -> b : declare intent — set flag[i] := TRUE
Sa(i) ==
    /\ pc[i] = "a"
    /\ flag'  = [flag EXCEPT ![i] = TRUE]
    /\ pc'    = [pc   EXCEPT ![i] = "b"]
    /\ UNCHANGED victim

\* b -> c : volunteer as victim — victim := i
Sb(i) ==
    /\ pc[i] = "b"
    /\ victim' = i
    /\ pc'     = [pc EXCEPT ![i] = "c"]
    /\ UNCHANGED flag

\* c -> cs : enter CS when either other is not interested OR I am not the victim
Sc(i) ==
    /\ pc[i] = "c"
    /\ ~flag[Other(i)] \/ victim # i
    /\ pc' = [pc EXCEPT ![i] = "cs"]
    /\ UNCHANGED <<flag, victim>>

\* cs -> d : leave CS, clear my flag
Scs(i) ==
    /\ pc[i] = "cs"
    /\ pc'   = [pc   EXCEPT ![i] = "d"]
    /\ flag' = [flag EXCEPT ![i] = FALSE]
    /\ UNCHANGED victim

\* d -> ncs : go back to non-critical section
Sd(i) ==
    /\ pc[i] = "d"
    /\ pc' = [pc EXCEPT ![i] = "ncs"]
    /\ UNCHANGED <<flag, victim>>

Step(i) == Sncs(i) \/ Sa(i) \/ Sb(i) \/ Sc(i) \/ Scs(i) \/ Sd(i)

Next == \E i \in Procs : Step(i)

Fairness == \A i \in Procs : WF_vars(Step(i))

Spec == Init /\ [][Next]_vars /\ Fairness

(***************************************************************************)
(*                              Properties                                 *)
(***************************************************************************)

\* MUTEX: at most one process is in the critical section at any time
Mutex == ~(pc[0] = "cs" /\ pc[1] = "cs")

\* Liveness: any process waiting to enter CS eventually does
Liveness == \A i \in Procs : (pc[i] = "c") ~> (pc[i] = "cs")

=============================================================================
