---------------------------- MODULE PetersonMC ----------------------------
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

Sncs(i) ==
    /\ pc[i] = "ncs"
    /\ pc'   = [pc EXCEPT ![i] = "a"]
    /\ UNCHANGED <<flag, victim>>

Sa(i) ==
    /\ pc[i] = "a"
    /\ flag'  = [flag EXCEPT ![i] = TRUE]
    /\ pc'    = [pc   EXCEPT ![i] = "b"]
    /\ UNCHANGED victim

Sb(i) ==
    /\ pc[i] = "b"
    /\ victim' = i
    /\ pc'     = [pc EXCEPT ![i] = "c"]
    /\ UNCHANGED flag

Sc(i) ==
    /\ pc[i] = "c"
    /\ ~flag[Other(i)] \/ victim # i
    /\ pc' = [pc EXCEPT ![i] = "cs"]
    /\ UNCHANGED <<flag, victim>>

Scs(i) ==
    /\ pc[i] = "cs"
    /\ pc'   = [pc   EXCEPT ![i] = "d"]
    /\ flag' = [flag EXCEPT ![i] = FALSE]
    /\ UNCHANGED victim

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

\* MUTEX
Mutex == ~(pc[0] = "cs" /\ pc[1] = "cs")

\* Liveness
Liveness == \A i \in Procs : (pc[i] = "c") ~> (pc[i] = "cs")

=============================================================================
