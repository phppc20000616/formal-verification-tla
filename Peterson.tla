------------------------------ MODULE Peterson ------------------------------
(***************************************************************************)
(*  Peterson's 2-process mutual exclusion algorithm.                       *)
(***************************************************************************)
EXTENDS Naturals, TLAPS

Procs     == {0, 1}
Locations == {1, 2, 3, 4, "cs"}
Other(i)  == IF i = 0 THEN 1 ELSE 0

VARIABLES pc, flag, victim
vars == <<pc, flag, victim>>

(***************************************************************************)
(*                            Specification                                *)
(***************************************************************************)

TypeOK ==
    /\ pc     \in [Procs -> Locations]
    /\ flag   \in [Procs -> BOOLEAN]
    /\ victim \in Procs

Init ==
    /\ pc     = [i \in Procs |-> 1]
    /\ flag   = [i \in Procs |-> FALSE]
    /\ victim \in Procs

\* line 1 -> 2 : declare intent (set my flag)
S1(i) ==
    /\ pc[i] = 1
    /\ pc'   = [pc   EXCEPT ![i] = 2]
    /\ flag' = [flag EXCEPT ![i] = TRUE]
    /\ UNCHANGED victim

\* line 2 -> 3 : volunteer as victim
S2(i) ==
    /\ pc[i] = 2
    /\ pc'     = [pc EXCEPT ![i] = 3]
    /\ victim' = i
    /\ UNCHANGED flag

\* line 3 -> cs : the other has not declared, enter
S3a(i) ==
    /\ pc[i] = 3
    /\ flag[Other(i)] = FALSE
    /\ pc' = [pc EXCEPT ![i] = "cs"]
    /\ UNCHANGED <<flag, victim>>

\* line 3 -> 4 : the other has declared, must check victim
S3b(i) ==
    /\ pc[i] = 3
    /\ flag[Other(i)] = TRUE
    /\ pc' = [pc EXCEPT ![i] = 4]
    /\ UNCHANGED <<flag, victim>>

\* line 4 -> 3 : I am still the victim, retry
S4a(i) ==
    /\ pc[i] = 4
    /\ victim = i
    /\ pc' = [pc EXCEPT ![i] = 3]
    /\ UNCHANGED <<flag, victim>>

\* line 4 -> cs : I am no longer the victim, enter
S4b(i) ==
    /\ pc[i] = 4
    /\ victim # i
    /\ pc' = [pc EXCEPT ![i] = "cs"]
    /\ UNCHANGED <<flag, victim>>

\* cs -> 1 : leave critical section (clear my flag)
SExit(i) ==
    /\ pc[i] = "cs"
    /\ pc'   = [pc   EXCEPT ![i] = 1]
    /\ flag' = [flag EXCEPT ![i] = FALSE]
    /\ UNCHANGED victim

Step(i) == S1(i) \/ S2(i) \/ S3a(i) \/ S3b(i) \/ S4a(i) \/ S4b(i) \/ SExit(i)

Next == \E i \in Procs : Step(i)

Fairness == \A i \in Procs : WF_vars(Step(i))

Spec == Init /\ [][Next]_vars /\ Fairness

(***************************************************************************)
(*                              Properties                                 *)
(***************************************************************************)

Mutex    == ~(pc[0] = "cs" /\ pc[1] = "cs")
Liveness == \A i \in Procs : (pc[i] = 2) ~> (pc[i] = "cs")

(***************************************************************************)
(*                       Strengthened Inductive Invariant                  *)
(*                                                                         *)
(*  Mutex alone is NOT inductive (e.g. <<cs,3>> with flag=<<F,T>> can move *)
(*  to <<cs,cs>>). We strengthen it with the two facts:                    *)
(*    I1 : flag[i] = FALSE  iff  pc[i] = 1                                  *)
(*    I2 : pc[i] = "cs"     ==>  pc[Other(i)] in {1,2}  \/  victim=Other(i) *)
(***************************************************************************)

I1 == \A i \in Procs : flag[i] = FALSE <=> pc[i] = 1

I2 == \A i \in Procs :
        pc[i] = "cs" => pc[Other(i)] \in {1,2} \/ victim = Other(i)

Inv == TypeOK /\ I1 /\ I2

(***************************************************************************)
(*                      TLAPS proof of safety: Spec => []Mutex             *)
(***************************************************************************)

LEMMA OtherInProcs == \A i \in Procs : Other(i) \in Procs /\ Other(i) # i
  BY DEF Procs, Other

LEMMA InvImpliesMutex == Inv => Mutex
  <1> SUFFICES ASSUME Inv, ~Mutex PROVE FALSE
    OBVIOUS
  <1>1. pc[0] = "cs" /\ pc[1] = "cs"
    BY DEF Mutex
  <1>2. pc[Other(0)] \in {1,2} \/ victim = Other(0)
    BY <1>1 DEF Inv, I2, Procs
  <1>3. pc[Other(1)] \in {1,2} \/ victim = Other(1)
    BY <1>1 DEF Inv, I2, Procs
  <1>4. Other(0) = 1 /\ Other(1) = 0
    BY DEF Other
  <1>5. victim = 1
    BY <1>1, <1>2, <1>4
  <1>6. victim = 0
    BY <1>1, <1>3, <1>4
  <1>7. QED BY <1>5, <1>6

LEMMA InitImpliesInv == Init => Inv
  <1> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <1>1. TypeOK
    BY DEF Init, TypeOK, Procs, Locations
  <1>2. I1
    BY DEF Init, I1, Procs
  <1>3. I2
    BY DEF Init, I2, Procs, Locations
  <1>4. QED BY <1>1, <1>2, <1>3 DEF Inv

LEMMA InvIsInductive == Inv /\ [Next]_vars => Inv'
  <1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <1> USE DEF Inv, TypeOK, I1, I2, Procs, Locations, Other, vars

  <1>0. CASE UNCHANGED vars
    BY <1>0

  <1>N. CASE Next
    <2>1. PICK i \in Procs : Step(i)
      BY <1>N DEF Next

    <2>2. CASE S1(i)        \* line 1 -> 2
      <3>1. pc' = [pc EXCEPT ![i] = 2] /\ flag' = [flag EXCEPT ![i] = TRUE]
            /\ victim' = victim /\ pc[i] = 1
        BY <2>2 DEF S1
      <3>2. TypeOK'
        BY <3>1
      <3>3. I1'
        BY <3>1
      <3>4. I2'
        \* For i: pc'[i] = 2 # cs, premise false.
        \* For j = Other(i): if pc'[j] = "cs" then pc[j] = "cs" (unchanged),
        \*   so by I2 we had pc[i] in {1,2} (yes, =1) or victim=i.
        \*   pc'[i] = 2 in {1,2}, so I2' holds.
        BY <3>1
      <3>5. QED BY <3>2, <3>3, <3>4

    <2>3. CASE S2(i)        \* line 2 -> 3
      <3>1. pc' = [pc EXCEPT ![i] = 3] /\ victim' = i /\ flag' = flag /\ pc[i] = 2
        BY <2>3 DEF S2
      <3>2. flag[i] = TRUE     \* needed for I1', because pc'[i] = 3
        BY <3>1
      <3>3. TypeOK'
        BY <3>1
      <3>4. I1'
        BY <3>1, <3>2
      <3>5. I2'
        \* For j: if pc'[j] = "cs" then j # i (pc'[i] = 3) so pc[j] = "cs".
        \* By I2 had pc[Other(j)] in {1,2} \/ victim=Other(j).
        \* If j = Other(i), Other(j) = i; pc[i]=2 in {1,2} held;
        \*   after action pc'[i]=3 not in {1,2}, but victim' = i = Other(j), OK.
        \* If j # Other(i) and j # i : impossible since Procs has only 0,1.
        BY <3>1
      <3>6. QED BY <3>3, <3>4, <3>5

    <2>4. CASE S3a(i)       \* line 3 -> cs (other not interested)
      <3>1. pc' = [pc EXCEPT ![i] = "cs"] /\ flag' = flag /\ victim' = victim
            /\ pc[i] = 3 /\ flag[Other(i)] = FALSE
        BY <2>4 DEF S3a
      <3>2. pc[Other(i)] = 1
        BY <3>1                      \* by I1
      <3>3. TypeOK'
        BY <3>1
      <3>4. I1'
        BY <3>1
      <3>5. I2'
        \* For j = i: pc'[i] = "cs", need pc'[Other(i)] in {1,2} \/ victim'=Other(i).
        \*   pc'[Other(i)] = pc[Other(i)] = 1 in {1,2}.
        \* For j = Other(i): if pc'[j] = "cs" then pc[j] = "cs", but pc[Other(i)]=1.
        \*   Contradiction, so vacuous.
        BY <3>1, <3>2
      <3>6. QED BY <3>3, <3>4, <3>5

    <2>5. CASE S3b(i)       \* line 3 -> 4
      <3>1. pc' = [pc EXCEPT ![i] = 4] /\ flag' = flag /\ victim' = victim /\ pc[i] = 3
        BY <2>5 DEF S3b
      <3>2. flag[i] = TRUE
        BY <3>1
      <3>3. TypeOK'
        BY <3>1
      <3>4. I1'
        BY <3>1, <3>2
      <3>5. I2'
        \* For j: if pc'[j] = "cs" then j # i (pc'[i]=4); pc[j] = "cs".
        \* By I2 had pc[Other(j)] in {1,2} \/ victim = Other(j).
        \* If j = Other(i): Other(j) = i, pc[i]=3 not in {1,2}, so victim = Other(j) = i.
        \*   victim'=victim=i still holds.
        BY <3>1
      <3>6. QED BY <3>3, <3>4, <3>5

    <2>6. CASE S4a(i)       \* line 4 -> 3 (I am the victim)
      <3>1. pc' = [pc EXCEPT ![i] = 3] /\ flag' = flag /\ victim' = victim
            /\ pc[i] = 4 /\ victim = i
        BY <2>6 DEF S4a
      <3>2. flag[i] = TRUE
        BY <3>1
      <3>3. TypeOK'
        BY <3>1
      <3>4. I1'
        BY <3>1, <3>2
      <3>5. I2'
        \* Same flavor as S3b: only Other(i) can be at "cs"; if so victim=i (=Other(Other(i))) holds.
        BY <3>1
      <3>6. QED BY <3>3, <3>4, <3>5

    <2>7. CASE S4b(i)       \* line 4 -> cs (I am NOT the victim)
      <3>1. pc' = [pc EXCEPT ![i] = "cs"] /\ flag' = flag /\ victim' = victim
            /\ pc[i] = 4 /\ victim # i
        BY <2>7 DEF S4b
      <3>2. victim = Other(i)
        BY <3>1                      \* victim in {0,1} and victim # i
      <3>3. flag[i] = TRUE
        BY <3>1
      \* (key) pc[Other(i)] # "cs" : otherwise by I2 (j=Other(i)) we would need
      \*   pc[i] in {1,2} \/ victim = i; pc[i]=4 and victim=Other(i)#i. Contradiction.
      <3>4. pc[Other(i)] # "cs"
        BY <3>1, <3>2
      <3>5. TypeOK'
        BY <3>1
      <3>6. I1'
        BY <3>1, <3>3
      <3>7. I2'
        \* For j=i: pc'[i]="cs", victim'=Other(i), second disjunct holds.
        \* For j=Other(i): pc'[j]=pc[j]#"cs" by <3>4, premise false.
        BY <3>1, <3>2, <3>4
      <3>8. QED BY <3>5, <3>6, <3>7

    <2>8. CASE SExit(i)     \* cs -> 1
      <3>1. pc' = [pc EXCEPT ![i] = 1] /\ flag' = [flag EXCEPT ![i] = FALSE]
            /\ victim' = victim /\ pc[i] = "cs"
        BY <2>8 DEF SExit
      \* By Inv => Mutex (already proved), pc[Other(i)] # "cs".
      <3>2. pc[Other(i)] # "cs"
        BY <3>1, InvImpliesMutex DEF Mutex
      <3>3. TypeOK'
        BY <3>1
      <3>4. I1'
        BY <3>1
      <3>5. I2'
        \* For j=i: pc'[i]=1#"cs", premise false.
        \* For j=Other(i): pc'[j]=pc[j]#"cs" by <3>2, premise false.
        BY <3>1, <3>2
      <3>6. QED BY <3>3, <3>4, <3>5

    <2>9. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF Step

  <1>Q. QED BY <1>0, <1>N

THEOREM SafetyProof == Spec => []Mutex
  <1>1. Init => Inv
    BY InitImpliesInv
  <1>2. Inv /\ [Next]_vars => Inv'
    BY InvIsInductive
  <1>3. Inv => Mutex
    BY InvImpliesMutex
  <1>4. QED
    BY <1>1, <1>2, <1>3, PTL DEF Spec


=============================================================================
