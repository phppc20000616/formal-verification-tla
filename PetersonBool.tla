---------------------------- MODULE PetersonBool ----------------------------
(*
  Peterson's 2-process mutual-exclusion algorithm specified as a
  Boolean-variable system.

  ── Encoding (15 Boolean variables) ─────────────────────────────
  Flags / victim:
    f0, f1 : flag[0], flag[1]
    v      : TRUE  iff  victim = 1   (FALSE iff victim = 0)

  Program counters (one-hot per process):
    p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d  -- process 0
    p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d  -- process 1

  Location semantics:
    ncs : non-critical section (not trying)
    a   : about to set flag[i] := TRUE
    b   : about to set victim := i
    c   : waiting: spin while flag[1-i] /\ victim = i
    cs  : critical section
    d   : about to set flag[i] := FALSE, then return to ncs

  ── Boolean-variable system interface ────────────────────────────
  This module defines:
    BoolStates  = { all valid 15-bit Boolean states }  (see below)
    BoolI       = initial states
    BoolT       = transition relation
    BoolP       = Mutex (safety property)
  These can be plugged into FSIS.tla / IC3.tla as
    States <- BoolStates,  I <- BoolI,  T <- BoolT,  P <- BoolP.
*)
EXTENDS Integers, FiniteSets

VARIABLES f0, f1, v,
          p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
          p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d

bvars == <<f0, f1, v,
           p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
           p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d>>

\* ── Type invariant ───────────────────────────────────────────────

TypeOK ==
  /\ f0 \in BOOLEAN /\ f1 \in BOOLEAN /\ v \in BOOLEAN
  /\ p0_ncs \in BOOLEAN /\ p0_a  \in BOOLEAN /\ p0_b \in BOOLEAN
  /\ p0_c   \in BOOLEAN /\ p0_cs \in BOOLEAN /\ p0_d \in BOOLEAN
  /\ p1_ncs \in BOOLEAN /\ p1_a  \in BOOLEAN /\ p1_b \in BOOLEAN
  /\ p1_c   \in BOOLEAN /\ p1_cs \in BOOLEAN /\ p1_d \in BOOLEAN

\* One-hot: exactly one PC bit is TRUE for each process.
\* (Maintained inductively by every action.)
PCOk ==
  /\ (IF p0_ncs THEN 1 ELSE 0) + (IF p0_a THEN 1 ELSE 0)
     + (IF p0_b THEN 1 ELSE 0) + (IF p0_c THEN 1 ELSE 0)
     + (IF p0_cs THEN 1 ELSE 0) + (IF p0_d THEN 1 ELSE 0) = 1
  /\ (IF p1_ncs THEN 1 ELSE 0) + (IF p1_a THEN 1 ELSE 0)
     + (IF p1_b THEN 1 ELSE 0) + (IF p1_c THEN 1 ELSE 0)
     + (IF p1_cs THEN 1 ELSE 0) + (IF p1_d THEN 1 ELSE 0) = 1

\* ── Safety property ──────────────────────────────────────────────

\* Mutex: no two processes in CS simultaneously
Mutex == ~(p0_cs /\ p1_cs)

\* ── Initialisation ───────────────────────────────────────────────
(*
  Both processes start at ncs with flags false; victim can be either.
*)
BoolInit ==
  /\ f0 = FALSE /\ f1 = FALSE
  /\ v \in BOOLEAN
  /\ p0_ncs = TRUE  /\ p0_a = FALSE /\ p0_b = FALSE
  /\ p0_c   = FALSE /\ p0_cs = FALSE /\ p0_d = FALSE
  /\ p1_ncs = TRUE  /\ p1_a = FALSE /\ p1_b = FALSE
  /\ p1_c   = FALSE /\ p1_cs = FALSE /\ p1_d = FALSE

\* ── Process 0 actions ────────────────────────────────────────────
(*  S0ncs : ncs → a  (decide to try entering CS)  *)
S0ncs ==
  /\ p0_ncs = TRUE
  /\ p0_ncs' = FALSE /\ p0_a' = TRUE
  /\ UNCHANGED <<f0, f1, v, p0_b, p0_c, p0_cs, p0_d,
                 p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d>>

(*  S0a : a → b  (set flag[0] := TRUE)  *)
S0a ==
  /\ p0_a = TRUE
  /\ f0' = TRUE
  /\ p0_a' = FALSE /\ p0_b' = TRUE
  /\ UNCHANGED <<f1, v, p0_ncs, p0_c, p0_cs, p0_d,
                 p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d>>

(*  S0b : b → c  (set victim := 0, i.e. v := FALSE)  *)
S0b ==
  /\ p0_b = TRUE
  /\ v' = FALSE
  /\ p0_b' = FALSE /\ p0_c' = TRUE
  /\ UNCHANGED <<f0, f1, p0_ncs, p0_a, p0_cs, p0_d,
                 p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d>>

(*  S0c : c → cs  (spin guard: ~flag[1] \/ victim ≠ 0, i.e. ~f1 \/ v)  *)
S0c ==
  /\ p0_c = TRUE
  /\ ~f1 \/ v
  /\ p0_c' = FALSE /\ p0_cs' = TRUE
  /\ UNCHANGED <<f0, f1, v, p0_ncs, p0_a, p0_b, p0_d,
                 p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d>>

(*  S0cs : cs → d  (exit CS, set flag[0] := FALSE)  *)
S0cs ==
  /\ p0_cs = TRUE
  /\ f0' = FALSE
  /\ p0_cs' = FALSE /\ p0_d' = TRUE
  /\ UNCHANGED <<f1, v, p0_ncs, p0_a, p0_b, p0_c,
                 p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d>>

(*  S0d : d → ncs  *)
S0d ==
  /\ p0_d = TRUE
  /\ p0_d' = FALSE /\ p0_ncs' = TRUE
  /\ UNCHANGED <<f0, f1, v, p0_a, p0_b, p0_c, p0_cs,
                 p1_ncs, p1_a, p1_b, p1_c, p1_cs, p1_d>>

\* ── Process 1 actions ────────────────────────────────────────────
(*  S1ncs : ncs → a  *)
S1ncs ==
  /\ p1_ncs = TRUE
  /\ p1_ncs' = FALSE /\ p1_a' = TRUE
  /\ UNCHANGED <<f0, f1, v,
                 p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
                 p1_b, p1_c, p1_cs, p1_d>>

(*  S1a : a → b  (set flag[1] := TRUE)  *)
S1a ==
  /\ p1_a = TRUE
  /\ f1' = TRUE
  /\ p1_a' = FALSE /\ p1_b' = TRUE
  /\ UNCHANGED <<f0, v, p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
                 p1_ncs, p1_c, p1_cs, p1_d>>

(*  S1b : b → c  (set victim := 1, i.e. v := TRUE)  *)
S1b ==
  /\ p1_b = TRUE
  /\ v' = TRUE
  /\ p1_b' = FALSE /\ p1_c' = TRUE
  /\ UNCHANGED <<f0, f1, p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
                 p1_ncs, p1_a, p1_cs, p1_d>>

(*  S1c : c → cs  (spin guard: ~flag[0] \/ victim ≠ 1, i.e. ~f0 \/ ~v)  *)
S1c ==
  /\ p1_c = TRUE
  /\ ~f0 \/ ~v
  /\ p1_c' = FALSE /\ p1_cs' = TRUE
  /\ UNCHANGED <<f0, f1, v, p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
                 p1_ncs, p1_a, p1_b, p1_d>>

(*  S1cs : cs → d  (exit CS, set flag[1] := FALSE)  *)
S1cs ==
  /\ p1_cs = TRUE
  /\ f1' = FALSE
  /\ p1_cs' = FALSE /\ p1_d' = TRUE
  /\ UNCHANGED <<f0, v, p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
                 p1_ncs, p1_a, p1_b, p1_c>>

(*  S1d : d → ncs  *)
S1d ==
  /\ p1_d = TRUE
  /\ p1_d' = FALSE /\ p1_ncs' = TRUE
  /\ UNCHANGED <<f0, f1, v, p0_ncs, p0_a, p0_b, p0_c, p0_cs, p0_d,
                 p1_a, p1_b, p1_c, p1_cs>>

\* ── System ───────────────────────────────────────────────────────

BoolNext ==
  \/ S0ncs \/ S0a \/ S0b \/ S0c \/ S0cs \/ S0d
  \/ S1ncs \/ S1a \/ S1b \/ S1c \/ S1cs \/ S1d

BoolSpec == BoolInit /\ [][BoolNext]_bvars

\* ── Boolean-variable system sets ─────────────────────────────────
(*
  The following operators define the system in the abstract
  (States, I, T, P) format expected by FSIS.tla and IC3.tla.
  A state is a record with 15 Boolean fields.
  BoolStates is the set of all valid (one-hot PC) records.
*)

Fields ==
  [f0    : BOOLEAN, f1    : BOOLEAN, v     : BOOLEAN,
   p0_ncs: BOOLEAN, p0_a  : BOOLEAN, p0_b  : BOOLEAN,
   p0_c  : BOOLEAN, p0_cs : BOOLEAN, p0_d  : BOOLEAN,
   p1_ncs: BOOLEAN, p1_a  : BOOLEAN, p1_b  : BOOLEAN,
   p1_c  : BOOLEAN, p1_cs : BOOLEAN, p1_d  : BOOLEAN]

\* Valid states: all 15-bit Boolean records with one-hot PC
BoolStates ==
  { s \in Fields :
      /\ (IF s.p0_ncs THEN 1 ELSE 0) + (IF s.p0_a THEN 1 ELSE 0)
         + (IF s.p0_b THEN 1 ELSE 0) + (IF s.p0_c THEN 1 ELSE 0)
         + (IF s.p0_cs THEN 1 ELSE 0) + (IF s.p0_d THEN 1 ELSE 0) = 1
      /\ (IF s.p1_ncs THEN 1 ELSE 0) + (IF s.p1_a THEN 1 ELSE 0)
         + (IF s.p1_b THEN 1 ELSE 0) + (IF s.p1_c THEN 1 ELSE 0)
         + (IF s.p1_cs THEN 1 ELSE 0) + (IF s.p1_d THEN 1 ELSE 0) = 1 }

\* Initial states: flags false, victim arbitrary, both at ncs
BoolI ==
  { s \in BoolStates :
      /\ s.f0 = FALSE /\ s.f1 = FALSE
      /\ s.p0_ncs = TRUE /\ s.p1_ncs = TRUE }

\* Transition relation: all valid (current, next) pairs
BoolT ==
  { <<s, t>> \in BoolStates \X BoolStates :
    \/ \* S0ncs
       /\ s.p0_ncs = TRUE /\ t.p0_ncs = FALSE /\ t.p0_a = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1 /\ t.v = s.v
       /\ t.p0_b = s.p0_b /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b
       /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S0a
       /\ s.p0_a = TRUE /\ t.f0 = TRUE /\ t.p0_a = FALSE /\ t.p0_b = TRUE
       /\ t.f1 = s.f1 /\ t.v = s.v /\ t.p0_ncs = s.p0_ncs
       /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b
       /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S0b
       /\ s.p0_b = TRUE /\ t.v = FALSE /\ t.p0_b = FALSE /\ t.p0_c = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1 /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a
       /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b
       /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S0c
       /\ s.p0_c = TRUE /\ (~s.f1 \/ s.v)
       /\ t.p0_c = FALSE /\ t.p0_cs = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1 /\ t.v = s.v
       /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b
       /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S0cs
       /\ s.p0_cs = TRUE /\ t.f0 = FALSE /\ t.p0_cs = FALSE /\ t.p0_d = TRUE
       /\ t.f1 = s.f1 /\ t.v = s.v /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a
       /\ t.p0_b = s.p0_b /\ t.p0_c = s.p0_c
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b
       /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S0d
       /\ s.p0_d = TRUE /\ t.p0_d = FALSE /\ t.p0_ncs = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1 /\ t.v = s.v
       /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b
       /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S1ncs
       /\ s.p1_ncs = TRUE /\ t.p1_ncs = FALSE /\ t.p1_a = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1 /\ t.v = s.v
       /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b
       /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_b = s.p1_b /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S1a
       /\ s.p1_a = TRUE /\ t.f1 = TRUE /\ t.p1_a = FALSE /\ t.p1_b = TRUE
       /\ t.f0 = s.f0 /\ t.v = s.v
       /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b
       /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S1b
       /\ s.p1_b = TRUE /\ t.v = TRUE /\ t.p1_b = FALSE /\ t.p1_c = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1
       /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b
       /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_cs = s.p1_cs /\ t.p1_d = s.p1_d
    \/ \* S1c
       /\ s.p1_c = TRUE /\ (~s.f0 \/ ~s.v)
       /\ t.p1_c = FALSE /\ t.p1_cs = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1 /\ t.v = s.v
       /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b
       /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b /\ t.p1_d = s.p1_d
    \/ \* S1cs
       /\ s.p1_cs = TRUE /\ t.f1 = FALSE /\ t.p1_cs = FALSE /\ t.p1_d = TRUE
       /\ t.f0 = s.f0 /\ t.v = s.v
       /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b
       /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_ncs = s.p1_ncs /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b /\ t.p1_c = s.p1_c
    \/ \* S1d
       /\ s.p1_d = TRUE /\ t.p1_d = FALSE /\ t.p1_ncs = TRUE
       /\ t.f0 = s.f0 /\ t.f1 = s.f1 /\ t.v = s.v
       /\ t.p0_ncs = s.p0_ncs /\ t.p0_a = s.p0_a /\ t.p0_b = s.p0_b
       /\ t.p0_c = s.p0_c /\ t.p0_cs = s.p0_cs /\ t.p0_d = s.p0_d
       /\ t.p1_a = s.p1_a /\ t.p1_b = s.p1_b /\ t.p1_c = s.p1_c /\ t.p1_cs = s.p1_cs }

\* Safety property: Mutex as a set of Boolean states
BoolP == { s \in BoolStates : ~(s.p0_cs /\ s.p1_cs) }

=============================================================================
