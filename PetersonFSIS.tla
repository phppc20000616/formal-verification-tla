---------------------------- MODULE PetersonFSIS ----------------------------
EXTENDS PetersonBool

C1 == (p0_b \/ p0_c \/ p0_cs) => f0

C2 == (p1_b \/ p1_c \/ p1_cs) => f1

C3 == p0_cs => (~(p1_c \/ p1_cs) \/ v)

C4 == p1_cs => (~(p0_c \/ p0_cs) \/ ~v)

chi == C1 /\ C2 /\ C3 /\ C4

Ind == Mutex /\ chi

AllBoolAssign ==
  /\ f0    \in BOOLEAN /\ f1    \in BOOLEAN /\ v     \in BOOLEAN
  /\ p0_ncs \in BOOLEAN /\ p0_a  \in BOOLEAN /\ p0_b  \in BOOLEAN
  /\ p0_c   \in BOOLEAN /\ p0_cs \in BOOLEAN /\ p0_d  \in BOOLEAN
  /\ p1_ncs \in BOOLEAN /\ p1_a  \in BOOLEAN /\ p1_b  \in BOOLEAN
  /\ p1_c   \in BOOLEAN /\ p1_cs \in BOOLEAN /\ p1_d  \in BOOLEAN

\* ── Check 1: Mutex alone is NOT S-inductive ──────────────────────
MutexInit    == AllBoolAssign /\ PCOk /\ Mutex
MutexIndSpec == MutexInit /\ [][BoolNext]_bvars

\* ── Check 2: Ind IS S-inductive ──────────────────────────────────
IndInit  == AllBoolAssign /\ PCOk /\ Ind
IndSpec  == IndInit /\ [][BoolNext]_bvars

=============================================================================
