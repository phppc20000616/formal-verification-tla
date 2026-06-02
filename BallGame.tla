---------------------------- MODULE BallGame ----------------------------
EXTENDS Naturals, TLAPS

CONSTANTS InitWhite, InitBlack

ASSUME InitAssumption ==
    /\ InitWhite \in Nat
    /\ InitBlack \in Nat
    /\ InitWhite + InitBlack >= 1

VARIABLES white, black

TypeOK == white \in Nat /\ black \in Nat

Init == white = InitWhite /\ black = InitBlack

DrawTwoWhite ==
    /\ white >= 2
    /\ white' = white - 2
    /\ black' = black + 1

DrawTwoBlack ==
    /\ black >= 2
    /\ white' = white
    /\ black' = black - 1

DrawOneEach ==
    /\ white >= 1
    /\ black >= 1
    /\ white' = white
    /\ black' = black - 1

Next ==
    /\ white + black >= 2
    /\ (DrawTwoWhite \/ DrawTwoBlack \/ DrawOneEach)

vars == <<white, black>>

Spec == Init /\ [][Next]_vars

Terminated == white + black = 1

WhiteParityInv == white % 2 = InitWhite % 2

InductiveInvariant == TypeOK /\ WhiteParityInv

THEOREM InitProperty == Init => InductiveInvariant
BY InitAssumption DEF Init, InductiveInvariant, TypeOK, WhiteParityInv

THEOREM NextProperty == InductiveInvariant /\ Next => InductiveInvariant'
<1> SUFFICES ASSUME InductiveInvariant, Next
             PROVE  InductiveInvariant'
  OBVIOUS
<1> USE DEF InductiveInvariant, TypeOK, WhiteParityInv, Next
<1>1 DrawTwoWhite \/ DrawTwoBlack \/ DrawOneEach
  OBVIOUS
<1>a CASE DrawTwoWhite
  BY <1>a, SMT DEF DrawTwoWhite
<1>b CASE DrawTwoBlack
  BY <1>b DEF DrawTwoBlack
<1>c CASE DrawOneEach
  BY <1>c DEF DrawOneEach
<1> QED
  BY <1>1, <1>a, <1>b, <1>c

THEOREM ParityInvariant == Spec => []InductiveInvariant
<1>1 InductiveInvariant /\ UNCHANGED vars => InductiveInvariant'
  BY DEF InductiveInvariant, TypeOK, WhiteParityInv, vars
<1>2 Spec => []InductiveInvariant
  BY PTL, InitProperty, NextProperty, <1>1 DEF Spec
<1> QED
  BY <1>2

THEOREM FinalColorTheorem ==
    Spec => [](Terminated =>
        \/ (InitWhite % 2 = 1 /\ white = 1 /\ black = 0)
        \/ (InitWhite % 2 = 0 /\ white = 0 /\ black = 1))
<1>1 Spec => []InductiveInvariant
  BY ParityInvariant
<1>2 InductiveInvariant /\ Terminated =>
        \/ (InitWhite % 2 = 1 /\ white = 1 /\ black = 0)
        \/ (InitWhite % 2 = 0 /\ white = 0 /\ black = 1)
  BY SMT DEF InductiveInvariant, TypeOK, WhiteParityInv, Terminated
<1> QED
  BY PTL, <1>1, <1>2

==========================================================================
