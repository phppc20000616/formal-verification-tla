---------------------------- MODULE PetersonIC3 ----------------------------
EXTENDS PetersonFSIS   

IC3_F0 == TypeOK /\ PCOk
          /\ f0 = FALSE /\ f1 = FALSE
          /\ p0_ncs = TRUE /\ p1_ncs = TRUE

IC3_F1 == Ind

IC3_F2 == Ind

\* ── Frame invariant checks ───────────────────────────────────────

IC3_FI2 == IC3_F0 => Mutex

\* FI3: frames are monotone (F0 ⊆ F1 ⊆ F2)
IC3_FI3_01 == IC3_F0 => IC3_F1    
IC3_FI3_12 == IC3_F1 => IC3_F2   

IC3_Fixpoint == IC3_F1 <=> IC3_F2

\* ── Check specs for IC3 ──────────────────────────────────────────
IC3_FrameSpec == BoolSpec   

=============================================================================
