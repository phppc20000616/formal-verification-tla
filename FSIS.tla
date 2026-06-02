---------------------------- MODULE FSIS ----------------------------
EXTENDS FiniteSets

CONSTANTS
  States,   
  I,       
  T,       
  P         

ASSUME IsFiniteSet(States)
ASSUME I \subseteq States
ASSUME P \subseteq States

Post(S) == { t \in States : \E s \in S : <<s, t>> \in T }

SInd(Q) ==
  /\ I \subseteq Q
  /\ Post(Q) \subseteq Q

IndRel(Q, R) ==
  /\ I \subseteq Q
  /\ Post(Q \cap R) \subseteq Q


VARIABLE chi  
VARIABLE res   

TypeOK ==
  /\ chi \subseteq States
  /\ res \in {"running", "safe", "unsafe"}

CurInv == P \cap chi

FSISInit ==
  /\ chi = States
  /\ res = "running"

AddClause ==
  /\ res = "running"
  /\ ~SInd(CurInv)                               
  /\ \E s \in CurInv :                           
       /\ Post({s}) \cap (States \ P) # {}        
       /\ \E C \in SUBSET States :              
            /\ s \notin C                       
            /\ IndRel(C, CurInv)                 
            /\ chi' = chi \cap C                
  /\ res' = res

DeclareSafe ==
  /\ res = "running"
  /\ SInd(CurInv)
  /\ chi' = chi
  /\ res' = "safe"

DeclareUnsafe ==
  /\ res = "running"
  /\ I \cap (States \ P) # {}
  /\ chi' = chi
  /\ res' = "unsafe"

FSISNext == AddClause \/ DeclareSafe \/ DeclareUnsafe

FSISSpec == FSISInit /\ [][FSISNext]_<<chi, res>>

Soundness ==
  res = "safe" =>
    /\ I \subseteq P
    /\ Post(CurInv) \subseteq CurInv

ChiDecreases == [][chi' \subseteq chi]_chi

THEOREM Thm_Soundness == FSISSpec => [](res = "safe" => Soundness)
<1> DEFINE Inv == (res = "safe" => Soundness)
<1>1. FSISInit => Inv
  BY DEF FSISInit, Inv, Soundness
<1>2. Inv /\ [FSISNext]_<<chi, res>> => Inv'
  <2>1. CASE AddClause
    BY <2>1 DEF AddClause, Inv, Soundness
  <2>2. CASE DeclareSafe
    BY <2>2 DEF DeclareSafe, Inv, Soundness, SInd, CurInv
  <2>3. CASE DeclareUnsafe
    BY <2>3 DEF DeclareUnsafe, Inv, Soundness
  <2>4. CASE UNCHANGED <<chi, res>>
    BY <2>4 DEF Inv, Soundness, CurInv
  <2>5. QED
    BY <2>1, <2>2, <2>3, <2>4 DEF FSISNext
<1>3. QED
  BY <1>1, <1>2 DEF FSISSpec

THEOREM FSISSpec => []TypeOK
<1>1. FSISInit => TypeOK   BY DEF FSISInit, TypeOK
<1>2. TypeOK /\ [FSISNext]_<<chi,res>> => TypeOK'
  BY DEF FSISNext, AddClause, DeclareSafe, DeclareUnsafe, TypeOK
<1>3. QED  BY <1>1, <1>2 DEF FSISSpec

=============================================================================
