---------------------------- MODULE IC3 ----------------------------
EXTENDS FiniteSets, Sequences, Integers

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

VARIABLE frames
VARIABLE res

k == Len(frames) - 1

Frame(i) == frames[i + 1]

FrameInv ==
  res # "unsafe" =>
    /\ Frame(0) = I
    /\ \A i \in 0 .. k : Frame(i) \subseteq P
    /\ \A i \in 0 .. k-1 : Frame(i) \subseteq Frame(i+1)

TypeOK ==
  /\ \A i \in 1 .. Len(frames) : frames[i] \subseteq States
  /\ res \in {"running", "safe", "unsafe"}
  /\ Len(frames) >= 1

IC3Init ==
  /\ frames = <<I>>
  /\ res = "running"

ExtendFrontier ==
  /\ res = "running"
  /\ frames' = Append(frames, P)
  /\ res' = res

StrengthenFrame ==
  /\ res = "running"
  /\ k >= 1
  /\ \E s \in Frame(k) :
       /\ Post({s}) \cap (States \ P) # {}
       /\ \E j \in 0 .. k :
          \E C \in SUBSET States :
            /\ s \notin C
            /\ IndRel(C, Frame(j))
            /\ frames' = [ i \in 1 .. Len(frames) |->
                             IF i <= j + 1
                             THEN frames[i] \cap C
                             ELSE frames[i] ]
  /\ res' = res

Propagate ==
  /\ res = "running"
  /\ k >= 1
  /\ \E i \in 0 .. k-1 :
       /\ Post(Frame(i)) \subseteq Frame(i)
       /\ frames' = [ j \in 1 .. Len(frames) |->
                        IF j = i + 2
                        THEN frames[j] \cap frames[j-1]
                        ELSE frames[j] ]
  /\ res' = res

DeclareSafe ==
  /\ res = "running"
  /\ k >= 1
  /\ \E i \in 0 .. k-1 :
       /\ Frame(i) = Frame(i+1)
       /\ I \subseteq Frame(i)
       /\ Post(Frame(i)) \subseteq Frame(i+1)
       /\ Frame(i) \subseteq P
  /\ frames' = frames
  /\ res' = "safe"

DeclareUnsafe ==
  /\ res = "running"
  /\ I \cap (States \ P) # {}
  /\ frames' = frames
  /\ res' = "unsafe"

IC3Next == ExtendFrontier \/ StrengthenFrame \/ Propagate
           \/ DeclareSafe \/ DeclareUnsafe

IC3Spec == IC3Init /\ [][IC3Next]_<<frames, res>>

Soundness ==
  res = "safe" =>
    \E i \in 0 .. k-1 :
      /\ I \subseteq Frame(i)
      /\ Post(Frame(i)) \subseteq Frame(i)
      /\ Frame(i) \subseteq P

THEOREM Thm_Soundness == IC3Spec => [](res = "safe" => Soundness)
<1> DEFINE Inv == (res = "safe" => Soundness)
<1>1. IC3Init => Inv
  BY DEF IC3Init, Inv, Soundness
<1>2. Inv /\ [IC3Next]_<<frames, res>> => Inv'
  <2>1. CASE ExtendFrontier
    BY <2>1 DEF ExtendFrontier, Inv, Soundness
  <2>2. CASE StrengthenFrame
    BY <2>2 DEF StrengthenFrame, Inv, Soundness
  <2>3. CASE Propagate
    BY <2>3 DEF Propagate, Inv, Soundness
  <2>4. CASE DeclareSafe
    BY <2>4 DEF DeclareSafe, Inv, Soundness, Frame, k
  <2>5. CASE DeclareUnsafe
    BY <2>5 DEF DeclareUnsafe, Inv, Soundness
  <2>6. CASE UNCHANGED <<frames, res>>
    BY <2>6 DEF Inv, Soundness, Frame, k
  <2>7. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF IC3Next
<1>3. QED
  BY <1>1, <1>2 DEF IC3Spec

THEOREM IC3Spec => []TypeOK
<1>1. IC3Init => TypeOK
  BY DEF IC3Init, TypeOK
<1>2. TypeOK /\ [IC3Next]_<<frames, res>> => TypeOK'
  BY DEF IC3Next, ExtendFrontier, StrengthenFrame, Propagate,
         DeclareSafe, DeclareUnsafe, TypeOK
<1>3. QED
  BY <1>1, <1>2 DEF IC3Spec

=============================================================================
