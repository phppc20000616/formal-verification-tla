-------------------- MODULE DijkstraSelfStab --------------------
EXTENDS Integers, FiniteSets

CONSTANTS N, K

ASSUME Assumption == N \in Nat \ {0} /\ K \in Nat \ {0}

VARIABLES x

Nodes == 0..N-1
States == 0..K-1

TypeOK == x \in [Nodes -> States]

LeftNeighbor(i) == IF i = 0 THEN N-1 ELSE i-1

Privileged(i) == IF i = 0
                 THEN x[0] = x[N-1]
                 ELSE x[i] # x[LeftNeighbor(i)]

Move(i) == IF i = 0
           THEN x' = [x EXCEPT ![0] = (x[0] + 1) % K]
           ELSE x' = [x EXCEPT ![i] = x[LeftNeighbor(i)]]

Step(i) == Privileged(i) /\ Move(i)

Init == x \in [Nodes -> States]

Next == \E i \in Nodes : Step(i)

Fairness == \A i \in Nodes : WF_x(Step(i))

Spec == Init /\ [][Next]_x /\ Fairness

NumPrivileged == Cardinality({i \in Nodes : Privileged(i)})

LegalState == NumPrivileged = 1

StableLegality == [](LegalState => []LegalState)

Convergence == <>LegalState

=============================================================
