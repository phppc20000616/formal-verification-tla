-------------------- MODULE EuclidSimple --------------------
EXTENDS Integers

Divisors(q) == {d \in 1..q : \E k \in 1..q : q = d * k}
Maximum(S) == CHOOSE x \in S : \A y \in S : x >= y
GCD(p,q) == Maximum(Divisors(p) \cap Divisors(q))
Number == Nat \ {0}

CONSTANTS M, N
VARIABLES x, y

Init == (x = M) /\ (y = N)

Next == \/ /\ x < y
           /\ y' = y - x
           /\ x' = x
        \/ /\ y < x
           /\ x' = x - y
           /\ y' = y
        \/ /\ x = y
           /\ UNCHANGED <<x, y>>

Spec == Init /\ [][Next]_<<x,y>>

ResultCorrect == (x = y) => x = GCD(M, N)

=============================================================