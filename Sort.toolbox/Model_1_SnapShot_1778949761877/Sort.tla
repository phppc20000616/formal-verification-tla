---------------------------- MODULE Sort ----------------------------
EXTENDS Naturals, Sequences

CONSTANTS N, MaxVal

ASSUME N \in Nat /\ MaxVal \in Nat

Sorted(s) == \A i \in 1..(Len(s)-1) : s[i] <= s[i+1]

IsPermutation(s1, s2) ==
    /\ Len(s1) = Len(s2)
    /\ LET n == Len(s1)
       IN \E f \in [1..n -> 1..n] :
            /\ \A i, j \in 1..n : i # j => f[i] # f[j]
            /\ \A i \in 1..n : s2[i] = s1[f[i]]

VARIABLE seq

TypeOK == seq \in [1..N -> 0..MaxVal]

Init == seq \in [1..N -> 0..MaxVal]

Sort ==
    \E s \in [1..N -> 0..MaxVal] :
        /\ Sorted(s)
        /\ IsPermutation(seq, s)
        /\ seq' = s

Next == Sort

Spec == Init /\ [][Next]_seq

IsSorted == Sorted(seq)

=============================================================================
