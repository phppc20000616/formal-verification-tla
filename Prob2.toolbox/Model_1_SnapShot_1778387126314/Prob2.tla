---------------------------- MODULE Prob2 ----------------------------
(* Problem 2: compute and print the values of TLA+ expressions.
   Uses ASSUME + Print so TLC evaluates each expression at startup. *)
EXTENDS Naturals, TLC

PrintVal(id, exp) == Print(<<id, exp>>, TRUE)

ASSUME
  \* 1. [i \in Nat |-> i^2][42]
  \*    Substituting i=42: 42^2 = 1764
  /\ PrintVal("1", [i \in Nat |-> i^2][42])

  \* 2. LET f == [i \in Nat |-> i^2]
  \*    IN  [f EXCEPT ![42] = 24][42]
  \*    The EXCEPT overrides f[42] to 24, so result = 24
  /\ LET f == [i \in Nat |-> i^2]
     IN  PrintVal("2", [f EXCEPT ![42] = 24][42])

  \* 3. LET f == [i \in Nat |-> i^2]
  \*    IN  [f EXCEPT ![42] = @ - 24, ![24] = 42][42]
  \*    @ at position 42 is f[42] = 1764; new value = 1764-24 = 1740
  /\ LET f == [i \in Nat |-> i^2]
     IN  PrintVal("3", [f EXCEPT ![42] = @ - 24, ![24] = 42][42])

  \* 4. LET f[i \in Nat] == IF i = 0 THEN 0 ELSE f[i-1] + i
  \*    IN  f[42]
  \*    f[n] = 0+1+...+n = n*(n+1)/2; f[42] = 42*43/2 = 903
  /\ LET f[i \in Nat] == IF i = 0 THEN 0 ELSE f[i-1] + i
     IN  PrintVal("4", f[42])

  \* 5. [i \in {"a","bc","d"} |-> IF i = "a" THEN 17 ELSE 42].a
  \*    .a is shorthand for ["a"]; when i="a" value is 17
  /\ PrintVal("5", [i \in {"a","bc","d"} |-> IF i = "a" THEN 17 ELSE 42]["a"])

  \* 6. Same function, access .bc ("bc" != "a" so value is 42)
  /\ PrintVal("6", [i \in {"a","bc","d"} |-> IF i = "a" THEN 17 ELSE 42]["bc"])

  \* 7. [a |-> 17, bc |-> 42, d |-> 42]["a"]
  \*    Record literal; field "a" = 17
  /\ PrintVal("7", [a |-> 17, bc |-> 42, d |-> 42]["a"])

  \* 8. [a |-> 17, bc |-> 42, d |-> 42]["bc"]  = 42
  /\ PrintVal("8", [a |-> 17, bc |-> 42, d |-> 42]["bc"])

  \* 9. DOMAIN [a |-> 17, bc |-> 42, d |-> 42]
  \*    Domain of a record is the set of its field names
  /\ PrintVal("9", DOMAIN [a |-> 17, bc |-> 42, d |-> 42])

  \* 10. LET f(a) == [i \in Nat |-> a^i]
  \*         g    == [j \in Nat |-> f(j)]
  \*     IN  g[2][3]
  \*     g[2] = f(2) = [i \in Nat |-> 2^i]; g[2][3] = 2^3 = 8
  /\ LET f(a) == [i \in Nat |-> a^i]
         g    == [j \in Nat |-> f(j)]
     IN  PrintVal("10", g[2][3])

  \* 11. Same expression again — same result 8
  /\ LET f(a) == [i \in Nat |-> a^i]
         g    == [j \in Nat |-> f(j)]
     IN  PrintVal("11", g[2][3])

  \* 12. [i \in Nat, j \in 1..10 |-> i*j][3,4]
  \*     Two-argument function; [3,4] means <<3,4>>; result = 3*4 = 12
  /\ LET h == [i \in Nat, j \in 1..10 |-> i*j]
     IN  PrintVal("12", h[3,4])

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x

=============================================================================
