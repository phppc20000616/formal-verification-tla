-------------------- MODULE Unknown --------------------
EXTENDS Integers, TLAPS

p | q == \E d \in 1..q : q = p * d
Divisors(q) == {d \in 1..q : d | q}
Maximum(S) == CHOOSE x \in S : \A y \in S : x >= y
GCD(p,q) == Maximum(Divisors(p) \cap Divisors(q))
LCM(p,q) == (p * q) \div GCD(p,q)
Number == Nat \ {0}

CONSTANTS a, b
VARIABLES x, y, u, v

Init == /\ x = a
        /\ y = b
        /\ u = a
        /\ v = b

Next == \/ /\ x > y
           /\ x' = x - y
           /\ u' = u + v
           /\ y' = y
           /\ v' = v
        \/ /\ y > x
           /\ y' = y - x
           /\ v' = v + u
           /\ x' = x
           /\ u' = u

Unknown == Init /\ [][Next]_<<x,y,u,v>>

InductiveInvariant ==
    /\ x \in Number
    /\ y \in Number
    /\ u \in Number
    /\ v \in Number
    /\ GCD(x, y) = GCD(a, b)
    /\ x * v + y * u = 2 * a * b

ASSUME NumberAssumption == a \in Number /\ b \in Number

AXIOM GCDProperty1 == \A p \in Number : GCD(p, p) = p
AXIOM GCDProperty2 == \A p, q \in Number : GCD(p, q) = GCD(q, p)
AXIOM GCDProperty3 == \A p, q \in Number : (p < q) => GCD(p, q) = GCD(p, q-p)
AXIOM GCDInNumber  == \A p, q \in Number : GCD(p, q) \in Number
AXIOM LCMProperty  == \A p, q \in Number :
                        /\ LCM(p, q) \in Number
                        /\ GCD(p, q) * LCM(p, q) = p * q

AXIOM MulComm   == \A p, q \in Int : p * q = q * p
AXIOM MulAssoc  == \A p, q, r \in Int : p * (q * r) = (p * q) * r
AXIOM Distrib   == \A p, q, r \in Int : p * (q + r) = p * q + p * r
AXIOM AddDouble == \A m \in Int : m + m = 2 * m
AXIOM AddComm   == \A p, q \in Int : p + q = q + p
AXIOM MulCancel == \A k \in Number :
                     \A p, q \in Int : k * p = k * q => p = q

THEOREM InitProperty == Init => InductiveInvariant
<1> SUFFICES ASSUME Init PROVE InductiveInvariant
  OBVIOUS
<1> USE DEF Init
<1>1 x \in Number /\ y \in Number /\ u \in Number /\ v \in Number
  BY NumberAssumption
<1>2 GCD(x, y) = GCD(a, b)
  OBVIOUS
<1>3 b * a = a * b
  BY NumberAssumption, MulComm DEF Number
<1>4 a * b + a * b = 2 * a * b
  <2>1 a * b + a * b = 2 * (a * b)
    BY NumberAssumption, AddDouble DEF Number
  <2>2 2 * (a * b) = 2 * a * b
    BY NumberAssumption, MulAssoc DEF Number
  <2> QED
    BY <2>1, <2>2
<1>5 x * v + y * u = 2 * a * b
  BY <1>3, <1>4
<1> QED
  BY <1>1, <1>2, <1>5 DEF InductiveInvariant

THEOREM NextProperty == InductiveInvariant /\ Next => InductiveInvariant'
<1> SUFFICES ASSUME InductiveInvariant, Next
             PROVE  InductiveInvariant'
  OBVIOUS
<1> USE DEF InductiveInvariant, Next, Number
<1>1 (x > y) \/ (y > x)
  OBVIOUS
<1>a CASE x > y
  <2>1 x - y \in Number
    BY <1>a DEF Number
  <2>2 u + v \in Number
    BY DEF Number
  <2>3 GCD(x - y, y) = GCD(x, y)
    <3>1 GCD(y, x) = GCD(y, x - y)
      BY <1>a, GCDProperty3
    <3>2 GCD(y, x) = GCD(x, y)
      BY GCDProperty2
    <3>3 GCD(y, x - y) = GCD(x - y, y)
      BY <2>1, GCDProperty2
    <3> QED
      BY <3>1, <3>2, <3>3
  <2>4 (x - y) * v + y * (u + v) = x * v + y * u
    BY <1>a, Distrib
  <2> QED
    BY <1>a, <2>1, <2>2, <2>3, <2>4 DEF InductiveInvariant
<1>b CASE y > x
  <2>1 y - x \in Number
    BY <1>b DEF Number
  <2>2 v + u \in Number
    BY DEF Number
  <2>3 GCD(x, y - x) = GCD(x, y)
    BY <1>b, <2>1, GCDProperty3
  <2>4 x * (v + u) + (y - x) * u = x * v + y * u
    BY <1>b, Distrib
  <2> QED
    BY <1>b, <2>1, <2>2, <2>3, <2>4 DEF InductiveInvariant
<1>2 QED
  BY <1>1, <1>a, <1>b

THEOREM InvariantToResult ==
    InductiveInvariant => (x # y \/ u + v = 2 * LCM(a, b))
<1> SUFFICES ASSUME InductiveInvariant, x = y
             PROVE  u + v = 2 * LCM(a, b)
  OBVIOUS
<1>1 x = GCD(a, b)
  BY GCDProperty1 DEF InductiveInvariant
<1>2 x * (u + v) = 2 * a * b
  <2>1 x * u + x * v = 2 * a * b
    BY AddComm DEF InductiveInvariant, Number
  <2>2 x * (u + v) = x * u + x * v
    BY Distrib DEF InductiveInvariant, Number
  <2> QED
    BY <2>1, <2>2, AddComm DEF InductiveInvariant, Number
<1>3 GCD(a, b) * (u + v) = 2 * a * b
  BY <1>1, <1>2
<1>4 GCD(a, b) \in Number
  BY NumberAssumption, GCDInNumber
<1>5 LCM(a, b) \in Number
  BY NumberAssumption, LCMProperty
<1>6 GCD(a, b) * LCM(a, b) = a * b
  BY NumberAssumption, LCMProperty
<1>7 GCD(a, b) * (2 * LCM(a, b)) = 2 * a * b
  <2>1 GCD(a, b) * (2 * LCM(a, b)) = GCD(a, b) * 2 * LCM(a, b)
    BY <1>4, <1>5, MulAssoc DEF Number
  <2>2 GCD(a, b) * 2 * LCM(a, b) = 2 * GCD(a, b) * LCM(a, b)
    BY <1>4, MulComm DEF Number
  <2>3 2 * GCD(a, b) * LCM(a, b) = 2 * (GCD(a, b) * LCM(a, b))
    BY <1>4, <1>5, MulAssoc DEF Number
  <2>4 2 * (GCD(a, b) * LCM(a, b)) = 2 * a * b
    BY <1>6, NumberAssumption, MulAssoc DEF Number
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4
<1>8 GCD(a, b) * (u + v) = GCD(a, b) * (2 * LCM(a, b))
  BY <1>3, <1>7
<1> QED
  BY <1>4, <1>5, <1>8, MulCancel DEF InductiveInvariant, Number

THEOREM Unknown => [](x # y \/ u + v = 2 * LCM(a, b))
<1>1 InductiveInvariant /\ UNCHANGED <<x,y,u,v>> => InductiveInvariant'
  BY DEF InductiveInvariant
<1>2 Unknown => []InductiveInvariant
  BY PTL, InitProperty, NextProperty, <1>1 DEF Unknown
<1>3 []InductiveInvariant => [](x # y \/ u + v = 2 * LCM(a, b))
  BY PTL, InvariantToResult
<1> QED
  BY <1>2, <1>3

=======================================================
