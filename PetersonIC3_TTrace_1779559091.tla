---- MODULE PetersonIC3_TTrace_1779559091 ----
EXTENDS Sequences, TLCExt, Toolbox, Naturals, TLC, PetersonIC3

_expression ==
    LET PetersonIC3_TEExpression == INSTANCE PetersonIC3_TEExpression
    IN PetersonIC3_TEExpression!expression
----

_trace ==
    LET PetersonIC3_TETrace == INSTANCE PetersonIC3_TETrace
    IN PetersonIC3_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        f0 = (FALSE)
        /\
        f1 = (FALSE)
        /\
        p0_cs = (TRUE)
        /\
        p0_ncs = (FALSE)
        /\
        p1_cs = (TRUE)
        /\
        p0_b = (FALSE)
        /\
        p1_a = (FALSE)
        /\
        p0_a = (FALSE)
        /\
        p1_d = (FALSE)
        /\
        p0_d = (FALSE)
        /\
        v = (FALSE)
        /\
        p1_c = (FALSE)
        /\
        p0_c = (FALSE)
        /\
        p1_b = (FALSE)
        /\
        p1_ncs = (FALSE)
    )
----

_init ==
    /\ p0_a = _TETrace[1].p0_a
    /\ p0_b = _TETrace[1].p0_b
    /\ p0_c = _TETrace[1].p0_c
    /\ p0_d = _TETrace[1].p0_d
    /\ v = _TETrace[1].v
    /\ f0 = _TETrace[1].f0
    /\ f1 = _TETrace[1].f1
    /\ p0_ncs = _TETrace[1].p0_ncs
    /\ p1_a = _TETrace[1].p1_a
    /\ p1_b = _TETrace[1].p1_b
    /\ p1_c = _TETrace[1].p1_c
    /\ p1_d = _TETrace[1].p1_d
    /\ p1_cs = _TETrace[1].p1_cs
    /\ p1_ncs = _TETrace[1].p1_ncs
    /\ p0_cs = _TETrace[1].p0_cs
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ p0_a  = _TETrace[i].p0_a
        /\ p0_a' = _TETrace[j].p0_a
        /\ p0_b  = _TETrace[i].p0_b
        /\ p0_b' = _TETrace[j].p0_b
        /\ p0_c  = _TETrace[i].p0_c
        /\ p0_c' = _TETrace[j].p0_c
        /\ p0_d  = _TETrace[i].p0_d
        /\ p0_d' = _TETrace[j].p0_d
        /\ v  = _TETrace[i].v
        /\ v' = _TETrace[j].v
        /\ f0  = _TETrace[i].f0
        /\ f0' = _TETrace[j].f0
        /\ f1  = _TETrace[i].f1
        /\ f1' = _TETrace[j].f1
        /\ p0_ncs  = _TETrace[i].p0_ncs
        /\ p0_ncs' = _TETrace[j].p0_ncs
        /\ p1_a  = _TETrace[i].p1_a
        /\ p1_a' = _TETrace[j].p1_a
        /\ p1_b  = _TETrace[i].p1_b
        /\ p1_b' = _TETrace[j].p1_b
        /\ p1_c  = _TETrace[i].p1_c
        /\ p1_c' = _TETrace[j].p1_c
        /\ p1_d  = _TETrace[i].p1_d
        /\ p1_d' = _TETrace[j].p1_d
        /\ p1_cs  = _TETrace[i].p1_cs
        /\ p1_cs' = _TETrace[j].p1_cs
        /\ p1_ncs  = _TETrace[i].p1_ncs
        /\ p1_ncs' = _TETrace[j].p1_ncs
        /\ p0_cs  = _TETrace[i].p0_cs
        /\ p0_cs' = _TETrace[j].p0_cs

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("PetersonIC3_TTrace_1779559091.json", _TETrace)

=============================================================================

 Note that you can extract this module `PetersonIC3_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `PetersonIC3_TEExpression.tla` file takes precedence 
  over the module `PetersonIC3_TEExpression` below).

---- MODULE PetersonIC3_TEExpression ----
EXTENDS Sequences, TLCExt, Toolbox, Naturals, TLC, PetersonIC3

expression == 
    [
        \* To hide variables of the `PetersonIC3` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        p0_a |-> p0_a
        ,p0_b |-> p0_b
        ,p0_c |-> p0_c
        ,p0_d |-> p0_d
        ,v |-> v
        ,f0 |-> f0
        ,f1 |-> f1
        ,p0_ncs |-> p0_ncs
        ,p1_a |-> p1_a
        ,p1_b |-> p1_b
        ,p1_c |-> p1_c
        ,p1_d |-> p1_d
        ,p1_cs |-> p1_cs
        ,p1_ncs |-> p1_ncs
        ,p0_cs |-> p0_cs
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_p0_aUnchanged |-> p0_a = p0_a'
        
        \* Format the `p0_a` variable as Json value.
        \* ,_p0_aJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(p0_a)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_p0_aModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].p0_a # _TETrace[s-1].p0_a
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated binary file.

\*
\*---- MODULE PetersonIC3_TETrace ----
\*EXTENDS IOUtils, TLC, PetersonIC3
\*
\*trace == IODeserialize("PetersonIC3_TTrace_1779559091.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE PetersonIC3_TETrace ----
EXTENDS TLC, PetersonIC3

trace == 
    <<
    ([f0 |-> FALSE,f1 |-> FALSE,p0_cs |-> TRUE,p0_ncs |-> FALSE,p1_cs |-> FALSE,p0_b |-> FALSE,p1_a |-> FALSE,p0_a |-> FALSE,p1_d |-> FALSE,p0_d |-> FALSE,v |-> FALSE,p1_c |-> TRUE,p0_c |-> FALSE,p1_b |-> FALSE,p1_ncs |-> FALSE]),
    ([f0 |-> FALSE,f1 |-> FALSE,p0_cs |-> TRUE,p0_ncs |-> FALSE,p1_cs |-> TRUE,p0_b |-> FALSE,p1_a |-> FALSE,p0_a |-> FALSE,p1_d |-> FALSE,p0_d |-> FALSE,v |-> FALSE,p1_c |-> FALSE,p0_c |-> FALSE,p1_b |-> FALSE,p1_ncs |-> FALSE])
    >>
----


=============================================================================

---- CONFIG PetersonIC3_TTrace_1779559091 ----

INVARIANT
    _inv

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Sat May 23 12:58:12 CDT 2026