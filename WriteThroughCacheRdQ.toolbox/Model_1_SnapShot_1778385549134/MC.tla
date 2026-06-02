---- MODULE MC ----
EXTENDS WriteThroughCacheRdQ, TLC

\* MV CONSTANT declarations@modelParameterConstants
CONSTANTS
v1, v2
----

\* MV CONSTANT declarations@modelParameterConstants
CONSTANTS
p1, p2
----

\* MV CONSTANT declarations@modelParameterConstants
CONSTANTS
a1
----

\* MV CONSTANT definitions Val
const_177838554601140000 == 
{v1, v2}
----

\* MV CONSTANT definitions Proc
const_177838554601141000 == 
{p1, p2}
----

\* MV CONSTANT definitions Adr
const_177838554601142000 == 
{a1}
----

\* CONSTANT definitions @modelParameterConstants:2QLen
const_177838554601143000 == 
2
----

=============================================================================
\* Modification History
\* Created Sat May 09 22:59:06 CDT 2026 by mac
