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
const_177838826335946000 == 
{v1, v2}
----

\* MV CONSTANT definitions Proc
const_177838826335947000 == 
{p1, p2}
----

\* MV CONSTANT definitions Adr
const_177838826335948000 == 
{a1}
----

\* CONSTANT definitions @modelParameterConstants:2QLen
const_177838826335949000 == 
2
----

=============================================================================
\* Modification History
\* Created Sat May 09 23:44:23 CDT 2026 by mac
