---- MODULE MC ----
EXTENDS WriteThroughCacheBug, TLC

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
const_177835039705128000 == 
{v1, v2}
----

\* MV CONSTANT definitions Proc
const_177835039705129000 == 
{p1, p2}
----

\* MV CONSTANT definitions Adr
const_177835039705130000 == 
{a1}
----

\* CONSTANT definitions @modelParameterConstants:2QLen
const_177835039705131000 == 
2
----

=============================================================================
\* Modification History
\* Created Sat May 09 13:13:17 CDT 2026 by mac
