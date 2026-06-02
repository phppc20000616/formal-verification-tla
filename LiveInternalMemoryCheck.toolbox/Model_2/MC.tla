---- MODULE MC ----
EXTENDS LiveInternalMemoryCheck, TLC

\* MV CONSTANT declarations@modelParameterConstants
CONSTANTS
v0, v1
----

\* MV CONSTANT declarations@modelParameterConstants
CONSTANTS
p1
----

\* MV CONSTANT declarations@modelParameterConstants
CONSTANTS
a0
----

\* MV CONSTANT definitions Val
const_177895665624816000 == 
{v0, v1}
----

\* MV CONSTANT definitions Proc
const_177895665624817000 == 
{p1}
----

\* MV CONSTANT definitions Adr
const_177895665624818000 == 
{a0}
----

\* CONSTANT definitions @modelParameterConstants:2InitMemInt
const_177895665624819000 == 
MyInitMemInt
----

\* CONSTANT definitions @modelParameterConstants:5Send(p, d, miOld, miNew)
const_177895665624820000(p, d, miOld, miNew) == 
MySend
----

\* CONSTANT definitions @modelParameterConstants:6Reply(p, d, miOld, miNew)
const_177895665624821000(p, d, miOld, miNew) == 
MyReply
----

=============================================================================
\* Modification History
\* Created Sat May 16 13:37:36 CDT 2026 by mac
