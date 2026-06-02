-------------------- MODULE LiveInternalMemoryCheck --------------------
EXTENDS LiveInternalMemory

CONSTANT MyNoVal  

MySend(p, d, miOld, miNew)  == miNew = [miOld EXCEPT ![p] = d]
MyReply(p, d, miOld, miNew) == miNew = [miOld EXCEPT ![p] = d]
MyInitMemInt == {[p \in Proc |-> MyNoVal]}

FailingProp == \A p \in Proc : (ctl[p] = "rdy") ~> (ctl[p] = "busy")

=============================================================================
