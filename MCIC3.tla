---------------------------- MODULE MCIC3 ----------------------------
EXTENDS IC3

MCStates == {"s0", "s1", "s2", "s3"}
MCI      == {"s0"}
MCT      == { <<"s0","s1">>, <<"s1","s0">>,
              <<"s2","s3">>, <<"s3","s2">> }
MCP      == {"s0", "s1", "s2"}

MCExtendFrontier ==
  /\ res = "running"
  /\ k < 4
  /\ frames' = Append(frames, P)
  /\ res' = res

MCNext == MCExtendFrontier \/ StrengthenFrame \/ Propagate
          \/ DeclareSafe \/ DeclareUnsafe

MCSpec == IC3Init /\ [][MCNext]_<<frames, res>>

=============================================================================
