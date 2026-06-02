------------------------------ MODULE RHClock2 ------------------------------
EXTENDS HourClock, Channel

ASSUME Data = 1..12

TypeInvariant ==
    /\ hr   \in 1..12
    /\ chan \in [val : Data, rdy : {0,1}, ack : {0,1}]

Init == HCini /\ ChanInit

Tick ==
    /\ chan.rdy = chan.ack
    /\ HCnxt
    /\ UNCHANGED chan

Reset == \E v \in Data : Rcv(v) /\ hr' = v

UserSend == \E v \in Data : Send(v) /\ UNCHANGED hr

Next == Tick \/ Reset \/ UserSend

Spec2 == Init /\ [][Next]_<<hr, chan>>

==============================================================================
