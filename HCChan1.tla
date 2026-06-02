------------------------------ MODULE HCChan1 --------------------------------
EXTENDS HourClock, Channel

ASSUME Data = 1..12

TypeInvariant ==
    /\ hr   \in 1..12
    /\ chan \in [val : Data, rdy : {0,1}, ack : {0,1}]

Init == HCini /\ ChanInit

Tick == HCnxt /\ UNCHANGED chan

SendTick == HCnxt /\ Send(hr)

RcvHr == (\E d \in Data : Rcv(d)) /\ UNCHANGED hr

Next == Tick \/ SendTick \/ RcvHr

Spec1 == Init /\ [][Next]_<<hr, chan>>

==============================================================================
