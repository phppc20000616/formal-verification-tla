------------------------------ MODULE Channel --------------------------------
EXTENDS Naturals

CONSTANT Data

VARIABLE chan

ChanInit ==
    chan \in {c \in [val : Data, rdy : {0,1}, ack : {0,1}] : c.rdy = c.ack}

Send(d) ==
    /\ chan.rdy = chan.ack
    /\ chan' = [chan EXCEPT !.val = d, !.rdy = 1 - chan.rdy]

Rcv(d) ==
    /\ chan.rdy # chan.ack
    /\ d = chan.val
    /\ chan' = [chan EXCEPT !.ack = 1 - chan.ack]

==============================================================================
