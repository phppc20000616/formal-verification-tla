-------------------------- MODULE WriteThroughCacheRdQ --------------------------
(* Part (b): Write-through cache with an extra FIFO queue rdQ on the
   data path from memory to the bus.  Values read from memory are placed
   in rdQ before being loaded into the cache, adding one asynchronous step
   between the memory read and the cache update. *)
EXTENDS Naturals, Sequences

CONSTANTS Proc, Adr, Val, QLen, NoVal
ASSUME (QLen \in Nat) /\ (QLen > 0)
ASSUME NoVal \notin Val

MReq == [op: {"Rd"}, adr: Adr, val: {NoVal}]
      \cup [op: {"Wr"}, adr: Adr, val: Val]

VARIABLES wmem, ctl, buf, cache, memQ, rdQ
vars == <<wmem, ctl, buf, cache, memQ, rdQ>>

TypeInvariant ==
    /\ wmem  \in [Adr -> Val]
    /\ ctl   \in [Proc -> {"rdy","busy","waiting","done"}]
    /\ cache \in [Proc -> [Adr -> Val \cup {NoVal}]]
    /\ memQ  \in Seq(Proc \X MReq)
    /\ rdQ   \in Seq(Proc \X Adr \X Val)

Init ==
    /\ wmem  \in [Adr -> Val]
    /\ ctl   = [p \in Proc |-> "rdy"]
    /\ buf   = [p \in Proc |-> NoVal]
    /\ cache = [p \in Proc |-> [a \in Adr |-> NoVal]]
    /\ memQ  = <<>>
    /\ rdQ   = <<>>

Req(p) ==
    /\ ctl[p] = "rdy"
    /\ \E r \in MReq :
         /\ buf' = [buf EXCEPT ![p] = r]
         /\ ctl' = [ctl EXCEPT ![p] = "busy"]
    /\ UNCHANGED <<wmem, cache, memQ, rdQ>>

Rsp(p) ==
    /\ ctl[p] = "done"
    /\ ctl' = [ctl EXCEPT ![p] = "rdy"]
    /\ buf' = [buf EXCEPT ![p] = NoVal]
    /\ UNCHANGED <<wmem, cache, memQ, rdQ>>

RdMiss(p) ==
    /\ ctl[p] = "busy"
    /\ buf[p].op = "Rd"
    /\ cache[p][buf[p].adr] = NoVal
    /\ Len(memQ) < QLen
    /\ memQ' = Append(memQ, <<p, buf[p]>>)
    /\ ctl'  = [ctl EXCEPT ![p] = "waiting"]
    /\ UNCHANGED <<wmem, buf, cache, rdQ>>

DoRd(p) ==
    /\ ctl[p] \in {"busy","waiting"}
    /\ buf[p].op = "Rd"
    /\ cache[p][buf[p].adr] # NoVal
    /\ buf' = [buf EXCEPT ![p] = cache[p][buf[p].adr]]
    /\ ctl' = [ctl EXCEPT ![p] = "done"]
    /\ UNCHANGED <<wmem, cache, memQ, rdQ>>

DoWr(p) ==
    LET r == buf[p]
    IN  /\ ctl[p] = "busy"
        /\ r.op = "Wr"
        /\ Len(memQ) < QLen
        /\ cache' = [q \in Proc |->
                      IF (p = q) \/ (cache[q][r.adr] # NoVal)
                      THEN [cache[q] EXCEPT ![r.adr] = r.val]
                      ELSE cache[q]]
        /\ rdQ'   = [i \in 1..Len(rdQ) |->
                      IF rdQ[i][2] = r.adr
                      THEN <<rdQ[i][1], r.adr, r.val>>
                      ELSE rdQ[i]]
        /\ memQ'  = Append(memQ, <<p, r>>)
        /\ buf'   = [buf EXCEPT ![p] = NoVal]
        /\ ctl'   = [ctl EXCEPT ![p] = "done"]
        /\ UNCHANGED wmem

vmem ==
    LET f[i \in 0..Len(memQ)] ==
          IF i = 0 THEN wmem
          ELSE IF memQ[i][2].op = "Rd"
               THEN f[i-1]
               ELSE [f[i-1] EXCEPT ![memQ[i][2].adr] = memQ[i][2].val]
    IN  f[Len(memQ)]

MemQWr ==
    LET r == Head(memQ)[2]
    IN  /\ memQ # <<>>
        /\ r.op = "Wr"
        /\ wmem' = [wmem EXCEPT ![r.adr] = r.val]
        /\ memQ' = Tail(memQ)
        /\ UNCHANGED <<buf, ctl, cache, rdQ>>

(* Read at head of memQ: instead of updating cache directly,
   enqueue <<proc, address, value>> into rdQ. *)
MemQRd ==
    LET p == Head(memQ)[1]
        r == Head(memQ)[2]
    IN  /\ memQ # <<>>
        /\ r.op = "Rd"
        /\ memQ' = Tail(memQ)
        /\ rdQ'  = Append(rdQ, <<p, r.adr, vmem[r.adr]>>)
        /\ UNCHANGED <<wmem, buf, ctl, cache>>

(* Dequeue head of rdQ and load value into the cache. *)
RdQDeq ==
    LET p == Head(rdQ)[1]
        a == Head(rdQ)[2]
        v == Head(rdQ)[3]
    IN  /\ rdQ # <<>>
        /\ rdQ'   = Tail(rdQ)
        /\ cache' = [cache EXCEPT ![p][a] = v]
        /\ UNCHANGED <<wmem, buf, ctl, memQ>>

Evict(p, a) ==
    /\ (ctl[p] = "waiting") => (buf[p].adr # a)
    /\ cache' = [cache EXCEPT ![p][a] = NoVal]
    /\ UNCHANGED <<wmem, buf, ctl, memQ, rdQ>>

Next ==
    \/ \E p \in Proc :
         Req(p) \/ Rsp(p) \/ RdMiss(p) \/ DoRd(p) \/ DoWr(p)
         \/ \E a \in Adr : Evict(p, a)
    \/ MemQWr \/ MemQRd \/ RdQDeq

Spec == Init /\ [][Next]_vars

Coherence ==
    \A p, q \in Proc, a \in Adr :
        (NoVal \notin {cache[p][a], cache[q][a]}) => (cache[p][a] = cache[q][a])

=============================================================================
