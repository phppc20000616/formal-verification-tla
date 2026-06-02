# Formal Verification with TLA+

TLA+ specifications, TLC model-checked properties, and TLAPS machine-checked proofs for distributed systems algorithms and protocols.

Developed in COMP_ENG 356 (Formal Methods) at Northwestern University.

## Highlights

- Verified **safety** (mutual exclusion, cache coherence) and **liveness** (no starvation, progress) properties using TLC model checking
- Wrote **mechanically checked proofs** using the TLA+ Proof System (TLAPS)
- Modeled **real-time** and **fairness** constraints in concurrent systems

---

## Specifications

### Mutual Exclusion

| Spec | Description |
|------|-------------|
| `Peterson.tla` / `PetersonBool.tla` | Peterson's two-process mutual exclusion algorithm |
| `PetersonMC.tla` | TLC-checkable model for safety and liveness |
| `PetersonFSIS.tla` | Peterson variant with finite-state inductive invariants |
| `PetersonIC3.tla` | Verification using IC3 / Property-Directed Reachability |
| `peterson_correctness_proof.tex` | TLAPS-verified correctness proof |

### Memory & Cache Protocols

| Spec | Description |
|------|-------------|
| `InternalMemory.tla` / `MemoryInterface.tla` | Formal model of an internal memory system |
| `LiveInternalMemory.tla` | Liveness verification under weak fairness |
| `WriteThroughCache.tla` | Write-through cache protocol specification |
| `LiveWriteThroughCache.tla` | Liveness properties of the cache protocol |
| `WriteThroughCacheBug.tla` | Deliberately buggy variant for counter-example generation |

### Clocks & Real-Time Systems

| Spec | Description |
|------|-------------|
| `HourClock.tla` / `LiveHourClock.tla` | Clock specification with liveness under fairness |
| `RHClock1.tla` / `RHClock2.tla` | Real-time clock refinement variants |
| `HourClockChannel.tla` | Clock combined with a communication channel |
| `RealTime.tla` | Real-time constraint module |

### Communication Channels

| Spec | Description |
|------|-------------|
| `Channel.tla` | Basic communication channel |
| `HCChan1.tla` / `HCChan2.tla` | Half-duplex channel protocol with correctness proofs |

### Additional Algorithms

| Spec | Description |
|------|-------------|
| `DijkstraSelfStab.tla` | Dijkstra's self-stabilizing token ring algorithm |
| `IC3.tla` | Exploration of the IC3 model-checking algorithm |
| `Sort.tla` | Verified sorting algorithm |
| `Euclid.tla` / `EuclidSpec.tla` | GCD algorithm: specification and refinement |
| `FSIS.tla` | Finite-state inductive safety invariants |
| `gcd.py` | GCD in Python, cross-referenced with TLA+ spec |

---

## Machine-Checked Proofs (TLAPS)

| File | Content |
|------|---------|
| `peterson_correctness_proof.tex` | Correctness of Peterson's mutual exclusion |
| `problem3_liveness.tex` | Liveness property proof |
| `BagsTheorems_proofs.tla` | Proofs of bag (multiset) theorems |
| `FiniteSetTheorems_proofs.tla` | Proofs of finite set theorems |
| `NaturalsInduction_proofs.tla` | Natural number induction principle |
| `SequenceTheorems_proofs.tla` | Sequence library proofs |
| `WellFoundedInduction_proofs.tla` | Well-founded induction proofs |

---

## Tools

| Tool | Role |
|------|------|
| [TLA+](https://lamport.azurewebsites.net/tla/tla.html) | Specification language designed by Leslie Lamport |
| [TLC](https://lamport.azurewebsites.net/tla/tools.html) | Explicit-state model checker |
| [TLAPS](https://tla.msr-inria.inria.fr/tlaps/content/Home.html) | Proof system for machine-checked TLA+ proofs |
| [TLA+ Toolbox](https://lamport.azurewebsites.net/tla/toolbox.html) | IDE for TLA+ development |

## Running the Specs

Open any `.toolbox` project in the TLA+ Toolbox, or run TLC from the command line:

```bash
java -jar tla2tools.jar -config <spec>.cfg <spec>.tla
```

To verify TLAPS proofs, install TLAPS and use the Toolbox's proof manager (Ctrl+G on each proof step).
