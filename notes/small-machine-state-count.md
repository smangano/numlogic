# Why three states matter

**An $n$-state scanning machine widens an input by at most $n-2$ wires per tick.** So no two-state machine ever widens an input, every orbit of a two-state machine is bounded, and all two-state machines cycle on every input. Three states are the fewest that can widen. This replaces the computed census of the 72 two-state tables by one proof that needs no enumeration.

Lean: [SmallMachineStateCount.lean](../lean/SmallMachineStateCount.lean) (Std only, standard axioms).

## The argument

The only hypothesis is that the machine sends finite inputs to finite inputs: from every state, a run of false wires eventually emits only false (`Finitary`).

1. **Silence after $n-1$ false wires** (`silent`). Follow the states $p_0,p_1,\dots$ visited on false wires. Among $p_0,\dots,p_n$ two are equal, say $p_a=p_b$ with $a<b\le n$, and the sequence is periodic from $p_a$ on. If a one were emitted at false wire $j\ge n-1\ge a$, it would be emitted again every $b-a$ wires for ever. So everything emitted from false wire $n-1$ on is false.
2. **Width** (`scan_lt`, `widen`). An input below $2^w$ is all false from wire $w$. The scan therefore emits false from wire $w+n-1$ on. Dropping the bit emitted at wire 0 leaves a number below $2^{w+n-2}$.
3. **Two states** (`two_states_narrow`, `two_states_cycle`). With $n=2$ the tick of an input below $2^w$ is below $2^w$. The orbit stays below $2^w$ and repeats by the pigeonhole principle.
4. **Sharpness** (`chain_tick`, `three_states_widen`). For every $n\ge2$ the machine `chain n` sends the input 1 to $2^{n-2}$: a true wire resets to state 0, false wires walk up to state $n-1$, and state $n-2$ alone emits a one. With $n=3$ it sends 1 to 2.

In words: to write above the top of the input a machine needs the state it is in when the input ends, a second state that writes the one, and a third that is silent. The drop of the low wire pays for the first of these.

## What the Lean file defines

`Machine n` is a table `Fin n × Bool → Fin n × Bool`. `scan` is defined on natural numbers, low wire first, and `tick` drops the low bit, as in `SmallMachineSlow`. The flush on false wires is cut after $n-1$ bits; `flushTo_stable` proves that later bits are all false. `scan_testBit` and `tick_testBit` prove that output wire $i$ of a tick is the bit emitted at input wire $i+1$ of the wire-by-wire scan, so the numerical definition is the scan of the paper.

The theorems hold for every starting state. The file is not yet linked to the base-six table codes of `SmallMachineSlow`, which fix three states.

## What it does not say

Widening is necessary for an escaping or open machine and far from sufficient. Among the 4,176 three-state tables, 3,312 cannot widen and 864 can (computed, not in Lean). All 398 escaping and nine open tables are among the 864, and so are about 457 tables that cycle.

Check: from `lean/`, run `lean SmallMachineStateCount.lean` with Lean 4.29.0 (about two seconds).
