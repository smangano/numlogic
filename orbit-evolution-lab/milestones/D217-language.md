# D2.17 proof language

[Walkthrough](D217-proofs.md) · [Grammar and fact names](../oel/d217lang.py) · [Public examples](../examples/d2/d217-inputs) · [Lean verifier](../oel/d217lean.py)

## A proof is data

The command `python3 -B -S d2.py proofs --task TASK.json --proposal PROGRAM.json` reads two separate files. A public scanner task contains six `rows` and one `goal` as in [D2.16](D216-gate.md). The additional `{"goal":"clock"}` asks for the general return-time implication from [D2.15](../lean/D215Direct.lean). The compiler sees the statement with no reference proof.

If a host supplies only `rows`, a submission must instead be wrapped as `{"side":"cycles","submission":...}` or `{"side":"escape","submission":...}`. The host then constructs that one exact claim. A side cannot replace an existing goal. This is a public interface check. It does not conceal scanner identities or implement a blind trial.

### A small example

Below is a complete **intermediate lemma** from the clock derivation. It takes an equality of residues and turns it into a divisibility claim.

```json
{
  "name": "cancel",
  "params": [["a","Nat"],["n","Nat"],["g","Nat"],["same","a == (a+n)%g"]],
  "type": "divides(g,n)",
  "proof": [
    ["have","total","Nat.mod_add_div(a+n,g)"],
    ["rw_at","total","-same"],
    ["exact","pair(infer,Eq.symm(Nat.add_left_cancel(total)))"]
  ]
}
```

In words, divide $a+n$ by $g$ with remainder. Replace the remainder by $a$ and cancel that $a$ from both sides. The remaining equality supplies the quotient witnessing divisibility. Lean infers the quotient marked `infer`. The complete [clock proposal](../examples/d2/d217-inputs/clock.json) also supplies the induction that proves the initial equality.

## Program structure

A program has `kind` equal to `proof`, a list `defs`, a list `lemmas` and a final `proof` block. An optional `using` field requests one verified supporting plan. The host owns the final type. The only source of new names is a checked declaration or local binder.

* Each definition contains `name`, `params`, `type` and `value`. Each lemma has the same fields with `proof` in place of `value`. A parameter is a pair of a name and a type expression. Later parameters can refer to earlier ones.
* Names begin with a letter, have at most 40 ASCII letters, digits or underscores, and cannot shadow existing names. The compiler prefixes them with `u_`. There are no forward references, self references or recursive definitions. Recursion in the mathematical argument is available through induction.
* Expressions are strings using Python's expression parser for parentheses and precedence. The program never executes Python expressions. Each accepted node is reconstructed as a Lean expression. Numbers are nonnegative integers below $2^{64}$. Names outside the [explicit fact lists](../oel/d217lang.py) are rejected. For instance `code` denotes the current scanner and `valid` is its checked flush proof.
* Use `+`, `-`, `*`, `//`, `%`, `**`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&`, and `|`. Subtraction on naturals stops at zero. Parenthesize comparisons on either side of a logical connective. Use `fn(A,B)`, `implies(P,Q)`, `iff(P,Q)` and `divides(g,n)` for arrows, implication, equivalence and divisibility.
* `allN(lambda i: ...)`, `someN(lambda i: ...)` and `funN(lambda i: ...)` bind one natural number. `allState` and `allBit` quantify over the scanner states and digits. `pair(...)` builds a Lean constructor. `infer` leaves an argument to Lean's elaborator. `auto` asks `omega` to discharge one arithmetic argument.

### Steps

A proof block is a list of operations. Each operation is a JSON array. The table gives the operation name and its subsequent arguments in order.

| Operation | Arguments | Effect |
| --- | --- | --- |
| `intro` | names | Introduce variables or hypotheses |
| `exact`, `apply`, `change` | expression | Finish the goal, apply a lemma, or change to an equivalent type by reduction |
| `have` | name, expression | Name an intermediate result |
| `have` | name, type, block | Prove a local claim with its own steps |
| `rw`, `simp`, `unfold` | one or more rules | Rewrite, simplify with just the given rules, or unfold named definitions. A leading minus reverses a rewrite. |
| `rw_at`, `simp_at`, `unfold_at` | name, then rules | Operate on a named hypothesis |
| `induct` | variable, new index, hypothesis, zero block, successor block | Ordinary natural number induction |
| `strong` | variable, new index, hypothesis, `null`, step block | Strong induction on all smaller values |
| `cases` | hypothesis name, claim, positive block, negative block | Reason by cases |
| `omega`, `decide`, `rfl`, `assumption`, `constructor`, `left`, `right`, `symm` | none | Fixed Lean operations. Decision uses `decide +kernel`. |

## Plans and composable facts

The D2.16 scanner plans and term format still work. Three additional plan types work on the nine public repetition tasks. Each can be submitted alone or supplied as `using` inside a proof. On a successful fit the latter exposes only the listed local facts. The rest of the proof still has to establish the host goal.

| Plan | Standalone check | Facts available to a proof |
| --- | --- | --- |
| `{"kind":"sketch","reader":[1,2,3,null,4,4,null,null,3,2],"gap":2,"limit":6}` | Fill missing destinations in lexicographic order, check a price and prove repetition | `cost(x)`, `dropCost(x)` for the selected stride and `fitsCost(x)` for the numerical bound |
| `{"kind":"window","gap":4}` | Verify closure of scanner stacks and deduce repetition from nonexpansion | `windowBound(x,n,hx)` takes $x<2^{n+g}$ to a bound $F^g(x)<2^{n+c}$, where $g$ is the gap and $c$ the fitted tail cap |
| `{"kind":"lock","width":5,"period":6}` | Verify a prefix return for arbitrary upper bits, earning only `partial` | `locked(x,hx)` takes $x\bmod 2^k=p$ to $F^t(x)\bmod 2^k=p$ for the recorded prefix, width and period |

Sketches have at most eight states, one or more holes, gap 1 or 2 and at most 32 completions. Windows use gaps 1–4. Locks use widths and periods 1–6 and start each tick in state zero. The search asks that no earlier return of that prefix occurred. It requires independence from the next high bit at **each** tick. It can miss a return that depends on the high bits along the way. The exported theorem asserts only the return.

## Reading the evidence

A `proved` response requires an exact typed theorem, successful Lean module replay and an axiom audit. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A `partial` response certifies a particular lower-level claim. A `miss` is confined to the attempted search. A `rejected` response identifies malformed input or failed proof obligations. `unsupported` describes an unavailable task or method. `resource` records a recognized budget limit with no credit. Toolchain and replay failures invalidate the check.

The proof trace records the submitted declarations, their rendered lines and syntactic references. The references show which earlier names appear. They cannot demonstrate that a lemma is necessary. A failed program's trace also contains later, unchecked lines. A solver's fitted arguments can accompany a failed proof. Always read the final verdict.

The worker uses a 120-second wall limit. A normalized packet is at most 128 KiB and a proof at most 64 KiB. Each group has at most 24 declarations with at most 24 parameters each. Each block has 1–96 operations. Expressions have at most 1,024 characters. The shared structural budget is 4,096 steps and expression nodes, with a depth cap of 32. The independent [explicit term format](D216-gate.md) retains its own limits. Hardening blocks native reduction hooks and audits dependencies before direct term checking.

No user-defined Lean imports, source files, executable metaprograms or arbitrary tactic strings are accepted. This bounded grammar is designed for controlled offline inputs. A fresh process is not a sandbox for untrusted Lean source. Do not pass raw source to the internal compiler helpers.
