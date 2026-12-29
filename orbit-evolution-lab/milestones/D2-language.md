# D2.1 · Programs that carry state and reuse definitions

[Orbit Evolution Lab](../README.md) · [Interpreter](../oel/d2lang.py) · [Tests](../tests/test_d2lang.py) · [Countdown control](../experiments/countdown/README.md)

An OEL program takes a word of bits and computes a value. It can call a previous definition, apply an operation once per bit or repeat a computation a bounded number of times. The state carried through those operations can itself be a word, a number, a truth value or a combination of these.

This is a language for proposing measurements and predicates. Evaluating one program on samples gives observations. A proof requires a separate check. The [D2.2 producer](../oel/d2proof.py) currently handles a smaller fragment of the language.

## A worked example

Suppose we want the positions at which a bit changes, relative to a starting bit of zero. Use a pair to remember the previous bit and the sequence of changes so far. Define a comparison once and call it from the update. Run this from `orbit-evolution-lab/` with Python 3.

~~~python
from oel.d2lang import evaluate, inline, validate

program = {
    "defs": [
        {"name": "changed", "params": [["x", "bool"], ["y", "bool"]],
         "body": ["xor", ["var", "x"], ["var", "y"]]},
        {"name": "step", "params": [["s", ["pair", "bool", "word"]], ["b", "bool"]],
         "body": ["pair", ["var", "b"],
                  ["cat", ["snd", ["var", "s"]],
                   ["single", ["call", "changed", ["fst", ["var", "s"]], ["var", "b"]]]]]}
    ],
    "body": ["fold", ["input"], ["pair", ["bool", False], ["word", []]], "step"]
}
trace = []
assert validate(program) == ["pair", "bool", "word"]
assert evaluate(program, [True, True, False, True], trace=trace) == [True, [True, False, True, True]]
print(inline(program, "step"))
for event in trace:
    print(event)
~~~

Words are always listed **low bit first**. For the integer 11, written 1011 in binary, the evaluator sees 1, 1, 0, 1.

| Index | Input bit | Previous bit | Change mask after the step, in scan order |
|---:|---:|---:|---|
| 0 | 1 | 0 | 1 |
| 1 | 1 | 1 | 10 |
| 2 | 0 | 1 | 101 |
| 3 | 1 | 0 | 1011 |

The program is JSON data. The Python example uses Python's `True` and `False`. A JSON file uses `true` and `false`. All identifiers and operations are strings. The interpreter resolves them against the checked definitions and a fixed set of primitives. Programs cannot invoke external code or inspect a scanner.

## Type and scope rules

The root has exactly two fields, `defs` and `body`. A definition has exactly `name`, an ordered list `params` of name/type pairs, and an expression `body`. Identifiers start with an ASCII letter or underscore, followed by letters, digits or underscores, with at most 32 characters in total. Function names are unique. Parameter names must be distinct within their definition.

The types are `"int"`, `"bool"`, `"word"` and `["pair", A, B]` for any supported types A and B, including nested pairs. Integers are signed. Booleans never pass as integers. A word is a list of booleans whose explicit length is preserved, including high zeros. For numerical experiments the caller can send the canonical word with no high zeros and the empty word for zero. A result pair is returned as a two-element list. Use the inferred type to distinguish it from a two-bit word.

The interpreter validates every definition and both branches of every conditional before evaluating. Only the root body has direct access to the input. A function receives all its data as parameters and can use only earlier functions. This rules out self-reference and mutual recursion. The result type of each definition is inferred.

| Expression | Result |
|---|---|
| `["int", n]`, `["bool", b]`, `["word", bits]` | A literal of the indicated type |
| `["input"]`, `["var", name]` | The input word, or a local parameter |
| `["call", name, ...args]` | The result of the named function on evaluated arguments |
| `["if", test, a, b]` | Evaluate the selected branch only. The test is Boolean and the branches have the same type. |
| `["pair", a, b]`, `["fst", p]`, `["snd", p]` | Form a pair or select a component |
| `["fold", word, seed, name]` | Apply the named function to the state and each bit in order. Its inputs have types S and bool and its output has type S, the type of the seed. |
| `["repeat", n, seed, name]` | Apply the named function to state S and integer index 0 through n−1. The result must have type S. A nonpositive n leaves the seed unchanged. |

All other expressions use `[operator, ...operands]` with eager evaluation.

| Operators | Arguments and result |
|---|---|
| `add`, `sub`, `mul`, `max`, `mod` | Two integers give an integer. Remainder uses the absolute value of the divisor and returns zero for divisor zero. |
| `lt`, `le`, `eq` | Integer order, or equality on two values of the same type, gives a Boolean. |
| `not`, `and`, `or`, `xor` | One Boolean for negation, two for the other Boolean operators |
| `digit`, `single` | A Boolean becomes 0 or 1, or a word of length one, respectively. |
| `length`, `at` | The length of a word, or the bit at a zero-based integer index. Negative and out-of-range positions read as false. |
| `cat`, `slice` | Concatenate two words in scan order, or slice a word using integer start (inclusive) and end (exclusive) clipped to its length and zero. |

## Evaluation and limits

- `validate(program)` returns the type of the root body.
- `inline(program, name)` expands ordinary calls within that definition, substituting actual expressions for parameters in their original scope. It leaves references to iteration steps intact. It charges each copy during expansion. It is a symbolic operation, and can run out of space on a compact program that the interpreter can evaluate.
- `evaluate(program, bits, trace=events, limits=...)` returns the value. Both keyword arguments are optional. Supply a list to collect one entry per completed fold or repeat step, including nested iterations in completion order. Each entry records `op`, `name`, `index`, `before`, `arg` and `after`. A failed evaluation appends nothing.

There are at most 24 definitions, 8 parameters per function, 6 nested pair levels and 48 levels of expression nesting. Syntax uses a 512-unit limit, counting expression nodes, definitions, parameters and each literal word bit. Integer literals have at most 64 magnitude bits. The same node and depth limits apply separately to inlining, including substitution work. Evaluation depth is limited to 128.

The default run limits can be reduced for a call, for example with `limits={"steps": 100}`. Each invocation starts with fresh counters.

| Key | Maximum | Charged for |
|---|---:|---|
| `steps` | 65,536 | Every expression evaluated, including repeated visits |
| `bits` | 4,096 | Maximum word length or integer magnitude bit length |
| `allocation` | 1,048,576 | Sum of expression result sizes in bits, charging each scalar or word at least one and adding the sizes of pair components |
| `trace` | 4,096 | Recorded iteration steps when a trace is requested |

Invalid input raises `ValueError`. A budget failure raises `ResourceLimit`, a subclass of `ValueError`. Neither is a counterexample. These are interpreter safeguards, separate from any future search policy or measure of mathematical value.

Run the focused tests with `python3 -B -m unittest discover -s tests -p test_d2lang.py -v`.
