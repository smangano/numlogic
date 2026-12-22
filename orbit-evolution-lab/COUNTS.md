# Counting typed programs before search

[M12 feasibility criteria](milestones/M12-programs.md#feasibility-before-m13) · [Implementation](oel/counts.py) · [Tests](tests/test_counts.py)

An exact count answers a narrow question. Given a fixed grammar and a description cost, how many different typed trees could we write? This count includes repeated subexpressions, expressions with the same behavior, and proposals for which the referee lacks a proof rule. Sampling weights, simplification, interpreter limits and proof success are separate measurements.

## What contributes to the count?

Each rule supplies a result type, a node head, a sequence of required child types and a positive integer cost. The head contains the operator and any literal tokens. Children follow it in order. For a fixed result type the head and arity must identify a unique production. Every child has its own independently chosen tree.

For example, consider two bit literals and binary exclusive OR, each costing one. The cost-three trees have an exclusive OR at the root and two literals. Four ordered choices of the leaves give four syntactic programs, even though there are just two possible values. Including the literals, the count **through** cost three is six.

Use the result type for the whole claim when reporting how many proposals fit a bound. Counting the measurement alone omits the surrounding claim and the choices of its parameters. A change to the available helper functions changes the grammar, so compare counts with the same available productions.

## How the count is computed

Write $a_T(n)$ for the number of trees of type $T$ costing **exactly** $n$. No tree costs zero. For a production $r$ with price $p_r$ and required child types $U_1,\ldots,U_k$, sum over positive child costs and then over the productions yielding $T$.

$$
a_T(n)=\sum_{r\,:\,\mathrm{result}(r)=T}
\ \sum_{i_1+\cdots+i_k=n-p_r}\ \prod_{j=1}^{k}a_{U_j}(i_j).
$$

A leaf contributes one precisely at its own price. Every other rule uses only lower costs, so increasing $n$ works even for recursive grammars. For each tree the root determines the production and the children determine a unique cost split. Conversely, each split and choice of child trees gives one legal tree. This proves the recurrence by induction.

The implementation shares coefficient arrays for products of the same type counts. Integer multiplication commutes, so these arrays can be reused even when the order of the child types differs. The multiplicity of productions is retained. Repeating a type twice gives two independently filled slots, with no division by a symmetry factor.

For [the initial grammar](oel/language.py), `counts(RULES, n)["claim"][n]` counts whole claims of cost exactly `n`. Sum that row for the cumulative count through `n`. The independent generator `enumerate_small(RULES, "claim", n)` yields one editable tree at a time for the exact cost.

From the lab directory, check the example with

~~~sh
python3 -B -m unittest discover -s tests -p test_counts.py -v
~~~

The separate enumerator builds trees directly in production order, trying smaller child costs first. It consults no count tables. The tests compare counts with the number of distinct emitted trees on a mixed grammar and check the binary example through cost 400. With $k$ internal nodes, a full binary tree has $k+1$ leaves. The Catalan count of ordered shapes times $2^{k+1}$ independent leaf assignments gives the expected coefficient at cost $2k+1$.
