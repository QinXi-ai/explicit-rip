# Exhaustive frame generation for the Slow schedule

[BruteFrame.lean](BruteFrame.lean) gives an exhaustive evaluator for the
same signed frame as the histogram implementation. [BruteFrameGrid.lean](BruteFrameGrid.lean)
also counts the generation of both lattice grids. The theorems concern
finite enumerations and the selected dimensions. The bit-operation
argument below describes a direct loop implementation. The
[counter machines](README.md#the-two-machine-theorems) use a separate
frame search, so the equality of outputs here concerns the direct
and histogram implementations.

## Equality of the outputs

`Brute.scan` sums pairs consisting of an integer loss and one visit.
It tries every full sign matrix, including dummy bits at already fixed
positions, and every full mask. `Brute.scan_eq` identifies its first
coordinate with `SignAlgorithm.count` via `count_correct`. Both children
at each greedy decision thus have the original scores, with the same
tie rule. `Brute.collect_eq` proves equality of the entire family.
`BruteFrame.generate_eq` identifies both saved tables, and
`BruteFrame.cached_entry` identifies every resulting frame entry for
\(j\ge4\).

## Exact count

Write \(J=2^{40j}\), \(Q=K=J^2\), \(L=J^7\), \(r=J^4\), \(m=Lr\),
\(N=2^{444j}\). Let \(B_s\) count integer vectors of dimension \(s\)
with squared norm at most \(64s\). Each block is absent or carries one
of \(B_r\) lattice points. An absent block and a block with the zero
point count separately. Thus `Brute.trials_eq` gives
\(T=(1+B_r)^{2L}\) support and vector choices for an ordered pair.

With \(g\) earlier groups, one objective call visits exactly
\(2^{Nm}(B_m+gT2^{L^2})\) individual tests. Each new group uses
\(2Nm\) calls. Summing \(g=0,\dots,Q-1\) counts every pair once.
The first-stage minimum evaluates two ternary objectives per candidate.
Together `BruteFrame.tests_eq` and `BruteFrame.tests_bound` give

\[
 V=2\cdot2^{JK}3^K+
       2Nm\,2^{Nm}\left(QB_m+\binom Q2 T\,2^{L^2}\right)
 \le 2^{272J^{23}}.
\]

Precompute and reuse both grids. At each depth in dimension \(s\),
the generator tries \(16s+1\) coordinates per surviving prefix.
`extensions_le` includes points rejected by the norm cut. For the
actual list of \(s\) coordinates the total \(E_s\) satisfies

\[
 E_s\le s(16s+1)2^{130s}\le 2^{147s+1}.
\]

The combined count is \(S=V+E_m+E_r\). For \(j>0\),
`BruteFrame.setup_le` proves \(S\le 2^{QNm}V\). The large factor
counts all simultaneous choices of every group matrix. It is slack in
the bound. The evaluator itself searches one group at a time.

## Conversion to final dimensions

For any fixed positive multiplier \(D\), set \(j=\mathrm{Slow.level}(x)\),
\(E=\mathrm{Slow.exponent}(D,x)\), \(d=320000E\), \(q=2^d\).
`BruteFrame.room` derives \(J^J\le d\) from the slower schedule's margin
and tightness. For each fixed \(a,b\in\mathbb N\), the following hold
for all sufficiently large \(x\).

* `BruteFrame.selected_polynomial` gives \((2^{QNm} V)^b d^a \le q\).
* `BruteFrame.selected_setup` gives \(S^b d^a \le q\).
* `BruteFrame.selected` gives \(q^2 \le x\),
  \(q^2\le\mathrm{Slow.rows}(D,x)\), and
  \(q^2\le\mathrm{Slow.columns}(D,x)\).

A direct implementation enumerates bit strings, masks, supports and
tuples by counters. Each individual Gram or cross score uses polynomially
many integer operations in \(J\), with coordinates bounded by \(8m\)
or \(8r\). A running violation count needs at most \(272J^{23}+1\)
bits. The first-stage rational comparison has numerator at most \(K^3\)
and denominator at most \(K^2\) for nonempty supports. Arrays for prior
groups use \(QNm\) bits. Sequential scans of saved grids and quadratic
deduplication of raw extensions add a fixed polynomial factor in \(S\)
and \(d\). Hence this implementation takes \(O(S^b d^a)\) bit operations
for some fixed \(a,b\), which is \(O(q)\) and polynomial in either
prescribed output size. This conclusion uses the Slow schedule and
applies to the auxiliary frame.

## Small execution checks

[BruteFrameSmoke.lean](examples/BruteFrameSmoke.lean) checks both values and
counts on tiny inputs. Its one-bit case gives 2,626 visits with either
a fixed or a free bit. A two-group run gives 2,728 visits. In dimension
two, 792 extensions yield 405 surviving lattice points. These examples
exercise the loops outside the asymptotic hypotheses.
