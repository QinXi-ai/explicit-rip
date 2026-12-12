# Access costs and the two dimension rules

The Lean statements use the namespace `ExplicitRIP.RipSize.Algorithm.Access`.
The integer input \(x\) specifies either the number of rows or the number of
columns. In both cases \(M\) denotes the final number of rows. The notation is
\(J=2^{40j}\), \(d=320000E\), and \(\log\) denotes the natural logarithm.

## The cost hypothesis

For a fixed nonnegative integer \(a\), [AccessCostBase.lean](AccessCostBase.lean)
defines the two integer quantities

\[
  S_a(j)=2^{aJ^{11}},\qquad
  T_a(j,E)=S_a(j)d^a.
\]

The names in Lean are `setup` and `charge`.
[AccessCost.lean](AccessCost.lean) proves `transfer` for every integer
charge \(t\) satisfying \(t\le T_a(j,E)\). Applying it to a running time
requires a separate proof of that inequality for the implementation and
cost model in question. The quantities can account for setup on every query.

| Dimension rule | Level \(j\) | Eventual bound on \(S_a\) | Eventual bound on \(T_a\) |
| --- | --- | --- | --- |
| Main | `level x` | \(M^c\) | \(M^c\) |
| Iterated logarithm | `level (Nat.log 2 x)` | \((\log M)^c\) | \((\log M)^{a+c}\) |

The bounds hold for **every real \(c>0\)**, with a threshold depending
on \(a,c\) and the fixed positive dimension multiplier. Choosing \(c=1\)
in the second line gives the integer exponent \(a+1\).
[AccessCostDimensions.lean](AccessCostDimensions.lean) proves both lines
for the actual selected parameters in `selected_main` and `selected_slow`.
For prescribed columns the comparison uses `rows D x` or `Slow.rows D x`.
Both schedules satisfy \(d\le\log M\le4d\).

The proof uses \(J^{11}=2^{440j}\) and `minimum j` \(=2^{448j}\).
Eventually \(a\le c2^{8j}\). The main schedule has
\(M\ge2^{2^{448j}}\), and the slower schedule has
\(\log M\ge2^{2^{448j}}\). For the main schedule the upper bound
\(d\le2^{448j+469}\) also gives \(T_a\le S_{918a}\).
In the slower schedule the factor \(d^a\) is bounded by \((\log M)^a\).

If setup is shared, `amortized` gives a second conditional bound for
the main schedule. With \(n>0\) columns and \(T_a\le M\), the hypothesis
\(t\le T_a+Mn\,d^a\) implies
\(t\le Mn(1+(\log M)^a)\).

## What is counted in the samplers

[SlopeAlgorithmRun.lean](SlopeAlgorithmRun.lean) fixes the seed order, the
successive evaluations and the final low-bit projection. Both seeds are
reused in all \(B=4459\) rounds. [SlopeAlgorithmBudget.lean](SlopeAlgorithmBudget.lean)
defines a list of field degrees and operation counts. Horner evaluation
charges one addition and one multiplication per coefficient. One slope
charges two additions and a division. One sampler on \(N\) bits has
\(1+5B\) field setup slots and at most \(2N+B(8N+3)\) field operations.

For one call to each sampler the input lengths are \(n_0\le d\) and
\(b n_0=d\). [AccessCostSampler.lean](AccessCostSampler.lean) and
[AccessCostFields.lean](AccessCostFields.lean) give these combined bounds.

| Quantity | Bound |
| --- | --- |
| Field setup slots, counting repeats | \(44592\) |
| Binary degree of each slot | \(1\le s\le d\) |
| Additions, multiplications and divisions together | \(71348d+26754\) |
| Bits for separate basis-product tensors | \(44592d^3\) |
| Candidate and law pairs in the reference search | \(44592\cdot 6\cdot (2^d)^4\) |

The last line counts tests, each of which requires arithmetic.
`SamplerBudget.reference_polynomial` bounds this count by \(267552M^2\)
when \(2^{2d}\le M\). If one setup costs at most \(P\) and one field
operation costs at most \(Q\) for all relevant degrees, then
`SamplerBudget.charge_le` bounds the bill by
\(44592P+(71348d+26754)Q\). The theorem `selected_sampler` supplies
the required call bounds at both schedules for the sampler multiplier.

## Matching the field presentation to the access bound

[SlopeAlgorithmTensor.lean](SlopeAlgorithmTensor.lean) accepts any certified
multiplication tensor. It stores the \(s^2\) pairwise basis products as
\(s\)-bit words. Repeated squaring evaluates the inverse using at most
\(2s\) field multiplications, with inverse zero defined as zero.
[SlopeAlgorithmField.lean](SlopeAlgorithmField.lean) supplies an executable
reference choice by enumerating up to \(2^s\) reduction words. Each trial
tests the field laws on tuples of at most three words. The packed tests
are equivalent to those in [BinaryCost.lean](BinaryCost.lean).

The [reference field test](ReferenceField.lean) has the same first
passing reduction as this exhaustive law check. Squaring must be
injective with a one-dimensional fixed space. The
[elimination proof](ReferenceFieldElimination.lean) and
[cost recurrence](ReferenceFieldCost.lean) give at most \(4s^3\)
coordinate writes and pivot inspections per trial in the stated model.
The [prepared sampler library](ReferenceSampler.lean) therefore has
the same values. This still permits \(2^s\) trials. The bound suffices
for polynomial time in the matrix dimensions.

[Appendix F](../proof/random_access.tex) gives the remaining bit-cost
arguments. Sections F.1 and F.2 use prime-degree extensions and
Frobenius fixed spaces for the fast entry bounds. Section F.3 preserves
the reference choices by using linear algebra to accelerate each test.
Section F.4 gives an alternative direct polynomial algorithm for the
iterated logarithm rule, with [a bound on the finite domains](BasicEnumeration.lean).
The call-list theorems do not measure Lean execution time.

## Limits for the slower schedule

[SlowResize.lean](SlowResize.lean) uses the same Boolean base family as
the main schedule. The selected level changes, while the exponent
continues to use the full bit length of \(x\). For each prescribed side
[AccessCostLimits.lean](AccessCostLimits.lean) proves `Slow.signed_limits`
under the base family's restricted isometry estimate. Both dimensions
diverge, \(n/M\) tends to infinity, \(M/n\) tends to zero, and the
distortion bound \(8(2C+1)(\log\log M)^{-1/224}\) tends to zero.
The same normalized sign matrices eventually have unit column norms and
distortion at most \(1/2\) on all complex inputs with at most
\(\lceil M^{2/3+10^{-5}}\rceil\) nonzero coordinates. The prescribed-column
version also gives a power of four as row count.
[The final theorem](RipSolution.lean) discharges the base estimate for
the four reference programs and proves exact dyadic entries on both
prescribed-column families. These limits are independent of the
running-time analysis.
