# Which matrix does an entry query compute?

This source review compares the [entry algorithm](../proof/random_access.tex)
with the Boolean functions in Lean. It covers sufficiently large admissible
dimensions. It gives a bit algorithm for evaluating those functions without
claiming a bound on time spent by the Lean runtime.

## Field choices for the fast and reference algorithms

The fast construction uses polynomial-time field construction and linear
algebra. Fix all choices once as functions of the dimensions, including the
order of prime factors, row reduction pivots, basis vectors, root choices,
node labels, and sign search ties. An entry query and a full printout must
use these same choices. In particular the scalar field, its binary
coordinates, the labels of the two pencils and the two input encodings
must be fixed before specifying the row or column of interest.

The reference functions use the first valid binary reduction in increasing
word order, prescribed embeddings and power bases. For the samplers,
[shortTable and longTable](EntryAlgorithmColors.lean) select
[canonical](SlopeAlgorithmField.lean). The
[modulation](EntryAlgorithmCubic.lean) and the
[pencils](PencilAlgorithmTower.lean) also use the reference binary fields.
The analytic estimates allow many choices. Equality of matrix entries
requires additional information.

The [two finite machines](README.md#the-two-machine-theorems) in
Appendix F.5 use the reference field algorithms with a different
frame selection. [WordFrameChoice](WordFrameChoice.lean) selects the
least complete second family passing the tests. The RIP proof for
those tables is [WordFamily](WordFamily.lean). The equality between
the direct and histogram algorithms discussed below concerns the
reference family alone.

### A change of basis that changes a whole column

Take a full-degree element \(\alpha\) of the cubic field of odd binary
degree \(\nu\). In one construction use the power basis starting with
\(1,\alpha,\ldots\). In the other, replace only the basis element
\(\alpha^{17}\) by \(\alpha^{17}+1\). This elementary basis change fixes
the code for \(1\). Both bases can be built in polynomial time using
the full-degree selection argument in the manuscript. Keep every other
field, search, index and sign convention fixed.

Set the concatenated input \((X,z)\) to the word with bit \(1\) set and all
other bits zero, numbering from zero. Both padded triples are
\((\alpha,0,0)\). The cubic gives \(\alpha^{17}\), with respective codes
\(2^{17}\) and \(2^{17}+1\). Since \(100E>17\), only the constant
coefficient of the sign polynomial is nonzero. Its low bit differs at
every evaluation point. Thus the whole modulation matrix for this
\((X,z)\) changes sign. The frame and middle factors stay fixed, so all
entries of each such column change sign. Both dimension rules preserve
these columns in the first complete base copy. At least one of the two
permitted fast choices must differ from any given reference family.

## Conventions for reproducing the reference signs

Indices below start at zero. A tuple is ordered with the first component
most significant. A vector of base-\(b\) digits represents
\(\sum_i x_i b^i\). These two conventions serve different purposes.

| Part | Choice in the reference function |
| --- | --- |
| [Rows and columns](EntryAlgorithmIndex.lean) | Rows have the frame row followed by \((v_1,v_2,v_3)\) and the modulation row. Columns use \((a,s,\tau,x_1,X,z,l,i)\), with frame index \(i\) varying fastest. |
| [Frame](SignAlgorithmTable.lean) | The high \(40j\) bits of \(a\) give the batch, the low \(40j\) its position. Both labels use their integer codes in the \(46j\)-bit scalar phase field. The first sign array minimizes the worst rational score with the earliest candidate winning ties. The second search processes groups in increasing pair order and locks signs in row, block, coordinate order, choosing the negative sign on ties. |
| [Restricted frequency](EntryAlgorithmFrequency.lean) | Split \(X\) into \(b\) consecutive blocks and pack \(\sum_{i=0}^{b-1}a^{2i}X_i\) with the first scalar in the low bits. The long sampler packs the full vector. |
| [Two seeds](SlopeAlgorithmRun.lean) | Use quotient and remainder by \(J\) in the short sampler and by \(J^3\) in the long one. This gives seed ranges \(J\times J\) and \(J^4\times J^3\). Reuse the same pair at every step. |
| [Evaluations](SlopeAlgorithmEval.lean) | Pad high bits by zeros. The low block is the constant coefficient. The node has the integer code of the corresponding seed component. |
| [Slope](SlopeAlgorithmLengths.lean) | The least \(n>1\) with \(2n\ge m'\) and \(3\operatorname{minFac}(n)>5120000\) gives the next degree. The two lengths are \(\lfloor e m'/200\rfloor\) and \(\lfloor\lambda/20480000\rfloor\). The low half is \(x\), the high half \(y\), and \((y+u)/(x+v)\) gives zero for zero denominator. Keep the low output bits. |
| [Modulation](EntryAlgorithmModulation.lean) | Concatenate \(X\) then \(z\), pad on the high end, evaluate the cubic and retain the first \(224\) blocks of \(100E\) bits in increasing coefficient order. Use coordinate zero of the evaluation and the binary Walsh dot product. |
| [Resize](ResizeAlgorithmWalsh.lean) | High bits select the extra Walsh factor, low bits the original indices. Repeat rows modulo the enlarged row count. The prescribed-column prefix lies in range. Boolean true gives \(+1/\sqrt M\) with the final row count \(M\). |

The restricted dual needs special care. The relevant equality is
[restriction_eq](EntryAlgorithmFrequency.lean). In the analytic data the
chosen equivalence must be the same one used in the color label.
[Checks.label and Checks.entry](EntryAlgorithmData.lean) express the
two comparisons to check after changing this interface. An arbitrary
equivalence obtained by counting the dual suffices for a list bound, but
can change which color the program reads.

## Uniformity of the ingredients

* [FirstWords and SecondWords](SlopeAlgorithmRates.lean) quantify over
  every valid field library and every input, seed and output bijection of
  the stated sizes. [fromTensor_valid](SlopeAlgorithmTensor.lean) accepts
  certified basis products for every positive degree. These results cover
  different field constructions for the sampler. The fixed Boolean entry
  still calls the reference library.
* Each [pencil](PencilAlgorithmGround.lean) needs a compatible tower
  \(K\to F\to L\to E'\), with \(F\to E'\) the composite through \(L\).
  Both pencils return matrices over the same \(K=\mathbb F_Q\) acting on
  the same \(V\). The two towers may choose different relative generators,
  embeddings and coordinate isomorphisms. Within a pencil the trace
  adjoint must be computed from its own coordinate isomorphism. A common
  top field and common full-degree element also work for the fast route.
* The [cubic estimate](EntryAlgorithmCubic.lean) uses an injective binary
  linear input map, a surjective coefficient projection and a nonzero
  binary functional. Changing a binary basis preserves these hypotheses.
  The Boolean implementation specifies particular maps.

## Bit costs

The following costs supplement the [sampler counts](ACCESS_COST.md)
and [frame counts](FRAME_COST.md).

1. In a binary field of degree \(s\), a dense basis-product tensor uses
   \(s^3\) bits. One product can be accumulated with \(O(s^3)\) binary
   operations by scanning the tensor. The repeated-squaring inverse
   uses at most \(2s\) products, including the zero-input convention.
   [SamplerBudget.counts](AccessCostSampler.lean) gives 44,592 setup
   slots and at most \(71348d+26754\) field operations for both samplers.
   All degrees are eventually at most \(d\). The bounded-gap degree
   search, rational floor calculations, digit extraction and packing
   also take polynomial time in \(d\). The 4,459 rational rate steps
   are independent of the dimension.
2. In the fast field construction each intermediate binary degree is
   \(O(d^2)\). To extract a relative basis from binary subfield bases,
   greedily add a vector if multiplying it by a binary basis of the
   smaller field increases the binary span. Each accepted vector adds
   the full smaller degree. Compute trace pairings by successive
   Frobenius powers and solve for the dual vectors and the adjoint by
   linear systems. Solve for the coefficients in the powers of
   \(\theta\) by expanding scalars in a binary basis. There are
   \(m_i^2\) polynomials with \(2m_i\) coefficients apiece and
   \(m_i\le m\le d\). Only the requested two nodes are evaluated.
   No step requires enumerating all \(H_i\) nodes.
3. In the reference search a degree-\(s\) reduction and its law tests
   use at most \(6(2^s)^4\) candidate and law pairs. In a relative
   extension \(L/F\) of degree \(r\) a coefficient vector has
   \(|F|^r=|L|\) possibilities. The [adjoint](PencilAlgorithmChange.lean)
   searches \(q\) vectors for each of \(m\) standard columns and
   checks \(q\) input vectors per candidate. The
   [two-pencil bound](PencilCostBounds.lean) of \(114q^8\) counts
   predicate cases for the specified shared search schedule. Each
   test still needs arithmetic, data movement and conversions.
   Materializing the selected embeddings, coordinates and packed
   intermediates keeps the total within \(q^{O_D(1)}\) bit operations.
   Even sequential scans of these finite tables preserve this coarse
   polynomial bound.
4. Use packed word arithmetic throughout. The
   [packed product and reduction](SlopeAlgorithmField.lean) agree with
   the reference operations. [preparedFirst_eq and preparedSecond_eq](PencilCost.lean)
   justify evaluating the same pencils with precomputed data.
   [Arithmetic.power](PencilCostArithmetic.lean) iterates once per unit
   of the exponent. Its equality theorem permits repeated squaring
   instead. The cost of directly evaluating curried vector operations,
   finite-type instances and search lists in Lean is outside this argument.
5. The mixed-radix conversions, two dot products for Walsh parity where
   applicable, restricted frequency, middle phase and absolute traces
   use polynomial work on \(O(d)\)-bit indices and arrays of polynomial
   length. The tensor part of the frame has \(J\) Walsh factors. Save
   both frame tables once per bulk printout. Their retained size is at
   most \(2J^{25}\) bits, allowing even a sequential scan per sign.
   An exact sign and \(M\) specify the answer. Optional numerical
   precision \(p\) adds polynomial work in \(p+\log M\).

For the fast choices this gives \(2^{O(J^{11})}d^{O_D(1)}\) including
frame setup and \(d^{O_D(1)}\) per sign once the frame has been stored.
[transfer and amortized](AccessCost.lean) convert a supplied charge
inequality into dimension bounds. The finite-search counts alone give
no such charge inequality. The sharper access claims use the fast choices.

For the reference functions, [Appendix F.3](../proof/random_access.tex)
preserves the first selected word using binary rank tests and unique linear
solutions. The [field proof](ReferenceFieldRing.lean) characterizes valid
reductions by the squaring map. The [search cost](ReferenceFieldCost.lean)
bounds the number of coordinate writes and pivot inspections by
\(2^s4s^3\). Prepared sampler values agree by
[preparedLibrary_eq](ReferenceSampler.lean). Keeping only the chosen
maps and coefficients after these tests permits setup in
\(2^{O(J^{11})}+q^2d^{O_D(1)}\) bit operations and queries in
\(d^{O_D(1)}\) thereafter. The full-output bound thus also holds for
the reference functions. These bit bounds use the manuscript argument.

There is a simpler polynomial-time route for prescribed columns and
the iterated logarithm rule. [Direct.table](BasicConstruction.lean)
uses [full frame enumeration](BRUTE_FRAME.md), prepared sampler fields
and two pencil plans. Its signs agree with the reference family.
[Enumeration.selected](BasicEnumeration.lean) bounds the sum of the
specified search-domain sizes and sampler arithmetic calls by \(M^3\).
Each test and every conversion still takes time. Appendix F.4 accounts
for this work and obtains a polynomial bound in the dimensions and
requested precision.
