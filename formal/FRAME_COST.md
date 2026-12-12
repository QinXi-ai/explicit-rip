# Cost of the auxiliary sign frame

The frame can be prepared in \(2^{O(J^{11})}\) bit operations. The two
saved sign arrays occupy at most \(2J^{25}\) bits. A query using these
arrays takes \(J^{O(1)}\) bit operations, even with sequential table scans.
The storage bound concerns the retained signs. The search can use more
temporary memory.

The entry theorem is [frameBit_spec](SignAlgorithmFrame.lean).
It identifies the Boolean output with the normalized entry of a single
certified frame for every row and column. The cost results culminate in
[SignAlgorithmAccess.lean](SignAlgorithmAccess.lean). Lean verifies
the search recurrences, the test counts, the histogram bounds and the
numerical inequalities below. The bit-operation analysis uses an explicit
implementation of the finite loops described here. These counts refer
to the histogram algorithm. The [finite instruction tables](README.md#the-two-machine-theorems)
use a separate search for a complete family of signs.

## Parameters

Use the notation of [the frame proof](../proof/frame.tex) and write \(m\)
for its \(m'\) throughout this note. For \(j\ge4\) the dimensions are

\[
  J=2^{40j},\quad Q=K=J^2,\quad L=J^7,\quad r=J^4,\quad
  m=Lr=J^{11},\quad N=2^{444j}\le J^{12},\quad h=2^{46j}\le J^2.
\]

The \(Q\) groups are the batch-position pairs. Every second-seed matrix
has \(N\) rows and \(m\) columns. In the equations below \(e\) counts
mask edges, and \(\ell=1+\lceil\log_2 L\rceil\).

## First seed

[firstSigns](SignAlgorithmFirst.lean) minimizes the worst exact rational
score. [ternary_eq](SignAlgorithmTernary.lean) proves that the three
options per coordinate, absent, negative and positive, give the same
maximum as all support and sign pairs. The empty support has score zero.
For a nonempty support of size \(s\) each unnormalized Walsh sum has
absolute value at most \(s\). For squared scores \(a_y\) the sum of the
largest \(K\) is

\[
    \sum_{t=0}^{s^2-1}\min\{K,\#\{y:a_y>t\}\}.
\]

[le_topSum and topSum_attained](SignAlgorithmTop.lean) prove both
directions of this identity. Dividing by \(Ks\) gives the squared
normalized score. The numerator is at most \(K^3\), and the denominator
is at most \(K^2\) by [first_sizes](SignAlgorithmCalls.lean). Thus exact
cross multiplication and the level counts cost a polynomial in \(J\)
per signed support. No logarithm is evaluated during minimization.
[firstSigns_tests](SignAlgorithmFirst.lean) proves the bound
\(121(1+\ln K)\), and [firstTable_threshold](SignAlgorithmTable.lean)
proves the Boolean test and all inequalities at the manuscript threshold
\(256(1+\lceil\log_2 K\rceil)\).

The count-annotated minimum in [compared_eq](SignAlgorithmCalls.lean)
returns the same array and counts two objective evaluations per candidate.
The bound on signed-support visits is
\(A=2\cdot2^{JK}3^K\le2^{4J^3}\).

## Second seed

[count](SignAlgorithmCounts.lean) evaluates two families of integer
histograms for a partial matrix. It includes every support pair \(P,S\)
with sizes \(p,q\), zero-pads their vectors, and counts all edges of
the full mask. Restricting to masks inside \(P\times S\) recovers the
required tests. The expected number of individual violations is below
\(1/4\) for the Gram tests and below \(1/4\) over all prior matrices for
the cross tests by [meanGram](SignAlgorithmMeanGram.lean) and
[meanAll](SignAlgorithmMeanCross.lean).

At each fixed sign both dummy choices still contribute their multiplicity.
The denominator stays \(2^{Nm}\). [Correct.split](SignAlgorithmConditional.lean)
shows that the two child counts sum to twice the parent count. Choosing
the smaller, with a negative sign on ties, yields zero violations at the
terminal node by [search_zero](SignAlgorithmGreedy.lean).
[counted_search](SignAlgorithmCalls.lean) counts \(2Nm\) whole-objective
evaluations per group, and [order_length](SignAlgorithmAccess.lean)
counts \(Q\) groups.

### Integer scores

The [Gram comparison](SignAlgorithmGram.lean) uses
\(a=\sum_n(\mathcal Z_{n,:}z)^2-N\|z\|^2\), where \(\mathcal Z\)
is the unnormalized sign matrix. The [cross comparison](SignAlgorithmCross.lean)
uses \(b=64rN\Xi\). The two acceptance inequalities are

\[
 a^2\le(64m\cdot256)^2Nm,\qquad
 b^2\le(64r\cdot256)^2Ne\big((p+q)r+e\ell\big).
\]

Every coordinate of a dimension-\(d\) lattice point has absolute value at
most \(8d\). The Gram linear scores are bounded by \(8m^2\). For a single
mask row, each of its \(Nr\) coefficients is bounded by
\(W=8r\cdot L\cdot r\cdot8r\). The edge count is an independent histogram
index. The following bounds apply to the merged tables.

| Histogram | Absolute score bound \(D\) | Number of bins | Total multiplicity |
|---|---|---|---|
| [Gram](SignAlgorithmGramSize.lean) | \(N(8m^2)^2+64Nm\) | \(2D+1\) | \(2^{Nm}\) |
| [One mask row](SignAlgorithmMaskSize.lean) | \(NrW\) | \((2D+1)(L+1)\) | \(2^{L+Nr}\) |
| [Full mask](SignAlgorithmMaskSize.lean) | \(LNrW\) | \((2D+1)(L^2+1)\) | \(2^{Nm+L^2}\) |

[int_combine](SignAlgorithmIntSize.lean) and
[pair_combine](SignAlgorithmPairSize.lean) apply to any intermediate
list of independent factors. The score bounds add and the multiplicities
multiply. A bin count is at most the total multiplicity.
[count_bits](SignAlgorithmCountSize.lean) also bounds the integer passed
to the greedy comparison. With \(g\le Q\) earlier groups it fits in

\[
     g+2L+260m+Nm+L^2+2\ \le\ 267J^{23}
\]

bits by [countBits_bound](SignAlgorithmBudget.lean). This is why the
factor \(2^{L^2}\) affects the bit lengths while a mask row needs only
\(2^L\) choices.

### Enumeration and the bit-operation bound

[prefixes](SignAlgorithmNet.lean) tries integers from \(-8d\) to \(8d\)
and discards vectors of squared norm above \(64d\) at every depth.
Zero extension injects each depth into the final lattice. Put \(B\)
equal to the number of dimension-\(m\) lattice points. Let \(T\) count
the support and vector assignments before considering any mask row.
[SignAlgorithmTrials.lean](SignAlgorithmTrials.lean) gives

\[
 B\le 2^{130m},\qquad
 T=\sum_{P,S}|\mathcal N_r|^{|P|+|S|}\le 2^{2L+260m}.
\]

Here \(\mathcal N_r\) denotes the integer lattice ball before normalization.
Each mask row can be enumerated separately by
[rowHist](SignAlgorithmMask.lean). [maskHist_read](SignAlgorithmMask.lean)
proves that convolving the results counts every assignment and every
full mask with its correct score and edge count.

For a direct bit implementation, generate ternary words, supports and
tuples of surviving lattice points by nested loops in a fixed order.
Use arrays for the current integer vectors and for partial sign choices.
In [pack](SignAlgorithmHist.lean) group equal keys by scanning the raw
bins for every distinct key. This takes at most quadratic work in the
raw length times a polynomial in the bit lengths. A convolution of two
merged tables has polynomial raw length by the bin bounds. The union
before packing a mask row has length at most \(2^L J^{O(1)}\). The
quadratic scan therefore costs \(2^{2L}J^{O(1)}\) per support and vector
assignment, including all \(L\) rows. The lattice prefix lists can
likewise be deduplicated by quadratic scans. For dimension \(m\) this
costs \(B^2J^{O(1)}\), and the dimension-\(r\) lattice injects into the
dimension-\(m\) lattice by zero padding. All additions, products,
comparisons and loop counters use polynomially many bits. These steps
justify a polynomial factor in \(J\) times the following enumeration
bound, with \(Q\) as an upper bound on the earlier groups.

\[
 A + 2QNm\big(B^2 + Q\,T\,2^{2L}\big)
       \ \le\ 2^{284J^{11}}.
\]

The left side is [FrameCost.setup](SignAlgorithmBudget.lean).
[setup_bound and setup_le](SignAlgorithmSetup.lean) verify the inequality
and the further bound \(2^E\) for \(j\ge2\) and \(E\ge2^{448j}\).
Multiplying by any fixed polynomial in \(J\) preserves the claimed
\(2^{O(J^{11})}\) bit cost. [setup_charge](SignAlgorithmAccess.lean)
connects a factor \(J^k\), for \(k\ge284\), to the common access budget.

## Reusing the tables

Save the first and second sign arrays once. [stored_eq and stored_bound](SignAlgorithmAccess.lean)
give \(JK+QNm\le2J^{25}\) bits. [cached_entry](SignAlgorithmAccess.lean)
certifies entry evaluation against these saved arrays. Only one second
sign, one distinguished first sign, the tensor Walsh signs and the scalar
trace are needed. The frame-specific binary fields have sizes \(Q,h\le
J^2\). The [finite reduction-word search](RipAlgorithmField.lean) tests
at most one word per field element and loops over at most triples of
field elements per word. All word operations and the [scalar trace](SignAlgorithmScalar.lean)
take polynomial time in \(J\). The tensor query processes \(J\) factors
with index lengths \(O(J\log J)\). Thus a direct implementation can pay
for setup once and spend polynomial time in \(J\) per frame entry.

## Reproduction

With the pinned PFR checkout, run `python verify.py --only SignAlgorithmAccess`
from this directory to rebuild and audit the dependency closure. The
optional [small execution checks](SignAlgorithm/Smoke.lean) can be run by
Lean with that build's object directory on its import path. They compare
the two convolutions with exhaustive sums on a tiny instance, including
a fixed bit and a zero block. These checks exercise the implementation
at small dimensions outside the asymptotic RIP hypotheses.
