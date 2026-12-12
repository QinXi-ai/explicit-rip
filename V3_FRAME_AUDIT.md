# Independent check of the auxiliary frame, dimensions and entry access

I found no blocking defect in the frame proposition, its use in the two sums, or the conversion to prescribed dimensions. The resulting RIP conclusion remains conditional on the analytical claims about modulation and colors. For the sharp support appendix I assume the stated affine character bound. I checked the algorithms needed from these ingredients separately from their analytical guarantees. This audit makes no claim about novelty or practical sizes.

The SHA-256 prefixes below identify the reviewed snapshots. All files except the entry point are in `proof/`.

| File | SHA-256 prefix |
|---|---|
| `explicit_rip.tex` | `437C1F17EAED41D1` |
| `construction.tex` | `A2CBC3F3A749EC95` |
| `frame.tex` | `395685F9B536A696` |
| `frame_tests.tex` | `DA9EBD15DAE30C94` |
| `geometry.tex` | `05414DDDFE55564A` |
| `assembly.tex` | `7B79C19F3E447BD2` |
| `sizes.tex` | `FB65B3651BC15937` |
| `random_access.tex` | `3E46E1CDEAF2A086` |
| `support.tex` | `89754C3653007019` |

## Simultaneous frame estimates

In `frame.tex` lines 8–37 the displacement equation $tz+t^2z^4=0$ has at most four solutions even for even binary degree. Only the batch factor survives in $P_{a,s}$. Products $P_{a,s}P_{g,r}$ therefore resolve the identity for distinct batches. Concatenating the first two seed indices into $S_a\otimes C_a$ involves an actual column permutation. Conjugation by the class-specific orthogonal matrices preserves the within-batch Gram norm before restricting columns.

For the entropy argument in lines 39–101, a maximizing vector at the current signs controls all **positive** flip differences simultaneously. The two equiprobable values contribute at most $e^x(x-y)^2/4$ for $x\ge y$. Taking the one-sided square inside the expectation gives the coefficient $1/2$, hence the bound $2v^2$ for the derivative of the log moment generating function divided by its argument. For a signed support of size $l$, dualizing the stacked Walsh transform gives $v^2\le 1/l$. The supremum already covers all lists of total size at most $K$. Thus the union costs only $(2K)^l$, against $(2K)^{-8l}$ per support. Integrating signed level sets costs $\sqrt{1+\log K}$ before squaring. Larger collections split into $\lceil |\mathcal J|/K\rceil$ parts.

In `frame_tests.tex` lines 14–59, the Gram exponential moment gives $2e^{-Nt^2/256}=2e^{-256m'}$. The net has at most $e^{65m'}$ points. Conditional on previous matrices of norm at most two, the independent-sign variance proxy for the cross score is at most $4E/N$. This gives the stated exponent $8192((p+q')r+E\ell_L)$, dominating both the product nets and the $L^{p+q'+2E}$ combinatorial factor. Each new matrix consequently admits a choice passing all tests against every earlier matrix. Transposition exchanges both the mask and the degrees.

The product-net approximation in lines 61–89 uses the maximum block norm on either side, so the two errors cost at most $1/4$ of the supremum. For the term $\sqrt{pE}$, replace $E$ by $\sum_{j:b_j>y}e_j$. The repeated list has length at most $L^2$ and squared norm $V_e^2$. This gives the factor $\sqrt{(1+\log L)(1+2\log L)}$. Interchanging sides gives the other term. The edge sum costs $U_d V_e$. For a complex pairing one may rotate it to be real and split into real and imaginary coordinates. Expanding the identity factor and the direct sum in orthonormal coordinates, Cauchy–Schwarz on each product gives the aggregate bounds even when masks vary between summands. The argument needs no net in the dimension of the identity.

## Interface with the two sums

In `assembly.tex` lines 118–174 the preimage of a common coordinate on the right depends on $\beta,a$ and the coordinate alone. The degree bound $D_\beta$ counts the union over $s$ before using the second sampler. For the lifted vector $w$ at this coordinate,

$$
\sum_s e_{s,r,\sigma}\|P_{a,s}P_{g,r}w\|^2
\le D_\beta\sum_s\|P_{a,s}w\|^2=D_\beta\|w\|^2.
$$

The left estimate follows with the roles exchanged. For fixed $\beta,a$ the full-frequency distribution on the restricted right line is independent of the opposing seed $\tau$. The two cost exponents coincide since $LJ^{-3}=r_f$. They give $J^{-1/8}$ up to the logarithm after summing over groups.

In lines 176–301 the full right transform and first test are independent of the target second seed. Moving each target into its own unitary coordinates before summing over that seed permits the use of $\|C_a^*\|\le 2$. The projections for distinct $r$ remain orthogonal after $P_{a,s}$. Applying $C_g$ and then dropping the separate unitaries gives the squared factor $(4/h)\cdot4\cdot4=64/h$. The pullback translations preserve the entire batch quotient, including the absent lines. Simultaneous diagonalization only uses one source class and one target batch at a time. Neither restoration step exchanges the order of $Z_a$ and the frequency projection. The resulting squared rate is $(Q/J+b)/h=O_D(J^{-3/20})$ before logarithms. The within-batch term $J^{-1/20}$ dominates both sums.

## Exact sign choices and bit cost

In `frame_tests.tex` lines 91–133 the integer Gram numerator has magnitude at most $64Nm'^2+64Nm'$. The cross numerator $64rN\Xi$ has magnitude at most $64Nr^2L^2$, by $\|z\|_1\le8r$ on a block lattice. A zero weight still doubles the count for a free sign. Summing histograms over mask rows before convolving distinct left blocks is valid because their sign sets are disjoint. Including free signs outside the support gives the same denominator for every test at a fixed prefix. Even with all masks the count has $O(Nm'+L^2+m'+\log Q)$ bits. Enumerating $2^L$ row choices per block adds a factor $2^{O(L)}$ to $2^{O(m')}$. Enumerating whole masks separately would cost $2^{J^{14}}$ and break the claimed setup time.

In `random_access.tex` lines 8–56, for odd prime $r$, every successful root lift multiplies the order by $r$. At termination a root of $x^r-a$ has a Frobenius orbit of size $r$, since the multiplier is a nonidentity $r$th root of unity already in $K'$. The degree-$hr$ fixed space lies in the constructed field of binary degree $hr[K':K]\le s^2$. For $r=2$ absolute trace is a nonzero linear functional even when $\operatorname{Tr}(1)=0$. Square-free splitting, fixed spaces, and the conditional subfield counts for $\theta$ all use polynomial-size binary systems. Full absolute degree gives the required relative degree for both embedded fields.

The sampler has a fixed number of stages and polynomial input lengths. Its choice of rough integer $\nu$ takes a bounded gap depending on $D$, and the polynomial evaluations need only one seed each. The cubic and one sign polynomial value, the relative trace duals and evaluation of the interpolated matrix all cost $d^{O_D(1)}$. Saving $JK+QN_fm_f$ signs suffices, with scalar phases computed as needed. The one-time cost $2^{O(J^{11})}$ is absorbed in the full output budget. For one entry it is $M^{o(1)}$, or $(\log M)^{O_D(1)}$ after the larger minimum in lines 85–99. The latter variant incurs the stated change to both logarithmic rates.

## Dimension changes and structural obstruction

In `sizes.tex` the limiting sparsity exponent exceeds the requested exponent by exactly $2197/2880300000$. At fixed $J$, the loss in the log row count is $O_D(J\log J)$ for either prescription. Consecutive minima compare within a fixed factor on the log scale, or on the double-log scale for fast access. The partial row copy changes the distortion by $O(1/g_*)$. Truncating columns preserves the bound by zero extension. The exponents follow from $(3/4-1/20)/(56/5)=1/16$ and $(-1/20)/(56/5)=-1/224$.

For the fixed slice in `construction.tex` lines 329–355, the support per nonzero frame coefficient equals $q\sum_z|\operatorname{supp}(W_{(X_0,z)}^*v)|$. Two rows of any flat real orthogonal matrix agree in half their positions. This proves the obstruction at $(T_0+1)q^2T/2$ independently of the sharp support appendix. The first complete column block survives both dimension conversions. The obstruction exponent relative to final rows is $6401/9601$. The sharper equality using the frame spark concerns only the specified common-vector family. In `support.tex` its lower bound uses the character bias, the eleven partition coefficients and the conditional two-coordinate argument.

## Reproducible checks

Run `python -B check_v3_frame_audit.py` with assertions enabled. The independent integer checks passed for 20,480 sign-array and signed-support pairs, all 163,840 directed flips, 729 partial sign assignments for Gram counts and 2,916 joint score/edge histograms. Six quadratic and seven odd-prime test towers passed, including two genuine intermediate lifts and seven full-degree selections. The small field fixtures use independent trial polynomial tests. They check the field identities and conditional counts.

I also ran `check_tensor_frame.py`, `check_sharp_line_support.py` and `check_explicit_rip_parameters.py` successfully. The tensor checks include 65,536 ordinary and 65,536 mixed masks at reduced sizes, using floating-point comparisons. These computations cannot verify asymptotic RIP or the full-scale algorithm.
