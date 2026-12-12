# Conditional audit of the base RIP estimate

I checked the following three files. The references use line numbers from the indicated snapshots.

| File | SHA-256 prefix |
|---|---|
| `proof/construction.tex` | AFB753FFBA027B13 |
| `proof/geometry.tex` | 24B6D0E11D04A947 |
| `proof/assembly.tex` | 6D12D8D19349862C |

**Conclusion.** Assuming exactly the frame, modulation and color-map propositions in construction lines 173–262, I find that the base estimate in assembly lines 292–303 follows for every support of at most $\lfloor q^2T^{.77}\rfloor$ columns and arbitrary complex coefficients. The error from the small blocks and missed lines can be written explicitly as $T^{-.008+o(1)}+T^{-.025+o(1)}$. The verification stops at the base matrix. The ingredient proofs, the conversion to prescribed dimensions, the running-time and entry-access corollaries, and the fourth-moment sharpening in construction lines 347–349 require separate checks.

## Coordinate matching

In geometry lines 14–76 summation in $v_2$ sets $v_3=tv_1+t^{-1}(X+y)$. The terms $t(z+w)^Tv_1$ occur twice and cancel. For $B=B_\alpha(X)+B_\beta(y)$ symmetric, the remaining coefficient of $v_1$ inside the trace is

$$
p_L+p_R+t^{-1}B(X+y)+\sqrt{t\,\mathrm{diag}(B)}.
$$

Indeed $\mathrm{Tr}(c u^2)=\mathrm{Tr}(\sqrt c\,u)$, including in even extension degree. The two sums contribute $q^2$ against $q^{-3}$. The residual sign factors into the two line-transform signs. Equating the two shifted coordinates gives exactly the vanishing of the displayed coefficient. For fixed colors the alternative labeling uses $\lambda=p_R+t^{-1}By$, which shifts by $e_t(B)$ on exchanging sides. The mixed binary form is nondegenerate by invertibility of $t$ and nondegeneracy of the trace pairing.

For a fixed matched block, the map $(x,l)\mapsto(X,z,l)$ is injective on the left and its right analogue uses $(y,w,l)$. Taking the union over $i$ and allowing all $i$ above that union gives an actual submatrix of the tensor product in geometry lines 91–99. The threshold in the modulation proposition counts the union without the $i$ factor. Distinct labels form a direct sum for fixed class and color choices. The remaining multiplicity is bounded by $(QKLH_1H_2)^2=T^{o(1)}$. This argument allows boundedly many rectangles per small block. Every mask insertion used here is a difference of such rectangles because each opposite color is fixed on the block.

## Lists and missed lines

For geometry lines 109–187, the count before taking the union over seeds and colors is at most $\min(2qT^{-.03},N_*|U|/R_*)$. Extending by $U$ gives losses of at most $.001$ and $.002$ in the two exponents, respectively. Even after summing over $H_i$ colors the resulting bound $\min(q,N_*)T^{-.018+o(1)}$ meets the projection hypothesis. The function $f(y)$ is allowed to depend on the fixed opposite color and the fixed source class. Representatives are distinct. Deleting a whole unit together ensures that all misses on a given label survive until the earliest deletion among those misses. The separate deletion orders for the two lists therefore cost at most $2H_1H_2\lceil T^{.02}\rceil$ lines per left line.

In geometry lines 196–278, the first summand of the missed energy uses the largest Fourier atom, and the second uses Parseval with at most one matching $p_L$ per $X$ on a fixed right line. The count of left modulation indices is bounded by the actual support even with multiplicities in $i$. Thus the total of all line coefficients for one source class is at most

$$
T^{2(.04)+.01+.77-1+o(1)}=T^{-.14+o(1)}.
$$

The reciprocal thresholds sum to at most $T^{-.09+o(1)}$. The incidence argument applies since two distinct lines meet at most once. Each unmarked count $r$ obeys $cr<T^{-.05}$, which yields the claimed norm bound after taking the square root. In lines 201–202 it would help to specify that a further input restriction is the same for all meetings of a given right line. Independent changes to its input for different $X$ would invalidate this use of Parseval. All applications in assembly use separate restrictions of the two vectors and a subset of whole line pairs.

## Entropy and masks

In assembly lines 12–100, summing the candidate-line count over directions costs $Q=T^{o(1)}$. A retained ordinary point on a candidate line lies on some other candidate line. This bounds the largest full-frequency atom by $T^{-.02}\le q^{-\gamma}$. For the second decomposition, applying $(x,w)\mapsto(x+gw,w)$ to the direction spaces and interleaving the blocks gives the Vandermonde system even when one scalar is zero. The walk count has slack $T^{.005}Q^{-2b}\to\infty$. Zero steps are harmless since the ordered directions and the endpoint determine the displacements uniquely.

For fixed $y,p_R$ let $f(w)$ be the vector-valued modulated input after $Z$. If $X_0$ extends $Y$, orthogonality gives exactly

$$
\sum_{X|_{U_a}=Y}\|\widehat f(X)\|^2
=\frac1{|U_a|}\sum_{D\in V/U_a}
\left\|\sum_{w\in D}\chi(t^{-1}w^T(X_0+y))f(w)\right\|^2.
$$

The annihilator calculation uses $tU_a=U_a$ and the double annihilator identity. It needs no nondegeneracy of the dot product restricted to $U_a$. Each nonzero inner sum uses at most $R_0-1$ points. This proves the required bound on the restricted-frequency atom.

In assembly lines 118–174 the preimage $p_R$ of a common coordinate depends only on $\beta,a$ and that coordinate. The union over $s$ of the second lists at $C_s(Y)$ is admissible since $K\le H_2^{\Gamma/2}$ eventually. For every fixed source class the input distribution on a line is fixed before averaging in $\tau$. For the lifted right vector $v$ at fixed coordinate and class, with $P_{g,r}v=v$, the weighted degrees obey

$$
\sum_s e_{s,r,\sigma}\|P_{a,s}P_{g,r}v\|^2
\le D_\beta\|v\|^2.
$$

The left bound follows on exchanging sides. The two commuting resolutions allow the mask inequality on each joint piece, with the $T$ coordinates included in its identity factor. A real version of the mask inequality also suffices by rotating the scalar pairing to be real and adjoining a two-dimensional identity factor for real and imaginary parts. No multiplicity $K$ remains in the weighted sums.

## One special endpoint

In assembly lines 176–239 the output must first be compared with the restricted form, then its norm can be enlarged to all target coordinates. After absorbing the pointwise modulation, the first multiplier on a fixed $y,p_R$ has a Fourier expansion

$$
F(y,p_R,X)=\sum_{u\in U_a} c_u(y,p_R+U)\chi(t^{-1}u^TX).
$$

Pullback sends each summand to the same coefficient times $\chi(t^{-1}u^Ty)$ and translation by $(tu,u)$. It changes the label in direction $a'+g$ by $(a+a')u\in U$. Hence the translations commute with all the coefficients in the batch, including on absent lines. This verifies simultaneous diagonalization on the full auxiliary space for each fixed source class.

The extension to whole cosets matters. For a control example set $y=0$ and use the multiplier $1_{\{X|_{U_a}=0\}}$ on all lines in one direction. In direction $a'$ use the corresponding zero-frequency multiplier only at $p'_R=0$. The first projector averages along $L_{a,g}$, the second averages along $L_{a',g}$ on that single line. Applied to the point mass at zero, their two products disagree at every nonzero $(tu,u)$ with $u\in U_a$ since $p'_R=(a+a')u\ne0$. The example tests the projection mechanism with unextended masks. The lists in geometry lines 114–118 explicitly avoid this problem.

For the merge, putting each target in its own unitary coordinates removes the target-dependent shift before summing over $\tau$. The first test is independent of $\tau$. The factors in the squared norm are at most $4/h$ from the scalar, $4$ from $C_a^*$ and $4$ from $C_g$. The contributions in $r$ are orthogonal after $P_{a,s}$ by cross-batch commutation. Thus $64/h$ suffices. The restoration estimate uses $\sum_sP_{a,s}=I$ and $\sum_a\|(I-Z_a)w\|^2\le(2b+2)\|w\|^2$ on the common support. Pointwise modulation preserves this support even when it mixes modulation indices outside $I$. Neither restoration step interchanges $Z_a$ with a frequency projection. Compression is applied only after fixing the source class and target batch. It requires no commutation of the $P_{a,s}$ within that batch.

## Exponents and independent checks

The complete group contribution is $O_D(J^{-3/40})$. The ordinary loss is $J^{2-(5/4+3)/2}(1+\log J)=J^{-1/8}(1+\log J)$. The mixed squared norm costs $O_D(J^{-3/20}(1+\log J)^2)$, giving $O_D(J^{-3/40}(1+\log J))$ in the form. The within-batch loss $O_D(J^{-1/20})$ dominates. The base sparsity exponent tends to $2/3+31/(300\cdot9601)$, strictly larger than $2/3+10^{-5}$. The actual null-vector example in construction lines 333–344 only bounds the exponent from above at $2/3+1/(3\cdot9601)$.

Run `python -B check_v3_global_audit.py` from this directory with Python 3 and NumPy. The script verifies the exact counts and the single-line control above. At every nonzero displacement in $L_{a,g}$ the two normalized products in that control return $1/16$ and $0$. Extending the same mask to the whole coset restores commutation. I verified the script with Python 3.12.14 and NumPy 2.3.5.

I also ran two finite algebra checks using integer character sums over $\mathbb F_4=\mathbb F_2[z]/(z^2+z+1)$, with independently seeded NumPy generators at seed 612. On $V=\mathbb F_4^2$ direct summation over all $4096$ row points agreed with the cross formula on $9216$ sampled pairs covering all distinct group scalars and all $X,y$. There were $3268$ nonzero pairings. On $V=\mathbb F_4^3$ with $g=3$, $a=1$, $a'=2$ in polynomial bit encoding, I formed 24 pairs of binary multipliers indexed by the line coset and restricted frequency. All $1,572,864$ tested commutator coefficients vanished. Using raw line labels in the control gave $783,380$ nonzero coefficients. These small instances test the identities only. They do not test asymptotic estimates or construct the three ingredients.
