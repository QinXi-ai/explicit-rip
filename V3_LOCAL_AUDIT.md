# Local modulation and sharp line support

I found no unresolved mathematical gap in the modulation proposition or the optional sharp support proposition in the snapshots below. I used the entropic Marton theorem as an external result and checked its statement against the cited primary source. My review covers the local arguments and their interface with a single matched block and line. It makes no claim about the rest of the global RIP proof or the computational complexity of the full construction.

| File in proof/ | SHA-256 prefix | Scope |
|---|---|---|
| construction.tex | A2CBC3F3A749EC95 | Modulation statement, column normalization, fixed-form kernel examples |
| affine.tex | B7D0B89E19852BCF | Cubic map and extractor corollary |
| walsh.tex | 39B594CA20D85D19 | Inverse estimate, moments, modulation bound |
| support.tex | 89754C3653007019 | Exact support and uniform gap |
| geometry.tex | 05414DDDFE55564A | Use of modulation in a single block and use of the line bound |

## Arbitrary binary subspaces

The assumption on $W$ is binary linearity. There is only one stage at which the rank proof needs an affine plane over $E$. The following checks explain how the argument transfers back to $W$.

1. Translation of a binary quadratic changes only its constant and linear parts. In the first difference of the cubic trace, only the triple product contributes to the polar form. Its six terms give the determinant, since all permutation signs agree in characteristic two. Thus squaring the character bias gives the upper bound $\mathbb E_v 2^{-R(v)/2}$ on every translate of $W$.
2. On each affine $E$-plane pivoting in the fixed coordinate order preserves the ordering $4,3,2$ of Frobenius shifts. The triple product restricts to a sum of products of at most two binary linear functions and affine terms. In particular $u^2v$ and $uv^2$ contribute shifts of size at most one. The trace adjoint of $\lambda h^{[a]}$ acting on a test variable uses the inverse shift on the coefficient. For the monomial on the coordinate $\lambda u+\mu v+\nu$, the contribution to the first radical equation is $c\lambda(\lambda h+\mu k)^{[a]}+\lambda(c(\lambda h+\mu k))^{[-a]}$. The two pivot terms survive separately, even if the third coordinate depends on both variables.
3. After taking sixteenth powers in both equations, each has a single highest total degree monomial. These are pure powers of different variables. Either reduction strictly lowers total degree, so at most $2^{8+a_i+a_j}\le 2^{15}$ monomials span the quotient. Evaluation on the set of common $E$-points is surjective by polynomial indicators. This bounds the cardinality of the radical, including for translated planes.
4. Under the assumed failure, the density of directions of rank at most $n/3$ exceeds $16(r+1)2^{-n/8}-2^{-n/6}>2^{-n/8}$. If they lie in one $E$-plane, its intersection with $W$ has binary dimension at least $r-n/8$. The rank on each translated intersection is at least $2(r-n/8)-2n-15$ by deleting rows and columns. Its bias is already too small.
5. Otherwise choose three independent low-rank axes over $E$. Only the determinant form is transformed in this basis. The special plane calculation above need never be repeated in the new coordinates. Projection deleting axis $i$ is a surjection onto a binary space of dimension $r-H_i$. Pullback preserves rank, giving $R(\lambda e_i)\ge2(p-H_i)$ for nonzero $\lambda\in A_i$ and $H_i\ge p-n/6$.
6. The key average over one axis counts pairs $(\lambda,v)$ satisfying $B_{\lambda e_i}(v,W)=0$. For a fixed $v$, the image of $A_i e_i$ in $W/\operatorname{rad}(B_v)$ is isotropic because two arguments of the determinant are $E$-collinear. Its binary dimension is at most $R(v)/2$. This proves the axis average lower bound with the necessary factor of two in the exponent. The zero direction contributes $2^{-H_i}<\eta_0^2/2$. Grouping the remaining mass into at most $r+1$ rank levels gives $k+b'<t/4-3$.
7. In the projected space $U$, the full section $A\times\{0\}$ can strictly contain the image of the original second axis. The kernel of its pairing against all of $U$ is exactly the kernel of its rectangular pairing against $B$, because projection onto $B$ is surjective. Isotropy in the radical quotient gives rank at most $k/2$. Exchanging the rectangular factors preserves this rank.

## Ratio set and endpoint arithmetic

Write $p=r-n$, $t=3p-n$, and $w=H_1-p$. In particular $-k/2\le w\le(n-2p)/3$ allows $w<0$. The normalized set $S$ satisfies

$$
\log_2|S|\ge p+w-b'\ge p-k/2-b'>p-t/4=(p+n)/4>n/3.
$$

The dimension $\dim C=H+w$ is retained in the quotient rank $p_0(z)$. For $y\ne0$, adjoining $C$ bounds $\dim(xA+yA)-H$ by $w+p_0(x)+p_0(y)$. This proves the two bounds on $d_A$ on $S$ and its ratio set, with their signed $w$ terms intact. For $h'<H$, each nonzero $z$ with $p_0(z)\le h'$ gives at least $2^{H-h'}/2$ nonzero pairs $(a,c)\in A\times C$ satisfying $c=za$. Each pair determines its ratio. Allowing for $z=0$ costs another factor of at most two when $|Z|\ge2$.

If the ratio set is all of $E$, the same count with $C=A$ implies $\min(H,n-H)\le w+2k+2$, including the trivial case $w+2k\ge H$. Both $H$ and $n-H$ are at least $p+w$. This forces $p\le2k+2<t/2-4$, impossible.

If the ratio set is proper, its additive stabilizer cannot contain $S$ and be invariant under multiplication by every element of $S$. That would include the entire unital subring generated by $S$, a finite field. Odd $n$ rules out a proper subfield containing such a large $S$. The escaping $u$ thus exists. The map $(x,y)\mapsto x+uy$ is injective on $S^2$, and $p_0$ on its image is at most $h'=2w+4k$. More explicitly,

$$
 H-h'\ge p-w-4k\ge t-4k>12,
 \qquad
 2(p+w)-2b'-(H+3w+4k+2)\ge t-4k-2b'-2>10.
$$

The first bound permits the intersection count, and the second contradicts it. Both margins hold throughout the allowable interval of $w$.

For $L_T=\log_2 T$, padding gives $\nu<6400L_T/3+2$ and $r=3161L_T$. Thus $(3r-4\nu)/8>2849L_T/24-1$. The surplus $17L_T/24$ beyond $118L_T$ absorbs the rounding and the prefactor $4\sqrt{r+1}$. A source of larger dimension partitions into translates of dimension $r$, so the same character estimate holds.

## Entropic inverse estimate

I checked [GGMT v2, equation (1.1)](https://arxiv.org/html/2311.05762v2#S1.E1) and [Theorem 1.8](https://arxiv.org/html/2311.05762v2#S1.Thmtheorem8). The distance uses independent copies of the marginal laws. For two binary vector space laws the **sum** of their distances to one uniform subgroup law is bounded by eleven times their distance. Subtraction equals addition here. Using bits rescales both sides equally.

The additive quadruple gives weights $|A_s|^2/\mathcal E(A)$. Conditional independence and exchangeability imply

$$
 \mathbb E_s d[Z_s;Z_s]\le H(S)-\bar h\le2(\log_2 a-\bar h),
 \qquad \log_2 a-\bar h\le\log_2 K_0.
$$

Using GGMT for two copies of the selected law costs $11d_s$ in the sum $u+v=2d[Z_s;U_{H_0}]$. The most populated coset has at least $2^{h_s-u}$ elements of $A_s$. The two log losses therefore total at most $(1+2\cdot11)\log_2 K_0$. This confirms the exponent 23.

One layer integral and the fourth Walsh moment lose $0.022$ and $2(0.022)$ respectively in the squared mass and energy calculations. The support caps add $1.60$ to the energy loss. Thus $23(1.60+0.044)=37.812$ and the dense intersection product loses $37.834$. In particular $|V_0|$ lies between $qT^{-38.634}$ and $qT^{38.612}$, leaving both $V_0$ and a coset of its right annihilator within the extractor's range.

## All right indices and complex coefficients

At moments $2r$ for $r=111,112$, the uniform polynomial seed kills each product having a nonempty set of odd row multiplicities. That product is a single nontrivial binary character, so its actual average has modulus at most $T^{-118}$. The sum of absolute coefficients is bounded by $(T^{-1/2}\|v\|_1)^{2r}\le\|v\|_2^{2r}$. Terms with only even multiplicities cost at most $(2r-1)!!T^{-r}\|v\|_2^{2r}$ per column after averaging. The estimate is deterministic and simultaneous in the constant test vector $v$.

For $P=A\cap V_0$, one modulation index per $x\in P$ suffices to witness the exceptional set. With $\langle a,b\rangle=a^*b$, taking the phase of $\langle u_{x,l_x},h(x)\rangle$ makes each witness positive. Let $m'=|P|$ and $b'$ count all chosen right pairs $(y,j)$. Hölder first costs $(b')^{2s-1}$ on precisely these pairs. Enlarging the sum of nonnegative powers then permits translation by every $w\in U^\perp$. The covariance $z(y+w)=\chi_0(x_0,w)z(y)$ leaves $z(y)$ as a constant test on the coset. There is no independence assumption on the supports, vectors or phases.

The right moment contributes $T^{1-s}$. On the left, testing in the direction of $z(y)$ and using moment $2s-2$ contributes $(m')^{2s-3}T^{2-s}|V_0|$. The remaining two powers sum to $q^2m'$ by Parseval. Cancelling $(m')^{2s-2}(b')^{2s-1}$ gives

$$
 b'(m')^2\le C_s^2 q^2|V_0|T^{3-2s+1.62s}
 =C_s^2 q^2|V_0|T^{-39.56}.
$$

Since $b'\ge|Y|$, the contradiction has a strict exponent margin of $1.726$. This argument includes any number of distinct indices at a physical point. The direct sum of pointwise synthesis maps is isometric, so the unmodulated estimate on exceptional points bounds all their rows. On the complement the threshold loses $T^{.80-.81}=T^{-.01}$. The proof applies to each subrectangle separately. Integrating both layers costs at most $1+\log(qT^{.80})$, absorbed by $T^{.002}$ even with the factor two.

In a matched block the fixed label determines $p_L$ from $X$ and $p_R$ from $y$. Repetition over the auxiliary index $i$ is harmless upon taking the union of distinct modulation pairs, allowing all $i$, and compressing the tensor product back to the initial row and column sets. For the line estimate the tail exponent is $-.01(112-1)=-1.11$. Expanding an extra identity factor in an orthonormal basis gives the same bound with aggregate squared norms.

## Sharp support and scope of the kernel claim

The independent check expands $P(S,W)^2$ in six real variables before discarding odd powers. Every term surviving the sign average in any dimension uses at most six indices, so this tests the entire symmetric identity. All 462 even monomials of degree twelve agree with the two nonnegative pair terms, the sum of squares and the seven tabulated residual coefficients.

The six-draw event of at least three distinct indices has probability at least $\tau^2$ by just the first three draws. For $\tau\ge1/10$ the certified loss is at least $4-66209/10^5=3.33791>2.56$. Near two coordinates the sign product is exactly balanced by row orthogonality, and conditional biases are at most twice the original bias, since the second character always contains the eliminated index. The conditional zero bound on $D_+$ is below $1/8$. On $D_-$ a nonzero remaining form is nonzero with probability above $3/10$, even after normalizing an arbitrarily small coefficient vector. Hence the only equality case is an equal pair of absolute values with zero tail. The finite union of lines argument extends this conclusion to complex coefficients.

For the fixed $h$ on $v_1=v_3=0$, each $z$ occurs with $q$ choices of $x_1$. Distinct auxiliary indices have disjoint coefficient supports. The lower bound per nonzero auxiliary coefficient is therefore $q^2T/2$, achieved by a common equal pair. Only kernels of the specified product form are minimized here.

## Reproduction

Run **python -B check_v3_local_audit.py** in the project directory. The script checks rational endpoint inequalities, the degree-twelve expansion and the Walsh contradiction margin. It also tests the dual identities with multiple right indices, complex phases and a nonsymmetric pairing on all 307 affine subspaces of $\mathbb F_2^4$. These finite identities serve as checks on normalizations and quantifiers. The asymptotic conclusion rests on the arguments above.
