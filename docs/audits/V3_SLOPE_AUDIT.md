# Independent audit of the color maps

I found no mathematical obstruction to the three claims of Proposition
Color maps at \(D=3200\). This covers the maps, their two applications in
the cross-term estimates, and the field and dimension algorithms. The
frame and modulation estimates are separate hypotheses for this audit.

## Sum and quotient bound

The proof in `proof/pencils.tex` gives the following finite sufficient
conditions for fewer than \(N^2/W\) pairs, with \(W\ge1\).

\[
 N>2^{346}W^{85},\qquad p>2^{249}NW^{60},\qquad
 \max_{F'\subsetneq F}|F'|<N/(2^{14}W^4).
\]

For a fixed ordered pair of nonzero endpoints, the maps from common
neighbors to representations are injective because \(\beta,\theta\ne0\).
Popularity of a quotient is invariant under inversion. The good relation
is thus symmetric. The bad triples account for at most \(1/32\) of the
lower bound on the total number of triples, and small neighborhoods for
at most \(1/4\). The surviving neighborhood yields \(s\ge N/(4W)\).
With \(L_0=2^{12}W^3\), the intersection argument gives
\(|E'|\ge s/L_0\), larger than every proper subfield.

If the ratio set fills the field, averaging would give
\(\min(s,p/s)\le 2\cdot4^4 L_0^{20}=2^{249}W^{60}\). Otherwise the
stabilizer argument works because all multipliers in \(E'/x_0\) are
nonzero. The escaping scalar gives
\(s\le4^4L_0^{28}=2^{344}W^{84}\). Each alternative contradicts the
displayed conditions.

In the slope application the three margins in exponents of \(p\) are
\(h'-85\kappa\ge14.05e\), \(1-h'-60\kappa\ge6.95e\) and
\(h'-4\kappa-r_0/4>r_0/4\). The last uses the least prime factor of
\(\nu\), which exceeds \(4/r_0\). The exceptional case
\(\theta b'=1\) costs at most \(N\) pairs. Since \(h'>\kappa\), this
term fits under \(N^2/W\). The four-hit union pays at most
\(.02em'\) bits against the \(.05em'\) gain.

## Dependence and conditioning

For a fixed first index, form \(\mu_0\) before revealing the second
index. All conditional evaluation bounds in `proof/samplers.tex` use
this same law. Weighting by \(\mu_0(P=w)\) prevents an exponential
loss from summing over prefixes. The two relevant deficits in the
evaluation bound are at least \(\gamma n_{\rm in}/8\) and
\(\gamma l_k/16\). The first recovery threshold is constant in table
one and \(O_D(J)\) in table two. The second is constant in both.

After the deletions the reference masses on the right side of the
prefix inequalities remain unchanged. Renormalizing after a deletion
could violate these inequalities. The corner-free bound uses an entire
union of at most \(2^{1+\lambda'}\) values of \(u\) for a fixed \(P\),
then at most one \(v\) for a fixed \(P'\). This accounts for dependencies
between \(u,v\) and the point. The induction uses a single heavy-output
list for the current subprobability at each fixed external seed.

There are 4,459 steps. Since \(m\) is divisible by \(bM_2\) and
\(M_2/M_1=1/\Gamma\) is integral, the required lengths are integral and
\(l_0/2^{4459}=n_0/M_i\). The bounded padding changes the lifted-list
exponent by \(O_D(1)\). Conditioning on \(Y\) loses at most \(2n_0\)
bits outside mass \(2^{-n_0}\). The identity \(\gamma b=10J\) leaves
the required \(7\gamma d/8\) bits.

In `proof/assembly.tex` the line energy after \(O'\) is fixed for the
whole average over \(\tau\). The union over \(s\) depends on \(Y\)
and costs \(K\le H_2^{\Gamma/2}\). In the other application \(Z_a\)
is fixed for the whole average over \(s\). Both uses allow the common
support to depend on the complete deterministic table.

## Interpolation and computation

The inclusions \(\mathbb F_Q\subseteq\mathbb F_{H_i}\subseteq
\mathbb F_q\) follow from \(m_i\mid m\). The trace-dual Moore matrix
is \(R'^{-\mathsf T}\), so the specialized matrix is
\(R'^{-1}\operatorname{diag}(\theta^{H^j})R'^{-\mathsf T}\).
The trace adjoint \(G_0\) preserves symmetry on descent. The map to
\(Z\) is bijective on all input pairs, even with nonlinear \(f\).
Removing the maximal common power of \(z-\theta\) preserves the interpolation
conditions and gives a nonzero specialization. The inequality \(r\le H\) then precludes cancellation
between distinct digit vectors after specialization. The two final
terms are \(o(H^{-4\Gamma})\) because \(m_*\to\infty\) and
\(\log m_*=o(\log H)\). In `proof/geometry.tex` the representatives
are fixed within each application and the shifts absorbed into \(f\)
are independent of the varying color.

For the algorithms, square-free factorization over binary extensions
uses the kernel of the absolute squaring map minus identity. At each
odd prime \(r\) the root-lifting phase multiplies the order by \(r\).
At termination the element has no \(r\)th root in the field, which
already contains all \(r\)th roots of unity. Frobenius therefore acts on
a root by a nontrivial multiplier of order \(r\). Fixed-space extraction recovers
the intended subextension. The common full-degree \(\theta\) and all
trace duals thus cost polynomial time in \(d\). The minima and the
spacing of admissible \(m\) are compatible with both prescribed
dimensions. The limiting sparsity exponent exceeds \(2/3+10^{-5}\)
by \(2197/2880300000\) before rounding, with \(\log M_\circ/\log
M\to1\) in both versions.

## Reproducible checks

Run `python check_slope_sampler.py` and `python check_v3_slope_audit.py`.
The second script uses Python 3.10 or later and the standard library.

- Across two conditional fibers in \(\mathbb F_{32}^2\), all 65,536
  singleton-list triples give a worst hit fraction of \(19/48\) over
  fixed laws of atom cap \(1/16\). A seed-dependent source achieves one.
- For correlated blocks sharing an index, optimizing over all
  corner-free masks and all dominated subprobabilities with the stated
  prefix caps gives \(95/187,\ 1107/2176,\ 18233/35904\). All are
  below \(25/32\).
- The tower of orders \(4,16,256,65536\) gives 16 symmetric matrices
  and 65,536 distinct encodings. Exactly one input hits the chosen
  singleton lists at more than three seeds.

These finite examples test the identities and quantifiers. The
asymptotic guarantees follow from the estimates above and in the proof.
