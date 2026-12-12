# Sparse kernels and the two ablations

Import `Kernel` and `KernelAblation`. The names below are in
`ExplicitRIP.RipSize` unless qualified by `ExplicitRIP.Kernel`.

## The base matrix

In [construction.tex](../proof/construction.tex), equation `eq:structural`
gives the threshold \(k_\times=(T_0+1)q^2T/2\), called `kernelK j E`.
[Data.actual_kernel_witness](KernelActual.lean) gives a nonzero complex
vector in the kernel of `D.actual` with at most \(k_\times\) nonzero entries
for every admissible choice of data. `Data.actual_no_rip` excludes
`FlatRIP` at this sparsity for every \(\delta<1\).

[ExplicitRIP.Kernel.lift_dependency](KernelTensor.lean) works with any
frame dependency of support at most \(k\). On a fixed slice \(X=X_0\),
[the sum of two distinct conjugate rows](KernelFlat.lean) uses exactly
\(T/2\) coordinates for every \(z\). [Character orthogonality](KernelSlice.lean)
gives the same output for every group and seed, so the lifted dependency
uses at most \(kq^2T/2\) entries. The frame has more columns than rows,
which permits \(k=T_0+1\).

## Dimension changes and exponents

[KernelTransport.lean](KernelTransport.lean) keeps the first complete
Walsh block through both dimension changes in [sizes.tex](../proof/sizes.tex).
For column truncation the retained prefix must contain the original block.
[Algorithm.base_obstruction](Kernel.lean) treats the original sign tables.
In both `Algorithm.main_obstruction` and `Algorithm.slow_obstruction`,
the first conjunct treats prescribed rows and the second prescribed columns.
For example,
`Algorithm.main_obstruction.1.distortion` gives \(\delta\ge1\) at every
sparsity at least \(k_\times\) for all sufficiently large prescribed row counts.

For the base and final row counts \(M\), [KernelSchedule.lean](KernelSchedule.lean)
and [KernelRate.strict_exponents](KernelRate.lean) verify the limits and
the strict comparison with `eq:gap` for \(D=3200\).

\[
 \frac23+10^{-5}
 <\lim\frac{\log k_{\rm base}}{\log M}=\frac{640077}{960100}
 <\lim\frac{\log k_\times}{\log M}=\frac{6401}{9601}
 =\frac23+\frac1{3(3D+1)} .
\]

## Changes to the factors

[KernelAblation.lean](KernelAblation.lean) covers the two examples in
`sec:ablations` of [construction.tex](../proof/construction.tex).

| Change | Kernel support at most | Witness | Failure at base sparsity |
| --- | --- | --- | --- |
| One fixed color matrix, arbitrary orthonormal modulation | \((T_0+1)qT\) | `Data.fixedColor_kernel` | `Data.fixedColor_no_rip` |
| One shared column direction across \(z\) at a fixed \(X_0\) | \((T_0+1)q^2\) | `Data.sharedColumn_kernel` | `Data.sharedColumn_no_rip` |

[ExplicitRIP.Kernel.Shared](KernelAblationTensor.lean) allows the column
index and scalar to depend on \(z\). [KernelRate.ablation_bounds](KernelAblationRate.lean)
bounds each support by \(2^{-75E}k_{\rm base}\) for admissible parameters.
`KernelRate.ablation_limits` gives both little-o statements.

## Scope

The exponent \(6401/9601\) describes an upper bound on the minimum kernel
support. [The sharp one-line bound](../proof/support.tex), its equality
cases and quantitative gap, and the matching minimum for the restricted
family with a common \(v\) in `sec:ablations` remain manuscript arguments.
The global minimum kernel support is undetermined.
