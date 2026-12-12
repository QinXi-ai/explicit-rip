# Deterministic binary fields and matrix pencils

Import `PencilCost` and open `ExplicitRIP.RipSize.Algorithm.Cost`. For
`a : Admissible j E`, bind `firstPlan a` and `secondPlan a` to records once.
Query each record with `.read z i j`. Theorems `firstPlan_eq` and
`secondPlan_eq` identify these functions with the original pencils.
`withMaps_meets` also permits three supplied field embeddings.

## What Lean checks

Write \(q=2^d\). For either sampler multiplier \(M\), put
\(K=2^{80j}\), \(H=2^{n_0/M}\), \(r=bM\), and \(n=m/r\).
`dimensions`, `word_lengths` and `degree_caps` give
\(K^n=H\), \(K^m=H^r=q\), \(H^{2r}=q^2\), and \(r\le m\le d<q\).
The four field sizes are \(K,H,q,q^2\). Each coefficient vector in a
search describes one element. The search never enumerates whole bases,
homomorphisms or matrices.

`scan_spec` instruments ordered first-success search, proves agreement
with `List.find?` and bounds predicate calls by list length. The reduction,
expansion, trace-dual and adjoint scans instantiate it. Other counts below
bound the full domains of the quantified tests, including skipped cases.

| Search | Test domain size or upper bound |
| --- | ---: |
| All reduction words and field laws at size \(w\) | \(6w^4\) |
| One power generator at size \(w\) | \(2w^3\) |
| Complete inverse coordinate table for that generator | \(w^2\) |
| Image of one binary generator from size \(u\) to \(v\) | \(v(2+2u^2)\) |
| All relative trace-dual elements over the node field | \(r^2q\) |
| All ground-coordinate adjoint columns | \(mq^2\) |
| All top-field polynomial coefficient searches | \(r^2q^2\) |

`searchBudget` sums four field choices, three binary source bases,
three relative bases, three embeddings and the last three rows.
`testDomains_le` relates the original list lengths and finite test types
to this sum. `admissible_domains` and `both_domains` give \(57q^8\) per
pencil and \(114q^8\) together. The count assumes that selected generators and
coordinate tables are shared. It counts indexed tests. Building operation
tables, forming candidate images and doing arithmetic are extra work.

`shifted_eq`, `product_eq` and `selectReduction_eq` verify normalization
after each shift and product. `Arithmetic.size` counts \(2w^2\) codes per
pair of operation tables. `stored_codes` gives \(2H^2+m+q+r^2\) persistent
codes per plan, and `plans_size` bounds both plans by \(10q^2\) codes.
These storage counts exclude temporary arrays and runtime overhead.

## Bit cost under an explicit evaluation schedule

Materialize words as binary integers, retain each selected reduction and
build the tables once. A product uses at most \(s^2\) shifts on \(s\)-bit
words by `shift_count`. Direct coordinate loops implement each shift in
\(O(s^2)\) bit operations. Here \(s\le 2d\). The finite-domain field
inverse, when needed, can scan one field by multiplication. Mathlib's
`Fintype.fieldOfDomain` uses `Fintype.bijInv` for this purpose.
Abstract field existence, power bases, trace nondegeneracy and the
realization theorem serve only in proofs.

Field and coefficient codes fit in \(2d\) bits. Pair-table offsets take
at most \(4d\) bits. The test counter fits in \(7+8d\) bits by
`counter_width`. All power degrees and Frobenius exponents are below
\(q^2\). Even repeated multiplication suffices. Form each candidate image
by evaluating at most \(q^2\) single-element expansions. Trace sums, dot
products and node evaluations have at most \(2d\) terms each. The number
of nested stages is fixed. Even linear scans of stored tables cost
polynomial time in \(q\). Together these give a deterministic
\(q^{O(1)}\) bit algorithm for the two pencils.

The bit-cost analysis is a hand argument. Lean establishes equal outputs,
array lengths and the stated test bounds. No theorem times a compiled
program or certifies its peak memory. A function-valued entry point can
rebuild tables on repeated calls, and even a stored plan can recompute
intermediate coordinates. The record interface separates construction
from queries. This analysis covers the fields and pencils only.
