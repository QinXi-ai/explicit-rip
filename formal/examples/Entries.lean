import BasicConstruction

/-! Small executable examples with independent expected values.

The resize examples have level zero. They exercise the public functions,
the fallback branch, the outer Walsh signs, row and column truncation
and dyadic rounding. They are outside the asymptotic RIP claim.
-/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Examples

def entries {m n : ℕ} (A : Signs m n) : List (List Bool) :=
  (List.finRange m).map fun i ↦ (List.finRange n).map (A i)

def expected (m n : ℕ) : List (List Bool) :=
  (List.range m).map fun i ↦ (List.range n).map fun j ↦
    ((i &&& j).bits.count true) % 2 == 0

#guard entries (fromRows 7) == expected 7 4
#guard entries (fromColumns 7) == expected 16 7
#guard entries (Slow.fromRows 13) == expected 13 8
#guard entries (Slow.fromColumns 13) == expected 16 13
#guard entries (Direct.table 7) == expected 16 7
#guard entries (fromRows 0) == []
#guard entries (fromColumns 0) == [[]]
#guard multiplier.log2 == 176488
#guard ((multiplier.log2 + 40) / 40) == 4413

#guard (List.range 10).map (fun p ↦ numerator 7 p false) ==
  [0, 0, -1, -3, -6, -12, -24, -48, -96, -193]
#guard amplitude 16 8 == 64
#guard amplitude 17 8 == 62
#guard (List.range 10).map support == [0,1,2,3,3,3,4,4,5,5]

-- Tests of the field library and projections, independent of the fallback.
#guard (Binary.index 2 (Binary.Reference.selectReduction (by decide : 0 < 2))).val == 3
#guard (Binary.code 2 (Pencils.inclusion (by decide : 1 ∣ 2)
    ((Binary.code 1).symm 1))).val == 1
#guard (Binary.code 1 (Cost.preparedChoice 1 1 1 1 1 0 0 0)).val == 0
#guard (Binary.code 1 (Cost.preparedChoice 1 1 1 1 1 1 0 0)).val == 1
#guard (Binary.code 1 (Cost.preparedChoice 1 1 2 1 1 1 0 0)).val == 0

open ExplicitRIP.Slope.Algorithm

-- GF(4) with polynomial X² + X + 1. Code 2 denotes X.
#guard ((preparedLibrary 2).mul (word 2 2) (word 2 2)).val == 3
#guard ((preparedLibrary 2).div (word 2 1) (word 2 0)).val == 0
#guard (evaluate preparedLibrary 2 2 (word 5 21)).val == 0
#guard (quotient preparedLibrary 2 (word 4 6) (word 1 0) (word 2 0)).val == 3
#guard (quotient preparedLibrary 2 (word 4 6) (word 1 0) (word 2 2)).val == 0

end ExplicitRIP.Examples
