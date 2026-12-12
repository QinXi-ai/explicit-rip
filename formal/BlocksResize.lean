import BlocksBase
import BlocksStack
import ResizeAlgorithm

/-! # Transport of the classwise bound through the final resizing -/

open Filter Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.RipSize.Blocks
noncomputable section

variable {j E M n u : ℕ} {C : ℝ} {a : Admissible j E}

/-- The sets of permitted atoms may vary separately in each Walsh copy. -/
def Copies (a : Admissible j E) (u : ℕ) (x : Fin (2^(colBits j E+u)) → ℂ) :=
  ∀ c, Allowed a (fun i ↦ x ((splitIndex u (colBits j E)).symm (c,i)))

def RowInputs (a : Admissible j E) (M : ℕ) :=
  Copies a (rowTensor j E M)

def ColumnInputs (a : Admissible j E) (n : ℕ) (x : Fin n → ℂ) :=
  Copies a (colTensor j E n) (zeroExtend x)

private lemma copy_cost {p : ℕ} (hC : 0 ≤ C) (hp : 4^j ≤ p) :
    C / (4 : ℝ)^j + (1 + C/(4 : ℝ)^j)/p ≤ (2*C+1)/(4 : ℝ)^j := by
  have hp' : (4 : ℝ)^j ≤ p := by exact_mod_cast hp
  have he : C / (4 : ℝ)^j ≤ C := div_le_self hC (one_le_pow₀ (by norm_num))
  calc
    _ ≤ C / (4 : ℝ)^j + (1 + C)/(4 : ℝ)^j := by gcongr
    _ = _ := by ring

theorem Good.copies (h : Good a (C/(4:ℝ)^j)) (hC : 0 ≤ C)
    (hp : 4^j ≤ M / 2^(rowBits j E + u))
    {x : Fin (2^(colBits j E+u)) → ℂ} (hx : Copies a u x) :
    Bound (normalize (repeatRows M (enlargeSigns u (base j E)))) ((2*C+1)/(4:ℝ)^j) x := by
  have hp' : 0 < M / 2^(rowBits j E + u) := lt_of_lt_of_le (by positivity) hp
  have hm : 2^(rowBits j E + u) ≤ M :=
    le_of_not_gt fun hlt ↦ hp'.ne' (Nat.div_eq_of_lt hlt)
  exact (repeat_bound hm (enlarge fun c ↦ h _ (hx c))).mono (copy_cost hC hp)

theorem Good.resize_rows (h : Good a (C/(4:ℝ)^j)) (hC : 0 ≤ C)
    (hp : 4^j ≤ M / 2^(rowBits j E + rowTensor j E M)) :
    ∀ x, RowInputs a M x →
      Bound (normalize (resizeRows j E M (base j E))) ((2*C+1)/(4:ℝ)^j) x :=
  fun _ hx ↦ h.copies hC hp hx

theorem Good.resize_columns (h : Good a (C/(4:ℝ)^j)) (hC : 0 ≤ C)
    (hn : n ≤ 2^(colBits j E + colTensor j E n)) :
    ∀ x, ColumnInputs a n x →
      Bound (normalize (resizeColumns j E n (base j E))) ((2*C+1)/(4:ℝ)^j) x := by
  intro x hx
  apply prefix_bound hn
  refine h.copies hC ?_ hx
  rw [Nat.le_div_iff_mul_le (by positivity),show (4:ℕ)^j = 2^(2*j) from (pow_mul 2 2 j).symm,
    mul_comm,← pow_add]

end
end ExplicitRIP.RipSize.Blocks

#print axioms ExplicitRIP.RipSize.Blocks.Good.copies
#print axioms ExplicitRIP.RipSize.Blocks.Good.resize_rows
#print axioms ExplicitRIP.RipSize.Blocks.Good.resize_columns
