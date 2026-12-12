import ResizeAlgorithmStack
import ResizeAlgorithmWalsh
import RipAlgorithmShape

/-! # Executable sign matrices at the two prescribed dimensions

An entry uses one base sign, the product of u Walsh signs, and integer
quotients and remainders. There is no choice of subsets or permutations.
The entry normalization always uses the final row count.
-/

namespace ExplicitRIP.RipSize.Algorithm

def resizeRows (j E M : ℕ) (A : BaseSigns j E) :
    Signs M (2^(colBits j E + rowTensor j E M)) :=
  repeatRows M (enlargeSigns (rowTensor j E M) A)

def resizeColumns (j E n : ℕ) (A : BaseSigns j E) :
    Signs (2^(rowBits j E + colTensor j E n + 2*j)) n :=
  let u := colTensor j E n
  prefixColumns n (repeatRows (2^(rowBits j E + u + 2*j)) (enlargeSigns u A))

def byRows (D M : ℕ) (A : BaseSigns (level M) (exponent D M)) : Signs M (columns D M) :=
  resizeRows _ _ M A

def byColumns (D n : ℕ) (A : BaseSigns (level n) (exponent D n)) : Signs (rows D n) n :=
  resizeColumns _ _ n A

variable {C : ℝ} {j E D M n : ℕ}

private lemma stack_bound (hC : 0 ≤ C) {p : ℕ} (hp : 4^j ≤ p) :
    C / (4 : ℝ)^j + (1 + C/(4 : ℝ)^j)/p ≤ (2*C+1)/(4 : ℝ)^j := by
  have hp' : (4 : ℝ)^j ≤ p := by exact_mod_cast hp
  have he : C / (4 : ℝ)^j ≤ C := div_le_self hC (one_le_pow₀ (by norm_num))
  calc
    _ ≤ C / (4 : ℝ)^j + (1 + C)/(4 : ℝ)^j := by gcongr
    _ = _ := by ring

theorem resizeRows_rip (hf : Fit M j E) (hC : 0 ≤ C) {A : BaseSigns j E}
    (h : FlatRIP (normalize A) (baseK E) (C/(4:ℝ)^j)) :
    FlatRIP (normalize (resizeRows j E M A)) (baseK E) ((2*C+1)/(4:ℝ)^j) := by
  have hm : 2^(rowBits j E + rowTensor j E M) ≤ M :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans (row_shape hf).1
  exact (repeatRows_partial (enlargeSigns_rip _ h) hm).mono le_rfl
    (stack_bound hC (row_copies hf).1)

theorem resizeColumns_rip (hf : Fit n j E) {A : BaseSigns j E}
    (h : FlatRIP (normalize A) (baseK E) (C/(4:ℝ)^j)) :
    FlatRIP (normalize (resizeColumns j E n A)) (baseK E) (C/(4:ℝ)^j) := by
  let u := colTensor j E n
  have he : 2^(2*j) * 2^(rowBits j E + u) = 2^(rowBits j E + u + 2*j) := by
    rw [mul_comm,← pow_add]
  exact prefixColumns_rip (repeatRows_full (enlargeSigns_rip u h) (by positivity) he)
    (col_shape hf).1

theorem byRows_rip (hf : Fit M (level M) (exponent D M)) (hC : 0 ≤ C)
    {A : BaseSigns (level M) (exponent D M)}
    (h : FlatRIP (normalize A) (baseK (exponent D M)) (C/(4:ℝ)^(level M))) :
    FlatRIP (normalize (byRows D M A)) (baseK (exponent D M)) ((2*C+1)/(4:ℝ)^(level M)) :=
  resizeRows_rip hf hC h

theorem byColumns_rip (hf : Fit n (level n) (exponent D n))
    {A : BaseSigns (level n) (exponent D n)}
    (h : FlatRIP (normalize A) (baseK (exponent D n)) (C/(4:ℝ)^(level n))) :
    FlatRIP (normalize (byColumns D n A)) (baseK (exponent D n)) (C/(4:ℝ)^(level n)) :=
  resizeColumns_rip hf h

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.resizeRows_rip
#print axioms ExplicitRIP.RipSize.Algorithm.resizeColumns_rip
#print axioms ExplicitRIP.RipSize.Algorithm.byRows_rip
#print axioms ExplicitRIP.RipSize.Algorithm.byColumns_rip
