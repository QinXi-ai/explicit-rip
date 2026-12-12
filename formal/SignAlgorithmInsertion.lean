import SignAlgorithmTable

/-! # Executable insertion sign of the first-seed tensor factor -/

open Finset Real ExplicitRIP.SignAlgorithm ExplicitRIP.SignTest ExplicitRIP.SignList

namespace ExplicitRIP.RipSize.Algorithm

variable (j : ℕ)

def insertAt (b : BatchIndex j) (s : FirstSeed j) (r : InputIndex j) : SeedRow j :=
  fun i ↦ if hi : i = b then s else other b r ⟨i,hi⟩

lemma insertAt_eq (b : BatchIndex j) (s : FirstSeed j) (r : InputIndex j) :
    insertAt j b s r = glue b s (other b r) := by
  funext i
  by_cases h : i = b
  · simp [insertAt,h]
  · rw [glue_ne h]
    simp [insertAt,h]

def localSign (σ : BatchIndex j × FirstSeed j → Bool) (a : FrameGroupIndex j)
    (i : BatchIndex j) (x y : FirstSeed j) : ℤ :=
  (if i = a.1 then sgn (σ (a.2,x)) else 1) * walshInt (walshLabel j) x y

theorem localSign_eq (σ : BatchIndex j × FirstSeed j → Bool) (a : FrameGroupIndex j)
    (i : BatchIndex j) (x y : FirstSeed j) :
    factors (walsh (walshLabel j)) σ a i x y =
      (localSign j σ a i x y : ℝ) / √(K j : ℝ) := by
  by_cases h : i = a.1 <;> simp [factors,h,signed,SignList.entry,localSign,
    walshInt_normalized,sgn_cast,mul_div_assoc]

def insertSign (σ : BatchIndex j × FirstSeed j → Bool) (a : FrameGroupIndex j)
    (s : FirstSeed j) (p : SeedRow j) (r : InputIndex j) : ℤ :=
  ∏ i, localSign j σ a i (p i) (insertAt j a.1 s r i)

lemma insertSign_abs (σ : BatchIndex j × FirstSeed j → Bool) (a : FrameGroupIndex j)
    (s : FirstSeed j) (p : SeedRow j) (r : InputIndex j) :
    |(insertSign j σ a s p r : ℝ)| = 1 := by
  simp only [insertSign,Int.cast_prod,abs_prod,localSign,Int.cast_mul,abs_mul,walshInt_abs,
    mul_one]
  exact prod_eq_one fun i _ ↦ by
    split
    · cases σ (a.2,p i) <;> norm_num [sgn]
    · norm_num

theorem insertSign_eq (σ : BatchIndex j × FirstSeed j → Bool) (a : FrameGroupIndex j)
    (s : FirstSeed j) (p : SeedRow j) (r : InputIndex j) :
    seedEntry (fun b : BatchIndex j ↦ other b) (walsh (walshLabel j)) σ a s p r =
      (insertSign j σ a s p r : ℝ) / √((K j : ℝ)^batch j) := by
  have he : (√(K j : ℝ))^batch j = √((K j : ℝ)^batch j) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← pow_mul,mul_comm (batch j),pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  simp only [seedEntry,tensor,localSign_eq,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,he,insertSign,Int.cast_prod,insertAt_eq]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.insertAt_eq
#print axioms ExplicitRIP.RipSize.Algorithm.insertSign_abs
#print axioms ExplicitRIP.RipSize.Algorithm.insertSign_eq
