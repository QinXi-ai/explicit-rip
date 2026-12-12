import SignListRel
import Mathlib.Data.Fintype.Pi

/-! # Sign flips and coordinate averages -/

open Finset

namespace ExplicitRIP.SignList
noncomputable section

variable {ι : Type} [DecidableEq ι]

/-- Flip the sign at a single coordinate. -/
def flipAt (i : ι) (σ : ι → Bool) (j : ι) := if j = i then !(σ j) else σ j

@[simp] lemma flipAt_self (i : ι) (σ : ι → Bool) : flipAt i σ i = !(σ i) := by
  simp [flipAt]

lemma flipAt_other {i j : ι} (h : j ≠ i) (σ : ι → Bool) : flipAt i σ j = σ j :=
  ite_eq_right h

@[simp] lemma flipAt_twice (i : ι) (σ : ι → Bool) : flipAt i (flipAt i σ) = σ := by
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

lemma flips_commute (i j : ι) (σ : ι → Bool) :
    flipAt i (flipAt j σ) = flipAt j (flipAt i σ) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp only [flipAt,hi,hj,↓reduceIte] <;> simp_all

def flipEquiv (i : ι) : (ι → Bool) ≃ (ι → Bool) :=
  ⟨flipAt i, flipAt i, flipAt_twice i, flipAt_twice i⟩

def pairAvg (i : ι) (Y : (ι → Bool) → ℝ) (σ : ι → Bool) := (Y σ + Y (flipAt i σ))/2

lemma pairAvg_pos {Y : (ι → Bool) → ℝ} (h : ∀ σ, 0 < Y σ) (i : ι) (σ : ι → Bool) :
    0 < pairAvg i Y σ := div_pos (add_pos (h _) (h _)) (by norm_num)

@[simp] lemma pairAvg_invariant (i : ι) (Y : (ι → Bool) → ℝ) (σ : ι → Bool) :
    pairAvg i Y (flipAt i σ) = pairAvg i Y σ := by
  rw [pairAvg, flipAt_twice, add_comm, pairAvg]

lemma pairAvg_commute (i j : ι) (Y : (ι → Bool) → ℝ) :
    pairAvg i (pairAvg j Y) = pairAvg j (pairAvg i Y) := by
  funext σ
  simp only [pairAvg, flips_commute i j]
  ring

lemma pairAvg_preserves {j : ι} {Y : (ι → Bool) → ℝ} (i : ι)
    (h : ∀ σ, Y (flipAt j σ) = Y σ) (σ : ι → Bool) :
    pairAvg i Y (flipAt j σ) = pairAvg i Y σ := by
  rw [pairAvg, flips_commute, h, h, pairAvg]

/-- Flips generate the entire sign cube, including the zero-coordinate case. -/
lemma eq_of_all_flips [Fintype ι] {Y : (ι → Bool) → ℝ}
    (h : ∀ i σ, Y (flipAt i σ) = Y σ) (σ τ : ι → Bool) : Y σ = Y τ := by
  have same (S : Finset ι) (a b : ι → Bool) (he : ∀ i ∉ S, a i = b i) : Y a = Y b := by
    induction S using Finset.induction_on generalizing a b with
    | empty => exact congrArg Y (funext fun i ↦ he i (notMem_empty _))
    | @insert i S hi ih =>
      by_cases heq : a i = b i
      · apply ih
        intro j hj
        by_cases hji : j = i
        · rwa [hji]
        exact he j (by simp [hji,hj])
      rw [← h i a]
      apply ih
      intro j hj
      by_cases hji : j = i
      · rw [hji, flipAt_self]
        cases hea : a i <;> cases heb : b i <;> simp_all
      rw [flipAt_other hji]
      exact he j (by simp [hji,hj])
  exact same univ σ τ (by simp)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.eq_of_all_flips
#print axioms ExplicitRIP.SignList.pairAvg_commute

