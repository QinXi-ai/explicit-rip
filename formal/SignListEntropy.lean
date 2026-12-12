import SignListCube
import SignTestBase

/-!
# Tensorization of entropy on a finite sign cube

Averaging a coordinate decreases each of the other relative-entropy
terms by joint midpoint convexity. Induction removes the coordinates
one at a time. The empty set of coordinates leaves a constant function.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

def entropy {α : Type} [Fintype α] (Y : α → ℝ) :=
  avg (fun x ↦ Y x * log (Y x)) - avg Y * log (avg Y)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def localEntropy (i : ι) (Y : (ι → Bool) → ℝ) :=
  avg (fun σ ↦ relative (Y σ) (pairAvg i Y σ))

lemma avg_flip (i : ι) (Y : (ι → Bool) → ℝ) :
    avg (fun σ ↦ Y (flipAt i σ)) = avg Y := avg_equiv (flipEquiv i) Y

lemma avg_pair (i : ι) (Y : (ι → Bool) → ℝ) : avg (pairAvg i Y) = avg Y := by
  have h : pairAvg i Y = fun σ ↦ (1/2) * (Y σ + Y (flipAt i σ)) := by
    funext σ
    rw [pairAvg]
    ring
  rw [h, avg_mul, avg_add, avg_flip]
  ring

lemma entropy_split (i : ι) (Y : (ι → Bool) → ℝ) :
    entropy Y = localEntropy i Y + entropy (pairAvg i Y) := by
  have he : avg (fun σ ↦ Y σ * log (pairAvg i Y σ)) =
      avg (fun σ ↦ pairAvg i Y σ * log (pairAvg i Y σ)) := by
    rw [← avg_pair i (fun σ ↦ Y σ * log (pairAvg i Y σ))]
    congr 1
    funext σ
    rw [pairAvg]
    simp only [pairAvg_invariant]
    rw [pairAvg]
    ring
  unfold entropy localEntropy relative
  rw [avg_sub, he, avg_pair]
  ring

lemma localEntropy_pair {Y : (ι → Bool) → ℝ} (hY : ∀ σ, 0 < Y σ) (i j : ι) :
    localEntropy j (pairAvg i Y) ≤ localEntropy j Y := by
  unfold localEntropy
  rw [pairAvg_commute j i, ← avg_pair i (fun σ ↦ relative (Y σ) (pairAvg j Y σ))]
  exact avg_mono fun σ ↦ relative_midpoint (hY σ) (pairAvg_pos hY j σ)
    (hY (flipAt i σ)) (pairAvg_pos hY j (flipAt i σ))

private lemma entropy_on (S : Finset ι) (Y : (ι → Bool) → ℝ) (hY : ∀ σ, 0 < Y σ)
    (hinv : ∀ i ∉ S, ∀ σ, Y (flipAt i σ) = Y σ) :
    entropy Y ≤ ∑ i ∈ S, localEntropy i Y := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    have he : Y = fun _ ↦ Y (fun _ ↦ false) :=
      funext fun σ ↦ eq_of_all_flips (fun i ↦ hinv i (notMem_empty _)) σ _
    rw [he, entropy, avg_const, avg_const, sub_self, sum_empty]
  | @insert i S hi ih =>
    have hinv' (j : ι) (hj : j ∉ S) (σ : ι → Bool) :
        pairAvg i Y (flipAt j σ) = pairAvg i Y σ := by
      by_cases he : j = i
      · rw [he, pairAvg_invariant]
      exact pairAvg_preserves i (hinv j (by simp [he,hj])) σ
    rw [entropy_split i, sum_insert hi]
    exact add_le_add le_rfl ((ih _ (pairAvg_pos hY i) hinv').trans
      (sum_le_sum fun j _ ↦ localEntropy_pair hY i j))

theorem tensorization (Y : (ι → Bool) → ℝ) (hY : ∀ σ, 0 < Y σ) :
    entropy Y ≤ ∑ i, localEntropy i Y :=
  entropy_on univ Y hY (fun i hi ↦ (hi (mem_univ i)).elim)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.entropy_split
#print axioms ExplicitRIP.SignList.tensorization

