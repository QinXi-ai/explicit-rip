import SignTestGramExtend
import SignTestUnion

/-! # Simultaneous Gram tests on all lattice vectors -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

def gramCut (N ι : Type) [Fintype N] [Fintype ι] :=
  256 * √((Fintype.card ι : ℝ) / Fintype.card N)

variable {N ι : Type} [Fintype N] [Nonempty N] [Fintype ι]

lemma gramCut_le_one (h : 65536 * Fintype.card ι ≤ Fintype.card N) :
    gramCut N ι ≤ 1 := by
  have hn : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have h' : 65536 * (Fintype.card ι : ℝ) ≤ Fintype.card N := by exact_mod_cast h
  rw [gramCut, ← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, sq_sqrt (by positivity),
    ← mul_div_assoc, div_le_iff₀ hn]
  norm_num
  exact h'

private lemma gram_small (N ι : Type) [Fintype N] [Fintype ι] [Nonempty N] [Nonempty ι] :
    exp (65 * Fintype.card ι) *
      (2 * exp (-(Fintype.card N : ℝ)*gramCut N ι^2/256)) < 1/4 := by
  have hn : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [mul_left_comm, ← exp_add, gramCut, mul_pow, sq_sqrt (by positivity)]
  rw [show 65 * (Fintype.card ι : ℝ) + -(Fintype.card N : ℝ) *
      (256^2 * ((Fintype.card ι : ℝ) / Fintype.card N)) / 256 =
      -(191 * Fintype.card ι) by field_simp; ring]
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith only [hm, add_one_le_exp (191 * (Fintype.card ι : ℝ))]

theorem gram_failure (N ι : Type) [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]
    [Nonempty N] [Nonempty ι] (h : 65536 * Fintype.card ι ≤ Fintype.card N) :
    avg (fun σ : N → ι → Bool ↦ fail (GramTests (net ι) (gramCut N ι) (seed σ))) < 1/4 := by
  let p (σ : N → ι → Bool) (x : ↥(net ι)) := |gram (seed σ) x.val| ≤ gramCut N ι
  have hh (x : ↥(net ι)) : avg (fun σ ↦ fail (p σ x)) ≤
      2 * exp (-(Fintype.card N : ℝ)*gramCut N ι^2/256) := by
    refine (avg_mono (fun σ ↦ fail_abs (gram (seed σ) x.val) (gramCut N ι))).trans ?_
    exact gram_tail N x.val (net_sq x.property) (by unfold gramCut; positivity) (gramCut_le_one h)
  refine lt_of_le_of_lt (avg_mono (g := fun σ ↦ fail (∀ x, p σ x))
    (fun _ ↦ fail_mono (fun ha x hx ↦ ha ⟨x,hx⟩))) ?_
  refine lt_of_le_of_lt (avg_fail_forall_le p hh) ?_
  rw [Fintype.card_coe]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (net_card ι) (by positivity)) (gram_small N ι)

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.gramCut_le_one
#print axioms ExplicitRIP.SignTest.gram_failure
