import RipAlgorithmField
import Mathlib.Data.List.OfFn

/-! # Ordered field search and prefixes of finite sums -/

open Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

variable {n : ℕ}

/-- A successful search in enumeration order selects the least admissible code. -/
theorem leastCode {α : Type} (e : α ≃ Fin n) (p : α → Bool) (a d : α)
    (h : ∃ b, p b = true) :
    (((List.finRange n).map e.symm).find? p).getD d = a →
    p a = true ∧ ∀ b, p b = true → (e a).val ≤ (e b).val := by
  intro ha
  have hf : ((List.finRange n).map e.symm).find? p = some a := by
    cases he : ((List.finRange n).map e.symm).find? p with
    | none =>
      obtain ⟨b, hb⟩ := h
      exact ((List.find?_eq_none.mp he) b
        (List.mem_map.mpr ⟨e b, List.mem_finRange _, e.symm_apply_apply b⟩) hb).elim
    | some b =>
      rw [he] at ha
      exact congrArg some ha
  rw [List.finRange, List.map_ofFn, List.find?_ofFn_eq_some] at hf
  obtain ⟨hpa, j, hj, hl⟩ := hf
  change e.symm j = a at hj
  refine ⟨hpa, fun b hb ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have hj' : e a = j := by rw [← hj, e.apply_symm_apply]
  rw [hj'] at hlt
  exact hl (e b) hlt (by simpa only [Function.comp_apply, e.symm_apply_apply] using hb)

/-- The characterization includes the first-word convention of `Binary.reduction`. -/
theorem eq_reduction_iff (hn : 0 < n) (a : Binary.Word n) :
    a = Binary.reduction hn ↔ Binary.Valid hn a ∧
      ∀ b, Binary.Valid hn b → (Binary.index n a).val ≤ (Binary.index n b).val := by
  have hm : Binary.Valid hn (Binary.reduction hn) ∧
      ∀ b, Binary.Valid hn b →
        (Binary.index n (Binary.reduction hn)).val ≤ (Binary.index n b).val := by
    let p := fun r ↦ decide (Binary.Valid hn r)
    have hex : ∃ b, p b = true := by
      obtain ⟨b, hb⟩ := Binary.valid_exists hn
      exact ⟨b, decide_eq_true hb⟩
    have hs := leastCode (Binary.index n) p (Binary.reduction hn) 0 hex rfl
    simpa only [p, decide_eq_true_eq] using hs
  refine ⟨fun h ↦ h.symm ▸ hm, fun ⟨ha, hl⟩ ↦ ?_⟩
  exact (Binary.index n).injective (Fin.ext (le_antisymm (hl _ hm.1) (hm.2 _ ha)))

variable {α : Type} [AddCommMonoid α]

def prefixSum (v : Fin n → α) (k : ℕ) : α :=
  ∑ j : Fin n with j.val < k, v j

lemma prefixSum_zero (v : Fin n → α) : prefixSum v 0 = 0 := by simp [prefixSum]

lemma prefixSum_succ (v : Fin n → α) (k : ℕ) (hk : k < n) :
    prefixSum v (k + 1) = prefixSum v k + v ⟨k, hk⟩ := by
  have he : (univ.filter fun j : Fin n ↦ j.val < k + 1) =
      insert (⟨k, hk⟩ : Fin n) (univ.filter fun j ↦ j.val < k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  unfold prefixSum
  rw [he, sum_insert (by simp), add_comm]

lemma prefixSum_end (v : Fin n → α) : prefixSum v n = ∑ t, v t := by
  simp [prefixSum]

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.eq_reduction_iff
#print axioms ExplicitRIP.Bounded.prefixSum_succ
