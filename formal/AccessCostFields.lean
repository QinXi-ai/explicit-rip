import AccessCostSampler
import BinaryCost

/-! # Accounting for field presentations and field operations

A slot of degree s and multiplicity t is charged F(s)+t G(s). The
same presentation can be reused. The bounds below also cover paying
the setup charge in full at each of the slots.
-/

namespace ExplicitRIP.RipSize.Algorithm.Access

def bill (F G : ℕ → ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun p ↦ F p.1 + p.2 * G p.1).sum

variable {P Q j E : ℕ}

private lemma bill_le (F G : ℕ → ℕ) (L : List (ℕ × ℕ))
    (h : ∀ p ∈ L, F p.1 ≤ P ∧ G p.1 ≤ Q) :
    bill F G L ≤ L.length * P + (L.map Prod.snd).sum * Q := by
  induction L with
  | nil => simp [bill]
  | cons p L ih =>
    have hp := h p (List.mem_cons_self)
    have hl := ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
    unfold bill at hl ⊢
    rw [List.map_cons,List.sum_cons,List.length_cons,List.map_cons,List.sum_cons,
      Nat.add_mul,Nat.add_mul]
    refine (Nat.add_le_add (Nat.add_le_add hp.1 (Nat.mul_le_mul_left _ hp.2)) hl).trans_eq ?_
    ring

theorem SamplerBudget.charge_le (h : SamplerBudget 4459 j E) (F G : ℕ → ℕ)
    (hf : ∀ s, 0 < s → s ≤ d E → F s ≤ P) (hg : ∀ s, 0 < s → s ≤ d E → G s ≤ Q) :
    bill F G (samplerCalls 4459 j E) ≤ 44592 * P + (71348*d E + 26754) * Q := by
  have ht (p) (hp : p ∈ samplerCalls 4459 j E) : F p.1 ≤ P ∧ G p.1 ≤ Q := by
    obtain ⟨hs,hs'⟩ := h.fields _ hp
    exact ⟨hf _ hs hs',hg _ hs hs'⟩
  obtain ⟨hl,hw⟩ := h.counts
  refine (bill_le _ _ _ ht).trans ?_
  rw [hl]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _

/-- Number of bits in all basis-product tensors if stored separately. -/
theorem SamplerBudget.tensor_bits (h : SamplerBudget 4459 j E) :
    bill (fun s ↦ s^3) (fun _ ↦ 0) (samplerCalls 4459 j E) ≤ 44592 * (d E)^3 := by
  simpa using h.charge_le (fun s ↦ s^3) (fun _ ↦ 0)
    (fun _ _ hs ↦ Nat.pow_le_pow_left hs 3) (Q:=0) (fun _ _ _ ↦ le_rfl)

/-- The candidate-law pairs checked in a complete enumeration before
any early stopping. This counts cases, without assigning unit bit cost. -/
def cases (s : ℕ) := (Binary.trials s).length * Fintype.card (Cost.Laws (Binary.Word s))

theorem SamplerBudget.reference_cases (h : SamplerBudget 4459 j E) :
    bill cases (fun _ ↦ 0) (samplerCalls 4459 j E) ≤ 44592 * (6*(2^(d E))^4) := by
  have hb (s : ℕ) (_ : 0 < s) (hs : s ≤ d E) : cases s ≤ 6*(2^(d E))^4 :=
    (Cost.field_cases s).trans
      (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hs) 4))
  simpa using h.charge_le cases (fun _ ↦ 0) hb (Q:=0) (fun _ _ _ ↦ le_rfl)

theorem packed_laws {s : ℕ} (hs : 0 < s) (r : Binary.Word s) :
    Slope.Algorithm.check hs r ↔ ∀ t, Cost.law hs r t := by
  rw [← Cost.valid_iff_laws]
  simp only [Slope.Algorithm.check,Slope.Algorithm.packedProd_eq,Binary.Valid]

end ExplicitRIP.RipSize.Algorithm.Access

#print axioms ExplicitRIP.RipSize.Algorithm.Access.SamplerBudget.charge_le
#print axioms ExplicitRIP.RipSize.Algorithm.Access.SamplerBudget.tensor_bits
#print axioms ExplicitRIP.RipSize.Algorithm.Access.SamplerBudget.reference_cases
#print axioms ExplicitRIP.RipSize.Algorithm.Access.packed_laws
