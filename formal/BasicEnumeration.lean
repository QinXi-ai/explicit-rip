import AccessCost
import BruteFrameGrid
import EntryAlgorithmCubic
import PencilCost
import ReferenceFieldCost

/-! # Search sizes for a direct polynomial construction

Count the two pencils, all field-law cases in both samplers, their
arithmetic calls, the remaining field searches and the full frame scan.
These are finite domain sizes with repeated calls, before assigning
bit costs to individual tests. The estimates use the slower level rule.
-/

open Filter ExplicitRIP.Slope

namespace ExplicitRIP.RipSize.Algorithm.Enumeration

/-- Degree list for the scalar, scalar phase, modulation and cubic fields. -/
def other (j E : ℕ) := [80*j, 46*j, 100*E, Binary.cubicDegree (100*E)]

def pencils (j E : ℕ) :=
  Cost.testDomains (80*j) (n₀ j E / samplerM₁ 4459) (d E) (b j * samplerM₁ 4459) (m j E) +
  Cost.testDomains (80*j) (n₀ j E / samplerM₂ 4459) (d E) (b j * samplerM₂ 4459) (m j E)

/-- The arithmetic entries count calls, not the cost of executing a call. -/
def domains (j E : ℕ) :=
  pencils j E + Access.bill Access.cases (fun _ ↦ 0) (Access.samplerCalls 4459 j E) +
    ((Access.samplerCalls 4459 j E).map Prod.snd).sum +
    ((other j E).map Access.cases).sum + BruteFrame.setup j

variable {j E : ℕ}

theorem other_degrees (h : Admissible j E) (s : ℕ) (hs : s ∈ other j E) :
    0 < s ∧ s ≤ d E := by
  have he := h.E_pos
  have hj := h.pos
  have hk : j ≤ E := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (show j ≤ 448*j by omega))).trans h.size
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at hs
  unfold d
  rcases hs with rfl|rfl|rfl|rfl <;> try omega
  unfold Binary.cubicDegree
  omega

theorem other_cases (h : Admissible j E) :
    ((other j E).map Access.cases).sum ≤ 24 * (q E)^4 := by
  have hs {s : ℕ} (ha : s ∈ other j E) : Access.cases s ≤ 6*(q E)^4 :=
    (Cost.field_cases s).trans
      (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide) (other_degrees h s ha).2) 4))
  have h₁ := hs (s:=80*j) (by simp [other])
  have h₂ := hs (s:=46*j) (by simp [other])
  have h₃ := hs (s:=100*E) (by simp [other])
  have h₄ := hs (s:=Binary.cubicDegree (100*E)) (by simp [other])
  simp only [other, List.map_cons, List.map_nil, List.sum_cons,List.sum_nil]
  omega

/-- The actual first-success reduction can use the linear test for
each remaining field, charging at most 4s³ coordinate operations per word. -/
theorem other_reductions (h : Admissible j E) (s : ℕ) (hs : s ∈ other j E) :
    ∃ u : 0 < s,
      let search := Binary.Reference.searchCost u (Binary.trials s)
      search.1.getD 0 = Binary.reduction u ∧ search.2 ≤ q E * (4 * d E^3) := by
  obtain ⟨u,hu⟩ := other_degrees h s hs
  have hp := Binary.Reference.reduction_cost u
  exact ⟨u,hp.1,hp.2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)))⟩

theorem domains_le (h : Admissible j E) (hb : Access.SamplerBudget 4459 j E)
    (hf : BruteFrame.setup j ≤ q E) : domains j E ≤ (q E)^9 := by
  have hp : pencils j E ≤ 114 * (q E)^8 := Cost.both_domains h
  have hq : 365793 ≤ q E := by
    have hd := h.E_pos
    exact le_trans (by decide : 365793 ≤ (2:ℕ)^19)
      (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have h₁ : 1 ≤ q E := by omega
  have h₂ : d E ≤ q E := Nat.lt_two_pow_self.le
  have h₃ : q E ≤ q E^8 := Nat.le_self_pow (by decide) _
  have h₄ : q E^4 ≤ q E^8 := Nat.pow_le_pow_right h₁ (by decide)
  have hr : Access.bill Access.cases (fun _ ↦ 0) (Access.samplerCalls 4459 j E) ≤
      44592 * (6 * (q E)^4) := hb.reference_cases
  have ht := other_cases h
  have ha := hb.counts.2
  refine le_trans (b := 365793 * q E^8) ?_ ?_
  · unfold domains
    omega
  · rw [show (9:ℕ) = 8+1 by rfl,pow_succ' (q E) 8]
    exact Nat.mul_le_mul_right _ hq

/-- A cubic bound in the number of rows for both prescribed sides. -/
theorem selected :
    ∀ᶠ x : ℕ in atTop,
      let j := Slow.level x
      let E := Slow.exponent multiplier x
      Admissible j E ∧ domains j E ≤ x^3 ∧ domains j E ≤ (Slow.rows multiplier x)^3 := by
  have hd : 0 < multiplier := samplerM₂_pos _
  obtain ⟨a,ha⟩ := eventually_atTop.mp eventually_admissible
  filter_upwards [Slow.eventually_fit hd a, Access.selected_sampler,
    BruteFrame.selected_setup hd 0 1] with x hx hs ht
  obtain ⟨hj,hf,he,hp⟩ := hx
  let j := Slow.level x
  let E := Slow.exponent multiplier x
  have h : Admissible j E := ha _ hj _ he hp
  have hb := domains_le h hs.2 (by simpa only [pow_one,pow_zero,mul_one] using ht)
  have row : (q E)^3 ≤ x := by
    rw [q, ← pow_mul]
    apply Nat.pow_le_of_le_log hf.pos.ne'
    have hc : colBits j E ≤ Nat.log 2 x := hf.fits
    unfold colBits rowBits at hc
    unfold d
    omega
  have col : (q E)^3 ≤ Slow.rows multiplier x := by
    change (q E)^3 ≤ 2^(rowBits j E + colTensor j E x + 2*j)
    rw [q, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold d rowBits
    omega
  rw [show 9 = 3*3 by rfl, pow_mul] at hb
  exact ⟨h,hb.trans (Nat.pow_le_pow_left row _),hb.trans (Nat.pow_le_pow_left col _)⟩

end ExplicitRIP.RipSize.Algorithm.Enumeration

#print axioms ExplicitRIP.RipSize.Algorithm.Enumeration.other_degrees
#print axioms ExplicitRIP.RipSize.Algorithm.Enumeration.other_cases
#print axioms ExplicitRIP.RipSize.Algorithm.Enumeration.other_reductions
#print axioms ExplicitRIP.RipSize.Algorithm.Enumeration.domains_le
#print axioms ExplicitRIP.RipSize.Algorithm.Enumeration.selected
