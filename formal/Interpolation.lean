import InterpolationDigits
import Mathlib.Algebra.Polynomial.Roots

/-!
# Counting list hits by interpolation

The nodes can lie in a subfield of the coefficient field. Each tuple
of coordinate polynomials specializes at θ to the successive H-powers
of a label. Too many hits force the curve polynomial to vanish, making
the label a root of a single nonzero polynomial of degree below H^j.
-/

open Finset Polynomial

namespace ExplicitRIP.Interpolation
noncomputable section

variable {E ι T : Type} [Field E] {H j m r : ℕ}

/-- Count distinct roots using an injective parametrization. -/
private lemma root_count {p : E[X]} (hp : p ≠ 0) (A : Finset ι)
    {γ : ι → E} (hγ : Function.Injective γ)
    (hv : ∀ z ∈ A, p.eval (γ z) = 0) : A.card ≤ p.natDegree := by
  by_contra! h
  exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun z : A ↦ γ z.val) (hγ.comp Subtype.val_injective)
    (fun z ↦ hv z.val z.property) (h.trans_eq (Fintype.card_coe A).symm))

variable [DecidableEq E]

/-- Nodes at which the polynomial tuple belongs to the prescribed list. -/
def hits (Z : Finset ι) (γ : ι → E) (D : ι → Finset (Fin j → E))
    (P : Fin j → E[X]) : Finset ι :=
  Z.filter fun z ↦ (fun i ↦ (P i).eval (γ z)) ∈ D z

/-- More hits than the degree bound force identically zero substitution. -/
theorem curve_eq_zero {Z : Finset ι} {γ : ι → E} (hγ : Function.Injective γ)
    {D : ι → Finset (Fin j → E)}
    {c : (Fin j → Fin r) → E[X]} (hc : ∀ a, (c a).natDegree ≤ r-1)
    (hv : Vanishes Z γ D c) {P : Fin j → E[X]} (hp : ∀ i, (P i).natDegree ≤ 2*m)
    (hmany : (1 + 2*m*j)*(r-1) < (hits Z γ D P).card) :
    alongCurve c P = 0 := by
  by_contra hn
  apply hmany.not_ge
  refine (root_count hn (hits Z γ D P) hγ ?_).trans (degree_alongCurve hc hp)
  intro z hz
  obtain ⟨hz, hy⟩ := mem_filter.mp hz
  rw [eval_alongCurve]
  exact hv z hz _ hy

/-- Fewer than H^j inputs can hit more lists than the substitution degree. -/
theorem exceptional_lt (Z : Finset ι) (γ : ι → E) (hγ : Function.Injective γ)
    (θ : E) (hθ : ∀ z ∈ Z, γ z ≠ θ) (D : ι → Finset (Fin j → E))
    (hr : 0 < r) (hrH : r ≤ H) (hA : (∑ z ∈ Z, (D z).card) < r^(j+1))
    (S : Finset T) (α : T → E) (hα : Function.Injective α)
    (P : T → Fin j → E[X]) (hdeg : ∀ t i, (P t i).natDegree ≤ 2*m)
    (hspec : ∀ t i, (P t i).eval θ = α t ^ (H^i.val)) :
    (S.filter (fun t ↦ (1 + 2*m*j)*(r-1) < (hits Z γ D (P t)).card)).card < H^j := by
  obtain ⟨c, hc, hd, hv⟩ := exists_normalized Z γ D θ hθ hA
  refine (root_count (labelPoly_ne_zero hrH hc) _ hα ?_).trans_lt
    ((degree_labelPoly hrH c θ).trans_lt (Nat.sub_lt (pow_pos (hr.trans_le hrH) _) one_pos))
  intro t ht
  have hz := curve_eq_zero hγ hd hv (hdeg t) (mem_filter.mp ht).2
  rw [← specialize c (P t) θ (α t) (hspec t), hz, eval_zero]

/-- Pay the full cap only for inputs above the ordinary threshold. -/
private lemma sum_threshold (S : Finset T) (f : T → ℕ) {b L : ℕ}
    (hcap : ∀ t ∈ S, f t ≤ H) (hbad : (S.filter (fun t ↦ L < f t)).card ≤ b) :
    ∑ t ∈ S, f t ≤ b * H + S.card * L := by
  calc
    _ ≤ ∑ t ∈ S, ((if L < f t then H else 0) + L) := by
      refine sum_le_sum fun t ht ↦ ?_
      split
      · exact (hcap t ht).trans (Nat.le_add_right _ _)
      · rename_i h
        simpa only [zero_add] using le_of_not_gt h
    _ = (S.filter (fun t ↦ L < f t)).card * H + S.card * L := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _

/-- The hit count for any injective node map into the coefficient field. -/
theorem hit_bound_on (Z : Finset ι) (γ : ι → E) (hγ : Function.Injective γ)
    (θ : E) (hZ : Z.card = H) (hθ : ∀ z ∈ Z, γ z ≠ θ) (D : ι → Finset (Fin j → E))
    (hr : 0 < r) (hrH : r ≤ H) (hA : (∑ z ∈ Z, (D z).card) < r^(j+1))
    (S : Finset T) (α : T → E) (hα : Function.Injective α)
    (P : T → Fin j → E[X]) (hdeg : ∀ t i, (P t i).natDegree ≤ 2*m)
    (hspec : ∀ t i, (P t i).eval θ = α t ^ (H^i.val)) :
    ∑ t ∈ S, (hits Z γ D (P t)).card ≤ H^j * H + S.card * ((1 + 2*m*j)*(r-1)) := by
  refine sum_threshold S (fun t ↦ (hits Z γ D (P t)).card) ?_ ?_
  · exact fun _ _ ↦ (card_filter_le _ _).trans_eq hZ
  · exact (exceptional_lt Z γ hγ θ hθ D hr hrH hA S α hα P hdeg hspec).le

/-- Specialization to a finite set of nodes in E disjoint from θ. -/
theorem hit_bound (Z : Finset E) (θ : E) (hZ : Z.card = H) (hθ : θ ∉ Z)
    (D : E → Finset (Fin j → E)) (hr : 0 < r) (hrH : r ≤ H)
    (hA : (∑ z ∈ Z, (D z).card) < r^(j+1))
    (S : Finset T) (α : T → E) (hα : Function.Injective α)
    (P : T → Fin j → E[X]) (hdeg : ∀ t i, (P t i).natDegree ≤ 2*m)
    (hspec : ∀ t i, (P t i).eval θ = α t ^ (H^i.val)) :
    ∑ t ∈ S, (Z.filter (fun z ↦ (fun i ↦ (P t i).eval z) ∈ D z)).card ≤
      H^j * H + S.card * ((1 + 2*m*j)*(r-1)) :=
  hit_bound_on Z id Function.injective_id θ hZ
    (fun _ hz he ↦ hθ (he ▸ hz)) D hr hrH hA S α hα P hdeg hspec

/-- A projection of the lists can merge tuples. It preserves every
original hit and cannot increase the total number of conditions. -/
theorem hit_bound_projection {Y : Type} [DecidableEq Y]
    (Z : Finset ι) (γ : ι → E) (hγ : Function.Injective γ)
    (θ : E) (hZ : Z.card = H) (hθ : ∀ z ∈ Z, γ z ≠ θ)
    (D : ι → Finset Y) (hr : 0 < r) (hrH : r ≤ H)
    (hA : (∑ z ∈ Z, (D z).card) < r^(j+1))
    (S : Finset T) (α : T → E) (hα : Function.Injective α)
    (P : T → Fin j → E[X]) (hdeg : ∀ t i, (P t i).natDegree ≤ 2*m)
    (hspec : ∀ t i, (P t i).eval θ = α t ^ (H^i.val))
    (π : T → ι → Y) (R : Y → Fin j → E)
    (heval : ∀ t z, R (π t z) = (fun i ↦ (P t i).eval (γ z))) :
    ∑ t ∈ S, (Z.filter (fun z ↦ π t z ∈ D z)).card ≤
      H^j * H + S.card * ((1 + 2*m*j)*(r-1)) := by
  let D' z := (D z).image R
  have hA' : (∑ z ∈ Z, (D' z).card) < r^(j+1) :=
    (sum_le_sum (fun z _ ↦ card_image_le (s := D z) (f := R))).trans_lt hA
  refine le_trans ?_ (hit_bound_on Z γ hγ θ hZ hθ D' hr hrH hA' S α hα P hdeg hspec)
  refine sum_le_sum fun t _ ↦ card_le_card ?_
  intro z hz
  obtain ⟨hz, hhit⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, mem_image.mpr ⟨π t z, hhit, heval t z⟩⟩

end
end ExplicitRIP.Interpolation

#print axioms ExplicitRIP.Interpolation.curve_eq_zero
#print axioms ExplicitRIP.Interpolation.exceptional_lt
#print axioms ExplicitRIP.Interpolation.hit_bound_on
#print axioms ExplicitRIP.Interpolation.hit_bound
#print axioms ExplicitRIP.Interpolation.hit_bound_projection

