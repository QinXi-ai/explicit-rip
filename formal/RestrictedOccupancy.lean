import RestrictedDirections

/-! # From marked points to ordinary and mixed support bounds -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly ExplicitRIP.Marking

variable {K : Type} [Field K] [DecidableEq K] {m : ℕ}
variable {E : Type*} [NormedAddCommGroup E]

def cut {ι : Type*} (P : ι → Prop) (w : ι → E) : ι → E := fun x ↦ if P x then w x else 0

lemma cut_en {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (w : ι → E) :
    en (cut P w) = ∑ x with P x, ‖w x‖^2 := by
  rw [en, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold cut
  by_cases hx : P x <;> simp [hx]

lemma cut_le {ι : Type*} [Fintype ι] (P : ι → Prop) (w : ι → E) :
    en (cut P w) ≤ en w := by
  rw [cut_en]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

lemma sub_cut {ι : Type*} (P : ι → Prop) (w : ι → E) :
    w - cut P w = cut (fun x ↦ ¬P x) w := by
  funext x
  by_cases h : P x <;> simp [cut, h]

def unrecorded (X M : Plane K m → Finset K) (a : K) (x : Plane K m) : Prop :=
  a ∉ X x ∧ a ∉ M x

def ordinaryOn (g : K) (C : Finset (K × V K m)) (X : Plane K m → Finset K)
    (a : K) (x : Plane K m) : Prop :=
  a ∉ X x ∧ (a,intercept (a+g) x) ∈ C

variable [Fintype K]

lemma cut_costs (T : Finset K) (C : Finset (K × V K m)) (g : K)
    (first M : Plane K m → Finset K) {b : ℕ}
    (hf : ∀ x, (first x).card ≤ 1) (hM : ∀ x, (M x).card < 2*b)
    (w : Plane K m → E) :
    let X := special (candidateDirections C g) first
    (∑ a ∈ T, en (cut (fun x ↦ a ∈ X x) w)) ≤ 2 * en w ∧
    (∑ a ∈ T, en (cut (fun x ↦ a ∉ X x ∧ a ∈ M x) w)) ≤ 2*(b:ℝ) * en w ∧
    (∑ a ∈ T, en (w - cut (unrecorded X M a) w)) ≤ (2*(b:ℝ)+2) * en w := by
  intro X
  have h₁ (a : K) : en (w - cut (unrecorded X M a) w) =
      ∑ x with ¬(a ∉ X x ∧ a ∉ M x), ‖w x‖^2 := by
    rw [sub_cut]
    exact cut_en (fun x ↦ ¬(a ∉ X x ∧ a ∉ M x)) w
  have h₂ (a : K) : en (cut (fun x ↦ a ∈ X x) w) = ∑ x with a ∈ X x, ‖w x‖^2 :=
    cut_en _ _
  have h₃ (a : K) : en (cut (fun x ↦ a ∉ X x ∧ a ∈ M x) w) =
      ∑ x with a ∉ X x ∧ a ∈ M x, ‖w x‖^2 := cut_en _ _
  simp only [h₁,h₂,h₃]
  simpa only [en, X, Nat.cast_mul, Nat.cast_ofNat] using
    exceptional_energy univ T (candidateDirections C g) first M (fun x ↦ ‖w x‖^2)
      (fun _ _ ↦ sq_nonneg _) (fun x _ ↦ hf x) (fun x _ ↦ hM x)

def atLine (g a : K) (p w : V K m) : Plane K m := (p+(a+g) • w,w)

omit [Fintype K] [DecidableEq K] in
lemma atLine_coset (g a : K) (p w : V K m) {U : Submodule K (V K m)} (u : U) :
    atLine g a p (w+u) - atLine g a p w ∈ graphDir g a U := by
  change (p+(a+g) • (w+(u:V K m))) - (p+(a+g) • w) =
    (a+g) • (w+(u:V K m)-w) ∧ w+(u:V K m)-w ∈ U
  simp only [smul_add, ← add_assoc, add_sub_cancel_left,
    and_iff_left u.property]

def residualCoset (S : Finset (Plane K m)) (M : Plane K m → Finset K) (g a : K)
    (U : Submodule K (V K m)) (p w : V K m) : Finset U :=
  univ.filter fun u ↦ atLine g a p (w+u) ∈ S ∧ a ∉ M (atLine g a p (w+u))

lemma residualCoset_bound (S : Finset (Plane K m)) (M : Plane K m → Finset K)
    (g a : K) (U : Submodule K (V K m)) (p w : V K m) :
    (residualCoset S M g a U p w).card ≤
      (S.filter fun x ↦ x-atLine g a p w ∈ graphDir g a U ∧ a ∉ M x).card := by
  refine card_le_card_of_injOn (fun u : U ↦ atLine g a p (w+u)) ?_ ?_
  · intro u hu
    obtain ⟨_,hs,hm⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hs, atLine_coset _ _ _ _ u,hm⟩
  · intro u _ v _ he
    exact Subtype.ext (add_left_cancel (congrArg Prod.snd he : w+(u:V K m) = w+v))

lemma residualCoset_support (S : Finset (Plane K m)) (M X : Plane K m → Finset K)
    (g a : K) (U : Submodule K (V K m)) (w : Plane K m → E) (hs : ∀ x ∉ S, w x = 0)
    (p l : V K m) (u : U) (hu : u ∉ residualCoset S M g a U p l) :
    lineSlice (a+g) p (cut (unrecorded X M a) w) (l+u) = 0 := by
  change (if unrecorded X M a (atLine g a p (l+u)) then w (atLine g a p (l+u)) else 0) = 0
  split
  · next h => exact hs _ (fun hh ↦ hu (mem_filter.mpr ⟨mem_univ _,hh,h.2⟩))
  · rfl

def residualLine (S : Finset (Plane K m)) (X : Plane K m → Finset K)
    (C : Finset (K × V K m)) (g a : K) (p : V K m) : Finset (V K m) :=
  univ.filter fun l ↦ (a,p) ∈ C ∧ atLine g a p l ∈ S ∧ a ∉ X (atLine g a p l)

lemma residualLine_bound (S : Finset (Plane K m)) (first : Plane K m → Finset K)
    (C : Finset (K × V K m)) (g a : K) (p : V K m) :
    (residualLine S (special (candidateDirections C g) first) C g a p).card ≤ C.card := by
  by_cases h : (a,p) ∈ C
  · refine le_trans ?_ ((ordinary_candidate_le S C g first h).trans
      (card_le_card (filter_subset _ _)))
    refine card_le_card_of_injOn (atLine g a p) ?_ ?_
    · intro l hl
      obtain ⟨_,_,hs,hm⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hs,rfl,hm⟩
    · exact fun _ _ _ _ he ↦ congrArg Prod.snd he
  simp [residualLine,h]

lemma residualLine_support (S : Finset (Plane K m)) (X : Plane K m → Finset K)
    (C : Finset (K × V K m)) (g a : K) (w : Plane K m → E)
    (hs : ∀ x ∉ S, w x = 0) (p l : V K m) (hl : l ∉ residualLine S X C g a p) :
    lineSlice (a+g) p (cut (ordinaryOn g C X a) w) l = 0 := by
  change (if ordinaryOn g C X a (atLine g a p l) then w (atLine g a p l) else 0) = 0
  split
  · next h =>
    have hh : (a,p) ∈ C := by simpa [atLine,intercept] using h.2
    exact hs _ (fun hw ↦ hl (mem_filter.mpr ⟨mem_univ _,hh,hw,h.1⟩))
  · rfl

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.cut_costs
#print axioms ExplicitRIP.Geometry.residualCoset_bound
#print axioms ExplicitRIP.Geometry.residualCoset_support
#print axioms ExplicitRIP.Geometry.residualLine_bound
#print axioms ExplicitRIP.Geometry.residualLine_support
