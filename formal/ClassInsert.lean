import ClassCharge

/-! # Inserting one or two tests after fixing the support -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {D : Contact K m ι κ Y} {T : ℝ} {I J : Finset (Atom K m ι)}
variable {N : Lines K m → Lines K m → Prop} {f g : Signal K m ι κ}

variable {L δ : ℝ} {M P Q : Lines K m → Lines K m → Prop}

def Contact.control (D : Contact K m ι κ Y) (T L δ : ℝ) (I J : Finset (Atom K m ι))
    (P : Lines K m → Lines K m → Prop) (g : Signal K m ι κ) :=
  Safe D.t T L δ I (D.edges (fun i r ↦ D.heavyAt T I J i r ∧ ¬ P i r)) g

omit [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [CharP K 2]
    [DecidableEq ι] [Fintype κ] [Fintype Y] [DecidableEq Y] in
lemma Contact.rect.flip (h : D.rect N) : D.rev.rect (fun r i ↦ N i r) := by
  intro y x
  obtain ⟨p,q,hp⟩ := h x y
  exact ⟨q,p,fun r i hr hi ↦ (hp i r hi hr).trans and_comm⟩

theorem insert_right (h : Sound D T) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf : active I f) (hg : active J g)
    (hN : D.rect N) (hM : D.rect M) (hs : D.control T L δ I J P g)
    (hi : ∀ i r, P i r → M i r) :
    ‖D.form N f g - D.form (fun i r ↦ N i r ∧ M i r) f g‖ ≤ 3 * charge T L δ Y f g := by
  refine le_trans (join_three (y:=charge T L δ Y f g) (charge_light h hN hf hg L δ) ?_
    (charge_light h (MaskRect.and hN hM) hf hg L δ)) ?_
  · rw [big_diff]
    refine (form_missed h hL hδ hf (Safe.mono hs h.hT hL ?_)).trans (charge_miss h.hT L δ f g Y)
    intro i r hr
    obtain ⟨hl,hb,_,hn⟩ := mem_edges.mp hr
    exact mem_edges.mpr ⟨hl,hb,fun hp ↦ hn (hi i r hp)⟩
  · exact le_of_eq (by ring)

theorem insert_first (h : Sound D T) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf : active I f) (hg : active J g) (hN : D.rect N)
    (hs : D.control T L δ I J P g) (hi : ∀ i r, P i r → N i r) :
    ‖D.full f g - D.form N f g‖ ≤ 3 * charge T L δ Y f g := by
  simpa only [Contact.full,true_and] using insert_right h hL hδ hf hg (rect_all D) hN hs hi

omit [CharP K 2] [DecidableEq K] [DecidableEq ι] [Fintype Y] [DecidableEq Y] in
lemma reverse_distance (D : Contact K m ι κ Y) (N M : Lines K m → Lines K m → Prop)
    (f g : Signal K m ι κ) :
    ‖D.form N f g - D.form M f g‖ =
    ‖D.rev.form (fun r i ↦ N i r) g f - D.rev.form (fun r i ↦ M i r) g f‖ := by
  rw [form_reverse,form_reverse,← map_sub,Complex.norm_conj]

theorem insert_both (h : Sound D T) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf : active I f) (hg : active J g) (hN : D.rect N) (hM : D.rev.rect M)
    (hs : D.control T L δ I J P g) (hi : ∀ i r, P i r → N i r)
    (hs' : D.rev.control T L δ J I Q f) (hi' : ∀ i r, Q i r → M i r) :
    ‖D.full f g - D.form (fun i r ↦ N i r ∧ M r i) f g‖ ≤ 6 * charge T L δ Y f g := by
  refine (norm_break _ (D.form N f g) _).trans ?_
  rw [reverse_distance D N]
  have hr := insert_right h.rev hL hδ hg hf hN.flip hM hs' hi'
  rw [charge_symm T L δ Y g f] at hr
  exact (add_le_add (insert_first h hL hδ hf hg hN hs hi) hr).trans_eq (by ring)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.insert_right
#print axioms ExplicitRIP.Geometry.insert_first
#print axioms ExplicitRIP.Geometry.insert_both
