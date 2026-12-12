import ClassHeavy

/-! # A class pair, restricted on arbitrary whole line pairs -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

/-- All data for one ordered pair of classes. -/
structure Contact (K : Type) (m : ℕ) (ι κ Y : Type) [Fintype ι] where
  a : K
  g : K
  t : K
  B : Y → Mtx K m
  c : V K m → Y
  d : V K m → Y
  u : Free K m → ι → EuclideanSpace ℂ ι
  G : κ → κ → ℂ

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def adjGram (G : κ → κ → ℂ) : κ → κ → ℂ := fun j k ↦ conj (G k j)

def Contact.rev (D : Contact K m ι κ Y) : Contact K m ι κ Y :=
  ⟨D.g,D.a,D.t,D.B,D.d,D.c,D.u,adjGram D.G⟩

structure Sound (D : Contact K m ι κ Y) (T : ℝ) : Prop where
  hT : 0 < T
  hq : (Fintype.card (V K m) : ℝ) = T^3200
  hag : D.a+D.g = D.t
  ht : D.t ≠ 0
  hB : ∀ c, (D.B c).IsSymm
  hu : Walsh.LocalBounds T D.u
  hG : GramBound D.G
  hG' : GramBound (adjGram D.G)

def Contact.term (D : Contact K m ι κ Y) (f g : Signal K m ι κ) :=
  oneTerm D.a D.g (D.B ∘ D.c) (D.B ∘ D.d) D.u D.G f g

def Contact.form (D : Contact K m ι κ Y) (N : Lines K m → Lines K m → Prop)
    (f g : Signal K m ι κ) : ℂ :=
  ∑ x, ∑ y, if N (lineOf D.t x.1) (lineOf D.t y.1) then D.term f g x y else 0

def Contact.heavyAt (D : Contact K m ι κ Y) (T : ℝ) (I J : Finset (Atom K m ι)) :=
  heavy T D.t D.B D.c D.d I J

def Contact.linked (D : Contact K m ι κ Y) := meet D.t (D.B ∘ D.c) (D.B ∘ D.d)

def Contact.full (D : Contact K m ι κ Y) (f g : Signal K m ι κ) := D.form (fun _ _ ↦ True) f g

variable {D : Contact K m ι κ Y} {T : ℝ} {I J : Finset (Atom K m ι)}
variable {N : Lines K m → Lines K m → Prop} {f g : Signal K m ι κ}

omit [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [CharP K 2]
    [DecidableEq ι] [Fintype κ] [Fintype Y] [DecidableEq Y] in
@[simp] lemma Contact.rev_rev (D : Contact K m ι κ Y) : D.rev.rev = D := by
  have he : adjGram (adjGram D.G) = D.G := by funext x y; simp [adjGram]
  simp only [rev,he]

omit [CharP K 2] [Fintype Y] [DecidableEq Y] in
lemma Sound.rev (h : Sound D T) : Sound D.rev T := by
  refine ⟨h.hT,h.hq, (add_comm _ _).trans h.hag, h.ht, h.hB,h.hu,h.hG', ?_⟩
  change GramBound D.rev.rev.G
  rw [Contact.rev_rev]
  exact h.hG

omit [Fintype Y] [DecidableEq Y] in
lemma term_off (h : Sound D T) {x y : Atom K m ι}
    (hn : ¬ D.linked (lineOf D.t x.1) (lineOf D.t y.1)) :
    D.term f g x y = 0 := by
  have hm : atomLabel true D.t (D.B (D.c x.1.2.1) + D.B (D.d y.1.2.1)) x ≠
      atomLabel false D.t (D.B (D.c x.1.2.1) + D.B (D.d y.1.2.1)) y :=
    fun he ↦ hn ((meet_label _ _ _ _ _ _).mpr he)
  unfold Contact.term oneTerm entries
  rw [cross_off (B:=D.B ∘ D.c) (D:=D.B ∘ D.d) h.hag h.ht (fun X ↦ h.hB (D.c X)) (fun y ↦ h.hB (D.d y)) rfl hm,
    zero_mul, zero_mul]

omit [Fintype Y] [DecidableEq Y] [CharP K 2] [DecidableEq K] [DecidableEq ι] in
lemma form_active (D : Contact K m ι κ Y) (N : Lines K m → Lines K m → Prop)
    (hf : active I f) (hg : active J g) :
    D.form N f g =
      ∑ x ∈ I, ∑ y ∈ J, if N (lineOf D.t x.1) (lineOf D.t y.1) then D.term f g x y else 0 := by
  rw [Contact.form]
  rw [← sum_subset (subset_univ I) (fun x _ hx ↦ show
    (∑ y, if N (lineOf D.t x.1) (lineOf D.t y.1) then D.term f g x y else 0) = 0 by
      simp [Contact.term, oneTerm, gram, hf x hx])]
  refine sum_congr rfl fun x _ ↦ Eq.symm (sum_subset (subset_univ J) ?_)
  intro y _ hy
  simp [Contact.term, oneTerm, gram, hg y hy]

omit [Fintype Y] [DecidableEq Y] [CharP K 2] [DecidableEq K] [DecidableEq ι] in
theorem term_reverse (D : Contact K m ι κ Y) (f g : Signal K m ι κ) (x y : Atom K m ι) :
    D.rev.term g f y x = conj (D.term f g x y) := by
  have h₁ : gram (adjGram D.G) (g y) (f x) = conj (gram D.G (f x) (g y)) := by
    simp only [gram,adjGram,mul_sum,map_sum,map_mul,starRingEnd_self_apply]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  have h₂ : cross D.g D.a (D.B ∘ D.d) (D.B ∘ D.c) y.1 x.1 =
      conj (cross D.a D.g (D.B ∘ D.c) (D.B ∘ D.d) x.1 y.1) := by
    simp only [cross,map_sum,map_mul,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [Contact.term, Contact.rev, oneTerm,entries,h₁,h₂,map_mul,inner_conj_symm]

omit [Fintype Y] [DecidableEq Y] [CharP K 2] [DecidableEq K] [DecidableEq ι] in
theorem form_reverse (D : Contact K m ι κ Y) (N : Lines K m → Lines K m → Prop)
    (f g : Signal K m ι κ) :
    D.rev.form (fun r i ↦ N i r) g f = conj (D.form N f g) := by
  rw [Contact.form,Contact.form,sum_comm]
  simp only [map_sum,term_reverse]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases h : N (lineOf D.t x.1) (lineOf D.t y.1) <;> simp [Contact.rev,h]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.Sound.rev
#print axioms ExplicitRIP.Geometry.term_off
#print axioms ExplicitRIP.Geometry.form_active
#print axioms ExplicitRIP.Geometry.term_reverse
#print axioms ExplicitRIP.Geometry.form_reverse
