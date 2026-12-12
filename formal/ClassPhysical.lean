import ClassAction

/-! # The same masked class form in physical and common coordinates -/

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

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [CharP K 2] [DecidableEq ι] in
lemma atoms_pairs (z : Atom K m ι → Atom K m ι → ℂ) :
    (∑ x, ∑ y, z x y) = ∑ x, ∑ y, ∑ i, ∑ j, z (x,i) (y,j) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  have h (i : ι) : (∑ y, z (x,i) y) = ∑ y, ∑ j, z (x,i) (y,j) := Fintype.sum_prod_type _
  simp only [h]
  rw [sum_comm]

def allowance (P : Prop) : ℂ := if P then 1 else 0

@[simp] theorem allowance_mul (P : Prop) (z : ℂ) : allowance P * z = if P then z else 0 := by
  by_cases h : P <;> simp [allowance,h]

omit [DecidableEq K] [CharP K 2] [DecidableEq ι] [Fintype Y] [DecidableEq Y] in
theorem form_physical (D : Contact K m ι κ Y) (N : Lines K m → Lines K m → Prop)
    (f g : Signal K m ι κ) :
    D.form N f g =
      ∑ x, ∑ y, allowance (N (lineOf D.t x) (lineOf D.t y)) *
        cross D.a D.g (D.B ∘ D.c) (D.B ∘ D.d) x y *
          joined (pointMod D.u f x) (actOn D.G (pointMod D.u g y)) := by
  rw [Contact.form,atoms_pairs]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [pointMod,pointMod,modulated_inner]
  simp only [Contact.term,oneTerm,entries,mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases h : N (lineOf D.t x) (lineOf D.t y) <;> simp [allowance,h,mul_assoc]

def clsFourier (t : K) (B : V K m → Mtx K m)
    (u : Free K m → ι → EuclideanSpace ℂ ι) (f : Signal K m ι κ)
    (X y p : V K m) (j : κ) :=
  common t B (fun x ↦ pointMod u f x j) X y p

omit [DecidableEq K] [CharP K 2] [DecidableEq ι] in
lemma common_act (t : K) (B : V K m → Mtx K m)
    (u : Free K m → ι → EuclideanSpace ℂ ι) (G : κ → κ → ℂ)
    (f : Signal K m ι κ) (X y p : V K m) (j : κ) :
    common t B (fun x ↦ actOn G (pointMod u f x) j) X y p =
      actOn G (clsFourier t B u f X y p) j := by
  simp only [clsFourier,common,actOn,lineFourier,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun w _ ↦ by simp only [smul_smul]; ring_nf

omit [Fintype Y] [DecidableEq Y] in
theorem form_common (h : Sound D T) (N : Lines K m → Lines K m → Prop)
    (f g : Signal K m ι κ) :
    D.form N f g =
      ∑ X, ∑ y, ∑ p₀,
        allowance (N (X,shift D.t (D.B (D.c X)) (X+y) p₀)
          (y,shift D.t (D.B (D.d y)) (X+y) p₀)) *
          joined (clsFourier D.t (D.B ∘ D.c) D.u f X y p₀)
            (actOn D.G (clsFourier D.t (D.B ∘ D.d) D.u g y X p₀)) := by
  rw [form_physical]
  let w (X p y r : V K m) := allowance (N (X,p) (y,r))
  let f' (k : κ) (x : Point K m) := pointMod D.u f x k
  let g' (k : κ) (x : Point K m) := actOn D.G (pointMod D.u g x) k
  calc
    _ = ∑ k, ∑ x, ∑ y, lineMask D.t w x y *
        cross D.a D.g (D.B ∘ D.c) (D.B ∘ D.d) x y * inner ℂ (f' k x) (g' k y) := by
      simp only [joined,mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      have hc (k) := cross_mask (B:=D.B ∘ D.c) (D:=D.B ∘ D.d) h.hag h.ht
        (fun _ ↦ h.hB _) (fun _ ↦ h.hB _) w (f' k) (g' k)
      simp only [hc]
      rw [sum_comm]
      refine sum_congr rfl fun X _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [joined,mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      unfold g'
      rw [common_act]
      rfl

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.form_physical
#print axioms ExplicitRIP.Geometry.form_common
