import ClassPhysical
import ClassCut

/-! # Reindexing the common transform over actual meeting lines -/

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

def Contact.edges (D : Contact K m ι κ Y) (N : Lines K m → Lines K m → Prop)
    (i : Lines K m) := univ.filter fun r ↦ D.linked i r ∧ N i r

omit [CharP K 2] [DecidableEq K] [DecidableEq ι] [Fintype κ] [Fintype Y] [DecidableEq Y] in
@[simp] lemma mem_edges {i r : Lines K m} : r ∈ D.edges N i ↔ D.linked i r ∧ N i r :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [CharP K 2] [DecidableEq ι] [Fintype κ] [Fintype Y] [DecidableEq Y] in
lemma sum_edges (D : Contact K m ι κ Y) (N : Lines K m → Lines K m → Prop)
    (F : Lines K m → Lines K m → ℂ) :
    ∑ i, ∑ r ∈ D.edges N i, F i r =
      ∑ X, ∑ y, ∑ p₀,
        let i := (X,shift D.t (D.B (D.c X)) (X+y) p₀)
        let r := (y,shift D.t (D.B (D.d y)) (X+y) p₀)
        allowance (N i r) * F i r := by
  simp only [Contact.edges, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  refine Eq.trans ?_ (sum_matching D.t (D.B (D.c X)) (D.B (D.d y)) (X+y)
    (fun p r ↦ allowance (N (X,p) (y,r)) * F (X,p) (y,r)))
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun r _ ↦ ?_
  by_cases h : D.linked (X,p) (y,r) <;>
    simp [allowance_mul,Contact.linked,meet,Function.comp_apply] at h ⊢ <;> simp [h]

def Contact.transferred (D : Contact K m ι κ Y) (g : Signal K m ι κ) (r : Lines K m)
    (k : κ) (w : V K m) :=
  actOn D.G (pointMod D.u g (linePoint D.t r.1 r.2 w)) k

omit [Fintype Y] [DecidableEq Y] in
theorem form_edges (h : Sound D T) (N : Lines K m → Lines K m → Prop) (f g : Signal K m ι κ) :
    D.form N f g = missed D.u D.t (D.edges N) (lineCoeff D.t f) (D.transferred g) := by
  rw [form_common h, missed, sum_edges]
  refine sum_congr rfl fun X _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun p₀ _ ↦ ?_
  dsimp only
  refine congrArg (fun z : ℂ ↦ _ * z) ?_
  rw [joined, receive]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← common_act]
  simp only [common,clsFourier,Function.comp_apply,add_comm y X]
  rfl

omit [Fintype Y] [DecidableEq Y] [CharP K 2] in
theorem transferred_energy (h : Sound D T) (g : Signal K m ι κ) (r : Lines K m) :
    ∑ k, ∑ w, ‖D.transferred g r k w‖^2 ≤ 16 * inputEn (lineCoeff D.t g r) := by
  rw [sum_comm,inputEn,sum_comm (s:=univ) (t:=univ) (f:=fun (k : κ) (w : V K m) ↦
    ∑ i, ‖lineCoeff D.t g r k w i‖^2),mul_sum]
  refine sum_le_sum fun w _ ↦ (en_actOn h.hG
    (pointMod D.u g (linePoint D.t r.1 r.2 w))).trans_eq ?_
  rw [pointMod, modulated_energy _ (h.hu.orthogonal _), sum_comm]
  rfl

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.sum_edges
#print axioms ExplicitRIP.Geometry.form_edges
#print axioms ExplicitRIP.Geometry.transferred_energy
