import CubicPolar
import CubicAxes

/-! # Binary sections along a field axis -/

open Module Finset ExplicitRIP.Walsh LinearMap

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2


variable {E : Type} [Field E] [Algebra k E]

def axis (v : Fin 3 → E) : E →ₗ[k] (Fin 3 → E) :=
  (toSpanSingleton E _ v).restrictScalars k

lemma axis_apply (v : Fin 3 → E) (a : E) : axis v a = a • v := rfl

lemma axis_inj {v : Fin 3 → E} (hv : v ≠ 0) : Function.Injective (axis v) :=
  smul_left_injective E hv

def axisSpace (W : Submodule k (Fin 3 → E)) (v : Fin 3 → E) :=
  W.comap (axis v)

lemma mem_axis {W : Submodule k (Fin 3 → E)} {v : Fin 3 → E} {a : E} :
    a ∈ axisSpace W v ↔ a • v ∈ W := Iff.rfl

def coordK (b : Basis (Fin 3) E (Fin 3 → E)) (i : Fin 3) : (Fin 3 → E) →ₗ[k] E :=
  (b.coord i).restrictScalars k

lemma coordK_apply (b : Basis (Fin 3) E (Fin 3 → E)) (i : Fin 3) (x : Fin 3 → E) :
    coordK b i x = b.repr x i := rfl

lemma coords (b : Basis (Fin 3) E (Fin 3 → E)) (x : Fin 3 → E) :
    x = coordK b 0 x • b 0 + coordK b 1 x • b 1 + coordK b 2 x • b 2 := by
  simpa only [Fin.sum_univ_three, coordK_apply] using (b.sum_repr x).symm

lemma coord_axis (b : Basis (Fin 3) E (Fin 3 → E)) (i j : Fin 3) (a : E) :
    coordK b i (a • b j) = if j=i then a else 0 := by
  change b.coord i _ = _
  rw [map_smul, Basis.coord_apply, b.repr_self_apply]
  simp [smul_eq_mul, mul_ite]

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.coords
#print axioms ExplicitRIP.Cubic.coord_axis
