import PencilCostPower
import PencilAlgorithmChange
import BinaryCostWord

/-! # Tables for the ground-field change of coordinates -/

open Module ExplicitRIP.RipSize.Algorithm.Pencils
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic

/-- Build the two scalar tables using the integer result of every shift. -/
def buildWords (s : ℕ) [NeZero s] : Arithmetic (.bits s) :=
  let trial := (Binary.trials s).find?
    (fun x ↦ decide (validCode (NeZero.pos s) x))
  let c := Binary.index s (trial.getD 0)
  let r := (Binary.index s).symm c
  have hr : r = Binary.reduction (NeZero.pos s) :=
    ((Binary.index s).symm_apply_apply (trial.getD 0)).trans (selectReduction_eq _)
  let f : Binary.Scalar s → Binary.Scalar s → Binary.Scalar s := fun x y ↦ product r x y
  ⟨binaryTable (.bits s) (· + ·), binaryTable (.bits s) f, read_binaryTable _ _, by
    intro x y
    rw [read_binaryTable,Binary.mul_eq]
    exact (product_eq r x y).trans (by rw [hr])⟩

variable {K F : Type} [Field K] [Fintype K] [DecidableEq K]
  [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
  {X : Listing F} (S : Arithmetic X) {m r n : ℕ}

def inner (x y : Fin r → F) := S.total fun i ↦ S.times.read (x i,y i)

omit [Fintype F] [DecidableEq F] in
theorem inner_eq (x y : Fin r → F) : S.inner x y = x ⬝ᵥ y := by
  simp only [inner,total_eq,times_eq,dotProduct]

def column (n : ℕ) (P : (Fin m → K) → Fin r → F) (j : Fin m) :=
  (X.words r).pick fun z ↦ ∀ p : Fin m → K,
    S.trace K n (S.inner (P p) z) = algebraMap K F (p j)

omit [Fintype F] [DecidableEq K] in
theorem column_eq (n : ℕ) (P : (Fin m → K) ≃ₗ[K] (Fin r → F)) (j : Fin m) :
    S.column n P j = adjoint X n P (Pi.single j 1) := by
  refine pick_congr _ fun z ↦ ?_
  simp only [trace_eq,inner_eq,dotProduct_single_one]

/-- Tabulate both directions of the power basis, each with |F| entries. -/
def maps (W : Listing K) (n : ℕ) :
    Table (W.words n) X × Table X (W.words n) :=
  let a := S.origin W n
  (table (W.words n) X (S.evaluate W a),table X (W.words n) (S.coefficients W n a))

theorem maps_forward (W : Listing K) (hn : finrank K F = n) :
    (S.maps W n).1.read = (powerEquiv W (generator_ok X hn) : (Fin n → K) → F) := by
  funext p
  simp only [maps,read_table,evaluate_eq,origin_eq]
  rfl

theorem maps_back (W : Listing K) (hn : finrank K F = n) :
    (S.maps W n).2.read = ((powerEquiv W (generator_ok X hn)).symm : F → (Fin n → K)) := by
  funext p
  simp only [maps,read_table,coefficients_eq,origin_eq]
  rfl

/-- Expose the stored forward and inverse maps as a linear equivalence. -/
def asEquiv (W : Listing K) (hn : finrank K F = n) : (Fin n → K) ≃ₗ[K] F :=
  let t := S.maps W n
  let e := powerEquiv W (generator_ok X hn)
  have hf : t.1.read = (e : (Fin n → K) → F) := S.maps_forward W hn
  have hb : t.2.read = (e.symm : F → (Fin n → K)) := S.maps_back W hn
  { toFun := t.1.read
    invFun := t.2.read
    left_inv := by rw [hf,hb]; exact e.left_inv
    right_inv := by rw [hf,hb]; exact e.right_inv
    map_add' := by rw [hf]; exact e.map_add
    map_smul' := by rw [hf]; exact e.map_smul }

theorem asEquiv_eq (W : Listing K) (hn : finrank K F = n) :
    S.asEquiv W hn = powerEquiv W (generator_ok X hn) := by
  apply LinearEquiv.ext
  exact fun p ↦ congrFun (S.maps_forward W hn) p

end ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.buildWords
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.inner_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.column_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.maps_forward
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.maps_back
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.asEquiv_eq
