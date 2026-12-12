import PencilCostDomains
import PencilAlgorithm

/-! # Prepared versions of both prescribed matrix pencils -/

open ExplicitRIP.Slope ExplicitRIP.Geometry ExplicitRIP.LineLists

namespace ExplicitRIP.RipSize.Algorithm.Cost

def preparedChoice (k f l r m : ℕ) : Fin (2^f) → Mtx (Binary.Scalar k) m :=
  if h : 0 < k ∧ 0 < f ∧ 0 < l ∧ m = r*(m/r) ∧ k*(m/r) = f ∧ f*r = l then
    (store h).read
  else fun _ ↦ Matrix.of fun _ _ ↦ (0 : Binary.Word k)

theorem preparedChoice_eq (k f l r m : ℕ) :
    preparedChoice k f l r m = Pencils.choosePencil k f l r m := by
  unfold preparedChoice Pencils.choosePencil
  split
  · rename_i h
    exact (store_eq h).trans (by rw [Pencils.choosePencil,dite_eq_left h])
  · rfl

def preparedFirst (j E : ℕ) : FirstColor j E → Mtx (Scalar j) (m j E) :=
  preparedChoice (80*j) (n₀ j E / samplerM₁ 4459) (d E)
    (b j * samplerM₁ 4459) (m j E)

def preparedSecond (j E : ℕ) : SecondColor j E → Mtx (Scalar j) (m j E) :=
  preparedChoice (80*j) (n₀ j E / samplerM₂ 4459) (d E)
    (b j * samplerM₂ 4459) (m j E)

theorem preparedFirst_eq (j E : ℕ) : preparedFirst j E = firstPencil j E :=
  preparedChoice_eq _ _ _ _ _

theorem preparedSecond_eq (j E : ℕ) : preparedSecond j E = secondPencil j E :=
  preparedChoice_eq _ _ _ _ _

theorem prepared_meets {j E : ℕ} [NeZero j] (a : Admissible j E) :
    Pencils.Meets (T E) (preparedFirst j E) ∧ Pencils.Meets (T E) (preparedSecond j E) := by
  rw [preparedFirst_eq,preparedSecond_eq]
  exact ⟨firstPencil_meets a, secondPencil_meets a⟩

variable {j E : ℕ} (a : Admissible j E)

def firstPlan : Stored (80*j) (n₀ j E / samplerM₁ 4459) (b j * samplerM₁ 4459) (m j E) :=
  store (valid_tower a (samplerM₁_pos 4459) (dvd_mul_right _ 3200000))

def secondPlan : Stored (80*j) (n₀ j E / samplerM₂ 4459) (b j * samplerM₂ 4459) (m j E) :=
  store (valid_tower a (samplerM₂_pos 4459) dvd_rfl)

theorem firstPlan_eq : (firstPlan a).read = firstPencil j E :=
  store_eq (valid_tower a (samplerM₁_pos 4459) (dvd_mul_right _ 3200000))

theorem secondPlan_eq : (secondPlan a).read = secondPencil j E :=
  store_eq (valid_tower a (samplerM₂_pos 4459) dvd_rfl)

theorem plans_size : (firstPlan a).codes + (secondPlan a).codes ≤ 10*(q E)^2 := by
  refine (Nat.add_le_add
    (stored_codes a (samplerM₁_pos 4459) (dvd_mul_right _ 3200000) (firstPlan a)).2
    (stored_codes a (samplerM₂_pos 4459) dvd_rfl (secondPlan a)).2).trans_eq ?_
  rw [← add_mul]

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.preparedChoice_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.preparedFirst_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.preparedSecond_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.prepared_meets
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.firstPlan_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.secondPlan_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.plans_size
