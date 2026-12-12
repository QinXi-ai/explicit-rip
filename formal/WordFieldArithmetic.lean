import WordFieldReduction

/-! # Bounded programs for arithmetic in the canonical binary field -/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.PF

variable {I : Type} {x s n : I → ℕ} [∀ i, NeZero (s i)] {a b : ∀ i, Binary.Scalar (s i)}

theorem zero (hs : Degree x s) : PF x (fun i ↦ (0 : Binary.Scalar (s i))) :=
  PW.zero hs

theorem one (hs : Degree x s) : PF x (fun i ↦ (1 : Binary.Scalar (s i))) :=
  PW.unit hs

theorem add (ha : PF x a) (hb : PF x b) (hs : Degree x s) :
    PF x (fun i ↦ a i + b i) :=
  ha.word.add hb.word hs

theorem mul (ha : PF x a) (hb : PF x b) (hs : Degree x s) :
    PF x (fun i ↦ a i * b i) :=
  (PW.reduction hs).prod ha.word hb.word hs

theorem sumFin (v : ∀ i, Fin (n i) → Binary.Scalar (s i)) (hs : Degree x s) (hn : PT x n)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (t j).val) →
      PF y (fun j ↦ v (r j) (t j))) : PF x (fun i ↦ ∑ t, v i t) :=
  PW.sumFin (fun i t ↦ v i t) hs hn h

theorem pow (ha : PF x a) (hn : PT x n) (hs : Degree x s) :
    PF x (fun i ↦ a i ^ n i) := by
  refine loop (fun i k ↦ a i ^ k) hs hn ((one hs).congr fun i ↦ (pow_zero _).symm) ?_
  intro J y r hr t _ _ hv
  exact (hv.mul (ha.pull r hr) (hs.pull r hr)).congr fun j ↦ (pow_succ _ _).symm

/-- A separate zero branch makes inversion valid also for the two-element field. -/
theorem inv (ha : PF x a) (hs : Degree x s) : PF x (fun i ↦ (a i)⁻¹) := by
  refine PT.findFin (fun i ↦ Binary.code (s i) (a i)⁻¹) hs.size ?_
  intro J y r hr t ht
  have hb := decode (s := fun j ↦ s (r j)) (t := t) ht
  have hsa := hs.pull r hr
  have haz := (ha.pull r hr).eq (zero hsa)
  have hbz := hb.eq (zero hsa)
  have hprod := (hb.mul (ha.pull r hr) hsa).eq (one hsa)
  refine ((haz.and hbz).or hprod).congr fun j ↦ ?_
  rw [← (Binary.code (s (r j))).symm_apply_eq]
  by_cases hj : a (r j) = 0
  · simp [hj]
  · simp [hj, mul_eq_one_iff_eq_inv₀ hj]

theorem div (ha : PF x a) (hb : PF x b) (hs : Degree x s) :
    PF x (fun i ↦ a i / b i) :=
  (ha.mul (hb.inv hs) hs).congr fun _ ↦ (div_eq_mul_inv _ _).symm

end ExplicitRIP.Bounded.PF

#print axioms ExplicitRIP.Bounded.PF.zero
#print axioms ExplicitRIP.Bounded.PF.one
#print axioms ExplicitRIP.Bounded.PF.add
#print axioms ExplicitRIP.Bounded.PF.mul
#print axioms ExplicitRIP.Bounded.PF.sumFin
#print axioms ExplicitRIP.Bounded.PF.pow
#print axioms ExplicitRIP.Bounded.PF.inv
#print axioms ExplicitRIP.Bounded.PF.div
