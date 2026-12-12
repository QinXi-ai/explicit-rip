import WordFrameInteger
import WordFrameSizes

/-! # Products of signs and Walsh labels as bounded programs -/

open Finset ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.Bounded

variable {I : Type} {x j n : I → ℕ}

theorem PB.prodSigns (f : ∀ i, Fin (n i) → ℤ) (hn : PT x n)
    (he : ∀ i a, f i a = 1 ∨ f i a = -1)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun u ↦ x (r u)) →
      (a : ∀ u, Fin (n (r u))) → PT y (fun u ↦ (a u).val) →
      PB y (fun u ↦ f (r u) (a u) = 1)) : PB x (fun i ↦ ∏ a, f i a = 1) := by
  let v := fun i a ↦ if f i a = 1 then 0 else 1
  have hv := PT.sumFin v hn (fun r hr a ha ↦
    (h r hr a ha).ite (PT.const _ 0) (PT.const _ 1))
  refine ((hv.mod (PT.const _ 2)).eq (PT.const _ 0)).congr fun i ↦ ?_
  have e : ∏ a, f i a = (-1 : ℤ)^(∑ a, v i a) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun a _ ↦ ?_
    rcases he i a with h|h <;> norm_num [v,h]
  rw [e,neg_one_pow_eq_one_iff_even (by decide),Nat.even_iff]

theorem PB.walshCoordinate {u : ∀ i, FirstSeed (j i)} {a : ∀ i, Fin (80 * j i)}
    (hk : PT x (fun i ↦ K (j i))) (hu : PT x (fun i ↦ (u i).val))
    (ha : PT x (fun i ↦ (a i).val)) :
    PB x (fun i ↦ walshLabel (j i) (u i) (a i) = true) := by
  let v := fun i ↦ finFunctionFinEquiv.symm (finCongr (K_bits (j i)) (u i))
  have hv : PT x (fun i ↦ (finFunctionFinEquiv (v i)).val) :=
    hu.congr fun i ↦ by simp [v]
  refine PB.of_iff (PT.digit (v:=v) (t:=a) hv (PT.const x 2)
    (hk.congr (fun i ↦ K_bits (j i))) ha) fun i ↦ ?_
  change (v i (a i)).val = 1 ↔ finTwoEquiv (v i (a i)) = true
  simp [finTwoEquiv,Fin.ext_iff]

theorem PB.walshInt {u v : ∀ i, FirstSeed (j i)} (hj : PT x j)
    (hk : PT x (fun i ↦ K (j i))) (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) :
    PB x (fun i ↦ SignAlgorithm.walshInt (walshLabel (j i)) (u i) (v i) = 1) := by
  unfold SignAlgorithm.walshInt
  refine PB.prodSigns _ ((PT.const x 80).mul hj) (fun _ _ ↦ by split <;> simp) ?_
  intro J y r hr a ha
  have h₁ := PB.walshCoordinate (j:=j ∘ r) (u:=fun t ↦ u (r t)) (a:=a)
    (hk.pull r hr) (hu.pull r hr) ha
  have h₂ := PB.walshCoordinate (j:=j ∘ r) (u:=fun t ↦ v (r t)) (a:=a)
    (hk.pull r hr) (hv.pull r hr) ha
  exact (h₁.and h₂).not.congr fun t ↦ by simp [Function.comp_apply]

namespace FrameSearch

theorem Ready.walsh {u v : ∀ i, FirstSeed (j i)} (h : Ready x j) (hu : W x u) (hv : W x v) :
    Z x (fun i ↦ walshInt (walshLabel (j i)) (u i) (v i)) := by
  have ht := PB.walshInt (u:=u) (v:=v) h.param h.k hu.val hv.val
  refine (Z.ite ht (Z.const x 1) (Z.const x (-1))).congr fun i ↦ ?_
  have he := walshInt_abs (walshLabel (j i)) (u i) (v i)
  have hz : walshInt (walshLabel (j i)) (u i) (v i) = 1 ∨
      walshInt (walshLabel (j i)) (u i) (v i) = -1 := by
    exact_mod_cast (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he
  split <;> omega

end FrameSearch
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PB.prodSigns
#print axioms ExplicitRIP.Bounded.PB.walshInt
