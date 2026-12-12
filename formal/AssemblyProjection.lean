import WalshEnergy

/-! # Finite splitting by commuting projections -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Assembly
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {e : W → ℝ}

structure Projector (e : W → ℝ) (F : W →ₗ[ℂ] W) : Prop where
  idem : ∀ w, F (F w) = F w
  split : ∀ w, e w = e (F w) + e (w - F w)

/-- An energy on finite tuples is always the sum of squared norms,
regardless of the norm instance on the product type. -/
def en {ι E : Type*} [Fintype ι] [Norm E] (f : ι → E) : ℝ := ∑ x, ‖f x‖^2

lemma en_nonneg {ι E : Type*} [Fintype ι] [Norm E] (f : ι → E) : 0 ≤ en f :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] lemma en_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] : en (0 : ι → E) = 0 :=
  by simp [en]

lemma en_sub_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (u v : ι → E) :
    en (u-v) ≤ 2 * en u + 2 * en v := by
  simp only [en, Pi.sub_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i) (v i)) 2).trans ?_
  nlinarith [sq_nonneg (‖u i‖-‖v i‖)]

lemma Projector.contract {F : W →ₗ[ℂ] W} (h : Projector e F) (he : ∀ w, 0 ≤ e w)
    (w : W) : e (F w) ≤ e w := by
  calc
    _ ≤ e (F w) + e (w - F w) := le_add_of_nonneg_right (he _)
    _ = _ := (h.split w).symm

lemma Projector.split_map {F G : W →ₗ[ℂ] W} (h : Projector e F)
    (hc : Function.Commute F G) (w : W) :
    e (G w) = e (G (F w)) + e (G (w - F w)) := by
  simpa only [map_sub, hc w] using h.split (G w)

variable {ι : Type*} {I : Finset ι} {F : ι → W →ₗ[ℂ] W}

/-- It suffices to prove an additive estimate on each simultaneous
zero/one eigenspace. No choice of basis is required. -/
theorem joint_splitting (hp : ∀ i ∈ I, Projector e (F i))
    (hc : ∀ i ∈ I, ∀ j ∈ I, Function.Commute (F i) (F j))
    (gap : W → ℝ) (hs : ∀ i ∈ I, ∀ w, gap w = gap (F i w) + gap (w - F i w))
    (h : ∀ w, (∀ i ∈ I, F i w = w ∨ F i w = 0) → 0 ≤ gap w)
    (w : W) : 0 ≤ gap w := by
  suffices H : ∀ J ⊆ I, ∀ v, (∀ j ∈ I, j ∉ J → F j v = v ∨ F j v = 0) → 0 ≤ gap v from
    H I (Subset.refl _) w (fun _ hj hj' ↦ False.elim (hj' hj))
  intro J
  induction J using Finset.induction_on with
  | empty =>
    exact fun _ v hv ↦ h v (fun i hi ↦ hv i hi (notMem_empty _))
  | @insert i J _ ih =>
    intro hI v hv
    have hi := hI (mem_insert_self i J)
    have hJ : J ⊆ I := (subset_insert i J).trans hI
    rw [hs i hi]
    apply add_nonneg
    · refine ih hJ _ fun j hj hj' ↦ ?_
      by_cases hij : j = i
      · subst j
        exact Or.inl ((hp i hi).idem v)
      rw [hc j hj i hi v]
      rcases hv j hj (by simp [hij,hj']) with h'|h'
      · exact Or.inl (by rw [h'])
      · exact Or.inr (by rw [h', map_zero])
    · refine ih hJ _ fun j hj hj' ↦ ?_
      by_cases hij : j = i
      · subst j
        exact Or.inr (by rw [map_sub, (hp i hi).idem v, sub_self])
      rw [map_sub, hc j hj i hi v]
      rcases hv j hj (by simp [hij,hj']) with h'|h'
      · exact Or.inl (by rw [h'])
      · exact Or.inr (by rw [h', map_zero, sub_zero])

/-- Batch inequality. Only F is a commuting family. The seed maps P
are allowed to fail to commute with one another. -/
theorem batch_bound (he : e 0 = 0) (P : ι → W →ₗ[ℂ] W)
    (hp : ∀ i ∈ I, Projector e (F i))
    (hc : ∀ i ∈ I, ∀ j ∈ I, Function.Commute (F i) (F j))
    (hP : ∀ i ∈ I, ∀ j ∈ I, Function.Commute (F i) (P j))
    {C k : ℝ} (compress : ∀ A ⊆ I, ∀ w, ∑ i ∈ A, e (P i w) ≤
        C * (1 + (A.card:ℝ) / k) * e w)
    (w : W) :
    ∑ i ∈ I, e (P i (F i w)) ≤ C * (e w + (∑ i ∈ I, e (F i w)) / k) := by
  let gap (v : W) := C * (e v + (∑ i ∈ I, e (F i v)) / k) -
    ∑ i ∈ I, e (P i (F i v))
  apply sub_nonneg.mp
  refine joint_splitting hp hc gap ?_ ?_ w
  · intro i hi v
    have h₁ (j) (hj : j ∈ I) := (hp i hi).split_map (hc i hi j hj) v
    have h₂ (j) (hj : j ∈ I) :
        e (P j (F j v)) = e (P j (F j (F i v))) + e (P j (F j (v - F i v))) := by
      have hcomm : Function.Commute (F i) ((P j).comp (F j)) := by
        intro x
        simp only [LinearMap.comp_apply, hP i hi j hj _, hc i hi j hj _]
      exact (hp i hi).split_map hcomm v
    unfold gap
    rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_add_distrib, sum_add_distrib,
      (hp i hi).split v]
    ring
  · intro v hv
    let A := I.filter fun i ↦ F i v = v
    have h₁ : ∑ i ∈ I, e (F i v) = (A.card : ℝ) * e v := by
      rw [← nsmul_eq_mul, ← sum_const]
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun i hi ↦ ?_
      split
      · next h => rw [h]
      next h => rw [(hv i hi).resolve_left h, he]
    have h₂ : ∑ i ∈ I, e (P i (F i v)) = ∑ i ∈ A, e (P i v) := by
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun i hi ↦ ?_
      split
      · next h => rw [h]
      next h => rw [(hv i hi).resolve_left h, map_zero, he]
    unfold gap
    rw [h₁,h₂]
    apply sub_nonneg.mpr
    exact (compress A (filter_subset _ _) v).trans_eq (by ring)

end
end ExplicitRIP.Assembly

#print axioms ExplicitRIP.Assembly.joint_splitting
#print axioms ExplicitRIP.Assembly.batch_bound
