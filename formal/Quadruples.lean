import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A fiber of small entropic doubling in a set of large energy

The argument is finite. Natural logarithms are used. The mass of the
difference s in a uniform additive quadruple is |A ∩ (A+s)|² / E(A).
All unnormalized quantities below remain defined on empty fibers.
-/

open Real Finset
open scoped Pointwise

namespace ExplicitRIP
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def fiber (A : Finset G) (s : G) : Finset G := A ∩ (A + {s})

def count (A : Finset G) (s : G) : ℝ := (fiber A s).card

lemma mem_fiber (A : Finset G) (s x : G) :
    x ∈ fiber A s ↔ x ∈ A ∧ x - s ∈ A := by
  rw [fiber, mem_inter, mem_add]
  constructor
  · rintro ⟨hx, y, hy, z, hz, h⟩
    rw [mem_singleton] at hz
    subst z
    rw [← h]
    exact ⟨by simpa [h] using hx, by simpa using hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, x - s, hy, s, mem_singleton_self _, sub_add_cancel _ _⟩

@[simp] lemma fiber_zero (A : Finset G) : fiber A 0 = A := by
  ext x
  simp [mem_fiber]

lemma count_nonneg (A : Finset G) (s : G) : 0 ≤ count A s := by
  unfold count
  positivity

lemma count_pos (A : Finset G) (s : G) :
    0 < count A s ↔ (fiber A s).Nonempty := by
  simp [count, card_pos]

lemma count_pair (A : Finset G) (s : G) :
    (fiber A s).card = ((A ×ˢ A).filter (fun xy ↦ xy.1 - xy.2 = s)).card := by
  refine card_bij' (fun x _ ↦ (x, x - s)) (fun xy _ ↦ xy.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_fiber] at hx
    exact mem_filter.mpr ⟨mem_product.mpr hx, sub_sub_cancel _ _⟩
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product] at h
    rw [mem_fiber, ← h.2, sub_sub_cancel]
    exact h.1
  · intro x _
    rfl
  · rintro ⟨x, y⟩ h
    simp only [mem_filter] at h
    simp [← h.2]

lemma fiber_comm (A : Finset G) (s t : G) :
    fiber (fiber A s) t = fiber (fiber A t) s := by
  ext x
  simp only [mem_fiber]
  rw [sub_right_comm x t s]
  exact and_and_and_comm

lemma joint_symm (A : Finset G) (s t : G) :
    count (fiber A s) t = count (fiber A t) s := by
  simp only [count, fiber_comm A s t]

variable [Fintype G]

lemma sum_count (A : Finset G) :
    ∑ s, count A s = (A.card : ℝ)^2 := by
  have h := sum_card_fiberwise_eq_card_filter (A ×ˢ A) (univ : Finset G)
    (fun xy ↦ xy.1 - xy.2)
  simp only [← count_pair, mem_univ, filter_true, card_product] at h
  unfold count
  rw [sq]
  exact_mod_cast h

def energy (A : Finset G) : ℝ := ∑ s, (count A s)^2

lemma energy_eq_addEnergy [Module (ZMod 2) G] (A : Finset G) :
    energy A = A.addEnergy A := by
  rw [addEnergy_eq_sum_sq, energy]
  simp only [count, count_pair, ZModModule.sub_eq_add, Nat.cast_sum, Nat.cast_pow]

lemma energy_pos (A : Finset G) (hA : A.Nonempty) : 0 < energy A := by
  have h : 0 < count A 0 := (count_pos A 0).mpr (by simpa using hA)
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, mem_univ _, pow_pos h 2⟩

/-- Unnormalized numerator of the self Ruzsa distance for the uniform law. -/
def cost (A : Finset G) : ℝ :=
  (A.card : ℝ)^2 * log A.card - ∑ s, count A s * log (count A s)

def distance (A : Finset G) : ℝ := cost A / (A.card : ℝ)^2

lemma cost_eq (A : Finset G) : (A.card : ℝ)^2 * distance A = cost A := by
  by_cases ha : A.card = 0
  · rw [card_eq_zero.mp ha]
    simp [cost, count, fiber]
  · unfold distance
    have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha
    field_simp

/-- Supporting-line inequality for x log x, with a harmless zero mass. -/
lemma log_linear {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x → 0 < y) :
    x - y ≤ x * (log x - log y) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simpa using hy
  have h' := hxy h
  have hlog := log_le_sub_one_of_pos (div_pos h' h)
  rw [log_div h'.ne' h.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at hmul
  linarith

/-- The log-sum inequality with unnormalized arrays of equal total mass. -/
lemma log_sum {ι : Type*} [Fintype ι] (x y f : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, 0 < x i → 0 < y i)
    (hf : ∀ i, 0 < x i → f i = log (x i) - log (y i))
    (ht : ∑ i, x i = ∑ i, y i) : 0 ≤ ∑ i, x i * f i := by
  have H : ∀ i, x i - y i ≤ x i * f i := by
    intro i
    rcases (hx i).eq_or_lt with h | h
    · rw [← h]
      simpa using hy i
    rw [hf i h]
    exact log_linear (hx i) (hy i) (hs i)
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) ↦ H i)
  rwa [sum_sub_distrib, ht, sub_self] at h

def weightedLog (A : Finset G) : ℝ := ∑ s, count A s ^ 2 * log (count A s)

/-- The conditional log size of a typical fiber is at least log(E/a²). -/
lemma weightedLog_lower (A : Finset G) (hA : A.Nonempty) :
    energy A * (log (energy A) - 2 * log A.card) ≤ weightedLog A := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have he := energy_pos A hA
  have H := log_sum
    (fun s ↦ (A.card : ℝ)^2 * count A s ^ 2)
    (fun s ↦ energy A * count A s)
    (fun s ↦ log (count A s) - (log (energy A) - 2 * log A.card))
    (fun s ↦ by positivity)
    (fun s ↦ mul_nonneg he.le (count_nonneg _ _))
    (by
      intro s hs
      have hc := count_nonneg A s
      rcases hc.eq_or_lt with h | h
      · simp [← h] at hs
      exact mul_pos he h)
    (by
      intro s hs
      have hc : count A s ≠ 0 := by intro h; simp [h] at hs
      rw [log_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hc),
          log_mul he.ne' hc, log_pow, log_pow]
      norm_num
      ring)
    (by rw [← mul_sum, ← mul_sum, sum_count, energy, mul_comm])
  simp only [mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul] at H
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  unfold weightedLog
  unfold energy at H ⊢
  linarith only [H]

/-- The ordered pair of differences has row marginal r_s², and is symmetric. -/
lemma joint_log (A : Finset G) (hA : A.Nonempty) :
    4 * weightedLog A - energy A * log (energy A) ≤
      ∑ s, ∑ t, count (fiber A s) t * log (count (fiber A s) t) := by
  let m (p : G × G) := count (fiber A p.1) p.2
  have he := energy_pos A hA
  have hs (p : G × G) (h : 0 < m p) : 0 < count A p.1 ∧ 0 < count A p.2 := by
    obtain ⟨x, hx⟩ := (count_pos _ _).mp h
    exact ⟨(count_pos _ _).mpr ⟨x, ((mem_fiber _ _ _).mp hx).1⟩,
      (count_pos _ _).mpr ⟨x, ((mem_fiber _ _ _).mp
        ((fiber_comm A p.1 p.2) ▸ hx : x ∈ fiber (fiber A p.2) p.1)).1⟩⟩
  have H := log_sum
    (fun p ↦ energy A * m p)
    (fun p ↦ (count A p.1)^2 * (count A p.2)^2)
    (fun p ↦ log (m p) + log (energy A) - 2*log (count A p.1) - 2*log (count A p.2))
    (fun _ ↦ mul_nonneg he.le (count_nonneg _ _))
    (fun _ ↦ by positivity)
    (by
      intro p hp
      obtain ⟨h, h'⟩ := hs p ((mul_pos_iff_of_pos_left he).mp hp)
      exact mul_pos (pow_pos h 2) (pow_pos h' 2))
    (by
      intro p hp
      have hm := (mul_pos_iff_of_pos_left he).mp hp
      obtain ⟨h, h'⟩ := hs p hm
      rw [log_mul he.ne' hm.ne', log_mul (pow_ne_zero _ h.ne') (pow_ne_zero _ h'.ne'),
          log_pow, log_pow]
      norm_num
      ring)
    (by
      rw [← mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [m, sum_count, ← mul_sum, ← sum_mul]
      unfold energy count
      rfl)
  have Hw : ∑ s, ∑ t, count (fiber A s) t * log (count A s) = weightedLog A := by
    simp only [← sum_mul, sum_count, weightedLog]
    rfl
  have Ht : ∑ s, ∑ t, count (fiber A s) t * log (count A t) = weightedLog A := by
    rw [sum_comm]
    simpa only [joint_symm A] using Hw
  simp only [mul_assoc, ← mul_sum] at H
  replace H := nonneg_of_mul_nonneg_right H he
  rw [Fintype.sum_prod_type] at H
  simp only [m, mul_sub, mul_add, mul_left_comm _ (2 : ℝ), sum_sub_distrib,
    sum_add_distrib, ← mul_sum, Hw, Ht] at H
  have hm : ∑ s, ∑ t, count (fiber A s) t * log (energy A) =
      energy A * log (energy A) := by
    simp only [← sum_mul, sum_count, energy]
    rfl
  rw [hm] at H
  linarith

/-- A nonempty fiber with the weighted entropic estimate used for GGMT. -/
theorem exists_fiber (A : Finset G) (hA : A.Nonempty) (K : ℝ)
    (hK : 0 < K) (hen : (A.card : ℝ)^3 ≤ K * energy A) :
    ∃ s, (fiber A s).Nonempty ∧
      log A.card - log (fiber A s).card + 11 * distance (fiber A s) ≤ 23 * log K := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have he := energy_pos A hA
  have hk := log_le_log (pow_pos ha 3) hen
  rw [log_pow, log_mul hK.ne' he.ne'] at hk
  norm_num at hk
  have hcost : ∑ s, (count A s)^2 * distance (fiber A s) =
      weightedLog A - ∑ s, ∑ t, count (fiber A s) t * log (count (fiber A s) t) := by
    conv_lhs => enter [2, s]; rw [count, cost_eq, cost]
    rw [sum_sub_distrib]
    rfl
  have hb : ∑ s, (count A s)^2 *
       (log A.card - log (fiber A s).card + 11 * distance (fiber A s) - 23 * log K) ≤ 0 := by
    simp only [mul_sub, mul_add, mul_left_comm _ (11 : ℝ), sum_sub_distrib,
      sum_add_distrib, ← mul_sum, hcost, ← sum_mul]
    have hw := weightedLog_lower A hA
    have hj := joint_log A hA
    have hk' := mul_le_mul_of_nonneg_left hk he.le
    unfold weightedLog energy count at *
    linarith
  by_contra! h
  have hc (s : G) : 0 ≤ count A s ^ 2 *
      (log A.card - log (fiber A s).card + 11 * distance (fiber A s) - 23 * log K) := by
    rcases (count_nonneg A s).eq_or_lt with h0 | hs
    · rw [← h0, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h s ((count_pos _ _).mp hs)).le)
  have Hz : (fiber A 0).Nonempty := by simpa using hA
  have h0 := mul_pos (pow_pos ((count_pos A 0).mpr Hz) 2) (sub_pos.mpr (h 0 Hz))
  exact hb.not_gt (sum_pos' (fun s _ ↦ hc s) ⟨0, mem_univ _, h0⟩)

end
end ExplicitRIP
