import CounterBasic

/-! # Arithmetic by elementary counter loops

The division accumulator counts successful positive multiples through
the current loop index. For a zero divisor it stays at zero, so the
resulting remainder is the dividend. Truncating powers after every
multiplication keeps the accumulator bounded even for large exponents.
-/

namespace ExplicitRIP.Bounded.PC

private lemma divStep (a b t : ℕ) :
    (if b = 0 then 0 else if (t + 1) * b ≤ a then t + 1 else min t (a / b)) =
      min (t + 1) (a / b) := by
  by_cases h : b = 0
  · simp [h]
  simp only [ite_eq_right h, ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
  split <;> omega

private lemma cappedMul (b u a : ℕ) : min b (min b u * a) = min b (u * a) := by
  by_cases h : a = 0
  · simp [h]
  rcases le_total u b with hu | hu
  · rw [min_eq_right hu]
  · have hb := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero h)
    rw [min_eq_left hu, min_eq_left hb, min_eq_left (Nat.le_trans hb (Nat.mul_le_mul_right _ hu))]

variable {I : Type} {X : I → Store} {S f g b : I → ℕ}

theorem add (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ f i + g i) := by
  refine loop (fun i t ↦ f i + t) hg hf (hf.bound.add hg.bound) ?_ ?_
  · exact fun i _ ht ↦ Nat.add_le_add_left ht (f i)
  · intro J Y r _ t _ _ hv
    exact hv.succ

theorem sub (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ f i - g i) := by
  refine loop (fun i t ↦ f i - t) hg hf hf.bound ?_ ?_
  · exact fun _ _ _ ↦ Nat.sub_le _ _
  · intro J Y r _ t _ _ hv
    exact hv.pred.congr fun _ ↦ Nat.sub_sub _ _ _

theorem mul (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ f i * g i) := by
  refine loop (fun i t ↦ f i * t) hg (const X S 0) (hf.bound.mul hg.bound) ?_ ?_
  · exact fun i _ ht ↦ Nat.mul_le_mul_left (f i) ht
  · intro J Y r lift t _ _ hv
    exact (hv.add (lift hf)).congr fun _ ↦ (Nat.mul_succ _ _).symm

theorem le (hf : PC X S f) (hg : PC X S g) : Pub X S (fun i ↦ f i ≤ g i) :=
  (hf.sub hg).isZero.congr fun _ ↦ Nat.sub_eq_zero_iff_le

theorem lt (hf : PC X S f) (hg : PC X S g) : Pub X S (fun i ↦ f i < g i) :=
  hf.succ.le hg

theorem eq (hf : PC X S f) (hg : PC X S g) : Pub X S (fun i ↦ f i = g i) :=
  ((hf.le hg).and (hg.le hf)).congr fun _ ↦ by omega

theorem min (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ min (f i) (g i)) :=
  (hf.sub (hf.sub hg)).congr fun _ ↦ Nat.sub_sub_eq_min _ _

theorem max (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ max (f i) (g i)) :=
  ((hf.le hg).ite hg hf).congr fun _ ↦ Nat.max_def.symm

theorem div (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ f i / g i) := by
  have hd : PC X S (fun i ↦ Min.min (f i) (f i / g i)) := by
    refine loop (fun i t ↦ Min.min t (f i / g i)) hf ?_ hf.bound ?_ ?_
    · exact (const X S 0).congr fun _ ↦ by simp
    · exact fun _ _ ht ↦ Nat.le_trans (min_le_left _ _) ht
    · intro J Y r lift t ht _ hv
      have hpass := (ht.succ.mul (lift hg)).le (lift hf)
      exact ((lift hg).isZero.ite (const _ _ 0) (hpass.ite ht.succ hv)).congr
        fun _ ↦ divStep _ _ _
  exact hd.congr fun _ ↦ min_eq_right (Nat.div_le_self _ _)

theorem mod (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ f i % g i) :=
  (hf.sub (hg.mul (hf.div hg))).congr fun _ ↦ Nat.mod_eq_sub_mul_div.symm

theorem powMin (hf : PC X S f) (hg : PC X S g) (hb : PC X S b) :
    PC X S (fun i ↦ Min.min (b i) (f i ^ g i)) := by
  refine loop (fun i t ↦ Min.min (b i) (f i ^ t)) hg ?_ hb.bound ?_ ?_
  · exact (hb.min (const X S 1)).congr fun _ ↦ by rw [Nat.pow_zero]
  · exact fun _ _ _ ↦ min_le_left _ _
  · intro J Y r lift t _ _ hv
    exact ((lift hb).min (hv.mul (lift hf))).congr fun _ ↦ by rw [cappedMul, Nat.pow_succ]

theorem pow (hf : PC X S f) (hg : PC X S g) (hb : PC X S b)
    (h : ∀ i, f i ^ g i ≤ b i) : PC X S (fun i ↦ f i ^ g i) :=
  (hf.powMin hg hb).congr fun i ↦ min_eq_right (h i)

end ExplicitRIP.Bounded.PC

#print axioms ExplicitRIP.Bounded.PC.add
#print axioms ExplicitRIP.Bounded.PC.sub
#print axioms ExplicitRIP.Bounded.PC.mul
#print axioms ExplicitRIP.Bounded.PC.le
#print axioms ExplicitRIP.Bounded.PC.lt
#print axioms ExplicitRIP.Bounded.PC.eq
#print axioms ExplicitRIP.Bounded.PC.min
#print axioms ExplicitRIP.Bounded.PC.max
#print axioms ExplicitRIP.Bounded.PC.div
#print axioms ExplicitRIP.Bounded.PC.mod
#print axioms ExplicitRIP.Bounded.PC.powMin
#print axioms ExplicitRIP.Bounded.PC.pow
