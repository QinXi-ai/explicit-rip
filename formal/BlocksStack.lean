import BlocksEnergy

/-! # Partial copies on a prescribed complex input -/

open Filter Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.RipSize.Blocks
noncomputable section


variable {m n M : ℕ} [NeZero m] {δ : ℝ} {A : Signs m n} {x : Fin n → ℂ}

private theorem copied {p r : ℕ} (hp : 0 < p) (e : Fin r ↪ Fin m)
    (h : Bound (normalize A) δ x) :
    Bound (FlatRIP.copyRows (Sum.elim (Prod.snd : Fin p × Fin m → Fin m) e) (normalize A))
      (δ + (1+δ)/p) x := by
  unfold Bound
  rw [FlatRIP.copy_energy, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  let w (r : Fin m) := ‖∑ i, normalize A r i * x i‖^2
  have hw (r : Fin m) : 0 ≤ w r := sq_nonneg _
  have he : ∑ r, w (e r) ≤ ∑ r, w r := by
    rw [← sum_map univ e w]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ ↦ hw r)
  have hm : r ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  exact FlatRIP.partial_error (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr hp) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hm) (sum_nonneg (fun _ _ ↦ hw _)) he h

private lemma scale (m M : ℕ) (hm : 0 < m) (b : Bool) :
    ((Real.sqrt (m:ℝ) / Real.sqrt (M:ℝ) : ℝ) : ℂ) * entry m b = entry M b := by
  have h : (Real.sqrt (m:ℝ) : ℂ) ≠ 0 := by positivity
  have he : ((Real.sqrt (m:ℝ) / Real.sqrt (M:ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (m:ℝ) : ℂ))⁻¹ = ((Real.sqrt (M:ℝ) : ℂ))⁻¹ := by
    rw [Complex.ofReal_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ h,one_mul]
  cases b <;> simp only [entry,Bool.false_eq_true,ite_false,ite_true,mul_neg,he]

theorem repeat_bound (hm : m ≤ M) (h : Bound (normalize A) δ x) :
    Bound (normalize (repeatRows M A)) (δ + (1+δ)/((M/m : ℕ) : ℝ)) x := by
  let p := M/m
  let r := M%m
  have hp : 0 < p := Nat.div_pos hm (NeZero.pos m)
  have hr : r < m := Nat.mod_lt M (NeZero.pos m)
  let a := Fin.castLEEmb hr.le
  let e : (Fin p × Fin m) ⊕ Fin r ≃ Fin M :=
    ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (Nat.div_add_mod' M m))
  let f := Sum.elim (Prod.snd : Fin p × Fin m → Fin m) a
  have hf (i) : modulo (e i).val = f i := by
    rcases i with (⟨i,b⟩|b)
    · apply Fin.ext
      change (b.val + m*i.val) % m = b.val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]
    · apply Fin.ext
      change (p*m + b.val) % m = b.val
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (b.isLt.trans hr)]
  have he : (fun i c ↦ FlatRIP.copyRows f (normalize A) (e.symm i) c) =
      normalize (repeatRows M A) := by
    funext i c
    have hi : modulo i.val = f (e.symm i) := by simpa only [e.apply_symm_apply] using hf (e.symm i)
    rw [FlatRIP.copyRows,Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,
      Algorithm.normalize,Algorithm.normalize,repeatRows,hi]
    exact scale _ _ (NeZero.pos m) _
  rw [← he]
  exact Bound.reindex e.symm (Equiv.refl _) (copied hp a h)

omit [NeZero m] in
def zeroExtend {k : ℕ} (x : Fin k → ℂ) (i : Fin n) : ℂ :=
  if hi : i.val < k then x ⟨i.val,hi⟩ else 0

omit [NeZero m] in
theorem prefix_bound [NeZero n] {k : ℕ} {v : Fin k → ℂ} (hk : k ≤ n)
    (h : Bound (normalize A) δ (zeroExtend v)) :
    Bound (normalize (prefixColumns k A)) δ v := by
  have he : (fun c : Fin k ↦ (modulo c.val : Fin n)) = Fin.castLEEmb hk := by
    funext c
    exact Fin.ext (Nat.mod_eq_of_lt (c.isLt.trans_le hk))
  change Bound (fun i c ↦ normalize A i ((fun a : Fin k ↦ (modulo a.val : Fin n)) c)) δ v
  rw [he]
  refine Bound.restrict (Fin.castLEEmb hk) h ?_ ?_
  · intro i
    simp [zeroExtend]
  · intro i hi
    have he : ¬i.val < k := fun lt ↦ hi ⟨⟨i.val,lt⟩,rfl⟩
    simp [zeroExtend,he]

end
end ExplicitRIP.RipSize.Blocks

#print axioms ExplicitRIP.RipSize.Blocks.repeat_bound
#print axioms ExplicitRIP.RipSize.Blocks.prefix_bound
