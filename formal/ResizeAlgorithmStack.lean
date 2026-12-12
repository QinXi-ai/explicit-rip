import ResizeAlgorithmBase
import RipStack

/-! # Repeating rows and taking a prefix of the columns -/

namespace ExplicitRIP.RipSize.Algorithm

variable {m n M N k : ℕ} {δ : ℝ}

def modulo {b : ℕ} [NeZero b] (i : ℕ) : Fin b := ⟨i % b,Nat.mod_lt i (NeZero.pos b)⟩

def prefixColumns [NeZero n] (N : ℕ) (A : Signs m n) : Signs m N :=
  fun i c ↦ A i (modulo c.val)

theorem prefixColumns_rip [NeZero n] {A : Signs m n}
    (h : FlatRIP (normalize A) k δ) (hn : N ≤ n) :
    FlatRIP (normalize (prefixColumns N A)) k δ := by
  have he : (fun c : Fin N ↦ (modulo c.val : Fin n)) = Fin.castLEEmb hn := by
    funext c
    exact Fin.ext (Nat.mod_eq_of_lt (c.isLt.trans_le hn))
  unfold prefixColumns
  change FlatRIP (fun i c ↦ normalize A i ((fun a : Fin N ↦ (modulo a.val : Fin n)) c)) k δ
  rw [he]
  exact h.restrict _

variable [NeZero m]

/-- Complete copies first, followed by the initial segment of one more copy. -/
def repeatRows (M : ℕ) (A : Signs m n) : Signs M n :=
  fun r i ↦ A (modulo r.val) i

private lemma scale_entry (m M : ℕ) (hm : 0 < m) (b : Bool) :
    ((Real.sqrt (m:ℝ) / Real.sqrt (M:ℝ) : ℝ) : ℂ) * entry m b = entry M b := by
  have h : (Real.sqrt (m:ℝ) : ℂ) ≠ 0 := by positivity
  have he : ((Real.sqrt (m:ℝ) / Real.sqrt (M:ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (m:ℝ) : ℂ))⁻¹ = ((Real.sqrt (M:ℝ) : ℂ))⁻¹ := by
    rw [Complex.ofReal_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ h,one_mul]
  cases b <;> simp only [entry,Bool.false_eq_true,ite_false,ite_true,mul_neg,he]

private lemma repeat_of_reindex {T : Type} [Fintype T] (f : T → Fin m)
    (e : T ≃ Fin M) (hf : ∀ i, modulo (e i).val = f i)
    {A : Signs m n} (h : FlatRIP (FlatRIP.copyRows f (normalize A)) k δ) :
    FlatRIP (normalize (repeatRows M A)) k δ := by
  have he : (fun i c ↦ FlatRIP.copyRows f (normalize A) (e.symm i) c) =
      normalize (repeatRows M A) := by
    funext i c
    have hi : modulo i.val = f (e.symm i) := by simpa only [e.apply_symm_apply] using hf (e.symm i)
    rw [FlatRIP.copyRows,Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,
      normalize,normalize,repeatRows,hi]
    exact scale_entry _ _ (NeZero.pos m) _
  rw [← he]
  exact h.reindex_rows _

theorem repeatRows_full {A : Signs m n} (h : FlatRIP (normalize A) k δ)
    {p : ℕ} (hp : 0 < p) (hM : p*m = M) :
    FlatRIP (normalize (repeatRows M A)) k δ := by
  let : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  let e : Fin p × Fin m ≃ Fin M := finProdFinEquiv.trans (finCongr hM)
  refine repeat_of_reindex Prod.snd e ?_ (h.stack (Fin p))
  rintro ⟨a,b⟩
  apply Fin.ext
  change (b.val + m*a.val) % m = b.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]

theorem repeatRows_partial {A : Signs m n} (h : FlatRIP (normalize A) k δ)
    (hm : m ≤ M) :
    FlatRIP (normalize (repeatRows M A)) k (δ + (1+δ)/((M/m : ℕ) : ℝ)) := by
  let p := M/m
  let r := M%m
  have hp : 0 < p := Nat.div_pos hm (NeZero.pos m)
  have hr : r < m := Nat.mod_lt M (NeZero.pos m)
  let : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  let a := Fin.castLEEmb hr.le
  let e : (Fin p × Fin m) ⊕ Fin r ≃ Fin M :=
    ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (Nat.div_add_mod' M m))
  have hs := h.stack_partial (Fin p) a
  rw [Fintype.card_fin] at hs
  refine repeat_of_reindex _ e ?_ hs
  rintro (⟨i,b⟩|b)
  · apply Fin.ext
    change (b.val + m*i.val) % m = b.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]
  · apply Fin.ext
    change (p*m + b.val) % m = b.val
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (b.isLt.trans hr)]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.prefixColumns_rip
#print axioms ExplicitRIP.RipSize.Algorithm.repeatRows_full
#print axioms ExplicitRIP.RipSize.Algorithm.repeatRows_partial
