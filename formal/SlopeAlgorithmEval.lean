import SlopeAlgorithmWord

/-! # Actual padded polynomial evaluation and its recovery threshold -/

open Finset

namespace ExplicitRIP.Slope.Algorithm

variable {s n k a : ℕ} {A : Ops s} {F : Type} [Field F]

/-- Number of coefficients, including a possibly incomplete top coefficient. -/
def chunks (n s : ℕ) := (n+s-1)/s

lemma chunks_le (hs : 0 < s) : chunks n s ≤ a ↔ n ≤ s*a := by
  rw [chunks, Nat.div_le_iff_le_mul hs, mul_comm s a]
  omega

lemma chunks_cover (n : ℕ) (hs : 0 < s) : n ≤ s*chunks n s :=
  (chunks_le hs).mp le_rfl

lemma chunks_self (n : ℕ) (hs : 0 < s) : chunks n s ≤ n :=
  (chunks_le hs).mpr (Nat.le_mul_of_pos_left _ hs)

/-- Horner evaluation. At each call, the next coefficient consists of
the low s bits of the remaining integer. -/
def horner (A : Ops s) (t : Word s) : ℕ → ℕ → Word s
  | 0, _ => word s 0
  | a+1, x => A.add (word s x) (A.mul t (horner A t a (x / 2^s)))

def evaluate (D : Library) (s : ℕ) (i : ℕ) (x : Word n) : Word s :=
  horner (D s) (word s i) (chunks n s) x.val

lemma digits_inj {q a x y : ℕ} (h : 0 < q) (hx : x < q^a) (hy : y < q^a)
    (he : ∀ i < a, x/q^i % q = y/q^i % q) : x = y := by
  induction a generalizing x y with
  | zero => rw [pow_zero] at hx hy; omega
  | succ a ih =>
    have hz : x % q = y % q := by simpa using he 0 (by omega)
    have hh : x/q = y/q := by
      rw [pow_succ] at hx hy
      refine ih ((Nat.div_lt_iff_lt_mul h).mpr hx) ((Nat.div_lt_iff_lt_mul h).mpr hy) ?_
      intro i hi
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact he (i+1) (by omega)
    exact (Nat.mod_add_div x q).symm.trans (by rw [hz, hh, Nat.mod_add_div])

lemma horner_eq (H : Model A F) (t : Word s) (a x : ℕ) :
    H.code (horner A t a x) =
      ∑ i ∈ range a, H.code (word s (x / (2^s)^i)) * H.code t ^ i := by
  induction a generalizing x with
  | zero => simp [horner,H.zero]
  | succ a ih =>
    rw [horner, H.add, H.mul, ih, sum_range_succ', mul_sum, add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ ?_) (by simp)
    rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ]
    ring

open Polynomial in
theorem horner_recovers (H : Model A F) (hk : k ≤ 2^s) (hn : n ≤ s*a) :
    Recovers (fun (i : Fin k) (x : Word n) ↦ horner A (word s i.val) a x.val) a := by
  have hx (x : Word n) : x.val < (2^s)^a := by
    rw [← pow_mul]
    exact x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn)
  let pad : Word n ↪ (Fin a → F) :=
    ⟨fun x i ↦ H.code (word s (x.val / (2^s)^i.val)), by
      intro x y h
      exact Fin.ext (digits_inj (by positivity) (hx x) (hx y)
        (fun i hi ↦ congrArg Fin.val (H.code.injective (congrFun h ⟨i,hi⟩))))⟩
  let node : Fin k ↪ F :=
    ⟨fun i ↦ H.code (word s i.val), H.code.injective.comp (word_inj hk)⟩
  have he (i : Fin k) (x : Word n) :
      polyCode pad node i x = H.code (horner A (word s i.val) a x.val) := by
    unfold polyCode
    rw [eval_eq_sum_degreeLTEquiv ((degreeLTEquiv F a).symm (pad x)).property,
      LinearEquiv.apply_symm_apply, horner_eq]
    exact Fin.sum_univ_eq_sum_range
      (fun z ↦ H.code (word s (x.val / (2^s)^z)) * H.code (word s i.val)^z) a
  intro u x y h
  exact poly_recovers pad node u x y (fun i ↦ (he _ _).trans
    ((congrArg H.code (h i)).trans (he _ _).symm))

/-- Even if the quantitative argument supplies a larger recovery count,
the evaluation always uses exactly ceil(n/s) coefficients. -/
theorem evaluate_recovers {D : Library} (hD : Valid D) (hs : 0 < s)
    (hk : k ≤ 2^s) (hx : 2^n ≤ (2^s)^a) :
    Recovers (fun (i : Fin k) (x : Word n) ↦ evaluate D s i.val x) a := by
  obtain ⟨F,_,_,_,⟨H⟩⟩ := hD s hs
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hx
  intro u x y h
  let v := Fin.castLEEmb ((chunks_le hs).mpr hx)
  exact horner_recovers H hk (chunks_cover n hs) (v.trans u) x y (fun i ↦ h (v i))

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.evaluate_recovers
