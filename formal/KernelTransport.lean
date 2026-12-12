import KernelBase
import ResizeAlgorithm

/-! # Persistence of a dependency through the binary dimension changes -/

open Finset
open scoped Classical

namespace ExplicitRIP.Kernel

variable {P Q M N : Type} [Fintype N] [Fintype Q] {k : ℕ}

/-- Embed the dependent columns, pull the rows back along any map and
rescale each row. No other columns enter the dependency. -/
theorem NullAt.copy {A : M → N → ℂ} (h : NullAt A k)
    (B : P → Q → ℂ) (e : N ↪ Q) (r : P → M) (b : P → ℂ)
    (he : ∀ p i, B p (e i) = b p * A (r p) i) : NullAt B k := by
  obtain ⟨S,hs,x,⟨i,hi⟩,hx,hn⟩ := h
  let y := Function.extend e x (fun _ ↦ 0)
  have hy (j) : y (e j) = x j := e.injective.extend_apply _ _ _
  have hz (j) (hj : j ∉ Set.range e) : y j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨S.map e, by rwa [card_map],y,⟨e i,by rwa [hy]⟩,?_,?_⟩
  · intro j hj
    by_cases h : j ∈ Set.range e
    · obtain ⟨z,rfl⟩ := h
      exact (hy _).trans (hx z (fun h ↦ hj (mem_map.mpr ⟨_,h,rfl⟩)))
    exact hz _ h
  · intro p
    have ht : (∑ j, B p (e j) * y (e j)) = ∑ j, B p j * y j :=
      Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ by rw [hz j hj,mul_zero]) (fun _ ↦ rfl)
    rw [← ht]
    simp only [he,hy,mul_assoc,← mul_sum,hn,mul_zero]

end ExplicitRIP.Kernel

namespace ExplicitRIP.RipSize.Algorithm

open ExplicitRIP.Kernel

variable {a b u M N k : ℕ}

lemma walsh_zero (r : Fin (2^u)) : walshBit (u:=u) 0 r = true := by
  have hz (i : Fin u) : dyadicBits u 0 i = false := by
    have h : (finFunctionFinEquiv.symm (0:Fin (2^u))) i = (0:Fin 2) := by
      apply Fin.ext
      change 0 / 2^i.val % 2 = 0
      simp
    change finTwoEquiv (finFunctionFinEquiv.symm (0:Fin (2^u)) i) = false
    rw [h]
    rfl
  simp [walshBit,SignAlgorithm.walshInt,hz]

lemma enlarge_left (A : Signs (2^a) (2^b)) (p : Fin (2^(a+u))) (i : Fin (2^b))
    (h : 2^b ≤ 2^(b+u)) :
    enlargeSigns u A p (Fin.castLE h i) = A (modulo p.val) i := by
  have h₁ : (splitIndex u b (Fin.castLE h i)).1 = 0 := Fin.ext (Nat.div_eq_of_lt i.isLt)
  have h₂ : (splitIndex u b (Fin.castLE h i)).2 = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [enlargeSigns,h₁,h₂,walsh_zero]
  change (true == A (modulo p.val) i) = _
  simp

/-- Preserve the first complete block of original columns. -/
theorem kernel_of_left {A : Signs (2^a) (2^b)} (h : NullAt (normalize A) k)
    (B : Signs M N) (hn : 2^b ≤ N)
    (he : ∀ p i, B p (Fin.castLE hn i) = A (modulo p.val) i) :
    NullAt (normalize B) k := by
  let z := ((Real.sqrt ((2^a:ℕ):ℝ) / Real.sqrt (M:ℝ) : ℝ) : ℂ)
  refine h.copy _ (Fin.castLEEmb hn) (fun p ↦ modulo p.val) (fun _ ↦ z) ?_
  intro p i
  have hp : (Real.sqrt ((2^a:ℕ):ℝ) : ℂ) ≠ 0 := by positivity
  have hz : z * ((Real.sqrt ((2^a:ℕ):ℝ) : ℂ))⁻¹ = ((Real.sqrt (M:ℝ):ℂ))⁻¹ := by
    unfold z
    rw [Complex.ofReal_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hp,one_mul]
  change entry M (B p (Fin.castLE hn i)) = z * entry (2^a) (A (modulo p.val) i)
  rw [he]
  cases A (modulo p.val) i <;> simp [entry] <;> simpa using hz.symm

lemma stacked_left (A : Signs (2^a) (2^b)) (p : Fin M) (i : Fin (2^b))
    (h : 2^b ≤ 2^(b+u)) :
    repeatRows M (enlargeSigns u A) p (Fin.castLE h i) = A (modulo p.val) i := by
  rw [repeatRows,enlarge_left]
  have hd : 2^a ∣ 2^(a+u) := pow_dvd_pow _ (Nat.le_add_right _ _)
  exact congrArg (fun r ↦ A r i) (Fin.ext (Nat.mod_mod_of_dvd _ hd))

theorem enlarged_kernel {A : Signs (2^a) (2^b)} (h : NullAt (normalize A) k) (u M : ℕ) :
    NullAt (normalize (repeatRows M (enlargeSigns u A))) k :=
  kernel_of_left h _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    (fun p i ↦ stacked_left A p i _)

theorem truncated_kernel {A : Signs (2^a) (2^b)} (h : NullAt (normalize A) k)
    (u M : ℕ) (hn : 2^b ≤ N) :
    NullAt (normalize (prefixColumns N (repeatRows M (enlargeSigns u A)))) k := by
  have hu : 2^b ≤ 2^(b+u) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  refine kernel_of_left h _ hn ?_
  intro p i
  have he : modulo (Fin.castLE hn i).val = Fin.castLE hu i :=
    Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le hu))
  rw [prefixColumns,he,stacked_left]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.Kernel.NullAt.copy
#print axioms ExplicitRIP.RipSize.Algorithm.enlarged_kernel
#print axioms ExplicitRIP.RipSize.Algorithm.truncated_kernel
