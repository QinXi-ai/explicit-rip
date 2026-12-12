import BinaryCost

/-! # Normalizing a binary word after every shift and every multiplication -/

open ExplicitRIP.RipSize.Algorithm.Binary

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {n : ℕ}

/-- Each intermediate result is an integer below 2^n. -/
def shifted (r a : Word n) : ℕ → Fin (2^n)
  | 0 => index n a
  | i+1 => index n (shift r ((index n).symm (shifted r a i)))

theorem shifted_eq (r a : Word n) (i : ℕ) :
    (index n).symm (shifted r a i) = (shift r)^[i] a := by
  induction i with
  | zero => rw [shifted,Equiv.symm_apply_apply,Function.iterate_zero_apply]
  | succ i ih => rw [shifted,Equiv.symm_apply_apply,ih,Function.iterate_succ_apply']

def productCode (r a b : Word n) : Fin (2^n) :=
  index n (∑ i : Fin n, a i • (index n).symm (shifted r b i.val))

def product (r a b : Word n) : Word n := (index n).symm (productCode r a b)

theorem product_eq (r a b : Word n) : product r a b = prod r a b := by
  simp only [product,productCode,Equiv.symm_apply_apply,shifted_eq,prod]

def validCode (hn : 0 < n) (r : Word n) : Prop :=
  (∀ a b c, product r (product r a b) c = product r a (product r b c)) ∧
  (∀ a b, product r a b = product r b a) ∧
  (∀ a, product r (unit hn) a = a) ∧
  (∀ a b c, product r a (b+c) = product r a b + product r a c) ∧
  (∀ a, product r 0 a = 0) ∧
  (∀ a b, product r a b = 0 → a = 0 ∨ b = 0)

set_option synthInstance.maxSize 512 in
instance (hn : 0 < n) (r : Word n) : Decidable (validCode hn r) := by
  unfold validCode
  infer_instance

theorem validCode_iff (hn : 0 < n) (r : Word n) : validCode hn r ↔ Valid hn r := by
  simp only [validCode,product_eq,Valid]

def selectReduction (hn : 0 < n) : Word n :=
  ((trials n).find? (fun r ↦ decide (validCode hn r))).getD 0

theorem selectReduction_eq (hn : 0 < n) : selectReduction hn = reduction hn := by
  have he : (fun r ↦ decide (validCode hn r)) = (fun r ↦ decide (Valid hn r)) := by
    funext r
    exact decide_eq_decide.mpr (validCode_iff hn r)
  rw [selectReduction,he,reduction]

theorem selectReduction_scan (hn : 0 < n) :
    let s := scan (fun r ↦ decide (validCode hn r)) (trials n)
    s.1.getD 0 = reduction hn ∧ s.2 ≤ 2^n := by
  obtain ⟨he,hc⟩ := scan_spec (fun r ↦ decide (validCode hn r)) (trials n)
  exact ⟨(congrArg (fun y ↦ y.getD 0) he).trans (selectReduction_eq hn),
    hc.trans_eq (trials_size n)⟩

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.shifted_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.product_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.validCode_iff
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.selectReduction_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.selectReduction_scan
