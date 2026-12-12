import WordFieldDefs
import PencilCostStorage

/-! # Uniform size bounds for the four fields in each tower -/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.Slope

namespace ExplicitRIP.Bounded.PencilWord

variable {I : Type} {x k f l m n j E : I → ℕ}

theorem smaller (hs : Degree x l) (hk : PT x k) (h : ∀ i, k i ≤ l i) :
    Degree x k :=
  ⟨hk, (PT.const x 2).pow hk hs.size (fun i ↦ Nat.pow_le_pow_right (by decide) (h i))⟩

theorem double (hs : Degree x l) : Degree x (fun i ↦ 2*l i) :=
  ⟨(PT.const x 2).mul hs.bits, (hs.size.mul hs.size).congr
    (fun _ ↦ by rw [two_mul, pow_add])⟩

theorem vector_size (hf : Degree x f) (hk : ∀ i, k i * n i = f i) :
    PT x (fun i ↦ (2 ^ k i) ^ n i) :=
  hf.size.congr fun i ↦ by rw [← pow_mul, hk i]

theorem trace_size (hf : Degree x f) (hk : ∀ i, k i * n i = f i) :
    PT x (fun i ↦ Fintype.card (Binary.Scalar (k i)) ^ n i) :=
  (vector_size hf hk).congr fun _ ↦ by rw [Binary.card]

theorem trace_card (hk : Degree x k) :
    PT x (fun i ↦ Fintype.card (Binary.Scalar (k i))) :=
  hk.size.congr fun _ ↦ (Binary.card _).symm

theorem parameters (a : ∀ i, Admissible (j i) (E i)) (M : ℕ)
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ 2 ^ d (E i))) :
    Degree x (fun i ↦ 80*j i) ∧ Degree x (fun i ↦ n₀ (j i) (E i) / M) ∧
    Degree x (fun i ↦ d (E i)) ∧ PT x (fun i ↦ b (j i) * M) ∧
    PT x (fun i ↦ RipSize.m (j i) (E i)) := by
  have hl : Degree x (fun i ↦ d (E i)) := ⟨(PT.const x 320000).mul hE, hq⟩
  have hje (i) : j i ≤ E i := (minimum_ge (j i)).trans (a i).size
  have hbatch : PT x (fun i ↦ batch (j i)) :=
    (smaller hl ((PT.const x 40).mul hj) (fun i ↦
      Nat.mul_le_mul (by decide) (hje i))).size
  have hf : PT x (fun i ↦ n₀ (j i) (E i) / M) :=
    (hE.div ((PT.const x 10).mul hbatch)).div (PT.const x M)
  refine ⟨smaller hl ((PT.const x 80).mul hj) (fun i ↦ Nat.mul_le_mul (by decide) (hje i)),
    smaller hl hf ?_, hl, ((PT.const x 3200000).mul hbatch).mul (PT.const x M),
    (PT.const x 4000).mul (hE.div hj)⟩
  intro i
  exact (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 320000)))

end ExplicitRIP.Bounded.PencilWord

#print axioms ExplicitRIP.Bounded.PencilWord.parameters
#print axioms ExplicitRIP.Bounded.PencilWord.vector_size
#print axioms ExplicitRIP.Bounded.PencilWord.trace_size
