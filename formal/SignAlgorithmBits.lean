import SignTestBase

/-! # Executable enumeration of sign assignments in a fixed order -/

open Finset

namespace ExplicitRIP.SignAlgorithm

def sgn (b : Bool) : ℤ := if b then 1 else -1

lemma sgn_cast (b : Bool) : (sgn b : ℝ) = SignTest.sign b := by
  cases b <;> norm_num [sgn, SignTest.sign]

variable {α β : Type} [DecidableEq α]

def bitVectors : List α → List (α → Bool)
  | [] => [fun _ ↦ false]
  | a :: t => (bitVectors t).flatMap fun f ↦
      [Function.update f a false, Function.update f a true]

lemma bitVectors_length (l : List α) : (bitVectors l).length = 2^l.length := by
  induction l with
  | nil => simp [bitVectors]
  | cons a l ih =>
    have he (L : List (α → Bool)) :
        (L.flatMap fun f ↦ [Function.update f a false, Function.update f a true]).length =
          L.length * 2 := by
      induction L with
      | nil => simp
      | cons f t ht => rw [List.flatMap_cons, List.length_append, ht, List.length_cons]; simp; omega
    rw [bitVectors,he,ih,List.length_cons,pow_succ]

lemma bitVectors_mem (l : List α) (σ : α → Bool) (h : ∀ i, σ i = true → i ∈ l) :
    σ ∈ bitVectors l := by
  induction l generalizing σ with
  | nil =>
    have he : σ = fun _ ↦ false := by
      funext i
      cases hi : σ i
      · rfl
      · exact (List.not_mem_nil (h i hi)).elim
    simp [he, bitVectors]
  | cons a l ih =>
    let τ := Function.update σ a false
    have hb : τ ∈ bitVectors l := by
      refine ih _ fun i hi ↦ ?_
      by_cases ha : i = a
      · simp [τ, ha] at hi
      rw [show τ i = σ i from Function.update_of_ne ha _ _] at hi
      exact (List.mem_cons.mp (h i hi)).resolve_left ha
    rw [bitVectors,List.mem_flatMap]
    refine ⟨τ,hb,?_⟩
    have he : Function.update τ a (σ a) = σ := by simp [τ]
    cases ha : σ a <;> rw [ha] at he <;> simp [he]

section Order

def indices (α : Type) [LinearOrder α] [Fintype α] : List α :=
  (univ : Finset α).sort (· ≤ ·)

@[simp] theorem mem_indices (β : Type) [LinearOrder β] [Fintype β] (i : β) : i ∈ indices β :=
  (mem_sort _).mpr (mem_univ _)

@[simp] theorem indices_length (β : Type) [LinearOrder β] [Fintype β] :
    (indices β).length = Fintype.card β := by simp [indices]

end Order
end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.bitVectors_length
#print axioms ExplicitRIP.SignAlgorithm.bitVectors_mem

