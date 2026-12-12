import SignAlgorithmRatio

/-! # Exactly three choices per coordinate in the signed-support search -/

open Finset

namespace ExplicitRIP.SignAlgorithm

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

def support (u : X → Option Bool) : Finset X := univ.filter fun i ↦ (u i).isSome

def label (u : X → Option Bool) (i : X) := (u i).getD false

def encode (S : Finset X) (s : X → Bool) (i : X) : Option Bool :=
  if i ∈ S then some (s i) else none

def ternaryWorst (W : X → X → ℤ) (σ : I × X → Bool) : ℚ :=
  univ.sup' univ_nonempty (fun u : X → Option Bool ↦ supportRatio W σ (support u) (label u))

theorem ternary_count : Fintype.card (X → Option Bool) = 3^Fintype.card X := by
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_bool]

lemma encoded_ratio (W : X → X → ℤ) (σ : I × X → Bool) (S : Finset X) (s : X → Bool) :
    supportRatio W σ (support (encode S s)) (label (encode S s)) = supportRatio W σ S s := by
  have hs : support (encode S s) = S := by
    ext i
    by_cases h : i ∈ S <;> simp [support,encode,h]
  have he : squareScore W σ S (label (encode S s)) = squareScore W σ S s := by
    funext y
    have h : listScore W σ S (label (encode S s)) y = listScore W σ S s y :=
      sum_congr rfl fun i hi ↦ by simp [label,encode,hi]
    rw [squareScore,squareScore,h]
  rw [hs,supportRatio,supportRatio,he]

theorem ternary_eq (W : X → X → ℤ) (σ : I × X → Bool) :
    ternaryWorst W σ = worstRatio W σ := by
  apply le_antisymm
  · refine sup'_le _ _ fun u _ ↦ ?_
    exact le_sup' (fun t : Finset X × (X → Bool) ↦ supportRatio W σ t.1 t.2)
      (mem_univ (support u,label u))
  · refine sup'_le _ _ fun t _ ↦ ?_
    rw [← encoded_ratio W σ t.1 t.2]
    exact le_sup' (fun u : X → Option Bool ↦ supportRatio W σ (support u) (label u))
      (mem_univ (encode t.1 t.2))

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.ternary_count
#print axioms ExplicitRIP.SignAlgorithm.ternary_eq
