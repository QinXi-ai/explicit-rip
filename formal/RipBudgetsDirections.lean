import RipBudgets
import RestrictedDirections

/-! # Actual Vandermonde subspaces and their batch sums -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Marking
open scoped Classical

namespace ExplicitRIP.RipSize
noncomputable section

variable {F B I κ : Type} [Field F] {j E : ℕ}

/-- The fixed coordinate identification by consecutive blocks. -/
def Admissible.coordinates (a : Admissible j E) (F : Type) [Field F] :
    Blocks (b j) (Fin (m j E / b j)) F ≃ₗ[F] V F (m j E) :=
  (LinearEquiv.curry F F (Fin (b j)) (Fin (m j E / b j))).symm.trans
    (LinearEquiv.funCongrLeft F F
      (finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' a.blocks_dvd))).symm)

section Batch

variable {s r : ℕ} [Fintype I]
  (φ : Blocks s κ F ≃ₗ[F] V F r) (e : F ≃ B × I)

/-- Sum the one-direction maps over every position of the given batch. -/
def batchMap (c : B) : (I → κ → F) →ₗ[F] V F r where
  toFun x := ∑ i, dirBasis φ (e.symm (c,i)) (x i)
  map_add' x y := by simp only [Pi.add_apply, map_add, sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum]

def batchSpace (c : B) : Submodule F (V F r) := LinearMap.range (batchMap φ e c)

theorem dir_le_batch (g : F) : dirSpace φ g ≤ batchSpace φ e (e g).1 := by
  rintro x ⟨u,rfl⟩
  let y (i : I) := if i = (e g).2 then u else 0
  refine ⟨y,?_⟩
  change (∑ i, dirBasis φ (e.symm ((e g).1,i)) (y i)) = dirBasis φ g u
  rw [sum_eq_single (e g).2]
  · simp [y]
  · intro i _ hi; simp [y,hi]
  · simp

theorem card_batchSpace [Fintype F] [Fintype κ] (c : B) :
    Fintype.card (batchSpace φ e c) ≤
      (Fintype.card F ^ Fintype.card κ) ^ Fintype.card I := by
  let f := batchMap φ e c
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨v,x,hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hh := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_fun, Fintype.card_fun] at hh
  rw [← Nat.card_eq_fintype_card] at hh ⊢
  exact hh

end Batch

variable [Fintype F]

theorem Admissible.dir_size (a : Admissible j E) (hF : Fintype.card F = Q j) (g : F) :
    Fintype.card (dirSpace (a.coordinates F) g) = U j E := by
  rw [card_dirSpace _ (b_pos j), Fintype.card_fin, hF, a.restriction_card]

theorem Admissible.freq_size (a : Admissible j E) (hF : Fintype.card F = Q j) (g : F) :
    Nat.card (Freq (dirSpace (a.coordinates F) g)) = U j E := by
  rw [card_freq, a.dir_size hF]

/-- Label each restricted dual space by the same finite alphabet. -/
def Admissible.freqEquiv (a : Admissible j E) (hF : Fintype.card F = Q j) (g : F) :
    Freq (dirSpace (a.coordinates F) g) ≃ Fin (U j E) := by
  exact (Module.finBasis F (dirSpace (a.coordinates F) g)).toDualEquiv.toEquiv.symm.trans
    (Fintype.equivOfCardEq (by rw [a.dir_size hF, Fintype.card_fin]))

theorem Admissible.batch_size [Fintype I] (a : Admissible j E) (hF : Fintype.card F = Q j)
    (e : F ≃ B × I) (hi : Fintype.card I = batch j) (c : B) :
    Fintype.card (batchSpace (a.coordinates F) e c) ≤ W j E := by
  refine (card_batchSpace (a.coordinates F) e c).trans_eq ?_
  rw [Fintype.card_fin, hF, hi, a.restriction_card, W]

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.dir_le_batch
#print axioms ExplicitRIP.RipSize.Admissible.dir_size
#print axioms ExplicitRIP.RipSize.Admissible.freqEquiv
#print axioms ExplicitRIP.RipSize.Admissible.batch_size
