import SignListFrameData
import SignTestParameters

/-! # Simultaneous existence of all three factors at the stated sizes -/

open Finset Real ExplicitRIP.Frame ExplicitRIP.SignTest

namespace ExplicitRIP.SignList.FrameData
noncomputable section

variable {K B I H X U N L R : Type}
variable [Fintype B] [DecidableEq B] [Fintype H] [Fintype X] [DecidableEq X]
variable [Fintype U] [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L]
variable [Fintype R] [DecidableEq R] {ℓ : ℝ}

/-- The explicit tensor construction after the three finite choices. -/
def build [Nonempty X] (e : K ≃ B × I) (u : ∀ c : B, U ≃ Other c X)
    {b : B × I → H → ℝ} (hb : ScalarFrame b) {W : X → X → ℝ} (hW : FlatOrthogonal W)
    {σ : I × X → Bool} (ht : TotalList (entry W σ))
    {C : B × I → N → L × R → ℝ} (hC : FamilyTests ℓ C)
    (hℓ : 1 + log (Fintype.card L : ℝ) ≤ ℓ) :
    FrameData K B I H X (B → X) U N L R ℓ where
  e := e
  b := b
  S := seedEntry u W σ
  C := C
  P := fun a ↦ seedProj W σ (e a)
  hb := hb
  hS := hW.seed_data u σ
  hC := hC
  hℓ := hℓ
  project := fun a s ↦ hW.seed_eq_lift u σ (e a) s
  resolution := fun a ↦ hW.resolution σ (e a)
  commute := fun _ _ hag ↦ seed_commute hag
  compress := compress_reindex e (ht.compress hW)

variable [Fintype I]

/-- A prescribed scalar partition can be fixed independently of all signs. -/
theorem exists_for (e : K ≃ B × I) {j : ℕ} (hj : 4 ≤ j)
    (hB : Fintype.card B = 2^(40*j)) (hI : Fintype.card I = 2^(40*j))
    (hH : Fintype.card H = 2^(46*j)) (hX : Fintype.card X = (2^(40*j))^2)
    (hU : Fintype.card U = Fintype.card X ^ (Fintype.card B - 1))
    (hN : (Fintype.card N)^10 = (2^(40*j))^111)
    (hL : Fintype.card L = (2^(40*j))^7) (hR : Fintype.card R = (2^(40*j))^4)
    (hℓ : 1 + log (Fintype.card L : ℝ) ≤ ℓ) :
    ∃ D : FrameData K B I H X (B → X) U N L R ℓ, D.e = e := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp (by rw [hX]; positivity)
  have hJ : 2^160 ≤ (2:ℕ)^(40*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hg : Fintype.card (B × I) = ((2:ℕ)^(40*j))^2 := by
    rw [Fintype.card_prod, hB, hI, sq]
  have hx : Fintype.card X = 2^(40*j*2) := by rw [hX, ← pow_mul]
  have hi : Fintype.card I ≤ Fintype.card X := by
    rw [hI, hx]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨b,hb⟩ := exists_scalar j (by omega) B I H hB hI hH
  obtain ⟨W,hW⟩ := exists_walsh hx
  obtain ⟨σ,ht⟩ := hW.total_list hi
  obtain ⟨C,hC⟩ := family_at_scale (B × I) N L R hJ hg hN hL hR hℓ
  exact ⟨build e (indexing hU) hb hW ht hC hℓ, rfl⟩

/-- Arbitrary labels of the requested cardinality, with a simultaneous
choice of the partition, scalar signs, insertion signs and second seeds. -/
theorem exists_frame [Fintype K] {j : ℕ} (hj : 4 ≤ j)
    (hK : Fintype.card K = (2^(40*j))^2)
    (hB : Fintype.card B = 2^(40*j)) (hI : Fintype.card I = 2^(40*j))
    (hH : Fintype.card H = 2^(46*j)) (hX : Fintype.card X = (2^(40*j))^2)
    (hU : Fintype.card U = Fintype.card X ^ (Fintype.card B - 1))
    (hN : (Fintype.card N)^10 = (2^(40*j))^111)
    (hL : Fintype.card L = (2^(40*j))^7) (hR : Fintype.card R = (2^(40*j))^4)
    (hℓ : 1 + log (Fintype.card L : ℝ) ≤ ℓ) :
    Nonempty (FrameData K B I H X (B → X) U N L R ℓ) := by
  let e : K ≃ B × I := Fintype.equivOfCardEq (by rw [Fintype.card_prod,hK,hB,hI,sq])
  obtain ⟨D,_⟩ := exists_for e hj hB hI hH hX hU hN hL hR hℓ
  exact ⟨D⟩

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.exists_for
#print axioms ExplicitRIP.SignList.FrameData.exists_frame

