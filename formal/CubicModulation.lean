import CubicTheorem
import SeedLocal
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Unconditional local estimates for a family of signed Walsh matrices

The field used by the cubic is constructed here from the number of
modulation labels. In particular there is no remaining bias, moment,
rank, inverse-theorem or auxiliary-field hypothesis.
-/

open Module Filter Finset Real ExplicitRIP.Walsh

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2

/-- The least odd degree whose three coordinates accommodate all input bits. -/
def degree (m : ℕ) : ℕ := 2 * ((6400*m+2)/6)+1

theorem degree_spec (m : ℕ) :
    Odd (degree m) ∧ 6400*m ≤ 3*degree m ∧ 3*degree m < 6400*m + 6 := by
  unfold degree
  exact ⟨⟨_, rfl⟩, by omega, by omega⟩

def RealFlat {G F : Type} [Fintype F] (T : ℝ)
    (u : G → F → EuclideanSpace ℂ F) : Prop :=
  ∀ x l i, u x l i = ((√T)⁻¹ : ℝ) ∨ u x l i = -(((√T)⁻¹ : ℝ) : ℂ)

theorem cubicColumns_flat {G E F : Type} [AddCommGroup G] [Module k G]
    [Field E] [Module k E] [Fintype E] [Field F] [Module k F] [Fintype F]
    (p : G →ₗ[k] (Fin 3 → E)) (hν : 6400*finrank k F ≤ 3*finrank k E) :
    RealFlat (Fintype.card F) (cubicColumns p hν) := by
  intro x l i
  rcases sq_eq_one_iff.mp (cubicSigns_sq p hν x i) with ha|ha <;>
    by_cases h : walshPair F l i = 0 <;>
    simp [cubicColumns, signColumns, walshColumns, χ, ha, h]

/-- The supplied construction works for all sufficiently large binary fields F
and all finite binary spaces G of size |F|^6400. -/
theorem eventually_modulation :
    ∀ᶠ T : ℝ in atTop,
      ∀ {G F : Type} [AddCommGroup G] [Module k G] [Fintype G] [DecidableEq G]
        [Field F] [Module k F] [Fintype F] [DecidableEq F],
        (Fintype.card F : ℝ) = T → (Fintype.card G : ℝ) = T^6400 →
        ∃ u : G → F → EuclideanSpace ℂ F, RealFlat T u ∧ LocalBounds T u := by
  filter_upwards [eventually_local_zeroPadding] with T hlocal
  intro G F _ _ _ _ _ _ _ _ hF hG
  let ν := degree (finrank k F)
  obtain ⟨ho, hν, hν'⟩ := degree_spec (finrank k F)
  have hm : 0 < finrank k F := Module.finrank_pos
  have hlarge : 100 ≤ ν := by unfold ν; omega
  let E := GaloisField 2 ν
  let : Fintype E := Fintype.ofFinite E
  have hd : finrank k E = ν := GaloisField.finrank 2 (by omega)
  change Odd ν at ho
  have hodd : Odd (finrank k E) := hd.symm ▸ ho
  have hb : CubicBias E := cubic_bias hodd (by omega)
  have hs : 6400 * finrank k F ≤ 3 * finrank k E := hν.trans_eq (by rw [hd])
  have he : 3 * finrank k E < 6400 * finrank k F + 6 := by rw [hd]; exact hν'
  let p := zeroPadding (padding_bound hF hG hs)
  exact ⟨cubicColumns p hs, hF ▸ cubicColumns_flat p hs, hlocal hF hG hs he hb⟩

/-- In particular for each sufficiently large binary label length m, we
supply the label field as well as the real flat modulation. -/
theorem eventually_modulation_bits :
    ∀ᶠ m : ℕ in atTop,
      ∀ {G : Type} [AddCommGroup G] [Module k G] [Fintype G] [DecidableEq G],
        Fintype.card G = 2^(6400*m) →
        ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
          Fintype.card F = 2^m ∧
          ∃ u : G → F → EuclideanSpace ℂ F,
            RealFlat ((2:ℝ)^m) u ∧ LocalBounds ((2:ℝ)^m) u := by
  classical
  have ht : Tendsto (fun m : ℕ ↦ (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually eventually_modulation, eventually_gt_atTop (0:ℕ)] with m h hm
  intro G _ _ _ _ hg
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have hf : Fintype.card F = 2^m := by
    rw [Module.card_eq_pow_finrank (K := k), ZMod.card, GaloisField.finrank 2 hm.ne']
  refine ⟨F, inferInstance, inferInstance, inferInstance, hf, ?_⟩
  apply h (G := G) (F := F)
  · exact_mod_cast hf
  · rw [hg, ← pow_mul, mul_comm m]
    push_cast
    rfl

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.cubicColumns_flat
#print axioms ExplicitRIP.Cubic.eventually_modulation
#print axioms ExplicitRIP.Cubic.eventually_modulation_bits
