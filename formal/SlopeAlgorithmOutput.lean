import SlopeAlgorithmIterate
import SlopeOutputFinal

/-! # The actual low-bit projection and the fixed two-index seed order -/

open Filter
open Finset

namespace ExplicitRIP.Slope.Algorithm

variable {Ω R Y : Type} [Fintype Ω] [Fintype R] [DecidableEq Y]
variable {m t n i k : ℕ} {u r L M ε : ℝ}

def splitOutput (ht : t ≤ m) (eY : Word t ≃ Y) : Word m ≃ Y × Word (m-t) :=
  (((finCongr (Nat.pow_sub_mul_pow 2 ht).symm).trans finProdFinEquiv.symm).trans
    (Equiv.prodComm _ _)).trans (eY.prodCongr (Equiv.refl _))

omit [DecidableEq Y] in
lemma splitOutput_fst (ht : t ≤ m) (eY : Word t ≃ Y) (x : Word m) :
    (splitOutput ht eY x).1 = eY (word t x.val) := rfl

theorem remap (Z : Fin i → Fin k → Ω → Word m) (hsm : Smooth Z u (atom r m) L)
    (eR : R ≃ Fin (i*k)) (eY : Word t ≃ Y) (ht : t ≤ m)
    (hM : M * (2:ℝ)^(m-t) * atom r m ≤ ε) :
    HitBound (fun seed x ↦
      eY (word t (Z (eR seed).divNat (eR seed).modNat x).val))
      u M (L + Fintype.card R * ε) := by
  let e := splitOutput ht eY
  let a : Fin i × Fin k ≃ R := finProdFinEquiv.trans eR.symm
  have hR : Fintype.card R = Fintype.card (Fin i) * Fintype.card (Fin k) := by
    rw [Fintype.card_congr a.symm, Fintype.card_prod]
  intro μ hn hs hu D hD
  let D' := fun p q ↦ (D (a (p,q)) ×ˢ (univ : Finset (Word (m-t)))).map e.symm.toEmbedding
  have hD' (p : Fin i) (q : Fin k) : ((D' p q).card:ℝ) ≤ M * (2:ℝ)^(m-t) := by
    simp only [D', card_map, card_product, card_univ, Word, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (hD _) (by positivity)
  have hhit := smooth_lists hsm (atom_pos _ _).le μ hn hs hu D' hD'
  simp only [D', mem_map_equiv, Equiv.symm_symm, mem_product, mem_univ, and_true] at hhit
  change (∑ seed, ∑ x with (e (Z (a.symm seed).1 (a.symm seed).2 x)).1 ∈ D seed, μ x) ≤ _
  rw [← a.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  refine hhit.trans (add_le_add_right ?_ _)
  rw [hR, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- The bound holds for all choices of field arithmetic, encoding of the
input, seed order and output naming. It specifies every table entry. -/
def WordBound (B J C : ℕ) : Prop :=
  ∀ (n t w i k : ℕ), n = w*(2^B*t) → J^4 ≤ t → 0 < w → blockFactor B ∣ w →
    i ≤ J^4 → k ≤ J^4 →
    ∀ (Ω R Y : Type) [Fintype Ω] [Fintype R] [Fintype Y] [DecidableEq Y],
    ∀ (D : Library), Valid D → ∀ (enc : Ω ≃ Word n) (eR : R ≃ Fin (i*k)) (eY : Word t ≃ Y),
      HitBound (fun seed x ↦ eY (table D B t k (eR seed).val (enc x))) (atom slopeInput n)
        ((Fintype.card Y : ℝ)^(1-3*targetLoss/2))
        ((C:ℝ) * ((w:ℝ)*k + i) + Fintype.card R * (1 / (J:ℝ)^3))

theorem word_bound {B : ℕ} (hr : 1-targetLoss ≤ rate B) :
    ∃ C : ℕ, ∀ᶠ J : ℕ in atTop, WordBound B J C := by
  obtain ⟨C, hC⟩ := generates B
  obtain ⟨l, hl⟩ := eventually_atTop.mp hC
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop 25600000, eventually_ge_atTop l,
    eventually_ge_atTop C] with J hJ hlJ hCJ
  have hj : 0 < J := by omega
  intro n t w i k hn ht hw hdiv hi hk Ω R Y _ _ _ _ D hD enc eR eY
  subst n
  have ht' : J^4 ≤ 2^B*t := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
  have hJ4 : J ≤ J^4 := by simpa using (Nat.pow_le_pow_right hj (show 1 ≤ 4 by decide))
  obtain ⟨s,_,hm,hm',_,_,hsm⟩ := hl (2^B*t) (hlJ.trans (hJ4.trans ht')) w hw hdiv Ω enc i k
    (by rw [Fintype.card_fin]; exact hi.trans ht')
    (by rw [Fintype.card_fin]; exact hk.trans ht') D hD
  rw [Fintype.card_fin, Fintype.card_fin] at hsm
  obtain ⟨htm,hmt⟩ := sampler_rounding hm hm'
  refine remap _ hsm eR eY htm ?_
  rw [Fintype.card_congr eY.symm, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact sampler_lift hr hj (sampler_length_large hJ ht) htm (hmt.trans hCJ)

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.splitOutput_fst
#print axioms ExplicitRIP.Slope.Algorithm.word_bound
