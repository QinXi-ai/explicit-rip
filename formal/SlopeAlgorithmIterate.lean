import SlopeAlgorithmAdvance

/-! # Uniform guarantees for the actual recursively evaluated word -/

open Filter
open Finset

namespace ExplicitRIP.Slope.Algorithm

/-- The estimate is uniform over every presentation of the binary fields
and every initial encoding. No table is selected inside this statement. -/
def Generates (B : ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ l₀ : ℕ in atTop,
    ∀ w : ℕ, 0 < w → blockFactor B ∣ w →
    ∀ (Ω : Type) [Fintype Ω] (enc : Ω ≃ Word (w*l₀)) (i j : ℕ),
      Fintype.card (Fin i) ≤ l₀ → Fintype.card (Fin j) ≤ l₀ →
    ∀ D : Library, Valid D →
    ∃ s : ℕ, stageBits l₀ B ≤ l₀ ∧ l₀ ≤ 2^B*stageBits l₀ B ∧
      2^B*stageBits l₀ B ≤ l₀+C ∧ 8*s ≤ 9*(blockFactor B * l₀) ∧
      Prepared (fun (p : Fin i) (q : Fin j) x ↦ run D l₀ p.val q.val (enc x) B) s
        (atom slopeInput (w*l₀)) (rate B)
        ((C:ℝ)*((w:ℝ)*Fintype.card (Fin j) + Fintype.card (Fin i)))

theorem initial : Generates 0 := by
  classical
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_bits_pay 2
    (by norm_num [slopeGamma] : (0:ℝ) < slopeGamma/8)] with l₀ hl hp
  intro w hw _ Ω _ enc i j hI _ D hD
  have hx : Fintype.card Ω ≤ (2^l₀)^w := by
    rw [Fintype.card_congr enc,Fintype.card_fin,← pow_mul,mul_comm]
  have hE := evaluate_input hD enc hl (hI.trans (Nat.lt_two_pow_self).le) hx
  refine ⟨l₀,le_rfl,by simp [stageBits],by simp [stageBits],?_,?_,?_⟩
  · rw [show blockFactor 0 = 1 by simp [blockFactor]]
    omega
  · exact ⟨fun p x ↦ evaluate D l₀ p.val (enc x),fun _ _ _ _ he ↦ he⟩
  · rw [rate]
    refine (smooth_base _ hE (atom_pos _ _).le (atom_pos _ _)).mono le_rfl le_rfl ?_
    rw [Nat.cast_one, one_mul]
    have hcost := first_cost (Fin i) hl hI hw le_rfl (show w*l₀ = w*l₀ from rfl) le_rfl hp
    refine (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)).trans ?_
    rw [mul_comm]
    exact le_add_of_nonneg_right (by positivity)

private lemma prefix_length {s b : ℕ} (h : 8*s ≤ 9*b) :
    8*(s+b*640000) ≤ 9*(b*640000) := by omega

/-- The upper bound on the padded output length has a bounded additive loss. -/
private lemma length_step {B m ν l₀ C C₀ C' : ℕ}
    (h : l₀ ≤ 2^B*m) (h' : 2^B*m ≤ l₀+C)
    (hp : m ≤ 2*ν) (hg : 2*ν ≤ m+C₀) (hC : C + 2^B*C₀ ≤ C') :
    l₀ ≤ 2^(B+1)*ν ∧ 2^(B+1)*ν ≤ l₀+C' := by
  rw [pow_succ, mul_assoc]
  refine ⟨h.trans (Nat.mul_le_mul_left _ hp), (Nat.mul_le_mul_left _ hg).trans ?_⟩
  rw [Nat.mul_add]
  omega

set_option maxHeartbeats 1000000 in
theorem next_stage (B : ℕ) (ih : Generates B) : Generates (B+1) := by
  obtain ⟨C, hC⟩ := ih
  obtain ⟨he, hlo, hhi⟩ := gain_spec B
  obtain ⟨C₀, c, hc, hstep⟩ := eventually_step_scale (rate_range B).1 he hlo hhi
  obtain ⟨M,hM⟩ := eventually_atTop.1 hstep
  obtain ⟨A, hA⟩ := secondary_coeff (blockFactor (B+1)) (2^B) hc
  let C' := C+2*A+3+2^B*C₀
  have hγ : 0 < slopeGamma/8 := div_pos gamma_pos (by norm_num)
  refine ⟨C', ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1, eventually_ge_atTop (2^B*M),
    eventually_bits_pay 2 hγ, eventually_bits_pay (A+1) hγ,
    second_capacity (2^B) (by positivity) hc] with l₀ hold h₀ hlarge hp hp' hseed
  intro w hw hdiv Ω _ enc i j hI hJ D hD
  let m := stageBits l₀ B
  have hΩ : Fintype.card Ω = 2^(w*l₀) :=
    (Fintype.card_congr enc).trans (Fintype.card_fin _)
  obtain ⟨s,hm,hm₁,hm₂,hs,h⟩ :=
    hold w hw ((block_step_dvd B).trans hdiv) Ω enc i j hI hJ D hD
  have hmin := Nat.le_of_mul_le_mul_left (hlarge.trans hm₁) (by positivity : 0 < 2^B)
  obtain ⟨ν, l, l', N, W, scale⟩ := hM m hmin
  obtain ⟨rfl,rfl,rfl⟩ := scale_eq scale
  have hcap := hseed m hm₁
  let k₁ := blockFactor B * 640000
  let k₂ := blockFactor (B+1)
  let b₁ := k₁*l₀
  let b₂ := k₂*l₀
  have hk : k₂ = k₁*640000 := block_step B
  have hk₁ : 0 < k₁ := Nat.mul_pos (block_pos B) (by decide)
  have hk₂ : 0 < k₂ := block_pos _
  have hd : k₁ ∣ k₂ := ⟨640000,hk⟩
  have heq : b₁ = (blockFactor B*l₀)*640000 := Nat.mul_right_comm _ _ _
  have heq' : b₂ = b₁*640000 := by unfold b₂; rw [hk, Nat.mul_right_comm]
  have hs₁ : 8*s*640000 ≤ 9*b₁ := by
    rw [heq, ← Nat.mul_assoc 9]
    exact Nat.mul_le_mul_right _ hs
  have hs' : 8*(s+b₁) ≤ 9*b₁ := by rw [heq]; exact prefix_length hs
  have hs₂ : 8*(s+b₁)*640000 ≤ 9*b₂ := by
    rw [heq', ← Nat.mul_assoc 9]
    exact Nat.mul_le_mul_right _ hs'
  obtain ⟨a₁,d₁,t₁⟩ := trial_exists h₀ hw hΩ hI hJ hk₁ (hd.trans hdiv)
    (show b₁ = k₁*l₀ from rfl) (Nat.le_of_dvd hk₂ hd) hA hs₁ hm₁ scale.hl
    (scale.hlu.trans (scale.hshort.trans hm)) scale.hll hp hp' hcap
  obtain ⟨a₂,d₂,t₂⟩ := trial_exists h₀ hw hΩ hI hJ hk₂ hdiv
    (show b₂ = k₂*l₀ from rfl) (le_refl k₂) hA hs₂ hm₁ scale.hl'
    (scale.hlu'.trans (scale.hshort.trans hm)) scale.hll' hp hp' hcap
  obtain ⟨hp₁,hp₂⟩ := length_step hm₁ hm₂ scale.hpad scale.hgap
    (show C + 2^B*C₀ ≤ C' from Nat.add_le_add_right (Nat.le_add_right C (2*A) |>.trans
      (Nat.le_add_right _ 3)) _)
  refine ⟨s+b₁+b₂, scale.hshort.trans hm, hp₁, hp₂, ?_, ?_⟩
  · change 8*(s+b₁+b₂) ≤ 9*b₂
    rw [heq']
    exact prefix_length hs'
  rw [rate]
  exact Prepared.advance hD enc h scale t₁ t₂ (residual hJ hcap) (Nat.le_add_right _ _)

theorem generates (B : ℕ) : Generates B := by
  induction B with
  | zero => exact initial
  | succ B ih => exact next_stage B ih

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.generates
