import SlopeSmooth
import SlopeScaleBase

/-! # Amplification with two external indices -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


open Filter

def slopeSplit : ℕ := 640000

def slopeInput : ℝ := 7*slopeGamma/8

/-- Number of bits used by the latest block at step B, relative to the
first block. -/
def blockFactor (B : ℕ) := slopeSplit^(2*B)

def slopeGain (r : ℝ) := min (r/200) ((1-r)/140)

def rate : ℕ → ℝ
  | 0 => slopeInitial
  | b+1 => rate b + slopeGain (rate b)

def targetLoss : ℝ := 1/3200000

/-- The proof works uniformly in the number w of initial blocks of
input capacity, even if it tends to infinity. The last two indices are
arbitrary finite types with at most l₀ elements apiece. -/
def StageBound (B : ℕ) (r : ℝ) : Prop :=
  ∃ C : ℕ, ∀ᶠ l₀ : ℕ in atTop,
    ∀ w : ℕ, 0 < w → blockFactor B ∣ w →
    ∀ (Ω I J : Type) [Fintype Ω] [Fintype I] [Fintype J],
      Fintype.card Ω = 2^(w*l₀) → Fintype.card I ≤ l₀ → Fintype.card J ≤ l₀ →
    ∃ m s : ℕ, m ≤ l₀ ∧ l₀ ≤ 2^B*m ∧ 2^B*m ≤ l₀+C ∧
      8*s ≤ 9*(blockFactor B * l₀) ∧
      HasStage Ω I J m s (atom slopeInput (w*l₀)) r
        ((C:ℝ) * ((w:ℝ)*Fintype.card J + Fintype.card I))

lemma HasStage.mono {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {m s : ℕ} {u r L L' : ℝ} (h : HasStage Ω I J m s u r L)
    (hL : L ≤ L') : HasStage Ω I J m s u r L' := by
  obtain ⟨P, X, hp, hx, hd, hs, hm, p, Z, hz, hsm⟩ := h
  exact ⟨P,X,hp,hx,hd,hs,hm,p,Z,hz,hsm.mono le_rfl le_rfl hL⟩

lemma rate_range (B : ℕ) : slopeInitial ≤ rate B ∧ rate B < 1 := by
  induction B with
  | zero =>
    rw [rate]
    exact ⟨le_rfl, by norm_num [slopeInitial, slopeGamma]⟩
  | succ B ih =>
    rw [rate]
    have h₀ := slopeInitial_pos
    have h : 0 < slopeGain (rate B) :=
      lt_min (by linarith [ih.1]) (by linarith [ih.2])
    have h' : slopeGain (rate B) ≤ (1 - rate B) / 140 := min_le_right _ _
    constructor <;> linarith [ih.1, ih.2]

lemma gain_spec (B : ℕ) :
    0 < slopeGain (rate B) ∧ 200 * slopeGain (rate B) ≤ rate B ∧
    rate B + 140 * slopeGain (rate B) ≤ 1 := by
  have h := rate_range B
  unfold slopeGain
  exact ⟨lt_min (by linarith [h.1,slopeInitial_pos]) (by linarith [h.2]),
    by linarith [min_le_left (rate B / 200) ((1-rate B) / 140)],
    by linarith [min_le_right (rate B / 200) ((1-rate B) / 140)]⟩

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.rate_range
#print axioms ExplicitRIP.Slope.gain_spec
#print axioms ExplicitRIP.Slope.HasStage.mono
