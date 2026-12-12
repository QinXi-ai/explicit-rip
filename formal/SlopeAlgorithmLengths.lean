import SlopeIterate
import Mathlib.Data.Rat.Floor

/-! # Deterministic degree and block lengths for the slope recurrence -/

open Finset

namespace ExplicitRIP.Slope.Algorithm

/-- The prime cutoff is exactly 4 / (3 / 1280000). -/
def accepted (m n : ℕ) : Prop :=
  1 < n ∧ m ≤ 2*n ∧ 5120000 < 3*n.minFac

instance (m n : ℕ) : Decidable (accepted m n) := by unfold accepted; infer_instance

private theorem cutoff (p : ℕ) : 5120000 < 3*p ↔ 4 / slopeInitial < (p:ℝ) := by
  have he : (4:ℝ) / slopeInitial = 5120000 / 3 := by norm_num [slopeInitial,slopeGamma]
  rw [he, div_lt_iff₀' (by norm_num : (0:ℝ)<3)]
  exact_mod_cast Iff.rfl

theorem accepted_iff (m n : ℕ) : accepted m n ↔ SlopeDegree m n := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,h₂,fun p hp hd ↦ (cutoff p).mp
      (h₃.trans_le (Nat.mul_le_mul_left _ (Nat.minFac_le_of_dvd hp.two_le hd)))⟩
  · intro h
    exact ⟨h.hν,h.hpad,(cutoff _).mpr
      (h.hprime _ (Nat.minFac_prime h.hν.ne') (Nat.minFac_dvd _))⟩

private theorem degree_search (m : ℕ) : ∃ k, accepted m ((m+1)/2+k) := by
  obtain ⟨_,H⟩ := bounded_slope_degree
  obtain ⟨n,h,_,_⟩ := H m
  refine ⟨n-(m+1)/2,?_⟩
  rw [Nat.add_sub_of_le (by have := h.hpad; omega)]
  exact (accepted_iff m n).mpr h

/-- Search starts at ceil(m/2). The factorial used in the gap proof
never enters the code. -/
def nextBits (m : ℕ) : ℕ := (m+1)/2 + Nat.find (degree_search m)

theorem nextBits_spec (m : ℕ) : SlopeDegree m (nextBits m) :=
  (accepted_iff _ _).mp (Nat.find_spec (degree_search m))

theorem nextBits_min {m n : ℕ} (hd : SlopeDegree m n) : nextBits m ≤ n := by
  have hp := hd.hpad
  have hx : accepted m ((m+1)/2 + (n-(m+1)/2)) := by
    rw [Nat.add_sub_of_le (by omega)]
    exact (accepted_iff _ _).mpr hd
  have h := Nat.find_min' (degree_search m) hx
  unfold nextBits
  omega

theorem search_bound :
    ∃ C : ℕ, ∀ m : ℕ, 2 * nextBits m ≤ m + C ∧ Nat.find (degree_search m) ≤ C := by
  obtain ⟨C,H⟩ := bounded_slope_degree
  refine ⟨C,fun m ↦ ?_⟩
  obtain ⟨n,hn,_,hgap⟩ := H m
  have h := nextBits_min hn
  unfold nextBits at h ⊢
  omega

def gainQ (r : ℚ) : ℚ := min (r/200) ((1-r)/140)

def rateQ : ℕ → ℚ
  | 0 => 3/1280000
  | b+1 => let r := rateQ b; r + gainQ r

def leftBits (b m : ℕ) := ⌊gainQ (rateQ b) * m / 200⌋₊

def rightBits (l : ℕ) := l / 20480000

lemma gainQ_cast (r : ℚ) : (gainQ r : ℝ) = slopeGain r := by
  unfold gainQ slopeGain
  rcases le_total (r/200) ((1-r)/140) with h|h
  ·
    have he : (r:ℝ)/200 ≤ (1-r)/140 := by exact_mod_cast h
    rw [min_eq_left h, min_eq_left he]
    push_cast
    rfl
  ·
    have he : (1-(r:ℝ))/140 ≤ r/200 := by exact_mod_cast h
    rw [min_eq_right h, min_eq_right he]
    push_cast
    rfl

lemma rateQ_cast (b : ℕ) : (rateQ b : ℝ) = rate b := by
  induction b with
  | zero => norm_num [rateQ, rate, slopeInitial, slopeGamma]
  | succ b ih => rw [rateQ, rate, Rat.cast_add, gainQ_cast, ih]

lemma leftBits_eq (b m : ℕ) : leftBits b m = ⌊slopeGain (rate b)*m/200⌋₊ := by
  unfold leftBits
  rw [← Int.floor_toNat, ← Rat.floor_cast (α:=ℝ)]
  push_cast
  rw [gainQ_cast,rateQ_cast,Int.floor_toNat]

lemma rightBits_eq (l : ℕ) : rightBits l = ⌊slopeSigma*l/2⌋₊ := by
  have he : slopeSigma*l/2 = (l:ℝ)/20480000 := by unfold slopeSigma slopeGamma; ring
  have h := Rat.natFloor_natCast_div_natCast l 20480000
  rw [← Int.floor_toNat, ← Rat.floor_cast (α:=ℝ)] at h
  push_cast at h
  rw [he, rightBits, ← Int.floor_toNat]
  exact h.symm

/-- The actual lengths are uniquely determined by the publicly specified input size. -/
theorem scale_eq {b m ν l l' C N : ℕ} {c W : ℝ}
    (h : StepScale (rate b) (slopeGain (rate b)) C c m ν l l' N W) :
    nextBits m = ν ∧ leftBits b m = l ∧ rightBits l = l' :=
  ⟨le_antisymm (nextBits_min h.degree) (h.minimal _ (nextBits_spec m)),
    (leftBits_eq b m).trans h.left_eq.symm, (rightBits_eq l).trans h.right_eq.symm⟩

def stageBits (l₀ : ℕ) : ℕ → ℕ
  | 0 => l₀
  | b+1 => nextBits (stageBits l₀ b)

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.search_bound
#print axioms ExplicitRIP.Slope.Algorithm.scale_eq
