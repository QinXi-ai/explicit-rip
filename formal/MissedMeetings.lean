import MissedPair
import RestrictedProjection

/-! # Missed meetings with a fixed right input across all frequencies -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Left lines have coordinates (X,p), right lines (y,r). -/
abbrev Lines (K : Type) (m : ℕ) := V K m × V K m

def meet (t : K) (B D : V K m → Mtx K m) (i r : Lines K m) :=
  shift t (B i.1) (i.1+r.1) i.2 = shift t (D r.1) (i.1+r.1) r.2

theorem meet_inj {N : Lines K m → Finset (Lines K m)}
    {B D : V K m → Mtx K m} (hN : ∀ i, ∀ r ∈ N i, meet t B D i r) (r : Lines K m) :
    Set.InjOn Prod.fst (incoming N r : Set (Lines K m)) := by
  rintro ⟨X,p⟩ hi ⟨Y,p'⟩ hj he
  change X = Y at he
  subst Y
  have h := hN _ _ (mem_filter.mp hi).2
  have h' := hN _ _ (mem_filter.mp hj).2
  exact Prod.ext rfl ((shiftEquiv t (B X) (X+r.1)).injective (h.trans h'.symm))

def lineY (t : K) (y : V K m) (v : κ → V K m → EuclideanSpace ℂ ι)
    (X : V K m) (k : κ) := lineFourier t y (v k) X

omit [DecidableEq ι] [DecidableEq K] in
lemma lineY_peak (t : K) (y : V K m) (v : κ → V K m → EuclideanSpace ℂ ι)
    (S : Finset (V K m)) (hs : ∀ k w, w ∉ S → v k w = 0)
    {u : ℝ} (hu : (∑ k, ∑ w, ‖v k w‖^2) ≤ 16*u) (X : V K m) :
    ∑ k, ‖lineY t y v X k‖^2 ≤ (S.card / (Fintype.card (V K m):ℝ)) * 16 * u := by
  refine (sum_le_sum (s:=univ) (fun k _ ↦ line_max_energy t y X (v k) S (hs k))).trans ?_
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

omit [DecidableEq ι] in
lemma lineY_total (ht : t ≠ 0) (y : V K m) (v : κ → V K m → EuclideanSpace ℂ ι)
    {u : ℝ} (hu : (∑ k, ∑ w, ‖v k w‖^2) ≤ 16*u) :
    ∑ X, ∑ k, ‖lineY t y v X k‖^2 ≤ 16*u := by
  rw [sum_comm]
  simpa only [lineY, lineFourier_parseval ht] using hu

def missedCost (T L : ℝ) (N : Lines K m → Finset (Lines K m))
    (I : Lines K m → V K m → Finset ι) (r : Lines K m) :=
  L * lineRate T * mass N (fun i ↦ countLine (I i)) r / Fintype.card (V K m)

def missed (u : Free K m → ι → EuclideanSpace ℂ ι) (t : K)
    (N : Lines K m → Finset (Lines K m)) (f : Lines K m → LineInput K m ι κ)
    (v : Lines K m → κ → V K m → EuclideanSpace ℂ ι) :=
  ∑ i, ∑ r ∈ N i, receive u t i.1 r.1 (f i) (lineY t r.1 (v r) i.1)

set_option maxHeartbeats 600000 in
theorem missed_bound {T L δ : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {u : Free K m → ι → EuclideanSpace ℂ ι}
    (hu : Walsh.LocalBounds T u) (hq : (Fintype.card (V K m) : ℝ) = T^3200)
    (ht : t ≠ 0) {B D : V K m → Mtx K m}
    {N : Lines K m → Finset (Lines K m)}
    (hm : ∀ i, ∀ r ∈ N i, meet t B D i r) (hN : ∀ i, ((N i).card:ℝ) ≤ L)
    (I : Lines K m → V K m → Finset ι)
    (f : Lines K m → LineInput K m ι κ)
    (hf : ∀ i k z l, l ∉ I i z → f i k z l = 0)
    (v : Lines K m → κ → V K m → EuclideanSpace ℂ ι)
    (S : Lines K m → Finset (V K m)) (hs : ∀ r k w, w ∉ S r → v r k w = 0)
    (w : Lines K m → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hen : ∀ r, (∑ k, ∑ l, ‖v r k l‖^2) ≤ 16 * w r)
    (hc : ∀ r, missedCost T L N I r * (S r).card ≤ δ) :
    ‖missed u t N f v‖^2 ≤ (∑ i, inputEn (f i)) * (16 * (δ + L * (1/T)) * ∑ r, w r) := by
  have hrate : 0 ≤ lineRate T := by unfold lineRate; positivity
  have hcount (i) : 0 ≤ countLine (I i) := by unfold countLine; positivity
  refine miss_form hcount hL hrate (by positivity : 0 ≤ 1/T) (by norm_num : (0:ℝ) ≤ 16)
    hN Prod.fst (meet_inj hm) (fun r X ↦ ∑ k, ‖lineY t r.1 (v r) X k‖^2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) w
    (fun r ↦ ((S r).card:ℝ) / Fintype.card (V K m)) hw
    (fun r ↦ lineY_peak t r.1 (v r) (S r) (hs r) (hen r))
    (fun r ↦ lineY_total ht r.1 (v r) (hen r)) ?_
    (fun i ↦ inputEn (f i)) (fun _ ↦ inputEn_nonneg _)
    (fun i r ↦ receive u t i.1 r.1 (f i) (lineY t r.1 (v r) i.1)) ?_
  · intro r
    exact le_trans (le_of_eq (by unfold missedCost; ring)) (hc r)
  · exact fun i r _ ↦ receive_bound hu hq t _ _ (f i) _ (I i) (hf i)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.meet_inj
#print axioms ExplicitRIP.Geometry.lineY_peak
#print axioms ExplicitRIP.Geometry.lineY_total
#print axioms ExplicitRIP.Geometry.missed_bound
