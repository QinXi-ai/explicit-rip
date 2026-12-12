import ClassMeeting

/-! # A missed test with a fixed input on all opposite lines -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {D : Contact K m ι κ Y} {T : ℝ} {I J : Finset (Atom K m ι)}
variable {N : Lines K m → Lines K m → Prop} {f g : Signal K m ι κ}

variable {L δ : ℝ} {A : Lines K m → Finset (Lines K m)}

def missCost (T L δ : ℝ) := 4 * Real.sqrt (δ + L * (1/T))

def held (t : K) (S : Lines K m → Finset (V K m)) (g : Signal K m ι κ) :=
  ∀ r w, w ∉ S r → ∀ l, g (linePoint t r.1 r.2 w,l) = 0

structure Safe (t : K) (T L δ : ℝ) (I : Finset (Atom K m ι))
    (A : Lines K m → Finset (Lines K m)) (g : Signal K m ι κ) : Prop where
  size : ∀ i, ((A i).card : ℝ) ≤ L
  load : ∃ S, held t S g ∧
    ∀ r, missedCost T L A (lineSupport t I) r * (S r).card ≤ δ

omit [Algebra (ZMod 2) K] [CharP K 2] [DecidableEq ι] [Fintype κ] in
lemma missedCost_mono (hT : 0 < T) (hL : 0 ≤ L) {A' : Lines K m → Finset (Lines K m)}
    (h : ∀ i, A' i ⊆ A i) (t : K) (I : Finset (Atom K m ι)) (r : Lines K m) :
    missedCost T L A' (lineSupport t I) r ≤ missedCost T L A (lineSupport t I) r := by
  have hc (i) : 0 ≤ countLine (lineSupport t I i) := by unfold countLine; positivity
  unfold missedCost
  have hr : 0 ≤ lineRate T := by unfold lineRate; positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mass_mono hc h r)
    (mul_nonneg hL hr)) (by positivity)

omit [Algebra (ZMod 2) K] [CharP K 2] [DecidableEq ι] [Fintype κ] in
lemma Safe.mono {t : K} (h : Safe t T L δ I A g) (hT : 0 < T) (hL : 0 ≤ L)
    {A' : Lines K m → Finset (Lines K m)} (hA : ∀ i, A' i ⊆ A i) :
    Safe t T L δ I A' g := by
  obtain ⟨S,hs,hc⟩ := h.load
  refine ⟨fun i ↦ (Nat.cast_le.mpr (card_le_card (hA i))).trans (h.size i), S,hs,?_⟩
  exact fun r ↦ (mul_le_mul_of_nonneg_right (missedCost_mono hT hL hA t I r)
    (by positivity)).trans (hc r)

omit [CharP K 2] [DecidableEq K] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    [Fintype K] [Algebra (ZMod 2) K] in
lemma held.transferred {S : Lines K m → Finset (V K m)}
    (h : held D.t S g) (r : Lines K m) (k : κ) (w : V K m) (hw : w ∉ S r) :
    D.transferred g r k w = 0 := by
  simp [Contact.transferred,actOn,pointMod,atMod,h r w hw]

omit [Fintype Y] [DecidableEq Y] in
theorem form_missed (h : Sound D T) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf : active I f) (hs : Safe D.t T L δ I (D.edges N) g) :
    ‖D.form N f g‖ ≤ missCost T L δ * Real.sqrt (signalEn f) * Real.sqrt (signalEn g) := by
  have ht := h.hT
  obtain ⟨S,hS,hload⟩ := hs.load
  have hm : ∀ i, ∀ r ∈ D.edges N i, D.linked i r := fun _ _ hr ↦ (mem_edges.mp hr).1
  have hx := missed_bound h.hT hL h.hu h.hq h.ht hm hs.size (lineSupport D.t I)
    (lineCoeff D.t f) (hf.line D.t) (D.transferred g) S (held.transferred hS)
    (fun r ↦ inputEn (lineCoeff D.t g r)) (fun _ ↦ inputEn_nonneg _) (transferred_energy h g)
    hload
  rw [form_edges h]
  apply le_of_sq_le_sq _ (by unfold missCost; positivity)
  refine hx.trans_eq ?_
  rw [signalEn_lines,signalEn_lines,missCost,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (signalEn_nonneg _), Real.sq_sqrt (signalEn_nonneg _),
    Real.sq_sqrt (by positivity)]
  ring

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.missedCost_mono
#print axioms ExplicitRIP.Geometry.Safe.mono
#print axioms ExplicitRIP.Geometry.form_missed
