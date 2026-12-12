import CrossGeometry
import AssemblyPair

/-! # Return across a missed meeting on an actual modulation line -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Coefficients on a line, allowing independent modulation indices at
each point and an arbitrary additional identity factor. -/
abbrev LineInput (K : Type) (m : ℕ) (ι κ : Type) := κ → V K m → ι → ℂ

def synth (u : Free K m → ι → EuclideanSpace ℂ ι) (X : V K m)
    (f : LineInput K m ι κ) (k : κ) (z : V K m) : EuclideanSpace ℂ ι :=
  ∑ i, f k z i • u (X,z) i

def inputEn (f : LineInput K m ι κ) : ℝ := ∑ k, ∑ z, ∑ i, ‖f k z i‖^2

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [DecidableEq ι] in
lemma inputEn_nonneg (f : LineInput K m ι κ) : 0 ≤ inputEn f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

def countLine (I : V K m → Finset ι) : ℝ := ∑ z, ((I z).card:ℝ)

def lineRate (T : ℝ) : ℝ := T^((1:ℝ)/100) / (T^3200*T)

def normPhase (t : K) (X y z : V K m) :=
  normFactor K m * χ (t⁻¹ * (z ⬝ᵥ (y+X)))

omit [DecidableEq K] in
lemma normPhase_sq (t : K) (X y z : V K m) :
    ‖normPhase t X y z‖^2 = (Fintype.card (V K m):ℝ)⁻¹ := by
  rw [normPhase, norm_mul, norm_χ, mul_one, ← norm_pow, normFactor_sq, norm_inv,
    Complex.norm_natCast]

/-- Scalar cross form of a left line transformed at the single right
frequency y, and a right output vector at X. -/
def receive (u : Free K m → ι → EuclideanSpace ℂ ι) (t : K) (X y : V K m)
    (f : LineInput K m ι κ) (v : κ → EuclideanSpace ℂ ι) : ℂ :=
  ∑ k, inner ℂ (lineFourier t X (synth u X f k) y) (v k)

omit [DecidableEq K] [DecidableEq ι] in
lemma receive_expansion (u : Free K m → ι → EuclideanSpace ℂ ι) (t : K) (X y : V K m)
    (f : LineInput K m ι κ) (v : κ → EuclideanSpace ℂ ι) (I : V K m → Finset ι)
    (hf : ∀ k z i, i ∉ I z → f k z i = 0) :
    receive u t X y f v =
    ∑ k, ∑ z, ∑ i ∈ I z, conj (f k z i) *
      (normPhase t X y z * inner ℂ (u (X,z) i) (v k)) := by
  simp only [receive, lineFourier, synth, inner_smul_left, conj_normFactor, conj_χ,
    sum_inner, mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun z _ ↦ ?_
  rw [← sum_subset (subset_univ (I z)) (fun i _ hi ↦
    show normFactor K m * (χ (t⁻¹ * (z ⬝ᵥ (y+X))) *
      (conj (f k z i) * inner ℂ (u (X,z) i) (v k))) = 0 by simp [hf k z i hi])]
  exact sum_congr rfl fun i _ ↦ by unfold normPhase; ring

omit [DecidableEq K] [DecidableEq ι] in
lemma receive_cs (u : Free K m → ι → EuclideanSpace ℂ ι) (t : K) (X y : V K m)
    (f : LineInput K m ι κ) (v : κ → EuclideanSpace ℂ ι) (I : V K m → Finset ι)
    (hf : ∀ k z i, i ∉ I z → f k z i = 0) :
    ‖receive u t X y f v‖^2 ≤ inputEn f *
      ((∑ k, ∑ z, ∑ i ∈ I z, ‖inner ℂ (u (X,z) i) (v k)‖^2) /
        (Fintype.card (V K m):ℝ)) := by
  rw [receive_expansion u t X y f v I hf]
  unfold inputEn
  simp only [sum_div]
  refine pair_sq (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) ?_
  intro k _
  refine pair_sq (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) ?_
  intro z _
  rw [← sum_subset (subset_univ (I z)) (fun i _ hi ↦
    show ‖f k z i‖^2 = 0 by simp [hf k z i hi])]
  refine pair_sq (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity) ?_
  intro i _
  simp only [norm_mul, mul_pow, normPhase_sq, div_eq_mul_inv]
  rw [Complex.norm_conj]
  exact le_of_eq (by ring)

theorem receive_bound {T : ℝ} {u : Free K m → ι → EuclideanSpace ℂ ι}
    (hu : Walsh.LocalBounds T u) (hq : (Fintype.card (V K m) : ℝ) = T^3200)
    (t : K) (X y : V K m) (f : LineInput K m ι κ) (v : κ → EuclideanSpace ℂ ι)
    (I : V K m → Finset ι) (hf : ∀ k z i, i ∉ I z → f k z i = 0) :
    ‖receive u t X y f v‖^2 ≤ inputEn f *
      ((lineRate T * countLine I + 1/T) * ∑ k, ‖v k‖^2) := by
  refine (receive_cs u t X y f v I hf).trans (mul_le_mul_of_nonneg_left ?_ (inputEn_nonneg _))
  rw [hq]
  refine (fixedLine hu hq X I κ v).trans_eq ?_
  unfold lineRate countLine
  ring

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.receive_expansion
#print axioms ExplicitRIP.Geometry.receive_cs
#print axioms ExplicitRIP.Geometry.receive_bound
