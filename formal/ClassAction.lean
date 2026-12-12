import ClassContact

/-! # Gram action on the frame index and pointwise modulation -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Fibers (κ ι : Type) := κ → EuclideanSpace ℂ ι

def actOn (G : κ → κ → ℂ) (x : Fibers κ ι) : Fibers κ ι :=
  fun k ↦ ∑ j, G k j • x j

def joined (x y : Fibers κ ι) := ∑ k, inner ℂ (x k) (y k)

def atMod (u : ι → EuclideanSpace ℂ ι) (x : ι → κ → ℂ) : Fibers κ ι :=
  fun k ↦ ∑ l, x l k • u l

def coords (v : Fibers κ ι) (l : ι) (k : κ) : ℂ := v k l

lemma joined_gram (G : κ → κ → ℂ) (x y : Fibers κ ι) :
    joined x (actOn G y) = ∑ l, gram G (coords x l) (coords y l) := by
  simp only [joined,actOn,gram,coords,PiLp.inner_apply,WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, RCLike.inner_apply, smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ mul_comm _ _

lemma en_coords (v : Fibers κ ι) : ∑ l, en (coords v l) = en v := by
  simp only [en,coords,EuclideanSpace.norm_sq_eq]
  rw [sum_comm]

lemma en_actOn {G : κ → κ → ℂ} (hG : GramBound G) (v : Fibers κ ι) :
    en (actOn G v) ≤ 16 * en v := by
  rw [← en_coords, ← en_coords v, mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  simpa only [actOn, coords, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, en]
    using hG (coords v l)

lemma modulated_inner (G : κ → κ → ℂ) (u v : ι → EuclideanSpace ℂ ι)
    (x y : ι → κ → ℂ) :
    joined (atMod u x) (actOn G (atMod v y)) =
      ∑ i, ∑ j, inner ℂ (u i) (v j) * gram G (x i) (y j) := by
  simp only [joined,actOn,atMod,gram,sum_inner,inner_smul_left]
  simp only [inner_sum,inner_smul_right,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring

lemma modulated_energy (u : ι → EuclideanSpace ℂ ι) (ho : Orthonormal ℂ u)
    (x : ι → κ → ℂ) : en (atMod u x) = ∑ i, en (x i) := by
  rw [en]
  conv_rhs => simp only [en]; rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  apply Complex.ofReal_injective
  simpa only [atMod, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul'] using
    ho.inner_sum (fun i ↦ x i k) (fun i ↦ x i k) univ

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}

def pointMod (u : Free K m → ι → EuclideanSpace ℂ ι) (f : Signal K m ι κ)
    (x : Point K m) : Fibers κ ι :=
  atMod (u x.2) (fun l ↦ f (x,l))

omit [Algebra (ZMod 2) K] [DecidableEq K] [Field K] in
lemma pointMod_energy {u : Free K m → ι → EuclideanSpace ℂ ι}
    (ho : ∀ x, Orthonormal ℂ (u x)) (f : Signal K m ι κ) :
    ∑ x, en (pointMod u f x) = signalEn f := by
  conv_rhs => rw [signalEn,atomEn,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  exact modulated_energy _ (ho x.2) (fun l ↦ f (x,l))

omit [Algebra (ZMod 2) K] [DecidableEq K] [Fintype K] [Fintype κ] in
lemma synth_at (t : K) (u : Free K m → ι → EuclideanSpace ℂ ι) (f : Signal K m ι κ)
    (i : Lines K m) (k : κ) (z : V K m) :
    synth u i.1 (lineCoeff t f i) k z = pointMod u f (linePoint t i.1 i.2 z) k := rfl

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.joined_gram
#print axioms ExplicitRIP.Geometry.en_actOn
#print axioms ExplicitRIP.Geometry.modulated_inner
#print axioms ExplicitRIP.Geometry.pointMod_energy
