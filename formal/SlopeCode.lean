import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial evaluations recover an input from any a coordinates -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


variable {X I Y : Type} {a : ℕ}

/-- An evaluation alphabet I, words indexed by X, output symbols in Y.
The row maps are selected once, independently of the lists and input law. -/
def Recovers (E : I → X → Y) (a : ℕ) : Prop :=
  ∀ u : Fin a ↪ I, ∀ x y, (∀ t, E (u t) x = E (u t) y) → x = y

section PolynomialCode
open Polynomial

/-- An injective coefficient encoder followed by a field evaluation. -/
def polyCode {F : Type} [Field F] (pad : X ↪ (Fin a → F)) (node : I ↪ F) (i : I) (x : X) :
    F := (((degreeLTEquiv F a).symm (pad x) : degreeLT F a) : F[X]).eval (node i)

theorem poly_recovers {F : Type} [Field F] (pad : X ↪ (Fin a → F)) (node : I ↪ F) :
    Recovers (polyCode pad node) a := by
  classical
  intro u x y h
  let f := (degreeLTEquiv F a).symm (pad x)
  let g := (degreeLTEquiv F a).symm (pad y)
  let p : F[X] := (f : F[X]) - (g : F[X])
  suffices hp : p = 0 from
    pad.injective ((degreeLTEquiv F a).symm.injective (Subtype.ext (sub_eq_zero.mp hp)))
  by_contra hp
  have hdeg : p.natDegree < a :=
    (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp (f-g).property)
  let Z := univ.image (fun t : Fin a ↦ node (u t))
  have hZ : Z.card = a := by
    unfold Z
    rw [card_image_of_injective _ (show Function.Injective (fun t ↦ node (u t)) from
      node.injective.comp u.injective),
      card_univ, Fintype.card_fin]
  have hz : Z.val ⊆ p.roots := by
    intro z hzz
    obtain ⟨t, _, rfl⟩ := mem_image.mp (show z ∈ Z from hzz)
    rw [mem_roots hp, IsRoot.def]
    unfold p
    rw [eval_sub, sub_eq_zero]
    exact h t
  exact hdeg.not_ge (hZ.symm.trans_le (card_le_degree_of_subset_roots hz))

/-- The sizes alone suffice to construct the evaluations for a field. -/
theorem exists_code (F : Type) [Field F] [Fintype F] [Fintype X] [Fintype I] [Fintype Y]
    (hF : Fintype.card F = Fintype.card Y) (hx : Fintype.card X ≤ (Fintype.card Y)^a)
    (hi : Fintype.card I ≤ Fintype.card Y) : ∃ E : I → X → Y, Recovers E a := by
  obtain ⟨pad⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Fin a → F) from by
      rw [Fintype.card_fun, Fintype.card_fin, hF]; exact hx)
  obtain ⟨node⟩ := Function.Embedding.nonempty_of_card_le (hi.trans_eq hF.symm)
  let e := Fintype.equivOfCardEq hF
  exact ⟨fun i x ↦ e (polyCode pad node i x), fun u x y h ↦
    poly_recovers pad node u x y (fun j ↦ e.injective (h j))⟩

/-- Evaluation maps into an arbitrary alphabet of 2^l letters. -/
theorem exists_binary_code [Fintype X] [Fintype I] [Fintype Y] {l : ℕ} (hl : 0 < l)
    (hY : Fintype.card Y = 2^l) (hx : Fintype.card X ≤ (Fintype.card Y)^a)
    (hi : Fintype.card I ≤ Fintype.card Y) : ∃ E : I → X → Y, Recovers E a := by
  let F := GaloisField 2 l
  let : Fintype F := Fintype.ofFinite F
  refine exists_code F ?_ hx hi
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hY, GaloisField.finrank 2 hl.ne']

end PolynomialCode

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq Y]

def hits (E : I → X → Y) (D : I → Finset Y) (x : X) : Finset I :=
  univ.filter fun i ↦ E i x ∈ D i

/-- Count the inputs with at least a hits by encoding an ordered list of
a pairs of a seed and a symbol. No independence of the a hits is required. -/
theorem many_hits (E : I → X → Y) (hE : Recovers E a) (D : I → Finset Y) {B : ℝ}
    (hD : ∀ i, ((D i).card : ℝ) ≤ B) :
    (((univ.filter fun x ↦ a ≤ (hits E D x).card).card : ℕ) : ℝ) ≤
      ((Fintype.card I : ℝ)*B)^a := by
  let A := univ.filter fun x ↦ a ≤ (hits E D x).card
  let T := univ.biUnion fun i : I ↦ ({i} : Finset I) ×ˢ D i
  have hs : (T.card : ℝ) ≤ (Fintype.card I : ℝ)*B := by
    have hT : T.card ≤ ∑ i, (D i).card := by
      refine card_biUnion_le.trans ?_
      simp
    refine (Nat.cast_le.mpr hT).trans ?_
    rw [Nat.cast_sum]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ ↦ hD i))
  have he (x : A) : Nonempty (Fin a ↪ ↥(hits E D x)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (mem_filter.mp x.2).2
  let u (x : A) := Classical.choice (he x)
  let ix (x : A) : Fin a ↪ I :=
    ⟨fun j ↦ (u x j).1, fun _ _ h ↦ (u x).injective (Subtype.ext h)⟩
  have hm (x : A) (j : Fin a) : (ix x j, E (ix x j) x) ∈ T := by
    have hx : E (ix x j) x ∈ D (ix x j) := (mem_filter.mp (u x j).2).2
    exact mem_biUnion.mpr ⟨_, mem_univ _, mem_product.mpr ⟨mem_singleton_self _, hx⟩⟩
  let code (x : A) (j : Fin a) : T := ⟨_, hm x j⟩
  have hinj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply hE (ix x)
    intro j
    have hxy := congrArg Subtype.val (congrFun h j)
    have heq : ix x j = ix y j := congrArg Prod.fst hxy
    exact (congrArg Prod.snd hxy).trans
      (congrArg (fun i ↦ E i y) heq.symm)
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hc
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hs _

/-- An unnormalized form of the list-recovery estimate. -/
theorem eval_list_mass (E : I → X → Y) (hE : Recovers E a)
    (D : I → Finset Y) {B : ℝ} (hD : ∀ i, ((D i).card : ℝ) ≤ B)
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) {c : ℝ} (hc : 0 ≤ c) (hmax : ∀ x, μ x ≤ c) :
    ∑ i, ∑ x with E i x ∈ D i, μ x ≤
      ((a - 1 : ℕ) : ℝ) * ∑ x, μ x +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * B)^a * c := by
  let A := univ.filter fun x ↦ a ≤ (hits E D x).card
  have hsum (x : X) :
      ∑ i, (if E i x ∈ D i then μ x else 0) ≤
      ((a-1 : ℕ) : ℝ) * μ x + if a ≤ (hits E D x).card then Fintype.card I * c else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((hits E D x).card : ℝ) * μ x ≤ _
    split_ifs with hx
    · exact (mul_le_mul (Nat.cast_le.mpr (card_le_univ _)) (hmax x) (hμ x)
        (by positivity)).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (hμ x)))
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hμ x)
  simp only [sum_filter]
  rw [sum_comm]
  refine (sum_le_sum fun x _ ↦ hsum x).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  apply add_le_add le_rfl
  rw [mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (many_hits E hE D hD) (Nat.cast_nonneg _)) hc

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.poly_recovers
#print axioms ExplicitRIP.Slope.exists_binary_code
#print axioms ExplicitRIP.Slope.many_hits
#print axioms ExplicitRIP.Slope.eval_list_mass
