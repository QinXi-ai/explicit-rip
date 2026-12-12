import CubicBase
import SeedEvaluation

/-!
# From the cubic estimate to affine output bias

Write T = 2^m, q = T^3200 and ν = dim E over the binary field. We test
a fixed subspace of dimension 3161m inside each source, average over all
its translates in the source, and use the same bound for every nonzero
output functional. The numerical estimate here holds for m ≥ 21.
-/

open Finset Module Real
open scoped Pointwise

namespace ExplicitRIP.Cubic
open ExplicitRIP.Walsh
noncomputable section

local notation "k" => ZMod 2

/-- The affine estimate on the original three-coordinate input. -/
def CubicBias (E : Type) [Field E] [Fintype E] [Module k E] : Prop :=
  ∀ (W : Submodule k (Fin 3 → E)) (x₀ : Fin 3 → E) (ℓ : E →ₗ[k] k), ℓ ≠ 0 →
    147 * finrank k E ≤ 100 * finrank k W →
    2 * finrank k W ≤ 3 * finrank k E →
    |∑ x ∈ pts W, (-1 : ℝ) ^ (ℓ (cubic (x₀+x))).val| ≤
      (4 * √((finrank k W : ℝ)+1) *
        (2 : ℝ) ^ ((4 * (finrank k E : ℝ) - 3 * (finrank k W : ℝ)) / 8)) *
        (pts W).card

section Arithmetic

private lemma prefactor_sq {m : ℕ} (hm : 21 ≤ m) :
    16 * (3161 * m + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private lemma prefactor {m : ℕ} (hm : 21 ≤ m) :
    4 * √((↑(3161 * m) : ℝ) + 1) ≤ (2 : ℝ) ^ ((m : ℝ)/2) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity), ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show (m : ℝ) / 2 * ↑(2 : ℕ) = m by push_cast; ring, rpow_natCast]
  rw [show (4 : ℝ)^2 = 16 by norm_num]
  exact_mod_cast prefactor_sq hm

/-- The factor 2^(m/2) is absorbed by the gap 17m/24 minus the effect
of rounding the field degree up by less than two. -/
theorem cubic_scale {m ν : ℕ} (hm : 21 ≤ m) (hν : 3*ν < 6400*m+6) :
    4 * √((↑(3161 * m) : ℝ) + 1) *
      (2 : ℝ) ^ ((4 * (ν : ℝ) - 3 * (↑(3161 * m) : ℝ))/8) ≤
      (((2 : ℝ)^m)^118)⁻¹ := by
  refine (mul_le_mul_of_nonneg_right (prefactor hm) (by positivity)).trans ?_
  rw [← rpow_add (by norm_num : (0 : ℝ) < 2), ← pow_mul,
    ← rpow_natCast, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have hm' : (21 : ℝ) ≤ m := by exact_mod_cast hm
  have hν' : 3 * (ν : ℝ) < 6400 * m + 6 := by exact_mod_cast hν
  push_cast
  linarith only [hm', hν']

end Arithmetic

section Slicing
variable {G : Type} [AddCommGroup G] [Module k G] [Fintype G]

theorem binary_card (G : Type) [AddCommGroup G] [Module k G] [Fintype G] :
    (Fintype.card G : ℝ) = (2 : ℝ) ^ finrank k G := by
  rw [Module.card_eq_pow_finrank (K := k), ZMod.card]
  push_cast
  rfl

theorem binary_pts_card (H : Submodule k G) : ((pts H).card : ℝ) = (2 : ℝ) ^ finrank k H := by
  classical
  rw [pts, Set.Finite.card_toFinset]
  exact binary_card H

omit [Fintype G] in
private lemma subspace_of_dim (H : Submodule k G) {r : ℕ} (h : r ≤ finrank k H) :
    ∃ V : Submodule k G, V ≤ H ∧ finrank k V = r := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  let P := Submodule.span k (Set.range f)
  refine ⟨P.map H.subtype, H.map_subtype_le P, ?_⟩
  rw [Submodule.finrank_map_subtype_eq]
  exact (finrank_span_eq_card hf).trans (Fintype.card_fin r)

/-- A bound on every translate of a subspace transfers to every translate
of a larger subspace by averaging the smaller translates. -/
theorem affine_average {H V : Submodule k G} (hV : V ≤ H) (v : G)
    (f : G → ℝ) {β : ℝ}
    (hb : ∀ z : G, |∑ w ∈ pts V, f (z+w)| ≤ β * (pts V).card) :
    |∑ y ∈ pts H, f (v+y)| ≤ β * (pts H).card := by
  have havg : (∑ y ∈ pts H, ∑ w ∈ pts V, f (v+y+w)) =
      (pts V).card * ∑ y ∈ pts H, f (v+y) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun w hw ↦ ?_
    refine sum_bijective (Equiv.addRight w) (Equiv.addRight w).bijective ?_ ?_
    · intro y
      simp only [mem_pts, Equiv.coe_addRight]
      exact (H.add_mem_iff_left (hV (mem_pts.mp hw))).symm
    · exact fun y _ ↦ congrArg f (add_assoc v y w)
  apply le_of_mul_le_mul_left _ (pts_pos V)
  calc
    _ = |∑ y ∈ pts H, ∑ w ∈ pts V, f (v+y+w)| := by
      rw [havg, abs_mul, abs_of_pos (pts_pos V)]
    _ ≤ ∑ _y ∈ pts H, β * (pts V).card :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ hb (v+y))
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Slicing

section Padding
variable {G E F : Type} [AddCommGroup G] [Module k G] [Fintype G]
variable [Field E] [Module k E] [Fintype E] [Field F] [Module k F] [Fintype F]

private def padBits {r s : ℕ} (_h : r ≤ s) : (Fin r → k) →ₗ[k] (Fin s → k) where
  toFun x i := if h : i.val < r then x ⟨i.val, h⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i.val < r <;> simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i.val < r <;> simp [hi]

private lemma padBits_injective {r s : ℕ} (h : r ≤ s) : Function.Injective (padBits h) := by
  intro x y hxy
  funext i
  simpa [padBits, i.isLt] using congrFun hxy (Fin.castLE h i)

omit [Fintype G] in
private lemma pad_dim (h : finrank k G ≤ 3 * finrank k E) :
    finrank k G ≤ finrank k (Fin 3 → E) := by
  rw [Module.finrank_pi_fintype]
  simpa using h

/-- Zero extension of the coordinates in fixed binary bases of G and E³. -/
def zeroPadding (h : finrank k G ≤ 3 * finrank k E) : G →ₗ[k] (Fin 3 → E) :=
  let e := (finBasis k G).equivFun
  let d := (finBasis k (Fin 3 → E)).equivFun
  d.symm.toLinearMap.comp ((padBits (pad_dim h)).comp e.toLinearMap)

theorem zeroPadding_injective (h : finrank k G ≤ 3 * finrank k E) :
    Function.Injective (zeroPadding h) :=
  (finBasis k (Fin 3 → E)).equivFun.symm.injective.comp
    ((padBits_injective (pad_dim h)).comp (finBasis k G).equivFun.injective)

omit [Fintype E] in
/-- The stated field-degree lower bound supplies all the input bits. -/
theorem padding_bound {T : ℝ} (hF : (Fintype.card F : ℝ) = T)
    (hG : (Fintype.card G : ℝ) = T^6400) (hν : 6400 * finrank k F ≤ 3 * finrank k E) :
    finrank k G ≤ 3 * finrank k E := by
  have h : finrank k G = 6400 * finrank k F := by
    apply (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
    change (2 : ℝ) ^ finrank k G = (2 : ℝ) ^ (6400 * finrank k F)
    rw [← binary_card G, hG, ← hF, binary_card F, ← pow_mul, mul_comm]
  exact h.trans_le hν

/-- Evaluate the cubic after a binary linear map into its three input coordinates. -/
def paddedCubic (p : G →ₗ[k] (Fin 3 → E)) (x : G) : E := cubic (p x)

private lemma test_on_subspace (hb : CubicBias E) {p : G →ₗ[k] (Fin 3 → E)}
    (hp : Function.Injective p) (V : Submodule k G) (z : G)
    {ℓ : E →ₗ[k] k} (hℓ : ℓ ≠ 0)
    (hlo : 147 * finrank k E ≤ 100 * finrank k V)
    (hhi : 2 * finrank k V ≤ 3 * finrank k E) :
    |∑ w ∈ pts V, (-1 : ℝ) ^ (ℓ (paddedCubic p (z+w))).val| ≤
      (4 * √((finrank k V : ℝ)+1) *
        (2 : ℝ) ^ ((4 * (finrank k E : ℝ) - 3 * (finrank k V : ℝ))/8)) *
        (pts V).card := by
  have hdim : finrank k (V.map p) = finrank k V :=
    (Submodule.equivMapOfInjective p hp V).finrank_eq.symm
  have hcard : ((pts (V.map p)).card : ℝ) = (pts V).card := by
    rw [binary_pts_card, binary_pts_card, hdim]
  have hsum : (∑ w ∈ pts V, (-1 : ℝ) ^ (ℓ (paddedCubic p (z+w))).val) =
      ∑ x ∈ pts (V.map p), (-1 : ℝ) ^ (ℓ (cubic (p z+x))).val := by
    refine sum_bij (fun w _ ↦ p w) ?_ (fun _ _ _ _ h ↦ hp h) ?_ ?_
    · exact fun w hw ↦ mem_pts.mpr (Submodule.mem_map.mpr ⟨w, mem_pts.mp hw, rfl⟩)
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp (mem_pts.mp hx)
      exact ⟨w, mem_pts.mpr hw, rfl⟩
    · intro w _
      rw [paddedCubic, map_add]
  rw [hsum]
  have h := hb (V.map p) (p z) ℓ hℓ (by rwa [hdim]) (by rwa [hdim])
  rwa [hdim, hcard] at h

/-- The affine output bias of the padded cubic. The argument works for
every linear embedding and needs only the indicated range of field degrees. -/
theorem CubicBias.linearBias [DecidableEq G] (hb : CubicBias E)
    {p : G →ₗ[k] (Fin 3 → E)} (hp : Function.Injective p)
    {T : ℝ} (hF : (Fintype.card F : ℝ) = T) (hlarge : (2 : ℝ)^21 ≤ T)
    (hν : 6400 * finrank k F ≤ 3 * finrank k E)
    (hν' : 3 * finrank k E < 6400 * finrank k F + 6) :
    LinearBias (paddedCubic p) (T^3200 / T^39) (T^118)⁻¹ := by
  intro H v hH ℓ hℓ
  have hT : T = (2 : ℝ) ^ finrank k F := hF.symm.trans (binary_card F)
  have hm : 21 ≤ finrank k F :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hlarge.trans_eq hT)
  have hsize : T^3200 / T^39 = (2 : ℝ)^(3161 * finrank k F) := by
    have hpos : 0 < T := by rw [hT]; positivity
    rw [div_eq_mul_inv, ← pow_sub₀ _ hpos.ne' (by decide : 39 ≤ 3200), hT,
      ← pow_mul, mul_comm]
  rw [hsize, binary_pts_card] at hH
  have hr := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hH
  obtain ⟨V, hV, hdim⟩ := subspace_of_dim H hr
  rw [← translate_sum]
  refine affine_average hV v (fun x ↦ (-1 : ℝ) ^ (ℓ (paddedCubic p x)).val)
    (β := (T^118)⁻¹) ?_
  intro z
  refine (test_on_subspace hb hp V z hℓ (by omega) (by omega)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pts_pos V).le
  rw [hdim, hT]
  exact cubic_scale hm hν'

end Padding

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.cubic_scale
#print axioms ExplicitRIP.Cubic.binary_pts_card
#print axioms ExplicitRIP.Cubic.affine_average
#print axioms ExplicitRIP.Cubic.padding_bound
#print axioms ExplicitRIP.Cubic.zeroPadding_injective
#print axioms ExplicitRIP.Cubic.CubicBias.linearBias

