import PencilCostTrace
import PencilAlgorithmSizes

/-! # A polynomial bound on the full set of search tests

This counts scalar predicate cases, not bit operations. The schedule fixes
the four fields, stores one coordinate table for each selected generator,
and computes the trace duals and polynomial coefficients once for all nodes.
-/

open ExplicitRIP.Slope

namespace ExplicitRIP.RipSize.Algorithm.Cost

/-- One generator search and a complete table of inverse coordinates. -/
def basisTests (w : ℕ) := 2*w^3 + w^2

/-- Source size u and target size v. Every target element is a candidate. -/
def imageTests (u v : ℕ) := v*(2 + 2*u^2)

/-- Ground, node, intermediate and top fields have sizes K, H, q, q².
The dimensions m and r are over the ground and node fields respectively.
There are three source generators and three relative power bases. -/
def searchBudget (K H q m r : ℕ) :=
  6*(K^4 + H^4 + q^4 + (q^2)^4) +
  (basisTests K + basisTests H + basisTests q) +
  (basisTests H + basisTests q + basisTests (q^2)) +
  (imageTests K H + imageTests H q + imageTests q (q^2)) +
  (r^2*q + m*q^2 + r^2*q^2)

private lemma basisTests_le {w B : ℕ} (hp : 1 ≤ B) (h : w ≤ B) :
    basisTests w ≤ 3*B^4 := by
  have h₂ := (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4))
  have h₃ := (Nat.pow_le_pow_left h 3).trans (Nat.pow_le_pow_right hp (by decide : 3 ≤ 4))
  unfold basisTests
  linarith only [h₂,h₃]

private lemma imageTests_le {u v B : ℕ} (hp : 1 ≤ B) (hu : u ≤ B) (hv : v ≤ B) :
    imageTests u v ≤ 4*B^4 := by
  have h₁ : 1 ≤ B^2 := Nat.one_le_pow _ _ hp
  have h₂ := Nat.pow_le_pow_left hu 2
  have h₃ := Nat.pow_le_pow_right hp (by decide : 3 ≤ 4)
  calc
    _ ≤ B*(4*B^2) := Nat.mul_le_mul hv (by linarith only [h₁,h₂])
    _ = 4*B^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₃

theorem searchBudget_le {K H q m r : ℕ} (hq : 1 ≤ q) (hK : K ≤ q) (hH : H ≤ q)
    (hm : m ≤ q) (hr : r ≤ q) : searchBudget K H q m r ≤ 57*q^8 := by
  let B := q^2
  have hp : 1 ≤ B := Nat.one_le_pow _ _ hq
  have h : q ≤ B := by simpa [B] using Nat.pow_le_pow_right hq (by decide : 1 ≤ 2)
  have hK' := hK.trans h
  have hH' := hH.trans h
  have hq₃ := Nat.pow_le_pow_right hq (by decide : 3 ≤ 8)
  have hq₄ := Nat.pow_le_pow_right hq (by decide : 4 ≤ 8)
  have he : B^4 = q^8 := (pow_mul q 2 4).symm
  have ht : r^2*q + m*q^2 + r^2*q^2 ≤ 3*B^4 := by
    calc
      _ ≤ q^2*q + q*q^2 + q^2*q^2 := by gcongr
      _ = q^3 + q^3 + q^4 := by ring
      _ ≤ _ := by rw [he]; linarith only [hq₃,hq₄]
  rw [← he,searchBudget]
  change 6*(K^4 + H^4 + q^4 + B^4) +
    (basisTests K + basisTests H + basisTests q) +
    (basisTests H + basisTests q + basisTests B) +
    (imageTests K H + imageTests H q + imageTests q B) +
    (r^2*q + m*q^2 + r^2*q^2) ≤ _
  linarith only [Nat.pow_le_pow_left hK' 4,Nat.pow_le_pow_left hH' 4,Nat.pow_le_pow_left h 4,
    basisTests_le hp hK',basisTests_le hp hH',basisTests_le hp h,basisTests_le hp le_rfl,
    imageTests_le hp hK' hH',imageTests_le hp hH' h,imageTests_le hp h le_rfl,ht]

variable {j E M : ℕ}

/-- The sizes of every binary degree and of both coordinate systems are
controlled by the same q, with no matrix enumeration. -/
theorem dimensions (a : Admissible j E) (hM : 0 < M) (h : M ∣ samplerM₂ 4459) :
    let H := 2^(n₀ j E / M)
    let r := b j * M
    (Q j)^m j E = q E ∧ H^r = q E ∧ (Q j)^(m j E / r) = H ∧
      2 ≤ Q j ∧ 2 ≤ H ∧ r ≤ m j E ∧ m j E ≤ d E ∧ d E < q E := by
  let H := 2^(n₀ j E / M)
  let r := b j * M
  have hr : 0 < r := Nat.mul_pos (b_pos j) hM
  have hd : r ∣ m j E := (Nat.mul_dvd_mul_left _ h).trans a.m_dvd
  have hj := a.pos
  have he : 0 < d E := Nat.mul_pos (by decide : 0 < 320000) a.E_pos
  have hm : 0 < m j E := Nat.pos_of_mul_pos_left (a.field_degree.trans_gt he)
  have hK : 2 ≤ Q j := by
    rw [Q_bits]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 80*j by omega)
  have hf : n₀ j E / M * r = d E := by
    unfold r
    rw [← a.d_eq,mul_left_comm,Nat.div_mul_cancel (h.trans a.sampler_dvd)]
  have hn : 0 < n₀ j E / M := Nat.pos_of_mul_pos_right (hf.trans_gt he)
  have hH : 2 ≤ H := by simpa [H] using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hq : H^r = q E := by unfold H; rw [← pow_mul,hf,q]
  have hu : (Q j)^(m j E / r) = H := by
    apply (Nat.pow_left_inj hr.ne').mp
    rw [← pow_mul, Nat.div_mul_cancel hd, a.field_card, hq]
  refine ⟨a.field_card,hq,hu,hK,hH,Nat.le_of_dvd hm hd,?_,Nat.lt_two_pow_self⟩
  rw [← a.field_degree]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem admissible_budget (a : Admissible j E) (hM : 0 < M) (h : M ∣ samplerM₂ 4459) :
    searchBudget (Q j) (2^(n₀ j E / M)) (q E) (m j E) (b j * M) ≤ 57*(q E)^8 := by
  obtain ⟨hk,hh,_,_,_,hr,hm,hd⟩ := dimensions a hM h
  have hp := Nat.mul_pos (b_pos j) hM
  refine searchBudget_le (Nat.one_le_pow _ _ (by decide : 0 < 2)) ?_ ?_
    (hm.trans hd.le) (hr.trans (hm.trans hd.le))
  · rw [← hk]
    exact Nat.le_self_pow (hp.trans_le hr).ne' _
  · rw [← hh]
    exact Nat.le_self_pow hp.ne' _

theorem both_pencils (a : Admissible j E) :
    searchBudget (Q j) (H₁ j E) (q E) (m j E) (b j * samplerM₁ 4459) +
    searchBudget (Q j) (H₂ j E) (q E) (m j E) (b j * samplerM₂ 4459) ≤ 114*(q E)^8 := by
  refine (Nat.add_le_add (admissible_budget a (samplerM₁_pos 4459) (dvd_mul_right _ 3200000))
    (admissible_budget a (samplerM₂_pos 4459) dvd_rfl)).trans_eq ?_
  rw [← add_mul]

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.searchBudget_le
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.dimensions
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.admissible_budget
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.both_pencils
