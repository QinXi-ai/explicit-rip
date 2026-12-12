import PencilAlgorithmTower

/-! # Integer conditions for the two binary towers -/

open ExplicitRIP.Slope ExplicitRIP.Geometry

namespace ExplicitRIP.RipSize.Algorithm.Pencils

/-- For invalid sizes the computation returns the zero array. At every
admissible size the first branch is used. -/
def choosePencil (k f l r d : ℕ) : Fin (2^f) → Mtx (Binary.Scalar k) d :=
  if h : 0 < k ∧ 0 < f ∧ 0 < l ∧ d = r*(d/r) ∧ k*(d/r) = f ∧ f*r = l then
    letI : NeZero k := ⟨h.1.ne'⟩
    letI : NeZero f := ⟨h.2.1.ne'⟩
    letI : NeZero l := ⟨h.2.2.1.ne'⟩
    binaryFamily h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  else fun _ ↦ Matrix.of fun _ _ ↦ (0 : Binary.Word k)

theorem choose_meets {k f l r d : ℕ} [NeZero k]
    (hl : 0 < l) (hd : r ∣ d) (hk : k*d = l) (hf : f*r = l)
    (hr : 2 ≤ r) (hs : 3200000*r^2 ≤ d) {T : ℝ} (hT : 0 ≤ T) (hq : T^3200 = (2:ℝ)^l) :
    Meets T (choosePencil k f l r d) := by
  have hr' : 0 < r := by omega
  have hf' : 0 < f := Nat.pos_of_mul_pos_right (hf.trans_gt hl)
  have he := Nat.mul_div_cancel' hd
  have he' : k*(d/r) = f := by
    apply Nat.eq_of_mul_eq_mul_right hr'
    rw [mul_assoc, Nat.div_mul_cancel hd, hk, hf]
  have hm : 3200000*r ≤ d/r := by
    rw [Nat.le_div_iff_mul_le hr', mul_assoc, ← sq]
    exact hs
  have h : 0 < k ∧ 0 < f ∧ 0 < l ∧ d = r*(d/r) ∧ k*(d/r) = f ∧ f*r = l :=
    ⟨NeZero.pos k,hf',hl,he.symm,he',hf⟩
  let : NeZero f := ⟨hf'.ne'⟩
  let : NeZero l := ⟨hl.ne'⟩
  rw [choosePencil,dite_eq_left h]
  exact binary_meets he.symm he' hf hr hm hT hq

variable {j E M : ℕ}

/-- The reserve in E already pays for both quadratic degree conditions. -/
theorem room (a : Admissible j E) (hM : M ≤ batch j) :
    3200000*(b j * M)^2 ≤ m j E := by
  have hb : b j * M ≤ 2^22 * (batch j)^2 := by
    rw [sq, ← mul_assoc,b,samplerB]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hM
  have ht : 3200000*(b j*M)^2*j ≤ E := by
    refine le_trans ?_ a.size
    calc
      _ ≤ 2^22 * (2^22 * (batch j)^2)^2 * 2^j :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hb _))
          Nat.lt_two_pow_self.le
      _ ≤ minimum j := by
        rw [batch,← pow_mul,← pow_add,← pow_mul,← pow_add,← pow_add,minimum]
        exact Nat.pow_le_pow_right (by decide) (by have := a.pos; omega)
  exact ((Nat.le_div_iff_mul_le a.pos).mpr ht).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4000))

theorem admissible_meets [NeZero j] (a : Admissible j E)
    (hM : 0 < M) (hm : M ∣ samplerM₂ 4459) :
    Meets (T E) (choosePencil (80*j) (n₀ j E / M) (d E) (b j * M) (m j E)) := by
  have hl : 0 < d E := Nat.mul_pos (by decide : 0 < 320000) a.E_pos
  have hd := (Nat.mul_dvd_mul_left (b j) hm).trans a.m_dvd
  have hf : n₀ j E / M * (b j*M) = d E := by
    rw [← a.d_eq, mul_left_comm, Nat.div_mul_cancel (hm.trans a.sampler_dvd)]
  have hr : 2 ≤ b j*M := (show 2 ≤ 3200000 by decide).trans
    ((Nat.le_mul_of_pos_right _ (batch_pos j)).trans (Nat.le_mul_of_pos_right _ hM))
  have hs := room a ((Nat.le_of_dvd (samplerM₂_pos _) hm).trans a.sampler)
  refine choose_meets hl hd a.field_degree hf hr hs (T_pos E).le ?_
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_pow, ← Nat.cast_pow, ← q_eq, q]

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.choosePencil
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.choose_meets
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.room
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.admissible_meets
