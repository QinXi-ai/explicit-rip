import PencilCostWidths
import PencilCostPrepared

/-! # A reusable plan and its persistent storage bound at every admissible size -/

open ExplicitRIP.Slope ExplicitRIP.Geometry ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

section
variable {k f l m r : ℕ}

/-- Retain a single record across all subsequent matrix queries. -/
structure Stored (k f r m : ℕ) where
  pos : 0 < f
  data :
    letI : NeZero f := ⟨pos.ne'⟩
    NodePlan (.bits k) (.bits f) m r

def Stored.read (t : Stored k f r m) (z : Fin (2^f)) : Mtx (Binary.Scalar k) m :=
  letI : NeZero f := ⟨t.pos.ne'⟩
  t.data.read ((Binary.code f).symm z)

def Stored.codes (t : Stored k f r m) : ℕ :=
  letI : NeZero f := ⟨t.pos.ne'⟩
  let p := t.data
  p.arithmetic.plus.codes.toArray.size + p.arithmetic.times.codes.toArray.size +
    p.columns.codes.toArray.size + p.back.codes.toArray.size + p.polys.codes.toArray.size

theorem Stored.codes_eq (t : Stored k f r m) :
    t.codes = 2*(2^f)^2 + m + (2^f)^r + r^2 := by
  let : NeZero f := ⟨t.pos.ne'⟩
  rw [Stored.codes,NodePlan.size,Binary.card]

def store (h : 0 < k ∧ 0 < f ∧ 0 < l ∧ m = r*(m/r) ∧ k*(m/r) = f ∧ f*r = l) :
    Stored k f r m :=
  letI : NeZero k := ⟨h.1.ne'⟩
  letI : NeZero f := ⟨h.2.1.ne'⟩
  letI : NeZero l := ⟨h.2.2.1.ne'⟩
  ⟨h.2.1,binaryPlan h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩

theorem store_eq (h : 0 < k ∧ 0 < f ∧ 0 < l ∧ m = r*(m/r) ∧ k*(m/r) = f ∧ f*r = l) :
    (store h).read = choosePencil k f l r m := by
  let : NeZero k := ⟨h.1.ne'⟩
  let : NeZero f := ⟨h.2.1.ne'⟩
  let : NeZero l := ⟨h.2.2.1.ne'⟩
  rw [choosePencil,dite_eq_left h]
  exact preparedBinary_eq h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

end

variable {j E M : ℕ}

theorem valid_tower (a : Admissible j E) (hM : 0 < M) (h : M ∣ samplerM₂ 4459) :
    let f := n₀ j E / M
    let r := b j * M
    0 < 80*j ∧ 0 < f ∧ 0 < d E ∧ m j E = r*(m j E/r) ∧ 80*j*(m j E/r) = f ∧ f*r = d E := by
  have hp := Nat.mul_pos (b_pos j) hM
  have hd := (Nat.mul_dvd_mul_left (b j) h).trans a.m_dvd
  have hl := Nat.mul_pos (by decide : 0 < 320000) a.E_pos
  have hf : n₀ j E / M * (b j * M) = d E := by
    rw [← a.d_eq,mul_left_comm,Nat.div_mul_cancel (h.trans a.sampler_dvd)]
  refine ⟨Nat.mul_pos (by decide) a.pos,Nat.pos_of_mul_pos_right (hf.trans_gt hl),hl,
    (Nat.mul_div_cancel' hd).symm,?_,hf⟩
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [mul_assoc,Nat.div_mul_cancel hd,a.field_degree,hf]

theorem stored_codes (a : Admissible j E) (hM : 0 < M) (h : M ∣ samplerM₂ 4459)
    (t : Stored (80*j) (n₀ j E/M) (b j*M) (m j E)) :
    t.codes = 2*(2^(n₀ j E/M))^2 + m j E + q E + (b j*M)^2 ∧ t.codes ≤ 5*(q E)^2 := by
  obtain ⟨_,hh,_,_,_,hr,hm,hd⟩ := dimensions a hM h
  have hH : 2^(n₀ j E/M) ≤ q E := by
    rw [← hh]
    exact Nat.le_self_pow (Nat.mul_pos (b_pos j) hM).ne' _
  have hq : q E ≤ (q E)^2 := Nat.le_self_pow (by decide) _
  have hm' := hm.trans hd.le
  rw [Stored.codes_eq,hh]
  exact ⟨rfl,by linarith only [hq,hm',Nat.pow_le_pow_left hH 2,Nat.pow_le_pow_left (hr.trans hm') 2]⟩

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Stored.codes_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.store_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.valid_tower
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.stored_codes
