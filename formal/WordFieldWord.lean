import WordFieldDefs
import WordFieldSearch
import BoundedFin
import ReferenceField

/-! # Word arithmetic as bounded programs

We read and write each bit through the same binary enumeration as the
field constructor. The only state retained between successive shifts or
additions is the code of one word.
-/

open Function ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.PW

variable {I : Type} {x s n : I → ℕ} {a b d : ∀ i, Binary.Word (s i)}

private def digits {m : ℕ} (w : Binary.Word m) : Fin m → Fin 2 :=
  fun j ↦ (ZMod.finEquiv 2).symm (w j)

theorem digit (ha : PW x a) {t : ∀ i, Fin (s i)}
    (ht : PT x (fun i ↦ (t i).val)) (hs : Degree x s) :
    PT x (fun i ↦ (a i (t i)).val) :=
  PT.digit (v := fun i ↦ digits (a i)) (t := t) ha.pt (PT.const x 2) hs.size ht

theorem vector (a : ∀ i, Binary.Word (s i)) (hs : Degree x s)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, Fin (s (r j))) → PT y (fun j ↦ (t j).val) →
      PT y (fun j ↦ (a (r j) (t j)).val)) : PW x a :=
  PT.vector (fun i ↦ digits (a i)) hs.bits (PT.const x 2) hs.size h

theorem zero (hs : Degree x s) : PW x (fun i ↦ (0 : Binary.Word (s i))) := by
  refine vector _ hs ?_
  intro J y _ _ _ _
  exact PT.const y 0

private lemma bitAdd {u v : I → ZMod 2} (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) : PT x (fun i ↦ (u i + v i).val) :=
  ((hu.add hv).mod (PT.const x 2)).congr fun i ↦ (ZMod.val_add (u i) (v i)).symm

private lemma bitMul {u v : I → ZMod 2} (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) : PT x (fun i ↦ (u i * v i).val) :=
  ((hu.mul hv).mod (PT.const x 2)).congr fun i ↦ (ZMod.val_mul (u i) (v i)).symm

theorem add (ha : PW x a) (hb : PW x b) (hs : Degree x s) :
    PW x (fun i ↦ a i + b i) := by
  refine vector _ hs ?_
  intro J y r hr t ht
  exact bitAdd ((ha.pull r hr).digit ht (hs.pull r hr)) ((hb.pull r hr).digit ht (hs.pull r hr))

theorem smul {u : I → ZMod 2} (ha : PW x a)
    (hu : PT x (fun i ↦ (u i).val)) (hs : Degree x s) :
    PW x (fun i ↦ u i • a i) := by
  refine vector _ hs ?_
  intro J y r hr t ht
  exact bitMul (hu.pull r hr) ((ha.pull r hr).digit ht (hs.pull r hr))

theorem sumFin (v : ∀ i, Fin (n i) → Binary.Word (s i)) (hs : Degree x s) (hn : PT x n)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (t j).val) →
      PW y (fun j ↦ v (r j) (t j))) : PW x (fun i ↦ ∑ t, v i t) := by
  have hp : PW x (fun i ↦ prefixSum (v i) (n i)) := by
    refine loop (fun i ↦ prefixSum (v i)) hs hn ?_ ?_
    · exact (zero hs).congr fun i ↦ (prefixSum_zero _).symm
    · intro J y r hr t ht hlt hp
      have hv := h r hr (fun j ↦ ⟨t j, hlt j⟩) ht
      exact (hp.add hv (hs.pull r hr)).congr fun j ↦ (prefixSum_succ _ _ (hlt j)).symm
  exact hp.congr fun i ↦ prefixSum_end _

variable [∀ i, NeZero (s i)]

theorem unit (hs : Degree x s) : PW x (fun i ↦ Binary.unit (NeZero.pos (s i))) := by
  refine vector _ hs ?_
  intro J y r _ t ht
  refine (ht.eq (PT.const y 0)).test.congr fun j ↦ ?_
  by_cases h : (t j).val = 0 <;> simp [Binary.unit, Pi.single_apply, Fin.ext_iff, h, ZMod.val_one]

private def prev {m : ℕ} (t : Fin m) : Fin m :=
  ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

private def high (m : ℕ) [NeZero m] : Fin m :=
  ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩

private lemma shift_bit {m : ℕ} [NeZero m] (d a : Binary.Word m) (t : Fin m) :
    Binary.shift d a t = (if 0 < t.val then a (prev t) else 0) + a (high m) * d t := by
  rw [← Binary.Reference.advance_eq (NeZero.pos m)]
  unfold Binary.Reference.advance
  split <;> rfl

theorem shift (hd : PW x d) (ha : PW x a) (hs : Degree x s) :
    PW x (fun i ↦ Binary.shift (d i) (a i)) := by
  refine vector _ hs ?_
  intro J y r hr t ht
  have h₁ : PT y (fun j ↦ (if 0 < (t j).val then a (r j) (prev (t j)) else 0).val) := by
    have hp := (ha.pull r hr).digit (t := fun j ↦ prev (t j)) (ht.sub (PT.const y 1))
      (hs.pull r hr)
    refine ((PT.const y 0).lt ht).ite hp (PT.const y 0) |>.congr fun j ↦ ?_
    by_cases h : 0 < (t j).val <;> simp [h]
  have h₂ := (ha.pull r hr).digit (t := fun j ↦ high (s (r j)))
    ((hs.bits.pull r hr).sub (PT.const y 1)) (hs.pull r hr)
  have h₃ := (hd.pull r hr).digit ht (hs.pull r hr)
  exact (bitAdd h₁ (bitMul h₂ h₃)).congr fun j ↦ by rw [shift_bit]

theorem iterateShift (hd : PW x d) (ha : PW x a) (hn : PT x n) (hs : Degree x s) :
    PW x (fun i ↦ (Binary.shift (d i))^[n i] (a i)) := by
  refine loop (fun i t ↦ (Binary.shift (d i))^[t] (a i)) hs hn ha ?_
  intro J y r hr t _ _ hp
  exact ((hd.pull r hr).shift hp (hs.pull r hr)).congr fun j ↦ (iterate_succ_apply' _ _ _).symm

theorem prod (hd : PW x d) (ha : PW x a) (hb : PW x b) (hs : Degree x s) :
    PW x (fun i ↦ Binary.prod (d i) (a i) (b i)) := by
  refine sumFin (fun i t ↦ a i t • (Binary.shift (d i))^[t.val] (b i)) hs hs.bits ?_
  intro J y r hr t ht
  have hu := (ha.pull r hr).digit ht (hs.pull r hr)
  exact ((hd.pull r hr).iterateShift (hb.pull r hr) ht (hs.pull r hr)).smul hu (hs.pull r hr)

end ExplicitRIP.Bounded.PW

#print axioms ExplicitRIP.Bounded.PW.digit
#print axioms ExplicitRIP.Bounded.PW.vector
#print axioms ExplicitRIP.Bounded.PW.sumFin
#print axioms ExplicitRIP.Bounded.PW.shift
#print axioms ExplicitRIP.Bounded.PW.prod
