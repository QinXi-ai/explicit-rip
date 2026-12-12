import BoundedProgram
import RipAlgorithmField

/-! # Bounded descriptions of binary words and field elements

Both the degree and the size of the field are supplied. Bounding just the
degree would give no polynomial bound for the field-search loops.
-/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

variable {I J : Type}

structure Degree (x s : I → ℕ) : Prop where
  bits : PT x s
  size : PT x (fun i ↦ 2 ^ s i)

def PW (x : I → ℕ) {s : I → ℕ} (a : ∀ i, Binary.Word (s i)) : Prop :=
  PT x (fun i ↦ (Binary.index (s i) (a i)).val)

def PF (x : I → ℕ) {s : I → ℕ} (a : ∀ i, Binary.Scalar (s i)) : Prop :=
  PT x (fun i ↦ (Binary.code (s i) (a i)).val)

variable {x s : I → ℕ} {y : J → ℕ}

theorem Degree.pull (hs : Degree x s) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    Degree y (fun j ↦ s (r j)) :=
  ⟨hs.bits.pull r hr, hs.size.pull r hr⟩

namespace PW

variable {a b : ∀ i, Binary.Word (s i)}

theorem pt (ha : PW x a) : PT x (fun i ↦ (Binary.index (s i) (a i)).val) := ha

theorem pull (ha : PW x a) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    PW y (fun j ↦ a (r j)) :=
  ha.pt.pull r hr

theorem congr (ha : PW x a) (he : ∀ i, a i = b i) : PW x b := funext he ▸ ha

theorem eq (ha : PW x a) (hb : PW x b) : PB x (fun i ↦ a i = b i) :=
  (ha.pt.eq hb.pt).congr fun i ↦ (Fin.ext_iff.symm.trans (Binary.index (s i)).injective.eq_iff)

theorem decode {t : ∀ i, Fin (2 ^ s i)} (ht : PT x (fun i ↦ (t i).val)) :
    PW x (fun i ↦ (Binary.index (s i)).symm (t i)) :=
  ht.congr fun i ↦ by rw [Equiv.apply_symm_apply]

theorem loop {n : I → ℕ} (v : ∀ i, ℕ → Binary.Word (s i))
    (hs : Degree x s) (hn : PT x n) (hz : PW x (fun i ↦ v i 0))
    (step : ∀ {K : Type} {z : K → ℕ} (r : K → I), PT z (fun k ↦ x (r k)) →
      (t : K → ℕ) → PT z t → (∀ k, t k < n (r k)) →
      PW z (fun k ↦ v (r k) (t k)) → PW z (fun k ↦ v (r k) (t k + 1))) :
    PW x (fun i ↦ v i (n i)) :=
  PT.loop (fun i t ↦ (Binary.index (s i) (v i t)).val) hn hs.size hz
    (fun i t _ ↦ (Binary.index (s i) (v i t)).isLt.le) step

end PW

namespace PF

variable {a b : ∀ i, Binary.Scalar (s i)}

theorem pt (ha : PF x a) : PT x (fun i ↦ (Binary.code (s i) (a i)).val) := ha

theorem word (ha : PF x a) : PW (s := s) x (fun i ↦ a i) := ha

theorem pull (ha : PF x a) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    PF y (fun j ↦ a (r j)) :=
  ha.pt.pull r hr

theorem congr (ha : PF x a) (he : ∀ i, a i = b i) : PF x b := funext he ▸ ha

theorem eq (ha : PF x a) (hb : PF x b) : PB x (fun i ↦ a i = b i) :=
  (ha.pt.eq hb.pt).congr fun i ↦ (Fin.ext_iff.symm.trans (Binary.code (s i)).injective.eq_iff)

theorem decode {t : ∀ i, Fin (2 ^ s i)} (ht : PT x (fun i ↦ (t i).val)) :
    PF x (fun i ↦ (Binary.code (s i)).symm (t i)) :=
  ht.congr fun i ↦ by rw [Equiv.apply_symm_apply]

theorem loop {n : I → ℕ} (v : ∀ i, ℕ → Binary.Scalar (s i))
    (hs : Degree x s) (hn : PT x n) (hz : PF x (fun i ↦ v i 0))
    (step : ∀ {K : Type} {z : K → ℕ} (r : K → I), PT z (fun k ↦ x (r k)) →
      (t : K → ℕ) → PT z t → (∀ k, t k < n (r k)) →
      PF z (fun k ↦ v (r k) (t k)) → PF z (fun k ↦ v (r k) (t k + 1))) :
    PF x (fun i ↦ v i (n i)) :=
  PT.loop (fun i t ↦ (Binary.code (s i) (v i t)).val) hn hs.size hz
    (fun i t _ ↦ (Binary.code (s i) (v i t)).isLt.le) step

end PF

theorem PB.fieldIte {p : I → Prop} [∀ i, Decidable (p i)] {a b : ∀ i, Binary.Scalar (s i)}
    (hp : PB x p) (ha : PF x a) (hb : PF x b) :
    PF x (fun i ↦ if p i then a i else b i) :=
  (hp.ite ha.pt hb.pt).congr fun i ↦ by by_cases h : p i <;> simp [h]

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Degree.pull
#print axioms ExplicitRIP.Bounded.PF.pull
#print axioms ExplicitRIP.Bounded.PF.decode
#print axioms ExplicitRIP.Bounded.PF.loop
#print axioms ExplicitRIP.Bounded.PB.fieldIte
