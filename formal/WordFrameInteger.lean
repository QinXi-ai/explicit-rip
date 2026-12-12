import WordFrameSum
import SignAlgorithmBits
import Mathlib.Tactic.Ring

/-! # Exact signed integer scores. The two registers hold positive and negative parts. -/

open Finset ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.Bounded.FrameSearch

variable {I : Type} {x : I → ℕ} {a b : I → ℤ}

structure Z (x : I → ℕ) (z : I → ℤ) : Prop where
  pos : PT x (fun i ↦ (z i).toNat)
  neg : PT x (fun i ↦ (-z i).toNat)

namespace Z

theorem congr (ha : Z x a) (e : ∀ i, a i = b i) : Z x b := funext e ▸ ha

theorem eqn (a : ℤ) : a = (a.toNat : ℤ) - (-a).toNat := by omega

theorem diff {u v : I → ℕ} (hu : PT x u) (hv : PT x v)
    (h : ∀ i, a i = (u i : ℤ) - v i) : Z x a := by
  exact ⟨(hu.sub hv).congr (fun i ↦ by have := h i; omega),
    (hv.sub hu).congr (fun i ↦ by have := h i; omega)⟩

theorem nat {u : I → ℕ} (hu : PT x u) : Z x (fun i ↦ (u i : ℤ)) :=
  diff hu (PT.const x 0) fun _ ↦ by simp

theorem const (x : I → ℕ) (a : ℤ) : Z x (fun _ ↦ a) :=
  ⟨PT.const x _,PT.const x _⟩

theorem add (ha : Z x a) (hb : Z x b) : Z x (fun i ↦ a i + b i) :=
  diff (ha.pos.add hb.pos) (ha.neg.add hb.neg) fun i ↦ by omega

theorem sub (ha : Z x a) (hb : Z x b) : Z x (fun i ↦ a i - b i) :=
  diff (ha.pos.add hb.neg) (ha.neg.add hb.pos) fun i ↦ by omega

theorem mul (ha : Z x a) (hb : Z x b) : Z x (fun i ↦ a i * b i) := by
  refine diff ((ha.pos.mul hb.pos).add (ha.neg.mul hb.neg))
    ((ha.pos.mul hb.neg).add (ha.neg.mul hb.pos)) fun i ↦ ?_
  push_cast
  calc
    _ = ((a i).toNat - ((-a i).toNat : ℤ)) * ((b i).toNat - ((-b i).toNat : ℤ)) :=
      congrArg₂ (· * ·) (eqn (a i)) (eqn (b i))
    _ = _ := by ring

theorem square (ha : Z x a) : Z x (fun i ↦ a i ^ 2) :=
  (ha.mul ha).congr fun _ ↦ (sq _).symm

theorem le (ha : Z x a) (hb : Z x b) : PB x (fun i ↦ a i ≤ b i) :=
  ((ha.pos.add hb.neg).le (hb.pos.add ha.neg)).congr fun i ↦ by omega

theorem natAbs (ha : Z x a) : PT x (fun i ↦ (a i).natAbs) :=
  (ha.pos.add ha.neg).congr fun i ↦ by omega

theorem ite {p : I → Prop} [∀ i, Decidable (p i)] (hp : PB x p)
    (ha : Z x a) (hb : Z x b) : Z x (fun i ↦ if p i then a i else b i) :=
  ⟨(hp.ite ha.pos hb.pos).congr (fun i ↦ by split <;> rfl),
   (hp.ite ha.neg hb.neg).congr (fun i ↦ by split <;> rfl)⟩

theorem sign {t : I → Bool} (ht : PB x (fun i ↦ t i = true)) :
    Z x (fun i ↦ sgn (t i)) := ite ht (const x 1) (const x (-1))

variable {A : I → Type} [∀ i, Code (A i)] [∀ i, Fintype (A i)]

theorem sum (f : ∀ i, A i → ℤ) (hn : PT x (fun i ↦ size (A i)))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, A (r j)) → W y t → Z y (fun j ↦ f (r j) (t j))) :
    Z x (fun i ↦ ∑ t, f i t) := by
  refine diff (sumWords (fun i t ↦ (f i t).toNat) hn (fun r hr t ht ↦ (h r hr t ht).pos))
    (sumWords (fun i t ↦ (-f i t).toNat) hn (fun r hr t ht ↦ (h r hr t ht).neg)) fun i ↦ ?_
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ eqn _

theorem sumSet [∀ i, DecidableEq (A i)] {S : ∀ i, Finset (A i)}
    (hS : W x S) (f : ∀ i, A i → ℤ) (hn : PT x (fun i ↦ size (A i)))
    (hs : PT x (fun i ↦ size (Finset (A i))))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, A (r j)) → W y t → Z y (fun j ↦ f (r j) (t j))) :
    Z x (fun i ↦ ∑ t ∈ S i, f i t) := by
  refine diff (hS.sum (fun i t ↦ (f i t).toNat) hn hs (fun r hr t ht ↦ (h r hr t ht).pos))
    (hS.sum (fun i t ↦ (-f i t).toNat) hn hs (fun r hr t ht ↦ (h r hr t ht).neg)) fun i ↦ ?_
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ eqn _

end Z
end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.Z.sum
#print axioms ExplicitRIP.Bounded.FrameSearch.Z.sumSet
