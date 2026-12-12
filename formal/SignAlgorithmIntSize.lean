import SignAlgorithmWidth
import SignAlgorithmLinear

/-! # Score range and multiplicity of every sign prefix -/

open Finset ExplicitRIP.SignAlgorithm.Hist

namespace ExplicitRIP.SignAlgorithm

structure IntSize (h : Table ℤ) (d b : ℕ) : Prop where
  size : ∀ p ∈ h, p.1.natAbs ≤ d
  distinct : Distinct h
  multiplicity : mass h = 2^b

theorem IntSize.bins {h : Table ℤ} {d b : ℕ} (x : IntSize h d b) : h.card ≤ 2*d+1 :=
  x.distinct.int x.size

theorem IntSize.bits {h : Table ℤ} {d b : ℕ} (x : IntSize h d b)
    {p : ℤ × ℕ} (hp : p ∈ h) : p.2 < 2^(b+1) :=
  ((bin_le_mass hp).trans_eq x.multiplicity).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem IntSize.map {h : Table ℤ} {d b k : ℕ} (x : IntSize h d b)
    (g : ℤ → ℤ) (hg : ∀ a : ℤ, a.natAbs ≤ d → (g a).natAbs ≤ k) :
    IntSize (push g h) k b := by
  refine ⟨?_,distinct_pack _ _ _,(mass_push _ _).trans x.multiplicity⟩
  intro p hp
  obtain ⟨u,hu,he⟩ := key_pack hp
  rw [← he]
  exact hg _ (x.size u hu)

variable {I R : Type} {d b : ℕ}

theorem int_combine {h : I → Table ℤ} (hh : ∀ i, IntSize (h i) d b) (l : List I) :
    IntSize (combine h l) (l.length*d) (b*l.length) := by
  refine ⟨size_combine Int.natAbs rfl Int.natAbs_add_le h (fun i ↦ (hh i).size) l,
    distinct_combine h l,?_⟩
  rw [mass_combine h _ (fun i ↦ (hh i).multiplicity),pow_mul]

def signStep (a : Option Bool) (z : ℤ) :=
  pack univ (fun s ↦ sgn (a.getD s) * z) (fun _ ↦ 1)

lemma signStep_size (a : Option Bool) {z : ℤ} (hz : z.natAbs ≤ d) :
    IntSize (signStep a z) d 1 := by
  refine ⟨?_,distinct_pack _ _ _,?_⟩
  · intro p hp
    obtain ⟨s,_,he⟩ := key_pack hp
    rw [← he]
    cases a.getD s <;> simp [sgn,hz]
  · simp [mass,signStep,read_pack]

lemma linear_size [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R]
    (a : I × R → Option Bool) {z : I × R → ℤ} (hz : ∀ i, (z i).natAbs ≤ d) :
    IntSize (linear a z) (Fintype.card (I × R)*d) (Fintype.card (I × R)) := by
  have h := int_combine (h:=fun i ↦ signStep (a i) (z i))
    (fun i ↦ signStep_size _ (hz i)) (indices I ×ˢ indices R)
  simpa only [linear,signStep,List.length_product,indices_length,Fintype.card_prod,one_mul] using h

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.IntSize.bins
#print axioms ExplicitRIP.SignAlgorithm.IntSize.bits
#print axioms ExplicitRIP.SignAlgorithm.linear_size
