import SignAlgorithmIntSize

/-! # Range and multiplicities for paired score and edge-count bins -/

open Finset ExplicitRIP.SignAlgorithm.Hist

namespace ExplicitRIP.SignAlgorithm

structure PairSize (h : Table (ℤ × ℕ)) (d e b : ℕ) : Prop where
  score : ∀ p ∈ h, p.1.1.natAbs ≤ d
  edges : ∀ p ∈ h, p.1.2 ≤ e
  distinct : Distinct h
  multiplicity : mass h = 2^b

variable {I : Type} {d e b : ℕ}

theorem PairSize.bins {h : Table (ℤ × ℕ)} (x : PairSize h d e b) :
    h.card ≤ (2*d+1)*(e+1) := x.distinct.pair x.score x.edges

theorem PairSize.bits {h : Table (ℤ × ℕ)} (x : PairSize h d e b)
    {p : (ℤ × ℕ) × ℕ} (hp : p ∈ h) : p.2 < 2^(b+1) :=
  ((bin_le_mass hp).trans_eq x.multiplicity).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem pair_combine {h : I → Table (ℤ × ℕ)} (hh : ∀ i, PairSize (h i) d e b) (l : List I) :
    PairSize (combine h l) (l.length*d) (l.length*e) (b*l.length) := by
  refine ⟨size_combine (fun a : ℤ × ℕ ↦ a.1.natAbs) rfl
    (fun x y ↦ Int.natAbs_add_le x.1 y.1) h (fun i ↦ (hh i).score) l,
    size_combine Prod.snd rfl (fun _ _ ↦ le_rfl) h (fun i ↦ (hh i).edges) l,
    distinct_combine h l,?_⟩
  rw [mass_combine h _ (fun i ↦ (hh i).multiplicity),pow_mul]

theorem pair_rows [Fintype I] [DecidableEq I]
    {h : Finset I → Table ℤ} (hh : ∀ i, IntSize (h i) d b) :
    PairSize (branches univ (fun i ↦ push (fun a ↦ (a,i.card)) (h i))) d
      (Fintype.card I) (Fintype.card I + b) := by
  refine ⟨?_,?_,distinct_pack _ _ _,?_⟩
  · intro p hp
    obtain ⟨⟨i,q⟩,hq,he⟩ := key_pack hp
    obtain ⟨u,hu,he'⟩ := key_pack (mem_sigma.mp hq).2
    rw [← he]
    change q.1.1.natAbs ≤ d
    change (u.1,i.card) = q.1 at he'
    rw [← he']
    exact (hh i).size u hu
  · intro p hp
    obtain ⟨⟨i,q⟩,hq,he⟩ := key_pack hp
    obtain ⟨u,_,he'⟩ := key_pack (mem_sigma.mp hq).2
    rw [← he]
    change q.1.2 ≤ Fintype.card I
    change (u.1,i.card) = q.1 at he'
    rw [← he']
    exact card_le_univ i
  · rw [mass_branches]
    simp only [mass_push,fun i ↦ (hh i).multiplicity,sum_const,card_univ,
      Fintype.card_finset,smul_eq_mul,pow_add]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.PairSize.bins
#print axioms ExplicitRIP.SignAlgorithm.PairSize.bits
#print axioms ExplicitRIP.SignAlgorithm.pair_rows
#print axioms ExplicitRIP.SignAlgorithm.pair_combine
