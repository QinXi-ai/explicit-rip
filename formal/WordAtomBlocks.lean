import WordAtomMatrix

/-! # The binary layout of the cubic modulation

Each output bit is tested at its original position in the concatenation.
Values beyond the two input blocks are zero. The program therefore needs
neither a large tuple code nor a comparison with a machine word length.
-/

open ExplicitRIP.Geometry ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.AtomWord

section Layout

variable {r s : ℕ} (a b : Binary.Word r)

private lemma join_left (u : Fin r) :
    Binary.join r r (a,b) (Fin.castAdd r u) = a u := by
  change Sum.elim a b (finSumFinEquiv.symm (Fin.castAdd r u)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private lemma join_right (u : Fin r) :
    Binary.join r r (a,b) (Fin.natAdd r u) = b u := by
  change Sum.elim a b (finSumFinEquiv.symm (Fin.natAdd r u)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

private lemma join_iff (t : Fin (r+r)) :
    (Binary.join r r (a,b) t).val = 1 ↔
      (∃ u : Fin r, t.val = u.val ∧ (a u).val = 1) ∨
      (∃ u : Fin r, t.val = r + u.val ∧ (b u).val = 1) := by
  constructor
  · intro ht
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective t
    cases u with
    | inl u =>
      rw [finSumFinEquiv_apply_left, join_left] at ht
      exact .inl ⟨u, rfl, ht⟩
    | inr u =>
      rw [finSumFinEquiv_apply_right, join_right] at ht
      exact .inr ⟨u, rfl, ht⟩
  · rintro (⟨u, he, ha⟩ | ⟨u, he, hb⟩)
    · rwa [show t = Fin.castAdd r u from Fin.ext he, join_left]
    · rwa [show t = Fin.natAdd r u from Fin.ext he, join_right]

private lemma pad_join_iff (h : r+r ≤ s) (t : Fin s) :
    (Binary.pad h (Binary.join r r (a,b)) t).val = 1 ↔
      (∃ u : Fin r, t.val = u.val ∧ (a u).val = 1) ∨
      (∃ u : Fin r, t.val = r + u.val ∧ (b u).val = 1) := by
  by_cases ht : t.val < r+r
  · simp only [Binary.pad, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left ht]
    exact join_iff a b ⟨t.val, ht⟩
  · simp only [Binary.pad, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right ht, ZMod.val_zero]
    constructor
    · omega
    · rintro (⟨u, hu, _⟩ | ⟨u, hu, _⟩) <;> omega

variable {n l : ℕ} [NeZero n]

theorem triple_bit_iff (h : n*r + n*r = 6400*l) (w : Free (Binary.Scalar n) r)
    (i : Fin 3) (b : Fin (Binary.cubicDegree l)) :
    (Binary.asBits _ (Binary.intoTriple h w i) b).val = 1 ↔
      (∃ u : Fin (r*n), (finProdFinEquiv (i,b)).val = u.val ∧
        (Binary.pack r n w.1 u).val = 1) ∨
      (∃ u : Fin (r*n), (finProdFinEquiv (i,b)).val = r*n + u.val ∧
        (Binary.pack r n w.2 u).val = 1) := by
  have hpad : r*n+r*n ≤ 3*Binary.cubicDegree l := by
    rw [mul_comm r]
    exact h.trans_le (ExplicitRIP.Cubic.degree_spec l).2.1
  exact pad_join_iff (Binary.pack r n w.1) (Binary.pack r n w.2) hpad (finProdFinEquiv (i,b))

end Layout

variable {I : Type} {x r n l : I → ℕ} [∀ i, NeZero (n i)]

theorem ReadVec.packDigit {v : ∀ i, V (Binary.Scalar (n i)) (r i)}
    (hv : ReadVec x v) (hn : Degree x n)
    {t : ∀ i, Fin (r i * n i)} (ht : PT x (fun i ↦ (t i).val)) :
    PT x (fun i ↦ (Binary.pack (r i) (n i) (v i) (t i)).val) :=
  (hv.get (t := fun i ↦ (finProdFinEquiv.symm (t i)).1) (ht.div hn.bits)).word.digit
    (t := fun i ↦ (finProdFinEquiv.symm (t i)).2) (ht.mod hn.bits) hn

theorem triple (hn : Degree x n) (hr : PT x r)
    (hc : Degree x (fun i ↦ Binary.cubicDegree (l i)))
    (h : ∀ i, n i*r i + n i*r i = 6400*l i)
    {w : ∀ i, Free (Binary.Scalar (n i)) (r i)}
    (ha : ReadVec x (fun i ↦ (w i).1)) (hb : ReadVec x (fun i ↦ (w i).2)) (i : Fin 3) :
    PF x (fun j ↦ Binary.intoTriple (h j) (w j) i) := by
  refine PW.vector (fun j ↦ Binary.asBits _ (Binary.intoTriple (h j) (w j) i)) hc ?_
  intro J y b hby t ht
  have H := hn.pull b hby
  have N := (hr.pull b hby).mul H.bits
  have P : PT y (fun j ↦ (finProdFinEquiv (i, t j)).val) :=
    ht.add ((hc.bits.pull b hby).mul (PT.const y i.val))
  have hbit : PB y (fun j ↦
      (Binary.asBits _ (Binary.intoTriple (h (b j)) (w (b j)) i) (t j)).val = 1) := by
    refine (PB.or ?_ ?_).congr (fun j ↦ (triple_bit_iff (h (b j)) (w (b j)) i (t j)).symm)
    · refine PB.exFin _ N ?_
      intro K z c hcz u hu
      have hu' := ((ha.pull b hby).pull c hcz).packDigit (H.pull c hcz) (t := u) hu
      exact ((P.pull c hcz).eq hu).and (hu'.eq (PT.const z 1))
    · refine PB.exFin _ N ?_
      intro K z c hcz u hu
      have hu' := ((hb.pull b hby).pull c hcz).packDigit (H.pull c hcz) (t := u) hu
      exact ((P.pull c hcz).eq ((N.pull c hcz).add hu)).and (hu'.eq (PT.const z 1))
  exact hbit.test.congr fun j ↦ by
    have he : ∀ u : ZMod 2, (if u.val = 1 then 1 else 0) = u.val := by decide
    exact he _

end ExplicitRIP.Bounded.AtomWord

#print axioms ExplicitRIP.Bounded.AtomWord.triple_bit_iff
#print axioms ExplicitRIP.Bounded.AtomWord.ReadVec.packDigit
#print axioms ExplicitRIP.Bounded.AtomWord.triple
