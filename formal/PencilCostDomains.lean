import PencilCostStorage

/-! # Connecting the actual finite test domains to the polynomial budget -/

open ExplicitRIP.Slope ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

/-- Each trial word is paired with the disjoint sum of the six laws. -/
def fieldDomain (s : ℕ) :=
  (Binary.trials s).length * Fintype.card (Laws (Binary.Word s))

/-- All generator tests and all inverse-coordinate tests. -/
def basisDomain {A B : Type} [Fintype A] [Fintype B]
    (X : Listing A) (Y : Listing B) (n : ℕ) :=
  Y.all.length * Fintype.card (GeneratorCases A B n) + Y.all.length * (X.words n).all.length

theorem basisDomain_eq {A B : Type} [Fintype A] [Fintype B]
    (X : Listing A) (Y : Listing B) (n : ℕ) (h : Fintype.card A ^ n = Fintype.card B) :
    basisDomain X Y n = basisTests (Fintype.card B) := by
  simp only [basisDomain,basisTests,Listing.all_length,GeneratorCases,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,h]
  ring

/-- Count full test domains in the order of the stored-table schedule.
The final block consists of the trace, adjoint and coefficient searches. -/
def testDomains (k f l r m : ℕ) :=
  let W := Listing.bits k
  let X := Listing.bits f
  let Y := Listing.bits l
  let Z := Listing.bits (2*l)
  (fieldDomain k + fieldDomain f + fieldDomain l + fieldDomain (2*l)) +
  (basisDomain .prime W k + basisDomain .prime X f + basisDomain .prime Y l) +
  (basisDomain W X (m/r) + basisDomain X Y r + basisDomain X Z (2*r)) +
  (X.all.length * Fintype.card (HomCases (Binary.Scalar k)) +
    Y.all.length * Fintype.card (HomCases (Binary.Scalar f)) +
    Z.all.length * Fintype.card (HomCases (Binary.Scalar l))) +
  (Fintype.card (Fin r) * Y.all.length * Fintype.card (Fin r) +
    Fintype.card (Fin m) * (X.words r).all.length * Fintype.card (Fin m → Binary.Scalar k) +
    Fintype.card (Fin r × Fin r) * (X.words (2*r)).all.length)

theorem testDomains_le {k f l r m : ℕ} (hk : k*m = l) (hf : f*r = l) (hn : k*(m/r) = f) :
    testDomains k f l r m ≤ searchBudget (2^k) (2^f) (2^l) m r := by
  have hp (s : ℕ) : Fintype.card (ZMod 2) ^ s = Fintype.card (Binary.Scalar s) := by
    rw [ZMod.card,Binary.card]
  have hb {s t n : ℕ} (h : s*n = t) :
      Fintype.card (Binary.Scalar s) ^ n = Fintype.card (Binary.Scalar t) := by
    rw [Binary.card,Binary.card,← pow_mul,h]
  have hz : f*(2*r) = 2*l := by rw [mul_left_comm,hf]
  have hq : 2^(2*l) = (2^l : ℕ)^2 := by rw [mul_comm 2,pow_mul]
  have ht : (2^f : ℕ)^r = 2^l := by rw [← pow_mul,hf]
  have hm : (2^k : ℕ)^m = 2^l := by rw [← pow_mul,hk]
  unfold testDomains
  dsimp only
  rw [basisDomain_eq _ _ _ (hp k),basisDomain_eq _ _ _ (hp f),basisDomain_eq _ _ _ (hp l),
    basisDomain_eq _ _ _ (hb hn),basisDomain_eq _ _ _ (hb hf),basisDomain_eq _ _ _ (hb hz),
    embedding_cases,embedding_cases,embedding_cases,dual_cases,
    adjoint_cases _ ((hb hf).trans (hb hk).symm),lift_cases]
  simp only [searchBudget,imageTests,Binary.card,hq,ht,hm]
  have he := field_cases (2*l)
  rw [hq] at he
  unfold fieldDomain
  linarith only [field_cases k,field_cases f,field_cases l,he]

theorem admissible_domains {j E M : ℕ} (a : Admissible j E)
    (hM : 0 < M) (h : M ∣ samplerM₂ 4459) :
    testDomains (80*j) (n₀ j E / M) (d E) (b j * M) (m j E) ≤ 57*(q E)^8 := by
  obtain ⟨_,_,_,_,hn,hf⟩ := valid_tower a hM h
  refine (testDomains_le a.field_degree hf hn).trans ?_
  simpa only [Q_bits,q] using admissible_budget a hM h

theorem both_domains {j E : ℕ} (a : Admissible j E) :
    testDomains (80*j) (n₀ j E / samplerM₁ 4459) (d E) (b j * samplerM₁ 4459) (m j E) +
    testDomains (80*j) (n₀ j E / samplerM₂ 4459) (d E) (b j * samplerM₂ 4459) (m j E) ≤
      114*(q E)^8 := by
  refine (Nat.add_le_add (admissible_domains a (samplerM₁_pos 4459) (dvd_mul_right _ 3200000))
    (admissible_domains a (samplerM₂_pos 4459) dvd_rfl)).trans_eq ?_
  rw [← add_mul]

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.basisDomain_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.testDomains_le
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.admissible_domains
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.both_domains
