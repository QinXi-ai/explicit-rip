import BinaryCost
import PencilAlgorithmEmbedding

/-! # Candidate and test counts for power bases, coordinates and embeddings -/

open Module ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {A K F E : Type} {n : ℕ}

theorem pick_scan [Zero A] [Fintype A] (X : Listing A) (p : A → Prop) [DecidablePred p] :
    let r := scan (fun x ↦ decide (p x)) X.all
    r.1.getD 0 = X.pick p ∧ r.2 ≤ Fintype.card A := by
  obtain ⟨he,hc⟩ := scan_spec (fun x ↦ decide (p x)) X.all
  exact ⟨congrArg (fun y ↦ y.getD 0) he,hc.trans_eq X.all_length⟩

theorem words_length [Fintype A] (X : Listing A) (n : ℕ) :
    (X.words n).all.length = Fintype.card A ^ n := by
  rw [Listing.all_length,Fintype.card_fun,Fintype.card_fin]

variable [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Field E] [Fintype E] [DecidableEq E]

/-- Injectivity tests compare two coefficient vectors. Surjectivity tests
compare a field element to one expansion. -/
abbrev GeneratorCases (K F : Type) (n : ℕ) :=
  ((Fin n → K) × (Fin n → K)) ⊕ (F × (Fin n → K))

section
variable [Algebra K F]

def generationTest (a : F) : GeneratorCases K F n → Prop
  | .inl (x,y) => value a x = value a y → x = y
  | .inr (z,x) => value a x = z

omit [Fintype K] [Fintype F] [DecidableEq F] in
theorem generates_iff (a : F) :
    Generates K n a ↔ (∀ x y : Fin n → K, generationTest a (.inl (x,y))) ∧
      ∀ z : F, ∃ x : Fin n → K, generationTest a (.inr (z,x)) := by
  simp only [Generates,generationTest]

omit [DecidableEq F] in
theorem generator_cases (Y : Listing F) (hn : finrank K F = n) :
    Y.all.length * Fintype.card (GeneratorCases K F n) = 2 * (Fintype.card F)^3 := by
  have hc := Module.card_eq_pow_finrank (K:=K) (V:=F)
  rw [hn] at hc
  simp only [Listing.all_length,GeneratorCases,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,← hc]
  ring

theorem expansion_scan (X : Listing K) (a z : F) (hn : finrank K F = n) :
    let r := scan (fun v : Fin n → K ↦ decide (value a v = z)) (X.words n).all
    r.1.getD 0 = expand X n a z ∧ r.2 ≤ Fintype.card F := by
  obtain ⟨he,hc⟩ := pick_scan (X.words n) (fun v ↦ value a v = z)
  have hcard := Module.card_eq_pow_finrank (K:=K) (V:=F)
  rw [hn] at hcard
  rw [Fintype.card_fun,Fintype.card_fin,← hcard] at hc
  exact ⟨he,hc⟩

end

abbrev HomCases (F : Type) := Bool ⊕ (Bool × F × F)

def homTest (f : F → E) : HomCases F → Prop
  | .inl false => f 0 = 0
  | .inl true => f 1 = 1
  | .inr (false,x,y) => f (x+y) = f x + f y
  | .inr (true,x,y) => f (x*y) = f x * f y

omit [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem preserves_iff (f : F → E) : Preserves f ↔ ∀ c, homTest f c := by
  simp only [Preserves,Sum.forall,Prod.forall,Bool.forall_bool,homTest,and_assoc]

omit [Field F] [DecidableEq F] [Field E] [DecidableEq E] in
theorem embedding_cases (F : Type) [Fintype F] (Y : Listing E) :
    Y.all.length * Fintype.card (HomCases F) =
      Fintype.card E * (2 + 2*(Fintype.card F)^2) := by
  simp only [Listing.all_length,HomCases,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,sq]

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.pick_scan
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.generates_iff
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.generator_cases
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.expansion_scan
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.preserves_iff
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.embedding_cases
