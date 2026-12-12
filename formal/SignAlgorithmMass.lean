import SignAlgorithmConvolve

/-! # Multiplicity bounds, including all intermediate convolutions -/

open Finset

namespace ExplicitRIP.SignAlgorithm.Hist

variable {A B I : Type}

def mass (h : Table A) : ℕ := read h (fun _ ↦ 1)

theorem mass_eq (h : Table A) : mass h = ∑ p ∈ h, p.2 := by simp [mass,read]

theorem bin_le_mass {h : Table A} {p : A × ℕ} (hp : p ∈ h) : p.2 ≤ mass h := by
  rw [mass_eq]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hp

theorem mass_push [DecidableEq B] (g : A → B) (h : Table A) :
    mass (push g h) = mass h := read_push g h (fun _ ↦ 1)

theorem mass_branches [DecidableEq A] (s : Finset I) (g : I → Table A) :
    mass (branches s g) = ∑ i ∈ s, mass (g i) := read_branches _ _ (fun _ ↦ 1)

theorem mass_join {C : Type} [DecidableEq C] (g : A → B → C) (h : Table A) (k : Table B) :
    mass (join g h k) = mass h * mass k := by
  rw [mass,read_join,mass_eq h,mass_eq k,read,sum_mul]
  simp [read]

variable [DecidableEq A] [AddCommMonoid A]

theorem mass_combine (h : I → Table A) (m : ℕ) (hh : ∀ i, mass (h i) = m) (l : List I) :
    mass (combine h l) = m^l.length := by
  induction l with
  | nil => simp [combine,mass,read_pointMass]
  | cons i l ih => rw [combine,mass_join,hh,ih,List.length_cons,pow_succ']

theorem prefix_bits (h : I → Table A) (b : ℕ) (hh : ∀ i, mass (h i) = 2^b)
    (l : List I) (p : A × ℕ) (hp : p ∈ combine h l) :
    p.2 < 2^(b*l.length+1) := by
  refine lt_of_le_of_lt (bin_le_mass hp) ?_
  rw [mass_combine h _ hh,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end ExplicitRIP.SignAlgorithm.Hist

#print axioms ExplicitRIP.SignAlgorithm.Hist.bin_le_mass
#print axioms ExplicitRIP.SignAlgorithm.Hist.mass_combine
#print axioms ExplicitRIP.SignAlgorithm.Hist.prefix_bits
