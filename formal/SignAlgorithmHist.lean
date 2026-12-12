import SignAlgorithmBits

/-!
# Finite integer histograms

Each bin stores a score and its multiplicity. The constructor groups
occurrences by their score, including coinciding branches of a free bit.
The convolution forms products of current bins only. All later operations
use the merged bins, so evaluating a histogram never unfolds all sign paths.
-/

open Finset

namespace ExplicitRIP.SignAlgorithm.Hist

abbrev Table (A : Type) := Finset (A × ℕ)

variable {A B C X : Type}

def read (h : Table A) (f : A → ℕ) : ℕ := ∑ p ∈ h, p.2 * f p.1

def pack [DecidableEq A] (s : Finset X) (g : X → A) (w : X → ℕ) : Table A :=
  (s.image g).image fun a ↦ (a, ∑ x ∈ s, if g x = a then w x else 0)

theorem pack_card [DecidableEq A] (s : Finset X) (g : X → A) (w : X → ℕ) :
    (pack s g w).card ≤ (s.image g).card := card_image_le

theorem read_pack [DecidableEq A] (s : Finset X) (g : X → A) (w : X → ℕ) (f : A → ℕ) :
    read (pack s g w) f = ∑ x ∈ s, w x * f (g x) := by
  rw [read,pack,sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x hx ↦ by simp [mem_image_of_mem g hx]

def pointMass (a : A) : Table A := {(a,1)}

def push [DecidableEq B] (g : A → B) (h : Table A) : Table B :=
  pack h (fun p ↦ g p.1) Prod.snd

def join [DecidableEq C] (g : A → B → C) (h : Table A) (k : Table B) : Table C :=
  pack (h ×ˢ k) (fun p ↦ g p.1.1 p.2.1) (fun p ↦ p.1.2 * p.2.2)

def branches [DecidableEq A] (s : Finset X) (g : X → Table A) : Table A :=
  pack (s.sigma g) (fun p ↦ p.2.1) (fun p ↦ p.2.2)

theorem read_pointMass (a : A) (f : A → ℕ) : read (pointMass a) f = f a := by
  simp [pointMass,read]

theorem read_push [DecidableEq B] (g : A → B) (h : Table A) (f : B → ℕ) :
    read (push g h) f = read h (fun a ↦ f (g a)) := by rw [push,read_pack]; rfl

theorem read_join [DecidableEq C] (g : A → B → C) (h : Table A) (k : Table B) (f : C → ℕ) :
    read (join g h k) f = read h (fun a ↦ read k (fun b ↦ f (g a b))) := by
  rw [join,read_pack,sum_product]
  simp only [read,mul_sum,mul_assoc]

theorem read_branches [DecidableEq A] (s : Finset X) (g : X → Table A) (f : A → ℕ) :
    read (branches s g) f = ∑ i ∈ s, read (g i) f := by
  rw [branches,read_pack,sum_sigma]
  rfl

end ExplicitRIP.SignAlgorithm.Hist

#print axioms ExplicitRIP.SignAlgorithm.Hist.pack_card
#print axioms ExplicitRIP.SignAlgorithm.Hist.read_pack
#print axioms ExplicitRIP.SignAlgorithm.Hist.read_join
#print axioms ExplicitRIP.SignAlgorithm.Hist.read_branches
