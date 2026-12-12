import SignAlgorithmHist

/-! # Convolving independently indexed histograms counts all assignments -/

open Finset

namespace ExplicitRIP.SignAlgorithm.Hist

variable {A I X : Type} [AddCommMonoid A] [DecidableEq A]

def combine (h : I → Table A) : List I → Table A
  | [] => pointMass 0
  | i :: l => join (· + ·) (h i) (combine h l)

variable [DecidableEq I] [Fintype X] (h : I → Table A) (g : I → X → A)
  (hh : ∀ i (f : A → ℕ), read (h i) f = ∑ x, f (g i x))
include hh

private lemma read_pi (l : List I) (hl : l.Nodup) (f : A → ℕ) :
    read (combine h l) f =
      ∑ p ∈ l.toFinset.pi (fun _ ↦ (univ : Finset X)),
        f (∑ i ∈ l.toFinset.attach, g i.val (p i.val i.property)) := by
  classical
  induction l generalizing f with
  | nil => simp [combine, read_pointMass]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let s := l.toFinset
    have hs : i ∉ s := by simpa [s]
    let t := fun _ : I ↦ (univ : Finset X)
    have hd : ∀ x ∈ t i, ∀ y ∈ t i, x ≠ y →
        Disjoint (image (Pi.cons s i x) (pi s t)) (image (Pi.cons s i y) (pi s t)) := by
      intro x _ y _ h
      simp only [disjoint_iff_ne, mem_image]
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
      have he' : Pi.cons s i x a i (mem_insert_self _ _) =
          Pi.cons s i y b i (mem_insert_self _ _) := by rw [he]
      rw [Pi.cons_same,Pi.cons_same] at he'
      exact h he'
    rw [combine,read_join,hh,List.toFinset_cons,pi_insert hs,sum_biUnion hd]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [ih hl,sum_image (fun _ _ _ _ he ↦ Pi.cons_injective hs he)]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [attach_insert,sum_insert,sum_image]
    · simp only [Pi.cons_same]
      congr 2
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Pi.cons_ne (by rintro rfl; exact hs j.property)]
    · exact fun _ _ _ _ ↦ Subtype.ext ∘ Subtype.mk.inj
    · simpa only [mem_image,mem_attach,Subtype.mk.injEq,true_and,Subtype.exists,
        exists_prop,exists_eq_right] using hs

theorem read_combine [Fintype I] (l : List I) (hl : l.Nodup) (hu : l.toFinset = univ)
    (f : A → ℕ) :
    read (combine h l) f = ∑ x : I → X, f (∑ i, g i (x i)) := by
  rw [read_pi h g hh l hl f]
  generalize l.toFinset = s at hu ⊢
  subst s
  rw [sum_univ_pi]
  simp

end ExplicitRIP.SignAlgorithm.Hist

#print axioms ExplicitRIP.SignAlgorithm.Hist.read_combine
