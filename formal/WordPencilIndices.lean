import BoundedProgram
import PencilAlgorithmChange

/-! # The exact linear indexing convention of the descent -/

open ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.Bounded.PencilWord

section
variable {d m n : ℕ}

def block (hd : d = m*n) : Fin d ≃ Fin m × Fin n :=
  (finCongr hd).trans finProdFinEquiv.symm

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  [DecidableEq F] {a : F} (W : Listing K) (ha : Generates K n a) (hd : d = m*n)

lemma reshape_apply (p : Fin d → K) (u : Fin m) :
    reshape (powerEquiv W ha) hd p u = value a (fun v ↦ p ((block hd).symm (u,v))) :=
  rfl

lemma reshape_symm_apply (z : Fin m → F) (u : Fin d) :
    (reshape (powerEquiv W ha) hd).symm z u =
      expand W n a (z (block hd u).1) (block hd u).2 :=
  rfl

end

variable {I : Type} {x d m n : I → ℕ} (hd : ∀ i, d i = m i * n i)

theorem flatten (hn : PT x n) {u : ∀ i, Fin (m i)} {v : ∀ i, Fin (n i)}
    (hu : PT x (fun i ↦ (u i).val)) (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ ((block (hd i)).symm (u i, v i)).val) :=
  hv.add (hn.mul hu)

theorem blockRow (hn : PT x n) {u : ∀ i, Fin (d i)} (hu : PT x (fun i ↦ (u i).val)) :
    PT x (fun i ↦ (block (hd i) (u i)).1.val) :=
  hu.div hn

theorem blockCol (hn : PT x n) {u : ∀ i, Fin (d i)} (hu : PT x (fun i ↦ (u i).val)) :
    PT x (fun i ↦ (block (hd i) (u i)).2.val) :=
  hu.mod hn

end ExplicitRIP.Bounded.PencilWord

#print axioms ExplicitRIP.Bounded.PencilWord.reshape_apply
#print axioms ExplicitRIP.Bounded.PencilWord.reshape_symm_apply
#print axioms ExplicitRIP.Bounded.PencilWord.flatten
#print axioms ExplicitRIP.Bounded.PencilWord.blockRow
#print axioms ExplicitRIP.Bounded.PencilWord.blockCol
