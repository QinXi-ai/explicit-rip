import WordPencilListing
import WordFieldArithmetic
import PencilAlgorithmEmbedding

/-! # Relative power coordinates and finite generator searches

The coefficient alphabet can be the prime field or another binary word
field. We charge for the entire word of coefficients, not just one digit.
-/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

open Pencils

variable {I J : Type} {x s n : I → ℕ} {y : J → ℕ}

theorem PF.pl {a : ∀ i, Binary.Scalar (s i)} (ha : PF x a) :
    PL x (fun i ↦ Listing.bits (s i)) a := ha

theorem PL.pf {a : ∀ i, Binary.Scalar (s i)}
    (ha : PL x (fun i ↦ Listing.bits (s i)) a) : PF x a := ha

namespace PencilWord

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, NeZero (s i)]
  [∀ i, Algebra (K i) (Binary.Scalar (s i))]

/-- The description of a relative coordinate system includes an algorithm for
the actual coefficient embedding. No basis or inverse is supplied. -/
structure Coordinates (x : I → ℕ) (X : ∀ i, Listing (K i)) (s n : I → ℕ)
    [∀ i, NeZero (s i)] [∀ i, Algebra (K i) (Binary.Scalar (s i))] : Prop where
  target : Degree x s
  length : PT x n
  alphabet : PT x (fun i ↦ (X i).size)
  size : PT x (fun i ↦ (X i).size ^ n i)
  zero : PL x X (fun _ ↦ 0)
  send : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
    (a : ∀ j, K (r j)) → PL y (fun j ↦ X (r j)) a →
    PF y (fun j ↦ algebraMap (K (r j)) (Binary.Scalar (s (r j))) (a j))

namespace Coordinates

variable {X : ∀ i, Listing (K i)}

theorem pull (C : Coordinates x X s n) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    Coordinates y (fun j ↦ X (r j)) (fun j ↦ s (r j)) (fun j ↦ n (r j)) :=
  ⟨C.target.pull r hr, C.length.pull r hr, C.alphabet.pull r hr,
    C.size.pull r hr, C.zero.pull r hr, fun u hu ↦ C.send (fun k ↦ r (u k)) (hr.pull u hu)⟩

theorem prime (hs : Degree x s) (hn : Degree x n) :
    Coordinates x (fun _ ↦ Listing.prime) s n := by
  refine ⟨hs, hn.bits, PT.const x 2, hn.size, PT.const x 0, ?_⟩
  intro J y r hr a ha
  have hp := ha.eq (show PL y (fun _ ↦ Listing.prime) (fun _ ↦ 0) from PT.const y 0)
  refine (hp.fieldIte (PF.zero (hs.pull r hr)) (PF.one (hs.pull r hr))).congr ?_
  intro j
  have he : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases he (a j) with h | h <;> simp [h]

variable {a z : ∀ i, Binary.Scalar (s i)}
  {v : ∀ i, Fin (n i) → K i}

theorem evaluate (C : Coordinates x X s n) (ha : PF x a)
    (hv : PL x (fun i ↦ (X i).words (n i)) v) :
    PF x (fun i ↦ value (a i) (v i)) := by
  refine PF.sumFin (fun i t ↦ v i t • a i ^ t.val) C.target C.length ?_
  intro J y r hr t ht
  have D := C.pull r hr
  have hvt := (hv.pull r hr).digit (t := t) D.alphabet D.size ht
  have hcoef := C.send r hr _ hvt
  exact (hcoef.mul ((ha.pull r hr).pow ht D.target) D.target).congr
    fun _ ↦ (Algebra.smul_def _ _).symm

theorem coefficients (C : Coordinates x X s n) (ha : PF x a) (hz : PF x z) :
    PL x (fun i ↦ (X i).words (n i)) (fun i ↦ expand (X i) (n i) (a i) (z i)) := by
  refine PL.pick (fun i ↦ (X i).words (n i)) (fun i v ↦ value (a i) v = z i) C.size ?_ ?_
  · exact PL.vector X _ C.length C.alphabet C.size (fun r hr _ _ ↦ C.zero.pull r hr)
  · intro J y r hr v hv
    exact ((C.pull r hr).evaluate (ha.pull r hr) hv).eq (hz.pull r hr)

theorem generates (C : Coordinates x X s n) (ha : PF x a) :
    PB x (fun i ↦ Generates (K i) (n i) (a i)) := by
  unfold Generates
  refine PB.and ?_ ?_
  · refine PL.all (fun i ↦ (X i).words (n i)) _ C.size ?_
    intro J y r hr v hv
    have D := C.pull r hr
    have hv' := D.evaluate (ha.pull r hr) hv
    refine PL.all (fun j ↦ (X (r j)).words (n (r j))) _ D.size ?_
    intro U w t ht b hb
    have hb' := (D.pull t ht).evaluate ((ha.pull r hr).pull t ht) hb
    exact ((hv'.pull t ht).eq hb').imp ((hv.pull t ht).eq hb)
  · refine PL.all (fun i ↦ Listing.bits (s i)) _ C.target.size ?_
    intro J y r hr z hz
    have D := C.pull r hr
    refine PL.ex (fun j ↦ (X (r j)).words (n (r j))) _ D.size ?_
    intro U w t ht b hb
    have hb' := (D.pull t ht).evaluate ((ha.pull r hr).pull t ht) hb
    exact hb'.eq (hz.pf.pull t ht)

theorem select [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (C : Coordinates x X s n) :
    PF x (fun i ↦ generator (K i) (n i) (.bits (s i))) := by
  refine PL.pick (fun i ↦ Listing.bits (s i)) (fun i ↦ Generates (K i) (n i))
    C.target.size (PF.zero C.target).pl ?_
  intro J y r hr a ha
  exact (C.pull r hr).generates ha.pf

end Coordinates
end PencilWord
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PencilWord.Coordinates.prime
#print axioms ExplicitRIP.Bounded.PencilWord.Coordinates.evaluate
#print axioms ExplicitRIP.Bounded.PencilWord.Coordinates.coefficients
#print axioms ExplicitRIP.Bounded.PencilWord.Coordinates.select
