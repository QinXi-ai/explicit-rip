import WordPencilBase
import WordPencilSizes

/-! # Uniform programs for the embeddings selected by the tower algorithm -/

open ExplicitRIP.RipSize.Algorithm ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.Bounded.PencilWord

variable {I : Type} {x s t n : I → ℕ} [∀ i, NeZero (s i)] [∀ i, NeZero (t i)]
  {a : ∀ i, Binary.Scalar (t i)} {z : ∀ i, Binary.Scalar (s i)}

theorem trialEval (hs : Degree x s) (ht : Degree x t) (ha : PF x a) (hz : PF x z) :
    PF x (fun i ↦ trial (.bits (s i)) (s i) (a i) (z i)) := by
  have P := Coordinates.prime hs hs
  exact (Coordinates.prime ht hs).evaluate ha (P.coefficients P.select hz)

theorem preserves (hs : Degree x s) (ht : Degree x t) (ha : PF x a) :
    PB x (fun i ↦ Preserves (trial (.bits (s i)) (s i) (a i))) := by
  have h₀ := (trialEval hs ht ha (PF.zero hs)).eq (PF.zero ht)
  have h₁ := (trialEval hs ht ha (PF.one hs)).eq (PF.one ht)
  refine h₀.and (h₁.and (PB.and ?_ ?_))
  · refine PL.all (fun i ↦ Listing.bits (s i)) _ hs.size ?_
    intro J y r hr u hu
    have S := hs.pull r hr
    have T := ht.pull r hr
    have hu' := trialEval S T (ha.pull r hr) hu.pf
    refine PL.all (fun j ↦ Listing.bits (s (r j))) _ S.size ?_
    intro K w b hb v hv
    have S' := S.pull b hb
    have T' := T.pull b hb
    have ha' := (ha.pull r hr).pull b hb
    have hv' := trialEval S' T' ha' hv.pf
    exact (trialEval S' T' ha' ((hu.pf.pull b hb).add hv.pf S')).eq
      ((hu'.pull b hb).add hv' T')
  · refine PL.all (fun i ↦ Listing.bits (s i)) _ hs.size ?_
    intro J y r hr u hu
    have S := hs.pull r hr
    have T := ht.pull r hr
    have hu' := trialEval S T (ha.pull r hr) hu.pf
    refine PL.all (fun j ↦ Listing.bits (s (r j))) _ S.size ?_
    intro K w b hb v hv
    have S' := S.pull b hb
    have T' := T.pull b hb
    have ha' := (ha.pull r hr).pull b hb
    have hv' := trialEval S' T' ha' hv.pf
    exact (trialEval S' T' ha' ((hu.pf.pull b hb).mul hv.pf S')).eq
      ((hu'.pull b hb).mul hv' T')

theorem includeEval (hs : Degree x s) (ht : Degree x t) (hd : ∀ i, s i ∣ t i)
    (hz : PF x z) : PF x (fun i ↦ inclusion (hd i) (z i)) := by
  have hp := PL.pick (fun i ↦ Listing.bits (t i))
    (fun i a ↦ Preserves (trial (.bits (s i)) (s i) a))
    ht.size (PF.zero ht).pl (fun r hr _ ha ↦ preserves (hs.pull r hr) (ht.pull r hr) ha.pf)
  exact trialEval hs ht hp.pf hz

theorem Coordinates.binary [∀ i, Algebra (Binary.Scalar (s i)) (Binary.Scalar (t i))]
    (hs : Degree x s) (ht : Degree x t) (hn : PT x n)
    (hd : ∀ i, s i*n i = t i)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (z : ∀ j, Binary.Scalar (s (r j))) → PF y z →
      PF y (fun j ↦ algebraMap (Binary.Scalar (s (r j))) (Binary.Scalar (t (r j))) (z j))) :
    Coordinates x (fun i ↦ Listing.bits (s i)) t n :=
  ⟨ht, hn, hs.size, vector_size ht hd, (PF.zero hs).pl, h⟩

end ExplicitRIP.Bounded.PencilWord

#print axioms ExplicitRIP.Bounded.PencilWord.trialEval
#print axioms ExplicitRIP.Bounded.PencilWord.preserves
#print axioms ExplicitRIP.Bounded.PencilWord.includeEval
#print axioms ExplicitRIP.Bounded.PencilWord.Coordinates.binary
