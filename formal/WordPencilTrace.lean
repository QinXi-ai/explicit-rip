import WordPencilEmbedding
import WordField
import PencilAlgorithmLift

/-! # Trace duals, transferred entries, and evaluation in the node field -/

open ExplicitRIP.RipSize.Algorithm ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.Bounded.PencilWord

variable {I : Type} {x f l e m c : I → ℕ} {u v : ∀ i, Fin (m i)}

theorem finEq (hu : PT x (fun i ↦ (u i).val)) (hv : PT x (fun i ↦ (v i).val)) :
    PB x (fun i ↦ u i = v i) :=
  (hu.eq hv).congr fun _ ↦ Fin.ext_iff.symm

variable [∀ i, NeZero (l i)] {a : ∀ i, Binary.Scalar (l i)}

theorem dualEval (hf : Degree x f) (hl : Degree x l) (hm : PT x m)
    (hfl : ∀ i, f i*m i = l i) (ha : PF x a) (hu : PT x (fun i ↦ (u i).val)) :
    PF x (fun i ↦ dual (Binary.Scalar (f i)) (.bits (l i)) (a i) (u i)) := by
  refine PL.pick (fun i ↦ Listing.bits (l i)) (fun i z ↦ ∀ t : Fin (m i),
    traceSum (Binary.Scalar (f i)) (m i) (z * a i ^ t.val) =
      if t = u i then 1 else 0) hl.size (PF.zero hl).pl ?_
  intro J y r hr z hz
  refine PB.allFin _ (hm.pull r hr) ?_
  intro K w b hb t ht
  let R := fun k ↦ r (b k)
  have H := hr.pull b hb
  have L := hl.pull R H
  have hzt := (hz.pf.pull b hb).mul ((ha.pull R H).pow ht L) L
  have tr := hzt.traceSum (fun k ↦ Binary.Scalar (f (R k))) L (hm.pull R H)
    ((trace_card hf).pull R H) ((trace_size hl hfl).pull R H)
  exact tr.eq ((finEq (u := t) (v := fun k ↦ u (R k)) ht (hu.pull R H)).fieldIte
    (PF.one L) (PF.zero L))

variable [∀ i, NeZero (e i)] [∀ i, Algebra (Binary.Scalar (l i)) (Binary.Scalar (e i))]
  {θ : ∀ i, Binary.Scalar (e i)}

theorem entryEval (hf : Degree x f) (hl : Degree x l) (hm : PT x m)
    (D : Coordinates x (fun i ↦ Listing.bits (l i)) e c)
    (hfl : ∀ i, f i*m i = l i) (ha : PF x a) (hθ : PF x θ)
    (hu : PT x (fun i ↦ (u i).val)) (hv : PT x (fun i ↦ (v i).val)) :
    PF x (fun i ↦ Pencils.entry (Binary.Scalar (f i)) (.bits (l i)) (a i) (θ i) (u i) (v i)) := by
  have hdu := dualEval hf hl hm hfl ha (u := u) hu
  have hdv := dualEval hf hl hm hfl ha (u := v) hv
  have hu' := D.send id (PT.input x) _ hdu.pl
  have hv' := hθ.mul (D.send id (PT.input x) _ hdv.pl) D.target
  unfold Pencils.entry
  refine PF.sumFin _ D.target hm ?_
  intro J y r hr t ht
  have E := D.target.pull r hr
  have hk := ((trace_card hf).pull r hr).pow ht ((trace_size hl hfl).pull r hr)
    (fun j ↦ Nat.pow_le_pow_right (by rw [Binary.card]; positivity) (t j).isLt.le)
  exact ((hu'.pull r hr).pow hk E).mul ((hv'.pull r hr).pow hk E) E

variable [∀ i, NeZero (f i)] [∀ i, Algebra (Binary.Scalar (f i)) (Binary.Scalar (e i))]
  {z : ∀ i, Binary.Scalar (f i)}

theorem nodeEval (hf : Degree x f) (hl : Degree x l) (hm : PT x m)
    (D : Coordinates x (fun i ↦ Listing.bits (l i)) e c)
    (C : Coordinates x (fun i ↦ Listing.bits (f i)) e (fun i ↦ 2*m i))
    (hfl : ∀ i, f i*m i = l i) (ha : PF x a) (hθ : PF x θ) (hz : PF x z)
    (hu : PT x (fun i ↦ (u i).val)) (hv : PT x (fun i ↦ (v i).val)) :
    PF x (fun i ↦ atNode (.bits (f i)) (.bits (l i)) (a i) (θ i) (z i) (u i) (v i)) := by
  have hentry := entryEval hf hl hm D hfl ha hθ (u := u) (v := v) hu hv
  have hcoords := C.coefficients hθ hentry
  simp only [atNode, Matrix.of_apply]
  refine PF.sumFin _ hf C.length ?_
  intro J y r hr t ht
  have F := hf.pull r hr
  have ht' := (hcoords.pull r hr).digit (t := t) F.size (C.size.pull r hr) ht
  exact ht'.pf.mul ((hz.pull r hr).pow ht F) F

end ExplicitRIP.Bounded.PencilWord

#print axioms ExplicitRIP.Bounded.PencilWord.dualEval
#print axioms ExplicitRIP.Bounded.PencilWord.entryEval
#print axioms ExplicitRIP.Bounded.PencilWord.nodeEval
