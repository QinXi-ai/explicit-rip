import WordPencilTrace
import WordPencilIndices

/-! # The descent to the ground field

We compute one adjoint column and one row of a matrix-vector product.
Neither a complete matrix nor a tuple of matrices is encoded in the state.
-/

open ExplicitRIP.RipSize.Algorithm ExplicitRIP.RipSize.Algorithm.Pencils
open scoped Matrix

namespace ExplicitRIP.Bounded.PencilWord

variable {I J : Type}

structure Descent (x k f d m n : I → ℕ) [∀ i, NeZero (k i)] [∀ i, NeZero (f i)]
    [∀ i, Algebra (Binary.Scalar (k i)) (Binary.Scalar (f i))] : Prop where
  ground : Degree x k
  rows : PT x m
  groundSize : PT x (fun i ↦ (2 ^ k i) ^ d i)
  nodeSize : PT x (fun i ↦ (2 ^ f i) ^ m i)
  length : ∀ i, d i = m i * n i
  dim : ∀ i, k i*n i = f i
  coord : Coordinates x (fun i ↦ Listing.bits (k i)) f n

namespace Descent

variable {x k f d m n : I → ℕ} {y : J → ℕ} [∀ i, NeZero (k i)] [∀ i, NeZero (f i)]
  [∀ i, Algebra (Binary.Scalar (k i)) (Binary.Scalar (f i))]

theorem pull (D : Descent x k f d m n) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    Descent y (fun j ↦ k (r j)) (fun j ↦ f (r j)) (fun j ↦ d (r j))
      (fun j ↦ m (r j)) (fun j ↦ n (r j)) :=
  ⟨D.ground.pull r hr, D.rows.pull r hr, D.groundSize.pull r hr, D.nodeSize.pull r hr,
    fun j ↦ D.length (r j), fun j ↦ D.dim (r j), D.coord.pull r hr⟩

def change (D : Descent x k f d m n) (i : I) :
    (Fin (d i) → Binary.Scalar (k i)) ≃ₗ[Binary.Scalar (k i)]
      (Fin (m i) → Binary.Scalar (f i)) :=
  reshape (powerEquiv (.bits (k i)) (generator_ok (.bits (f i)) (degree (D.dim i))))
    (D.length i)

variable {p : ∀ i, Fin (d i) → Binary.Scalar (k i)}
  {z : ∀ i, Fin (m i) → Binary.Scalar (f i)} {u v : ∀ i, Fin (d i)}

theorem changeEval (D : Descent x k f d m n)
    (hp : PL x (fun i ↦ (Listing.bits (k i)).words (d i)) p)
    {t : ∀ i, Fin (m i)} (ht : PT x (fun i ↦ (t i).val)) :
    PF x (fun i ↦ D.change i (p i) (t i)) := by
  simp only [change, reshape_apply]
  refine D.coord.evaluate D.coord.select ?_
  refine PL.vector (fun i ↦ Listing.bits (k i)) _ D.coord.length D.ground.size D.coord.size ?_
  intro J y r hr s hs
  have E := D.pull r hr
  have hst := flatten E.length E.coord.length (u := fun j ↦ t (r j)) (v := s) (ht.pull r hr) hs
  exact (hp.pull r hr).digit (t := fun j ↦ (block (E.length j)).symm (t (r j), s j))
    E.ground.size E.groundSize hst

theorem pairEval (D : Descent x k f d m n)
    (hp : PL x (fun i ↦ (Listing.bits (k i)).words (d i)) p)
    (hz : PL x (fun i ↦ (Listing.bits (f i)).words (m i)) z) :
    PF x (fun i ↦ traceSum (Binary.Scalar (k i)) (n i) (D.change i (p i) ⬝ᵥ z i)) := by
  refine PF.traceSum ?_ _ D.coord.target D.coord.length (trace_card D.ground)
    (trace_size D.coord.target D.dim)
  unfold dotProduct
  refine PF.sumFin _ D.coord.target D.rows ?_
  intro J y r hr t ht
  have E := D.pull r hr
  have hpt := E.changeEval (hp.pull r hr) (t := t) ht
  have hzt := (hz.pull r hr).digit (t := t) E.coord.target.size E.nodeSize ht
  exact hpt.mul hzt.pf E.coord.target

theorem adjointEval (D : Descent x k f d m n) (hv : PT x (fun i ↦ (v i).val)) :
    PL x (fun i ↦ (Listing.bits (f i)).words (m i))
      (fun i ↦ adjoint (.bits (f i)) (n i) (D.change i) (Pi.single (v i) 1)) := by
  unfold adjoint
  refine PL.pick (fun i ↦ (Listing.bits (f i)).words (m i)) _ D.nodeSize ?_ ?_
  · refine PL.vector (fun i ↦ Listing.bits (f i)) _ D.rows D.coord.target.size D.nodeSize ?_
    exact fun r hr _ _ ↦ (PF.zero (D.coord.target.pull r hr)).pl
  · intro J y r hr z hz
    refine PL.all (fun j ↦ (Listing.bits (k (r j))).words (d (r j))) _
      (D.groundSize.pull r hr) ?_
    intro K w b hb p hp
    let R := fun k ↦ r (b k)
    have H := hr.pull b hb
    have E := D.pull R H
    have htr := E.pairEval hp (hz.pull b hb)
    have hpv := hp.digit (t := fun k ↦ v (R k)) E.ground.size E.groundSize (hv.pull R H)
    have hmap := D.coord.send R H _ hpv
    exact (htr.eq hmap).congr fun _ ↦ by rw [dotProduct_single_one]; exact Iff.rfl

theorem lowerEval (D : Descent x k f d m n)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (Binary.Scalar (f i)))
    (hB : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a b : ∀ j, Fin (m (r j))) → PT y (fun j ↦ (a j).val) → PT y (fun j ↦ (b j).val) →
      PF y (fun j ↦ B (r j) (a j) (b j)))
    (hu : PT x (fun i ↦ (u i).val)) (hv : PT x (fun i ↦ (v i).val)) :
    PF x (fun i ↦ lowerMatrix (.bits (f i)) (n i) (D.change i) (B i) (u i) (v i)) := by
  let w := fun i ↦ adjoint (.bits (f i)) (n i) (D.change i) (Pi.single (v i) 1)
  have hw := D.adjointEval (v := v) hv
  let row := fun i ↦ (block (D.length i) (u i)).1
  let col := fun i ↦ (block (D.length i) (u i)).2
  have hr : PT x (fun i ↦ (row i).val) := blockRow D.length D.coord.length (u := u) hu
  have hc : PT x (fun i ↦ (col i).val) := blockCol D.length D.coord.length (u := u) hu
  have hprod : PF x (fun i ↦ (B i *ᵥ w i) (row i)) := by
    refine PF.sumFin (fun i t ↦ B i (row i) t * w i t) D.coord.target D.rows ?_
    intro J y r h t ht
    have F := D.coord.target.pull r h
    have ht' := (hw.pull r h).digit (t := t) F.size (D.nodeSize.pull r h) ht
    exact (hB r h (fun j ↦ row (r j)) t (hr.pull r h) ht).mul ht'.pf F
  exact ((D.coord.coefficients D.coord.select hprod).digit (t := col)
    D.ground.size D.coord.size hc).pf

end Descent
end ExplicitRIP.Bounded.PencilWord

#print axioms ExplicitRIP.Bounded.PencilWord.Descent.changeEval
#print axioms ExplicitRIP.Bounded.PencilWord.Descent.pairEval
#print axioms ExplicitRIP.Bounded.PencilWord.Descent.adjointEval
#print axioms ExplicitRIP.Bounded.PencilWord.Descent.lowerEval
