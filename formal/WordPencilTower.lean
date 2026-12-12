import WordPencilDescent
import PencilAlgorithmSizes

/-! # Programs for the selected binary tower

The embedding from the node field into the largest field is the prescribed
composite. Choosing a different embedding could change the output bits.
-/

open ExplicitRIP.RipSize.Algorithm ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.Bounded.PencilWord

variable {I : Type} {x k f l d m n : I → ℕ} {z : ∀ i, Fin (2 ^ f i)}
  {u v : ∀ i, Fin (d i)}

theorem binaryEval [∀ i, NeZero (k i)] [∀ i, NeZero (f i)] [∀ i, NeZero (l i)]
    (hk : Degree x k) (hf : Degree x f) (hl : Degree x l) (hm : PT x m) (hn : PT x n)
    (hd : ∀ i, d i = m i*n i) (hkn : ∀ i, k i*n i = f i) (hfl : ∀ i, f i*m i = l i)
    (hz : PT x (fun i ↦ (z i).val)) (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) :
    PF x (fun i ↦ binaryFamily (hd i) (hkn i) (hfl i) (z i) (u i) (v i)) := by
  have hkl (i) : k i * d i = l i := by
    rw [hd, mul_comm (m i), ← mul_assoc, hkn, hfl]
  have hfe (i) : f i * (2*m i) = 2*l i := by rw [mul_left_comm, hfl]
  have h₁ (i) : k i ∣ f i := ⟨n i, (hkn i).symm⟩
  have h₂ (i) : f i ∣ l i := ⟨m i, (hfl i).symm⟩
  have h₃ (i) : l i ∣ 2*l i := dvd_mul_left _ _
  let : ∀ i, Algebra (Binary.Scalar (k i)) (Binary.Scalar (f i)) :=
    fun i ↦ (inclusion (h₁ i)).toAlgebra
  let : ∀ i, Algebra (Binary.Scalar (f i)) (Binary.Scalar (l i)) :=
    fun i ↦ (inclusion (h₂ i)).toAlgebra
  let : ∀ i, Algebra (Binary.Scalar (l i)) (Binary.Scalar (2*l i)) :=
    fun i ↦ (inclusion (h₃ i)).toAlgebra
  let : ∀ i, Algebra (Binary.Scalar (f i)) (Binary.Scalar (2*l i)) :=
    fun i ↦ Algebra.compHom _ (algebraMap (Binary.Scalar (f i)) (Binary.Scalar (l i)))
  have he := double hl
  have C₁ := Coordinates.binary hk hf hn hkn
    (fun r hr _ h ↦ includeEval (hk.pull r hr) (hf.pull r hr) (fun j ↦ h₁ (r j)) h)
  have C₂ := Coordinates.binary hf hl hm hfl
    (fun r hr _ h ↦ includeEval (hf.pull r hr) (hl.pull r hr) (fun j ↦ h₂ (r j)) h)
  have C₃ := Coordinates.binary hl he (PT.const x 2) (fun _ ↦ mul_comm _ _)
    (fun r hr _ h ↦ includeEval (hl.pull r hr) (he.pull r hr) (fun j ↦ h₃ (r j)) h)
  have C₄ := Coordinates.binary hf he ((PT.const x 2).mul hm) hfe
    (fun r hr _ h ↦ C₃.send r hr _ (C₂.send r hr _ h.pl).pl)
  have D : Descent x k f d m n :=
    ⟨hk, hm, vector_size hl hkl, vector_size hl hfl, hd, hkn, C₁⟩
  have hz' := PF.decode (s := f) (t := z) hz
  refine D.lowerEval (u := u) (v := v)
    (fun i ↦ atNode (.bits (f i)) (.bits (l i))
      (generator (Binary.Scalar (f i)) (m i) (.bits (l i)))
      (generator (Binary.Scalar (f i)) (2*m i) (.bits (2*l i))) ((Binary.code (f i)).symm (z i)))
    ?_ hu hv
  intro J y r hr a b ha hb
  exact nodeEval (hf.pull r hr) (hl.pull r hr) (hm.pull r hr)
    (C₃.pull r hr) (C₄.pull r hr) (fun j ↦ hfl (r j))
    (C₂.select.pull r hr) (C₄.select.pull r hr) (hz'.pull r hr) (u := a) (v := b) ha hb

theorem chooseEval (hk : Degree x k) (hf : Degree x f) (hl : Degree x l)
    (hm : PT x m) (hd : PT x d)
    (h : ∀ i, 0 < k i ∧ 0 < f i ∧ 0 < l i ∧ d i = m i*(d i/m i) ∧
      k i*(d i/m i) = f i ∧ f i*m i = l i)
    (hz : PT x (fun i ↦ (z i).val)) (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) :
    PF x (fun i ↦ choosePencil (k i) (f i) (l i) (m i) (d i) (z i) (u i) (v i)) := by
  let : ∀ i, NeZero (k i) := fun i ↦ ⟨(h i).1.ne'⟩
  let : ∀ i, NeZero (f i) := fun i ↦ ⟨(h i).2.1.ne'⟩
  let : ∀ i, NeZero (l i) := fun i ↦ ⟨(h i).2.2.1.ne'⟩
  refine (binaryEval hk hf hl hm (hd.div hm) (fun i ↦ (h i).2.2.2.1)
    (fun i ↦ (h i).2.2.2.2.1) (fun i ↦ (h i).2.2.2.2.2)
    (u := u) (v := v) (z := z) hz hu hv).congr ?_
  intro i
  rw [choosePencil, dite_eq_left (h i)]

end ExplicitRIP.Bounded.PencilWord

#print axioms ExplicitRIP.Bounded.PencilWord.binaryEval
#print axioms ExplicitRIP.Bounded.PencilWord.chooseEval
