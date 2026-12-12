import PencilCostNode
import PencilCostMaps
import PencilCostGround

/-! # A prepared node evaluator with the same output as the binary pencil -/

open Module ExplicitRIP.RipSize.Algorithm.Pencils
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Cost

/-- The four stored objects are concrete arrays of integer codes. -/
structure NodePlan {K F : Type} [Field F] (W : Listing K) (X : Listing F) (m r : ℕ) where
  arithmetic : Arithmetic X
  columns : Table (indices m) (X.words r)
  back : Table (X.words r) (W.words m)
  polys : Table (pairs (indices r) (indices r)) (X.words (2*r))

def NodePlan.read {K F : Type} [Field F] {W : Listing K} {X : Listing F} {m r : ℕ}
    (t : NodePlan W X m r) (z : F) : Matrix (Fin m) (Fin m) K :=
  let B := t.arithmetic.values t.polys z
  Matrix.of fun i j ↦ t.back.read (fun p ↦ t.arithmetic.inner (B p) (t.columns.read j)) i

theorem NodePlan.size {K F : Type} [Field F] [Fintype F] {W : Listing K} {X : Listing F}
    {m r : ℕ} (t : NodePlan W X m r) :
    t.arithmetic.plus.codes.toArray.size + t.arithmetic.times.codes.toArray.size +
      t.columns.codes.toArray.size + t.back.codes.toArray.size + t.polys.codes.toArray.size =
      2*(Fintype.card F)^2 + m + (Fintype.card F)^r + r^2 := by
  have h : X.size = Fintype.card F :=
    ((Fintype.card_congr X.index).trans (Fintype.card_fin _)).symm
  rw [Arithmetic.size,Vector.size_toArray,Vector.size_toArray,Vector.size_toArray]
  change _ + m + X.size^r + r*r = _
  rw [h,sq r]

section

variable {K F L E : Type} [Field K] [Fintype K] [DecidableEq K] [Field F] [Fintype F]
  [DecidableEq F] [Field L] [Fintype L] [DecidableEq L] [Field E] [Fintype E] [DecidableEq E]
  [Algebra K F] [Algebra F L] [Algebra F E] [Algebra L E]
  {X : Listing F} {Y : Listing L} {Z : Listing E}
  (W : Listing K) (S : Arithmetic X) (U : Arithmetic Y) (V : Arithmetic Z)
  {m r n : ℕ} (hd : m = r*n) (hn : finrank K F = n)

/-- Prepare the coordinate maps and polynomial entries before a node is given. -/
def plan : NodePlan W X m r :=
  let P := reshape (S.asEquiv W hn) hd
  let G := table (indices m) (X.words r) fun j ↦ S.column n P j
  let back := table (X.words r) (W.words m) P.symm
  let a := U.origin X r
  let θ := V.origin X (2*r)
  ⟨S,G,back,Arithmetic.polynomialTable U V X r a θ⟩

def prepared : F → Matrix (Fin m) (Fin m) K := (plan W S U V hd hn).read

theorem prepared_eq : prepared W S U V hd hn = family W X Y Z hd hn := by
  funext z
  ext i j
  have he := Arithmetic.nodes_eq S U V r z
  unfold Arithmetic.nodes at he
  simp only [prepared,plan,NodePlan.read,read_table,Arithmetic.asEquiv_eq,Arithmetic.inner_eq,
    Arithmetic.column_eq,he,family,lowerMatrix,Matrix.of_apply]
  rfl

end

variable {k f l r m n : ℕ} [NeZero k] [NeZero f] [NeZero l]
  (hd : m = r*n) (hk : k*n = f)

def planWithMaps
    (S : Arithmetic (.bits f)) (U : Arithmetic (.bits l)) (V : Arithmetic (.bits (2*l)))
    (a : Binary.Scalar k →+* Binary.Scalar f)
    (b : Binary.Scalar f →+* Binary.Scalar l)
    (c : Binary.Scalar l →+* Binary.Scalar (2*l)) :
    NodePlan (.bits k) (.bits f) m r :=
  letI := a.toAlgebra
  letI := b.toAlgebra
  letI := c.toAlgebra
  letI : Algebra (Binary.Scalar f) (Binary.Scalar (2*l)) :=
    Algebra.compHom _ (algebraMap (Binary.Scalar f) (Binary.Scalar l))
  plan (.bits k) S U V hd (degree hk)

def prepareWithMaps
    (S : Arithmetic (.bits f)) (U : Arithmetic (.bits l)) (V : Arithmetic (.bits (2*l)))
    (a : Binary.Scalar k →+* Binary.Scalar f)
    (b : Binary.Scalar f →+* Binary.Scalar l)
    (c : Binary.Scalar l →+* Binary.Scalar (2*l)) :
    Fin (2^f) → Matrix (Fin m) (Fin m) (Binary.Scalar k) :=
  let B := planWithMaps hd hk S U V a b c
  fun z ↦ B.read ((Binary.code f).symm z)

theorem prepareWithMaps_eq
    (S : Arithmetic (.bits f)) (U : Arithmetic (.bits l)) (V : Arithmetic (.bits (2*l)))
    (a : Binary.Scalar k →+* Binary.Scalar f)
    (b : Binary.Scalar f →+* Binary.Scalar l)
    (c : Binary.Scalar l →+* Binary.Scalar (2*l)) :
    prepareWithMaps hd hk S U V a b c = withMaps hd hk a b c := by
  unfold prepareWithMaps planWithMaps withMaps
  simp only [← prepared.eq_def,prepared_eq]

/-- The four arithmetic tables are shared by all three embeddings and
the prepared polynomial evaluator. -/
def binaryPlan (hf : f*r = l) : NodePlan (.bits k) (.bits f) m r :=
  let R := Arithmetic.buildWords k
  let S := Arithmetic.buildWords f
  let U := Arithmetic.buildWords l
  let V := Arithmetic.buildWords (2*l)
  planWithMaps hd hk S U V
    (cachedInclusion R S ⟨n,hk.symm⟩)
    (cachedInclusion S U ⟨r,hf.symm⟩)
    (cachedInclusion U V (dvd_mul_left l 2))

def preparedBinary (hf : f*r = l) :
    Fin (2^f) → Matrix (Fin m) (Fin m) (Binary.Scalar k) :=
  let B := binaryPlan hd hk hf
  fun z ↦ B.read ((Binary.code f).symm z)

theorem preparedBinary_eq (hf : f*r = l) :
    preparedBinary hd hk hf = binaryFamily hd hk hf := by
  unfold preparedBinary binaryPlan
  simp only [cachedInclusion_eq]
  exact prepareWithMaps_eq hd hk (Arithmetic.buildWords f) (Arithmetic.buildWords l)
    (Arithmetic.buildWords (2*l)) (inclusion ⟨n,hk.symm⟩) (inclusion ⟨r,hf.symm⟩)
    (inclusion (dvd_mul_left l 2))

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.NodePlan.size
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.prepared_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.prepareWithMaps_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.preparedBinary_eq
