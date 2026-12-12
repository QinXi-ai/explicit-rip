import PencilCostEmbedding
import PencilAlgorithmTower

/-! # A table-backed embedding interface for the binary tower -/

open ExplicitRIP.RipSize.Algorithm.Pencils
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {k f l r m n : ℕ} [NeZero k] [NeZero f] [NeZero l]

/-- Wrap a verified integer table as a field homomorphism. -/
def tableHom {F E : Type} [Field F] [Field E] {X : Listing F} {Y : Listing E}
    (t : Table X Y) (he : ∃ φ : F →+* E, t.read = (φ : F → E)) : F →+* E where
  toFun := t.read
  map_zero' := by obtain ⟨φ,hφ⟩ := he; rw [hφ]; exact map_zero φ
  map_one' := by obtain ⟨φ,hφ⟩ := he; rw [hφ]; exact map_one φ
  map_add' := by obtain ⟨φ,hφ⟩ := he; rw [hφ]; exact map_add φ
  map_mul' := by obtain ⟨φ,hφ⟩ := he; rw [hφ]; exact map_mul φ

def cachedInclusion (R : Arithmetic (.bits k)) (S : Arithmetic (.bits f)) (hd : k ∣ f) :
    Binary.Scalar k →+* Binary.Scalar f :=
  tableHom (Arithmetic.select R S k) ⟨inclusion hd,
    Arithmetic.read_select R S (scalar_rank k) (by rw [scalar_rank]; exact hd)⟩

theorem cachedInclusion_eq (R : Arithmetic (.bits k)) (S : Arithmetic (.bits f)) (hd : k ∣ f) :
    cachedInclusion R S hd = inclusion hd := by
  apply DFunLike.ext
  intro x
  exact congrFun (Arithmetic.read_select R S (scalar_rank k) (by rw [scalar_rank]; exact hd)) x

/-- The matrix algorithm also accepts any three user-supplied embeddings.
They need only be homomorphisms between the indicated fields. -/
def withMaps (hd : m = r*n) (hk : k*n = f)
    (a : Binary.Scalar k →+* Binary.Scalar f)
    (b : Binary.Scalar f →+* Binary.Scalar l)
    (c : Binary.Scalar l →+* Binary.Scalar (2*l)) :
    Fin (2^f) → Matrix (Fin m) (Fin m) (Binary.Scalar k) :=
  letI := a.toAlgebra
  letI := b.toAlgebra
  letI := c.toAlgebra
  letI : Algebra (Binary.Scalar f) (Binary.Scalar (2*l)) :=
    Algebra.compHom _ (algebraMap (Binary.Scalar f) (Binary.Scalar l))
  fun z ↦ family (.bits k) (.bits f) (.bits l) (.bits (2*l)) hd (degree hk)
    ((Binary.code f).symm z)

theorem withMaps_meets (hd : m = r*n) (hk : k*n = f) (hf : f*r = l)
    (a : Binary.Scalar k →+* Binary.Scalar f)
    (b : Binary.Scalar f →+* Binary.Scalar l)
    (c : Binary.Scalar l →+* Binary.Scalar (2*l))
    (hr : 2 ≤ r) (hsize : 3200000*r ≤ n) {T : ℝ} (hT : 0 ≤ T) (hq : T^3200 = (2:ℝ)^l) :
    Meets T (withMaps hd hk a b c) := by
  let := a.toAlgebra
  let := b.toAlgebra
  let := c.toAlgebra
  let : Algebra (Binary.Scalar f) (Binary.Scalar (2*l)) :=
    Algebra.compHom _ (algebraMap (Binary.Scalar f) (Binary.Scalar l))
  let : IsScalarTower (Binary.Scalar f) (Binary.Scalar l) (Binary.Scalar (2*l)) :=
    .of_algebraMap_eq' rfl
  have he : f*(2*r) = 2*l := by rw [mul_left_comm,hf]
  have hq' : T^3200 = (Fintype.card (Binary.Scalar f) : ℝ)^r := by
    rw [Binary.card,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,hf,hq]
  let B := family (.bits k) (.bits f) (.bits l) (.bits (2*l)) hd (degree hk)
  have h : Meets T B := family_meets (.bits k) (.bits f) (.bits l) (.bits (2*l))
    hd (degree hk) (degree hf) (degree he) hr hsize hT hq'
  refine ⟨fun z ↦ h.1 ((Binary.code f).symm z),fun t ht ↦ ?_⟩
  exact relabel_projection (B := fun z y ↦ t⁻¹ • (B z *ᵥ y)) (Binary.code f).symm (h.2 t ht)

def cachedFamily (hd : m = r*n) (hk : k*n = f) (hf : f*r = l) :
    Fin (2^f) → Matrix (Fin m) (Fin m) (Binary.Scalar k) :=
  let R := Arithmetic.build (.bits k)
  let S := Arithmetic.build (.bits f)
  let U := Arithmetic.build (.bits l)
  let V := Arithmetic.build (.bits (2*l))
  withMaps hd hk
    (cachedInclusion R S ⟨n,hk.symm⟩)
    (cachedInclusion S U ⟨r,hf.symm⟩)
    (cachedInclusion U V (dvd_mul_left l 2))

theorem cachedFamily_eq (hd : m = r*n) (hk : k*n = f) (hf : f*r = l) :
    cachedFamily hd hk hf = binaryFamily hd hk hf := by
  unfold cachedFamily
  simp only [cachedInclusion_eq]
  rfl

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.cachedInclusion_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.withMaps_meets
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.cachedFamily_eq
