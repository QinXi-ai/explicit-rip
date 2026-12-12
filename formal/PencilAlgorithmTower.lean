import PencilAlgorithmEmbedding
import PencilAlgorithmGround
import RipBudgetsPencils

/-! # The binary field tower for one symmetric matrix pencil -/

open Module ExplicitRIP.LineLists
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Pencils

variable {k f l m n d : ℕ} [NeZero k] [NeZero f] [NeZero l]

private lemma div_of_mul {a b c : ℕ} (h : a*b = c) : a ∣ c := ⟨b,h.symm⟩

/-- The four independent word fields are connected by the selected
embeddings. The top embedding from the node field is the composite. -/
def binaryFamily (hd : d = m*n) (hk : k*n = f) (hf : f*m = l) :
    Fin (2^f) → Matrix (Fin d) (Fin d) (Binary.Scalar k) :=
  letI : Algebra (Binary.Scalar k) (Binary.Scalar f) :=
    (inclusion (div_of_mul hk)).toAlgebra
  letI : Algebra (Binary.Scalar f) (Binary.Scalar l) :=
    (inclusion (div_of_mul hf)).toAlgebra
  letI : Algebra (Binary.Scalar l) (Binary.Scalar (2*l)) :=
    (inclusion (dvd_mul_left l 2)).toAlgebra
  letI : Algebra (Binary.Scalar f) (Binary.Scalar (2*l)) :=
    Algebra.compHom _ (algebraMap (Binary.Scalar f) (Binary.Scalar l))
  fun z ↦ family (.bits k) (.bits f) (.bits l) (.bits (2*l)) hd (degree hk)
    ((Binary.code f).symm z)

theorem binary_meets (hd : d = m*n) (hk : k*n = f) (hf : f*m = l)
    (hm : 2 ≤ m) (hsize : 3200000*m ≤ n) {T : ℝ} (hT : 0 ≤ T)
    (hq : T^3200 = (2 : ℝ)^l) : Meets T (binaryFamily hd hk hf) := by
  let : Algebra (Binary.Scalar k) (Binary.Scalar f) :=
    (inclusion (div_of_mul hk)).toAlgebra
  let : Algebra (Binary.Scalar f) (Binary.Scalar l) :=
    (inclusion (div_of_mul hf)).toAlgebra
  let : Algebra (Binary.Scalar l) (Binary.Scalar (2*l)) :=
    (inclusion (dvd_mul_left l 2)).toAlgebra
  let : Algebra (Binary.Scalar f) (Binary.Scalar (2*l)) :=
    Algebra.compHom _ (algebraMap (Binary.Scalar f) (Binary.Scalar l))
  let : IsScalarTower (Binary.Scalar f) (Binary.Scalar l) (Binary.Scalar (2*l)) :=
    .of_algebraMap_eq' rfl
  have he : f*(2*m) = 2*l := by rw [mul_left_comm, hf]
  have hq' : T^3200 = (Fintype.card (Binary.Scalar f) : ℝ)^m := by
    rw [Binary.card,Nat.cast_pow,Nat.cast_ofNat,← pow_mul, hf, hq]
  let B := family (.bits k) (.bits f) (.bits l) (.bits (2*l)) hd (degree hk)
  have h : Meets T B := family_meets (.bits k) (.bits f) (.bits l) (.bits (2*l))
    hd (degree hk) (degree hf) (degree he) hm hsize hT hq'
  refine ⟨fun z ↦ h.1 ((Binary.code f).symm z), fun t ht ↦ ?_⟩
  exact relabel_projection (B := fun z y ↦ t⁻¹ • (B z *ᵥ y)) (Binary.code f).symm (h.2 t ht)

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.binaryFamily
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.binary_meets
