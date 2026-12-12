import RipScale

/-! # Boolean sign tables and their common row normalization -/

namespace ExplicitRIP.RipSize.Algorithm

abbrev Signs (m n : ℕ) := Fin m → Fin n → Bool

abbrev BaseSigns (j E : ℕ) := Signs (2^rowBits j E) (2^colBits j E)

/-- True denotes the positive sign. The square root is used only in proofs. -/
noncomputable def entry (m : ℕ) (b : Bool) : ℂ :=
  if b then ((Real.sqrt (m:ℝ):ℂ))⁻¹ else -((Real.sqrt (m:ℝ):ℂ))⁻¹

noncomputable def normalize {m n : ℕ} (A : Signs m n) (i : Fin m) (k : Fin n) : ℂ :=
  entry m (A i k)

end ExplicitRIP.RipSize.Algorithm
