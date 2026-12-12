import TracePencil

/-! # Choosing the auxiliary extensions of a finite base field -/

open Module

namespace ExplicitRIP.TracePencil
noncomputable section

/-- A field of any positive relative degree, with its base embedding.
The embedding follows from divisibility of the prime-field degrees. -/
theorem extension_of_degree (F : Type) [Field F] [Finite F] {m : ℕ} (hm : 0 < m) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L), finrank F L = m := by
  obtain ⟨p, hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let := ZMod.algebra F p
  let L := GaloisField p (finrank (ZMod p) F * m)
  have hpos : 0 < finrank (ZMod p) F := Module.finrank_pos
  have hL : finrank (ZMod p) L = finrank (ZMod p) F * m :=
    GaloisField.finrank p (Nat.mul_pos hpos hm).ne'
  have hd : finrank (ZMod p) F ∣ finrank (ZMod p) L := ⟨m, hL⟩
  obtain ⟨g⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  let : Algebra F L := g.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p) F L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨L, inferInstance, inferInstance, inferInstance, Nat.eq_of_mul_eq_mul_left hpos
    ((Module.finrank_mul_finrank (ZMod p) F L).trans hL)⟩

/-- The interpolation data exist for every positive vector length.
No intermediate field, generator or basis is an input to this theorem. -/
theorem exists_realization (F : Type) [Field F] [Fintype F] {m : ℕ} (hm : 0 < m) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra F E),
      finrank F E = 2*m ∧ Nonempty (Realization F E m) := by
  obtain ⟨L, _, _, _, hL⟩ := extension_of_degree F hm
  obtain ⟨E, _, _, _, hE⟩ := extension_of_degree L (by decide : 0 < 2)
  let : Algebra F E := Algebra.compHom E (algebraMap F L)
  let : IsScalarTower F L E := .of_algebraMap_eq' rfl
  have hFE : finrank F E = 2*m := by
    rw [← Module.finrank_mul_finrank F L E, hL, hE, mul_comm]
  exact ⟨E, inferInstance, inferInstance, inferInstance, hFE, ⟨ofTower F L E hL hFE⟩⟩

end
end ExplicitRIP.TracePencil

#print axioms ExplicitRIP.TracePencil.extension_of_degree
#print axioms ExplicitRIP.TracePencil.exists_realization
