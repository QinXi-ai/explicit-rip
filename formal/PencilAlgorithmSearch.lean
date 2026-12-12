import RipAlgorithmField

/-! # Ordered finite searches and power coordinates for the two pencils -/

open Finset Module

namespace ExplicitRIP.RipSize.Algorithm.Pencils

/-- A prescribed order, independent of all subsequent searches. -/
structure Listing (A : Type) where
  size : ℕ
  index : A ≃ Fin size

namespace Listing
variable {A : Type}

def words (X : Listing A) (n : ℕ) : Listing (Fin n → A) :=
  ⟨X.size^n, (Equiv.arrowCongr (Equiv.refl _) X.index).trans finFunctionFinEquiv⟩

def bits (n : ℕ) : Listing (Binary.Scalar n) := ⟨_,Binary.code n⟩

def prime : Listing (ZMod 2) := ⟨2,(ZMod.finEquiv 2).symm.toEquiv⟩

def all (X : Listing A) := (List.finRange X.size).map X.index.symm

theorem all_length [Fintype A] (X : Listing A) : X.all.length = Fintype.card A := by
  simp [all, Fintype.card_congr X.index]

lemma mem_all (X : Listing A) (x : A) : x ∈ X.all :=
  List.mem_map.mpr ⟨X.index x, List.mem_finRange _, X.index.symm_apply_apply x⟩

variable [Zero A] (X : Listing A) (p : A → Prop) [DecidablePred p]

def pick : A := (X.all.find? (fun a ↦ decide (p a))).getD 0

theorem pick_spec (h : ∃ x, p x) : p (X.pick p) := by
  unfold pick
  cases he : X.all.find? (fun a ↦ decide (p a)) with
  | none =>
    obtain ⟨x,hx⟩ := h
    exact ((List.find?_eq_none.mp he) x (X.mem_all x) (decide_eq_true hx)).elim
  | some x =>
    have hx := List.find?_some he
    exact of_decide_eq_true hx

theorem pick_eq {x : A} (hx : p x) (hu : ∀ y, p y → y = x) : X.pick p = x :=
  hu _ (X.pick_spec p ⟨x,hx⟩)

end Listing

variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Expansion of an n-tuple of coefficients using powers of a. -/
def value (a : F) (v : Fin n → K) := ∑ i, v i • a^i.val

lemma value_single (a : F) (i : Fin n) :
    value a (Pi.single i (1:K)) = a^i.val := by
  rw [value, sum_eq_single i]
  · simp
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, zero_smul]
  · simp

def Generates (K : Type) [Field K] [Algebra K F] (n : ℕ) (a : F) : Prop :=
  (∀ x y : Fin n → K, value a x = value a y → x = y) ∧
  ∀ z : F, ∃ x : Fin n → K, value a x = z

variable [Fintype K] [DecidableEq K] [Fintype F] [DecidableEq F]

instance (a : F) : Decidable (Generates K n a) := by
  unfold Generates
  infer_instance

def generator (K : Type) [Field K] [Algebra K F] [Fintype K] [DecidableEq K]
    (n : ℕ) (Y : Listing F) := Y.pick (Generates K n)

def expand (X : Listing K) (n : ℕ) (a z : F) :=
  (X.words n).pick fun v ↦ value a v = z

omit [DecidableEq K] [DecidableEq F] in
theorem exists_generator (hn : finrank K F = n) : ∃ a : F, Generates K n a := by
  let pb := Field.powerBasisOfFiniteOfSeparable K F
  let b := pb.basis.reindex (finCongr (pb.finrank.symm.trans hn))
  have he (v : Fin n → K) : value pb.gen v = b.equivFun.symm v := by
    rw [Basis.equivFun_symm_apply,value]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show b i = pb.gen^i.val by unfold b; rw [Basis.reindex_apply,pb.basis_eq_pow]; rfl]
  refine ⟨pb.gen, fun x y h ↦ b.equivFun.symm.injective ?_, fun z ↦ ⟨b.equivFun z, ?_⟩⟩
  · rwa [← he,← he]
  · rw [he,LinearEquiv.symm_apply_apply]

theorem generator_ok (Y : Listing F) (hn : finrank K F = n) :
    Generates K n (generator K n Y) := Y.pick_spec _ (exists_generator hn)

variable (X : Listing K) {a : F}
omit [Fintype K] [DecidableEq K] [Fintype F] in
lemma value_expand (ha : Generates K n a) (z : F) : value a (expand X n a z) = z :=
  (X.words n).pick_spec _ (ha.2 z)

omit [Fintype K] [DecidableEq K] [Fintype F] in
lemma expand_value (ha : Generates K n a) (x : Fin n → K) : expand X n a (value a x) = x :=
  ha.1 _ _ (value_expand X ha _)

/-- Unlike a nonconstructive inverse of a bijection, both directions here
compute using the prescribed order. -/
def powerEquiv (ha : Generates K n a) : (Fin n → K) ≃ₗ[K] F where
  toFun := value a
  invFun := expand X n a
  left_inv := expand_value X ha
  right_inv := value_expand X ha
  map_add' := by
    intro x y
    simp only [value,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [value,Pi.smul_apply,smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

/-- The abstract power basis is used only in correctness proofs. -/
noncomputable def powerBasis (ha : Generates K n a) : PowerBasis K F where
  gen := a
  dim := n
  basis := Basis.ofEquivFun (powerEquiv X ha).symm
  basis_eq_pow := by
    intro i
    rw [Basis.coe_ofEquivFun]
    exact value_single a i

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.Listing.pick_spec
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.generator_ok
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.value_expand
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.powerEquiv
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.powerBasis
