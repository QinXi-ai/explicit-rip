import ReferenceFieldRing

/-! # Testing independence of a list of columns over the two-element field

The input is a linear map on words. At each step we take the next column,
choose a nonzero coordinate and use it to eliminate that coordinate from
the remaining columns. Each pivot and each intermediate word is tabulated
so a later coordinate access does not replay the elimination.
-/

namespace ExplicitRIP.RipSize.Algorithm.Binary.Reference

variable {n : ℕ}

/-- Each column is materialized before the next elimination step. -/
abbrev Column (n : ℕ) := Vector (ZMod 2) n

def pack (x : Word n) : Column n := Vector.ofFn x

def unpack (v : Column n) : Word n := fun i ↦ v[i.val]

lemma unpack_pack (x : Word n) : unpack (pack x) = x := by
  funext i
  simp [pack, unpack]

def basis (i : Fin n) : Word n := Pi.single i 1

private def project (p : Word n) (j : Fin n) : Module.End (ZMod 2) (Word n) where
  toFun x := x - x j • p
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, add_sub_add_comm]
  map_smul' c x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_sub, smul_eq_mul, mul_smul]

private lemma project_apply (p x : Word n) (j : Fin n) :
    project p j x = x - x j • p := rfl

private def eliminate (p : Column n) (j : Fin n) (x : Column n) : Column n :=
  pack (project (unpack p) j (unpack x))

/-- Test the selected columns of a binary linear map by Gaussian elimination. -/
def independent : List (Fin n) → (Fin n → Column n) → Bool
  | [], _ => true
  | i :: is, columns =>
    let p := columns i
    match (List.finRange n).find? (fun j ↦ decide (unpack p j = 1)) with
    | none => false
    | some j => independent is (fun k ↦ eliminate p j (columns k))

/-- Coefficients outside the column list vanish. -/
def Supported (is : List (Fin n)) (x : Word n) : Prop :=
  ∀ k, k ∉ is → x k = 0

def TrivialKernel (is : List (Fin n)) (f : Module.End (ZMod 2) (Word n)) : Prop :=
  ∀ x, Supported is x → f x = 0 → x = 0

private lemma pivot_iff {is : List (Fin n)} {i j : Fin n}
    {f : Module.End (ZMod 2) (Word n)} (hi : i ∉ is) (hp : f (basis i) j = 1) :
    TrivialKernel (i :: is) f ↔ TrivialKernel is ((project (f (basis i)) j).comp f) := by
  constructor
  · intro h x hx hy
    rw [LinearMap.comp_apply, project_apply, ← map_smul f, ← map_sub] at hy
    have hz := h _ (by
      intro k hk
      simp only [List.mem_cons, not_or] at hk
      simp [hx k hk.2, basis, Pi.single_eq_of_ne hk.1]) hy
    have hc : f x j = 0 := by
      simpa [hx i hi, basis] using congrFun hz i
    simpa [hc] using hz
  · intro h x hx hy
    have hs : Supported is (x - x i • basis i) := by
      intro k hk
      by_cases he : k = i
      · subst k
        simp [basis]
      · have hz := hx k (by simp [he, hk])
        simp [basis, hz, Pi.single_eq_of_ne he]
    have hproj : project (f (basis i)) j (f (basis i)) = 0 := by
      rw [project_apply, hp, one_smul, sub_self]
    have hy' : ((project (f (basis i)) j).comp f) (x - x i • basis i) = 0 := by
      rw [LinearMap.comp_apply, map_sub, map_smul, hy, map_sub, map_zero, map_smul,
        hproj, smul_zero, sub_self]
    have hz := sub_eq_zero.mp (h _ hs hy')
    have hc : x i = 0 := by
      have hpc : x i • f (basis i) = 0 := by rw [← map_smul f, ← hz, hy]
      simpa [hp] using congrFun hpc j
    simpa [hc] using hz

theorem independent_iff (is : List (Fin n)) (h : is.Nodup)
    (f : Module.End (ZMod 2) (Word n)) :
    independent is (fun i ↦ pack (f (basis i))) = true ↔ TrivialKernel is f := by
  induction is generalizing f with
  | nil =>
    rw [independent, eq_self, true_iff]
    intro x hx _
    exact funext fun i ↦ hx i (by simp)
  | cons i is ih =>
    obtain ⟨hi, htail⟩ := List.nodup_cons.mp h
    simp only [independent, eliminate, unpack_pack]
    split
    · rename_i he
      have hz : f (basis i) = 0 := by
        funext j
        exact (bit_cases _).resolve_right fun h1 ↦
          List.find?_eq_none.mp he j (List.mem_finRange j) (decide_eq_true h1)
      refine iff_of_false (by decide) fun hk ↦ ?_
      have hs : Supported (i :: is) (basis i) := by
        intro k hmem
        exact Pi.single_eq_of_ne (fun hki ↦ hmem (List.mem_cons.mpr (.inl hki))) _
      have heq := congrFun (hk _ hs hz) i
      simp [basis] at heq
    · rename_i j he
      have hs := List.find?_some he
      have hp : f (basis i) j = 1 := of_decide_eq_true hs
      exact (ih htail _).trans (pivot_iff hi hp).symm

end ExplicitRIP.RipSize.Algorithm.Binary.Reference

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.independent_iff
