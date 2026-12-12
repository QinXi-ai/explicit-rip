import RestrictedEnergy

/-! # Tests on entire cosets and commuting pullbacks -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Plane (K : Type) (m : ℕ) := V K m × V K m

def intercept (t : K) (x : Plane K m) : V K m := x.1 - t • x.2

def move (t : K) (u : V K m) (x : Plane K m) : Plane K m :=
  (x.1 + t • u, x.2 + u)

def foliation (t : K) : Plane K m ≃ Plane K m where
  toFun x := (x.1+t • x.2,x.2)
  invFun x := (intercept t x,x.2)
  left_inv x := by simp [intercept]
  right_inv x := by simp [intercept]

def lineSlice (t : K) (p : V K m) (f : Plane K m → E) (w : V K m) : E :=
  f (p+t • w,w)

omit [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] in
lemma intercept_move (s t : K) (u : V K m) (x : Plane K m) :
    intercept s (move t u x) = intercept s x + (t-s) • u := by
  simp only [intercept, move, smul_add, sub_smul]
  abel

omit [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] in
lemma move_comm (s t : K) (u v : V K m) (x : Plane K m) :
    move s v (move t u x) = move t u (move s v x) := by
  simp only [move, Prod.mk.injEq]
  exact ⟨add_right_comm _ _ _, add_right_comm _ _ _⟩

def phaseCoeff (U : Submodule K (V K m)) (t : K) (y : V K m) (z : Freq U × U) : ℂ :=
  (Fintype.card U : ℂ)⁻¹ * χ (t⁻¹ * (z.1 z.2 + ((z.2 : V K m) ⬝ᵥ y)))

/-- The restricted Fourier multiplier in the original plane coordinates. -/
def testProj (U : Submodule K (V K m)) (t : K) (y : V K m)
    (D : V K m → Finset (Freq U)) : (Plane K m → E) →ₗ[ℂ] (Plane K m → E) where
  toFun f x := ∑ z ∈ D (intercept t x) ×ˢ (univ : Finset U),
    phaseCoeff U t y z • f (move t z.2 x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_sum, smul_comm c]

omit [DecidableEq K] in
lemma testProj_apply (U : Submodule K (V K m)) (t : K) (y : V K m)
    (D : V K m → Finset (Freq U)) (f : Plane K m → E) (x : Plane K m) :
    testProj U t y D f x =
      ∑ z ∈ D (intercept t x) ×ˢ (univ : Finset U),
        phaseCoeff U t y z • f (move t z.2 x) := rfl

omit [DecidableEq K] in
lemma testProj_line (U : Submodule K (V K m)) (t : K) (y p : V K m)
    (D : V K m → Finset (Freq U)) (f : Plane K m → E) :
    lineSlice t p (testProj U t y D f) =
      fun w ↦ ∑ r ∈ D p, freqAverage U t y r (lineSlice t p f) w := by
  funext w
  simp only [lineSlice, testProj_apply, intercept, add_sub_cancel_right, sum_product,
    phaseCoeff, move, freqAverage, smul_sum, smul_smul, smul_add, add_assoc]

omit [DecidableEq K] in
theorem testProj_multiplier (ht : t ≠ 0) (U : Submodule K (V K m))
    (y p X : V K m) (D : V K m → Finset (Freq U)) (f : Plane K m → E) :
    lineFourier t y (lineSlice t p (testProj U t y D f)) X =
      if resFreq U X ∈ D p then lineFourier t y (lineSlice t p f) X else 0 := by
  rw [testProj_line]
  have he (S : Finset (Freq U)) (g : Freq U → V K m → E) :
      lineFourier t y (fun w ↦ ∑ r ∈ S, g r w) X =
        ∑ r ∈ S, lineFourier t y (g r) X := by
    simp only [lineFourier, smul_sum]
    rw [sum_comm]
  rw [he (D p) (fun r ↦ freqAverage U t y r (lineSlice t p f))]
  simp only [freqAverage_multiplier ht, sum_ite_eq]

/-- A list assignment is constant on every coset, including at absent lines. -/
def OnCosets {α : Type*} (B : Submodule K (V K m)) (D : V K m → α) : Prop :=
  ∀ p u, u ∈ B → D (p + u) = D p

omit [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] in
lemma OnCosets.fixed {α : Type*} {B U : Submodule K (V K m)} {D : V K m → α}
    (h : OnCosets B D) (hUB : U ≤ B) (s t : K) (u : U) (x : Plane K m) :
    D (intercept s (move t u x)) = D (intercept s x) := by
  rw [intercept_move, h _ _ (B.smul_mem _ (hUB u.property))]

omit [DecidableEq K] in
theorem testProj_commute {B U U' : Submodule K (V K m)}
    {D : V K m → Finset (Freq U)} {D' : V K m → Finset (Freq U')}
    (hUB : U ≤ B) (hU'B : U' ≤ B) (h : OnCosets B D) (h' : OnCosets B D')
    (s t : K) (y : V K m) (f : Plane K m → E) :
    testProj U s y D (testProj U' t y D' f) =
      testProj U' t y D' (testProj U s y D f) := by
  funext x
  simp only [testProj_apply, h.fixed hU'B, h'.fixed hUB, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ ?_
  rw [move_comm, smul_comm]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.testProj_multiplier
#print axioms ExplicitRIP.Geometry.testProj_commute
