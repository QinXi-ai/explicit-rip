import BasicEnumeration
import ReferenceSampler
import RipSolution

/-! # A direct exhaustive evaluator for the prescribed-column family

The exhaustively scanned frame, the two stored pencils and the sampler
field library give exactly the previously certified signs. The theorem
also bounds the number of cases in the finite search domains. Converting
these counts to a bit bound is a separate argument in Appendix F.
-/

open Filter ExplicitRIP.Statement ExplicitRIP.Geometry
open ExplicitRIP.Slope.Algorithm

namespace ExplicitRIP.RipSize.Algorithm.Direct

section
variable {j E : ℕ} [NeZero j] [NeZero E] (a : Admissible j E)

/-- Compute only the two requested nodes. -/
def color (g : Scalar j) (s : FirstSeed j) (τ : SecondSeed j) (x : V (Scalar j) (m j E)) :
    Mtx (Scalar j) (m j E) :=
  let c := Slope.Algorithm.first preparedLibrary 4459 (batch j) (n₀ j E) s (restriction a g x)
  let t := Slope.Algorithm.second preparedLibrary 4459 (batch j) (n₀ j E) τ (longIndex a x)
  (Cost.firstPlan a).read c + (Cost.secondPlan a).read t

omit [NeZero E] in
theorem color_eq (g : Scalar j) (s : FirstSeed j) (τ : SecondSeed j) :
    color a g s τ = colorMatrix a g s τ := by
  funext x
  rw [color,preparedLibrary_eq,Cost.firstPlan_eq,Cost.secondPlan_eq]
  rfl

def bit (p : BaseRow j E) (i : BaseCol j E) : Bool :=
  let g := i.1
  let s := i.2.1
  let τ := i.2.2.1
  let A := (BruteFrame.generate j).1
  timesSign (FrameTables.bit j A g s τ p.1 i.2.2.2.2)
    (Binary.atomBit (mod_size a) g (color a g s τ) p.2 i.2.2.2.1)

theorem bit_eq (p : BaseRow j E) (i : BaseCol j E) : bit a p i = rawBit a p i := by
  simp only [bit, BruteFrame.generate_eq, color_eq]
  rfl

end

def signs (j E : ℕ) : BaseSigns j E :=
  if a : Admissible j E then
    letI : NeZero j := ⟨a.pos.ne'⟩
    letI : NeZero E := ⟨a.E_pos.ne'⟩
    fun r k ↦ bit a ((rowIndex a).symm r) ((colIndex a).symm k)
  else fun _ _ ↦ true

theorem signs_eq (j E : ℕ) : signs j E = base j E := by
  unfold signs base
  split
  · rename_i a
    let : NeZero j := ⟨a.pos.ne'⟩
    let : NeZero E := ⟨a.E_pos.ne'⟩
    funext r k
    exact bit_eq a _ _
  · rfl

def table (n : ℕ) : Fin (Slow.rows multiplier n) → Fin n → Bool :=
  Slow.byColumns multiplier n (signs (Slow.level n) (Slow.exponent multiplier n))

theorem table_eq : table = Slow.fromColumns := by
  funext n
  rw [table,signs_eq,Slow.fromColumns]

/-- A single family suffices for Problem 9. All entries are dyadic.
The cubic inequality concerns case counts and arithmetic call counts.
It does not count each case as one bit operation. -/
theorem direct_answer :
    (2/3:ℝ) < 640077/960100 ∧
    Dyadic (Slow.rows multiplier) table ∧
    (∃ C : ℝ, 0 < C ∧
      Guarantee (Real.log ∘ Real.log) C (Slow.rows multiplier) id Slow.order table) ∧
    ∀ᶠ n : ℕ in atTop,
      let j := Slow.level n
      let E := Slow.exponent multiplier n
      Admissible j E ∧ Enumeration.domains j E ≤ (Slow.rows multiplier n)^3 := by
  rw [table_eq]
  obtain ⟨hg,_,hd,C,hC,_,_,_,h⟩ := answer
  exact ⟨hg,hd,⟨C,hC,h⟩, Enumeration.selected.mono fun _ hx ↦ ⟨hx.1,hx.2.2⟩⟩

end ExplicitRIP.RipSize.Algorithm.Direct

#print axioms ExplicitRIP.RipSize.Algorithm.Direct.color_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Direct.bit_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Direct.signs_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Direct.table
#print axioms ExplicitRIP.RipSize.Algorithm.Direct.table_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Direct.direct_answer
