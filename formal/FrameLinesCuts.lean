import FrameLinesMixed

/-! # Exceptional and recorded energies for full group signals -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Assembly
open scoped Classical

namespace ExplicitRIP.Frame
noncomputable section

variable {K S L ι R E : Type} {m : ℕ}
variable {Spt : S → L → V K m → Finset (Plane K m)}

lemma signalSupported.cut [Zero E] {f : Signal K m S L ι R E} (hf : signalSupported Spt f)
    (A : S → L → V K m → Plane K m → Prop) : signalSupported Spt (signalCut A f) := by
  intro r σ y l k x hx
  change (if A r σ y x then planePart f r σ y l k x else 0) = 0
  rw [hf r σ y l k x hx, ite_self]

lemma signalEnergy_nonneg [Fintype K] [Fintype S] [Fintype L] [Fintype ι] [Fintype R]
    [Norm E] (f : Signal K m S L ι R E) : 0 ≤ signalEnergy f := by
  unfold signalEnergy
  positivity

variable [Field K] [Fintype K] [DecidableEq K]
variable {T : Finset K} {g : K} {U : K → Submodule K (V K m)} {b : ℕ} {u δ : ℝ}
variable {cost : S → L → V K m → K × V K m → ℝ}
variable (M : ∀ r σ y, Marks (Spt r σ y) T g U b u δ (cost r σ y))
variable (C : S → L → V K m → Finset (K × V K m))

def specialKeep (a : K) (r : S) (σ : L) (y : V K m) (x : Plane K m) : Prop :=
  a ∈ (M r σ y).exc (C r σ y) x

def normalKeep (a : K) (r : S) (σ : L) (y : V K m) (x : Plane K m) : Prop :=
  ¬specialKeep M C a r σ y x

def recordedKeep (a : K) (r : S) (σ : L) (y : V K m) (x : Plane K m) : Prop :=
  normalKeep M C a r σ y x ∧ a ∈ (M r σ y).recorded x

variable [NormedAddCommGroup E]

theorem split_special (a : K) (f : Signal K m S L ι R E) :
    signalCut (specialKeep M C a) f + signalCut (normalKeep M C a) f = f := by
  funext r σ x l k
  by_cases h : specialKeep M C a r σ x.2.1 (x.1,x.2.2) <;>
    simp [signalCut, normalKeep, h]

theorem split_normal (a : K) (f : Signal K m S L ι R E) :
    signalCut (recordedKeep M C a) f + signalCut (mixedKeep M C a) f =
      signalCut (normalKeep M C a) f := by
  funext r σ x l k
  by_cases h : a ∈ (M r σ x.2.1).recorded (x.1,x.2.2) <;>
    by_cases he : a ∈ (M r σ x.2.1).exc (C r σ x.2.1) (x.1,x.2.2) <;>
    simp [signalCut, recordedKeep, normalKeep, specialKeep, mixedKeep, unrecorded, h, he]

theorem split_signal (a : K) (f : Signal K m S L ι R E) :
    signalCut (specialKeep M C a) f + signalCut (recordedKeep M C a) f +
      signalCut (mixedKeep M C a) f = f := by
  rw [add_assoc, split_normal, split_special]

variable [Fintype S] [Fintype L] [Fintype ι] [Fintype R]

omit [Field K] [DecidableEq K] in
lemma sum_signal_energy (A : K → Signal K m S L ι R E) (T : Finset K) :
    (∑ a ∈ T, signalEnergy (A a)) =
      ∑ r, ∑ σ, ∑ y, ∑ l, ∑ k, ∑ a ∈ T, en (planePart (A a) r σ y l k) := by
  simp only [signalEnergy_planes]
  exact sum_plane_comm T _

/-- Each direction has its own masks. The constants charge each input point
at most twice as special and fewer than 2b times as recorded. -/
theorem signalCut_costs (f : Signal K m S L ι R E) :
    (∑ a ∈ T, signalEnergy (signalCut (specialKeep M C a) f)) ≤ 2 * signalEnergy f ∧
    (∑ a ∈ T, signalEnergy (signalCut (recordedKeep M C a) f)) ≤ 2*(b:ℝ) * signalEnergy f ∧
    (∑ a ∈ T, signalEnergy (f - signalCut (mixedKeep M C a) f)) ≤
      (2*(b:ℝ)+2) * signalEnergy f := by
  have h (r : S) (σ : L) (y : V K m) (l : ι) (k : R) :=
    cut_costs T (C r σ y) g (M r σ y).first (M r σ y).recorded
      (M r σ y).hfirst (M r σ y).hrec (planePart f r σ y l k)
  refine ⟨?_,?_,?_⟩
  all_goals
    rw [sum_signal_energy, signalEnergy_planes]
    simp only [mul_sum]
    refine sum_le_sum fun r _ ↦ sum_le_sum fun σ _ ↦ sum_le_sum fun y _ ↦
      sum_le_sum fun l _ ↦ sum_le_sum fun k _ ↦ ?_
  · exact (h r σ y l k).1
  · exact (h r σ y l k).2.1
  · exact (h r σ y l k).2.2

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.split_signal
#print axioms ExplicitRIP.Frame.signalCut_costs
