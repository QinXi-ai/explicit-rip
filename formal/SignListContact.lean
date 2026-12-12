import SignListModulated

/-! # Identifying each ordered class term as a geometric contact -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Assembly ExplicitRIP.SignTest
open scoped ComplexConjugate

namespace ExplicitRIP.SignList.FrameData
noncomputable section

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (F : FrameData K B I H X T U N L R ℓ)

theorem adjG (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L) :
    adjGram (F.G a s τ g r σ) = F.G g r σ a s τ := by
  funext j k
  simp only [adjGram,G,frameGram,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

variable {Y ι : Type} {m : ℕ} [Field K] [Fintype K] [Algebra (ZMod 2) K] [Fintype ι]
variable (M : Y → Mtx K m) (c : K → X → L → V K m → Y)
variable (u : Free K m → ι → EuclideanSpace ℂ ι)

def contact (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L) :
    Contact K m ι (U × R) Y :=
  ⟨a,g,a+g,M,c a s τ,c g r σ,u,F.G a s τ g r σ⟩

omit [Algebra (ZMod 2) K] [Fintype K] in
theorem contact_rev (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L) :
    (F.contact M c u a s τ g r σ).rev = F.contact M c u g r σ a s τ := by
  simp only [Contact.rev, contact, F.adjG, add_comm g a]

theorem classPair_eq_contact (f : K → X → L → Signal K m ι (U × R))
    (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L) :
    F.classPair (modulated M c u) f a s τ g r σ =
      (F.contact M c u a s τ g r σ).full (f a s τ) (f g r σ) := by
  simp only [classPair, modulated_gram, Contact.full, Contact.form, ↓reduceIte]
  rfl

theorem crossSum_eq_contacts [DecidableEq B] (f : K → X → L → Signal K m ι (U × R)) :
    F.crossSum (modulated M c u) f =
      ∑ g, ∑ a with F.batch a ≠ F.batch g, ∑ s, ∑ τ, ∑ r, ∑ σ,
        (F.contact M c u a s τ g r σ).full (f a s τ) (f g r σ) := by
  simp only [crossSum,groupPair,F.classPair_eq_contact]

variable [DecidableEq K] [DecidableEq ι]

theorem contact_sound {T₀ : ℝ} (hT : 0 < T₀) (hq : (Fintype.card (V K m) : ℝ) = T₀^3200)
    (hM : ∀ y, (M y).IsSymm) (hu : Walsh.LocalBounds T₀ u)
    {a g : K} (hag : F.batch a ≠ F.batch g) (s : X) (τ : L) (r : X) (σ : L) :
    Sound (F.contact M c u a s τ g r σ) T₀ := by
  have ht : a + g ≠ 0 := by
    rw [← ZModModule.sub_eq_add, sub_ne_zero]
    exact fun h ↦ hag (congrArg F.batch h)
  refine ⟨hT,hq,rfl,ht,hM,hu,F.gram_bound a s τ g r σ,?_⟩
  rw [contact, F.adjG]
  exact F.gram_bound g r σ a s τ

/-- The restricted isometry statement now has just one estimate to prove
over independent atom supports, written entirely in geometric notation. -/
theorem flat_rip_of_contacts [CharP K 2] [DecidableEq B] [Fintype I] {T₀ : ℝ}
    (hι : (Fintype.card ι : ℝ) = T₀) (hf : Cubic.RealFlat T₀ u) (hu : Walsh.LocalBounds T₀ u)
    {k : ℕ} {err : ℝ}
    (hc : ∀ f : K → X → L → Signal K m ι (U × R),
      (∀ a s τ, ∃ A : Finset (Atom K m ι), A.card ≤ k ∧ active A (f a s τ)) →
      ‖∑ g, ∑ a with F.batch a ≠ F.batch g, ∑ s, ∑ τ, ∑ r, ∑ σ,
        (F.contact M c u a s τ g r σ).full (f a s τ) (f g r σ)‖ ≤
          err * ∑ a, ∑ s, ∑ τ, signalEn (f a s τ)) :
    FlatRIP (F.columns (modulated M c u)) k (4/3 * gramCut N (L × R) + err) := by
  apply F.flat_rip (modulated_data M c u hι hf hu)
  intro f h
  rw [F.crossSum_eq_contacts]
  exact hc f h

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.contact_rev
#print axioms ExplicitRIP.SignList.FrameData.contact_sound
#print axioms ExplicitRIP.SignList.FrameData.crossSum_eq_contacts
#print axioms ExplicitRIP.SignList.FrameData.flat_rip_of_contacts

