import SignListProjector

/-! # First-seed compression in the assembly interface -/

open Finset ExplicitRIP.Assembly

namespace ExplicitRIP.SignList
noncomputable section

variable {B I X : Type} [DecidableEq B] [Fintype X] [DecidableEq X]
variable {W : X → X → ℝ} {σ : I × X → Bool}

/-- The batch is the first component, and its position selects the
diagonal signs on that one factor. -/
def seedProj (W : X → X → ℝ) (σ : I × X → Bool) (a : B × I) (s : X) :=
  siteProj (signed W σ a.2) a.1 s

omit [DecidableEq X] in
theorem seed_commute {a a' : B × I} (ha : a.1 ≠ a'.1) (s t : X) :
    Function.Commute (seedProj W σ a s) (seedProj W σ a' t) :=
  siteProj_commute _ _ ha s t

theorem FlatOrthogonal.seed_resolution (hW : FlatOrthogonal W) (σ : I × X → Bool)
    (a : B × I) (w : Space B X) : (∑ s, seedProj W σ a s w) = w :=
  (hW.signed σ a.2).site_resolution a.1 w

theorem FlatOrthogonal.seed_mul (hW : FlatOrthogonal W) (σ : I × X → Bool)
    (a : B × I) (s t : X) (w : Space B X) :
    seedProj W σ a t (seedProj W σ a s w) = if s = t then seedProj W σ a s w else 0 :=
  (hW.signed σ a.2).site_mul a.1 s t w

variable [Fintype B]

theorem FlatOrthogonal.seed_projector (hW : FlatOrthogonal W) (σ : I × X → Bool)
    (a : B × I) (s : X) :
    Projector (fun w ↦ ‖w‖^2) (seedProj W σ a s) :=
  (hW.signed σ a.2).projector a.1 s

theorem FlatOrthogonal.seed_energy (hW : FlatOrthogonal W) (σ : I × X → Bool)
    (a : B × I) (w : Space B X) : (∑ s, ‖seedProj W σ a s w‖^2) = ‖w‖^2 :=
  (hW.signed σ a.2).site_energy a.1 w

/-- Compression holds on every subset D of the group indices. On each
slice, the list drops the common batch coordinate without collisions. -/
theorem TotalList.compress [Nonempty X] (ht : TotalList (entry W σ))
    (hW : FlatOrthogonal W) (D : Finset (B × I)) :
    Compress D Prod.fst (seedProj W σ) (fun w ↦ ‖w‖^2) (listBound (Fintype.card X)) := by
  classical
  intro b J hJ w
  let key (q : (B × I) × X) := (q.1.2,q.2)
  have hbatch (q) (hq : q ∈ J) : q.1.1 = b :=
    ((mem_batch D Prod.fst b q).mp (hJ hq)).2
  have hinj : Set.InjOn key ↑J := by
    intro p hp q hq he
    have hpos : p.1.2 = q.1.2 := congrArg Prod.fst he
    have hseed := congrArg Prod.snd he
    exact Prod.ext (Prod.ext ((hbatch p hp).trans (hbatch q hq).symm) hpos) hseed
  have he :
      (∑ q ∈ J, ‖seedProj W σ q.1 q.2 w‖^2) =
        ∑ q ∈ J.image key, ∑ r : Other b X,
          ‖∑ x, slice b w r x * (entry W σ x q : ℂ)‖^2 := by
    rw [sum_image hinj]
    refine sum_congr rfl fun q hq ↦ ?_
    change ‖siteProj (signed W σ q.1.2) q.1.1 q.2 w‖^2 = _
    rw [hbatch q hq]
    exact (hW.signed σ q.1.2).project_norm b q.2 w
  dsimp only
  rw [he, sum_comm, norm_slices b w, mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  have hr := ht.arbitrary (J.image key) (slice b w r)
  rwa [card_image_of_injOn hinj] at hr

theorem FlatOrthogonal.exists_compression [Nonempty X] [Fintype I] [DecidableEq I]
    (hW : FlatOrthogonal W) (hI : Fintype.card I ≤ Fintype.card X) :
    ∃ σ : I × X → Bool, TotalList (entry W σ) ∧
      ∀ D : Finset (B × I), Compress D Prod.fst (seedProj W σ) (fun w ↦ ‖w‖^2)
        (121 * (1 + Real.log (Fintype.card X))^2) := by
  obtain ⟨σ,ht⟩ := hW.total_list hI
  exact ⟨σ,ht,ht.compress hW⟩

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.seed_commute
#print axioms ExplicitRIP.SignList.TotalList.compress
#print axioms ExplicitRIP.SignList.FlatOrthogonal.exists_compression

