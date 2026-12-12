import EntryAlgorithmData

/-! # Uniform estimates for the explicitly generated base signs -/

open Filter

namespace ExplicitRIP.RipSize.Algorithm

def ClassFamily (C : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, minimum j ≤ E → increment multiplier j ∣ E →
    ∃ a : Admissible j E, Blocks.Good a (C / (4:ℝ)^j)

theorem ClassFamily.tables {C : ℝ} (h : ClassFamily C) : TableFamily C := by
  filter_upwards [h] with j hj E hE hd
  obtain ⟨a,ha⟩ := hj E hE hd
  exact ha.flatRIP

/-- All signs, both sampler seeds and all matrix entries have been fixed
before any choices of classwise support are quantified. -/
theorem generated_classes : ∃ C : ℝ, 0 < C ∧ ClassFamily C := by
  obtain ⟨c,hc,hb⟩ := eventually_checks
  refine ⟨assemblyConst c,assemblyConst_pos hc.le,?_⟩
  filter_upwards [eventually_admissible,hb] with j ha hh E hE hd
  have a := ha E hE hd
  let : NeZero j := ⟨a.pos.ne'⟩
  let : NeZero E := ⟨a.E_pos.ne'⟩
  exact ⟨a,(hh E a).classwise hc⟩

theorem generated_tables : ∃ C : ℝ, 0 < C ∧ TableFamily C := by
  obtain ⟨C,hC,hb⟩ := generated_classes
  exact ⟨C,hC,hb.tables⟩

theorem generated_proven :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ M : ℕ in atTop, Proven C M (columns multiplier M) (normalize (fromRows M))) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (rows multiplier n) ∧
        Proven C (rows multiplier n) n (normalize (fromColumns n))) := by
  obtain ⟨C,hC,hb⟩ := generated_tables
  exact ⟨C,hC,resize_family hC hb⟩

theorem generated_limits {C : ℝ} (hC : 0 < C) (hb : TableFamily C) :
    Limits atTop C id (columns multiplier) ∧ Limits atTop C (rows multiplier) id ∧
    (∀ᶠ M : ℕ in atTop, Certified C M (columns multiplier M) (normalize (fromRows M))) ∧
    (∀ᶠ n : ℕ in atTop, IsSquare (rows multiplier n) ∧
      Certified C (rows multiplier n) n (normalize (fromColumns n))) := by
  obtain ⟨hr,hk⟩ := resize_family hC hb
  have pr : Limits atTop C id (columns multiplier) :=
    limits (.inl tendsto_id) (hr.mono fun _ hi ↦ hi.1)
  have pk : Limits atTop C (rows multiplier) id :=
    limits (.inr tendsto_id) (hk.mono fun _ hi ↦ hi.2.1)
  refine ⟨pr,pk,?_,?_⟩
  · filter_upwards [hr,pr.small] with M h₁ h₂
    exact Proven.certify h₁ h₂
  · filter_upwards [hk,pk.small] with n h₁ h₂
    exact ⟨h₁.1,Proven.certify h₁.2 h₂⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.ClassFamily.tables
#print axioms ExplicitRIP.RipSize.Algorithm.generated_classes
#print axioms ExplicitRIP.RipSize.Algorithm.generated_tables
#print axioms ExplicitRIP.RipSize.Algorithm.generated_proven
#print axioms ExplicitRIP.RipSize.Algorithm.generated_limits
