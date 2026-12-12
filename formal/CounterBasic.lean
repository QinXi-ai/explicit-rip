import CounterBound

/-! # Tests by counter expressions -/

namespace ExplicitRIP.Bounded.Pub

open Classical

variable {I : Type} {S f g : I → ℕ} {X : I → Store} {p q : I → Prop}

theorem congr (hp : Pub X S p) (e : ∀ i, p i ↔ q i) : Pub X S q :=
  (funext fun i ↦ propext (e i)) ▸ hp

theorem ite (hp : Pub X S p) (hf : PC X S f) (hg : PC X S g) [∀ i, Decidable (p i)] :
    PC X S (fun i ↦ if p i then f i else g i) := by
  unfold Pub at hp
  exact (hp.branch hg hf).congr fun i ↦ by by_cases h : p i <;> simp [h]

theorem test (hp : Pub X S p) [∀ i, Decidable (p i)] :
    PC X S (fun i ↦ if p i then 1 else 0) := hp.ite (PC.const X S 1) (PC.const X S 0)

theorem not (hp : Pub X S p) : Pub X S (fun i ↦ ¬p i) := by
  unfold Pub
  exact (hp.ite (PC.const X S 0) (PC.const X S 1)).congr fun i ↦ by
    by_cases h : p i <;> simp [h]

theorem and (hp : Pub X S p) (hq : Pub X S q) : Pub X S (fun i ↦ p i ∧ q i) := by
  unfold Pub
  exact (hp.ite hq.test (PC.const X S 0)).congr fun i ↦ by
    by_cases h : p i <;> simp [h]

theorem of_iff (hf : PC X S f) (e : ∀ i, f i = 1 ↔ p i) : Pub X S p :=
  (hf.pred.isZero.and hf.isZero.not).congr fun i ↦ by rw [← e]; omega

theorem or (hp : Pub X S p) (hq : Pub X S q) : Pub X S (fun i ↦ p i ∨ q i) := by
  unfold Pub
  exact (hp.ite (PC.const X S 1) hq.test).congr fun i ↦ by
    by_cases h : p i <;> simp [h]

theorem imp (hp : Pub X S p) (hq : Pub X S q) : Pub X S (fun i ↦ p i → q i) :=
  (hp.not.or hq).congr fun _ ↦ or_iff_not_imp_left.trans (by simp)

theorem iff (hp : Pub X S p) (hq : Pub X S q) : Pub X S (fun i ↦ p i ↔ q i) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ ↦ iff_iff_implies_and_implies.symm

end ExplicitRIP.Bounded.Pub

#print axioms ExplicitRIP.Bounded.Pub.ite
