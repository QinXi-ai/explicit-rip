import BoundedFin
import WordFrameCode

/-! # Access, finite quantifiers and canonical minimization on words -/

namespace ExplicitRIP.Bounded.FrameSearch

variable {I : Type} {x : I → ℕ} {A B : I → Type} [∀ i, Code (A i)] [∀ i, Code (B i)]

theorem W.call {f : ∀ i, A i → B i} {a : ∀ i, A i}
    (hf : W x f) (ha : W x a)
    (hb : PT x (fun i ↦ size (B i))) (hs : PT x (fun i ↦ size (A i → B i))) :
    W x (fun i ↦ f i (a i)) := by
  let v := fun i (k : Fin (size (A i))) ↦ index (f i (index.symm k))
  refine (PT.digit (v:=v) (t:=fun i ↦ index (a i)) hf.expr hb hs ha.expr).congr ?_
  intro i
  simp [v,word]

theorem W.mem [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {S : ∀ i, Finset (A i)}
    {a : ∀ i, A i} (hS : W x S) (ha : W x a) (hs : PT x (fun i ↦ size (Finset (A i)))) :
    PB x (fun i ↦ a i ∈ S i) :=
  (hS.memBits.call ha (PT.const x 2) hs).bit.congr fun i ↦ by simp [indicator]

theorem W.decode {u : ∀ i, Fin (size (A i))}
    (hu : PT x (fun i ↦ (u i).val)) : W x (fun i ↦ index.symm (u i)) :=
  hu.congr fun i ↦ by simp [word]

theorem every (p : ∀ i, A i → Prop) (hn : PT x (fun i ↦ size (A i)))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a : ∀ j, A (r j)) → W y a → PB y (fun j ↦ p (r j) (a j))) :
    PB x (fun i ↦ ∀ a, p i a) := by
  refine (PB.allFin (fun i k ↦ p i (index.symm k)) hn ?_).congr ?_
  · intro J y r hr t ht
    exact h r hr _ (W.decode (u:=t) ht)
  · intro i
    exact ⟨fun f a ↦ by simpa using f (index a),fun f k ↦ f _⟩

theorem someWord (p : ∀ i, A i → Prop) (hn : PT x (fun i ↦ size (A i)))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a : ∀ j, A (r j)) → W y a → PB y (fun j ↦ p (r j) (a j))) :
    PB x (fun i ↦ ∃ a, p i a) := by
  have t := every (fun i a ↦ ¬ p i a) hn fun r hr a ha ↦ (h r hr a ha).not
  exact t.not.congr fun i ↦ by simp

theorem W.select (p : ∀ i, A i → Prop) (he : ∀ i, ∃ a, p i a)
    (hn : PT x (fun i ↦ size (A i)))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a : ∀ j, A (r j)) → W y a → PB y (fun j ↦ p (r j) (a j))) :
    W x (fun i ↦ pick (p i) (he i)) := by
  refine PT.findFin (fun i ↦ index (pick (p i) (he i))) hn ?_
  intro J y r hr u hu
  let a := fun j ↦ index.symm (u j)
  have ha : W y a := W.decode (u:=u) hu
  have hp := h r hr a ha
  have hm : PB y (fun j ↦ ∀ b, p (r j) b → word (a j) ≤ word b) := by
    refine every _ (hn.pull r hr) ?_
    intro K z s hs b hb
    exact (h (r ∘ s) (hr.pull s hs) b hb).imp ((ha.expr.pull s hs).le hb.expr)
  refine (hp.and hm).congr fun j ↦ ?_
  rw [← pick_iff (p (r j)) (he (r j)),← Equiv.symm_apply_eq]

end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.W.select
