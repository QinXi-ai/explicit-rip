import WordFieldWord

/-! # The canonical reduction word has a bounded program

Enumerating the complete word space is permitted because its cardinality
is available as a bounded quantity. The program checks the six laws of
the original field construction for all triples of inputs.
-/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.PW

variable {I : Type} {x s : I → ℕ}

theorem all (p : ∀ i, Binary.Word (s i) → Prop) (hs : Degree x s)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a : ∀ j, Binary.Word (s (r j))) → PW y a → PB y (fun j ↦ p (r j) (a j))) :
    PB x (fun i ↦ ∀ a, p i a) := by
  refine (PB.allFin (fun i t ↦ p i ((Binary.index (s i)).symm t)) hs.size ?_).congr ?_
  · intro J y r hr t ht
    exact h r hr _ (decode (t := t) ht)
  · intro i
    exact (Binary.index (s i)).symm.surjective.forall.symm

private def laws {m : ℕ} (hm : 0 < m) (d a b c : Binary.Word m) : Prop :=
  let P := Binary.prod d
  P (P a b) c = P a (P b c) ∧ P a b = P b a ∧ P (Binary.unit hm) a = a ∧
  P a (b + c) = P a b + P a c ∧ P 0 a = 0 ∧ (P a b = 0 → a = 0 ∨ b = 0)

private lemma valid_iff {m : ℕ} (hm : 0 < m) (d : Binary.Word m) :
    Binary.Valid hm d ↔ ∀ a b c, laws hm d a b c := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ a b c
    exact ⟨h₁ a b c, h₂ a b, h₃ a, h₄ a b c, h₅ a, h₆ a b⟩
  · intro h
    exact ⟨fun a b c ↦ (h a b c).1, fun a b ↦ (h a b 0).2.1,
      fun a ↦ (h a 0 0).2.2.1, fun a b c ↦ (h a b c).2.2.2.1,
      fun a ↦ (h a 0 0).2.2.2.2.1, fun a b ↦ (h a b 0).2.2.2.2.2⟩

variable [∀ i, NeZero (s i)] {d a b c : ∀ i, Binary.Word (s i)}

private lemma test (hd : PW x d) (ha : PW x a) (hb : PW x b) (hc : PW x c)
    (hs : Degree x s) : PB x (fun i ↦ laws (NeZero.pos (s i)) (d i) (a i) (b i) (c i)) := by
  have hab := hd.prod ha hb hs
  have h₁ := (hd.prod hab hc hs).eq (hd.prod ha (hd.prod hb hc hs) hs)
  have h₂ := hab.eq (hd.prod hb ha hs)
  have h₃ := (hd.prod (unit hs) ha hs).eq ha
  have h₄ := (hd.prod ha (hb.add hc hs) hs).eq (hab.add (hd.prod ha hc hs) hs)
  have h₅ := (hd.prod (zero hs) ha hs).eq (zero hs)
  have h₆ := (hab.eq (zero hs)).imp ((ha.eq (zero hs)).or (hb.eq (zero hs)))
  exact h₁.and (h₂.and (h₃.and (h₄.and (h₅.and h₆))))

theorem valid (hd : PW x d) (hs : Degree x s) :
    PB x (fun i ↦ Binary.Valid (NeZero.pos (s i)) (d i)) := by
  refine (all (fun i a ↦ ∀ b c, laws (NeZero.pos (s i)) (d i) a b c) hs ?_).congr
    (fun i ↦ (valid_iff _ _).symm)
  intro J y r hr a ha
  refine all _ (hs.pull r hr) ?_
  intro K z u hu b hb
  refine all _ ((hs.pull r hr).pull u hu) ?_
  intro L w v hv c hc
  exact (((hd.pull r hr).pull u hu).pull v hv).test ((ha.pull u hu).pull v hv)
    (hb.pull v hv) hc (((hs.pull r hr).pull u hu).pull v hv)

theorem reduction (hs : Degree x s) :
    PW x (fun i ↦ Binary.reduction (NeZero.pos (s i))) := by
  refine PT.findFin (fun i ↦ Binary.index (s i) (Binary.reduction (NeZero.pos (s i))))
    hs.size ?_
  intro J y r hr t ht
  have ha := decode (s := fun j ↦ s (r j)) (t := t) ht
  have hsa := hs.pull r hr
  refine ((ha.valid hsa).and ?_).congr (fun j ↦
    (eq_reduction_iff _ _).symm.trans (Binary.index (s (r j))).symm_apply_eq)
  refine all _ hsa ?_
  intro K z u hu b hb
  exact (hb.valid (hsa.pull u hu)).imp ((ha.pt.pull u hu).le hb.pt)

end ExplicitRIP.Bounded.PW

#print axioms ExplicitRIP.Bounded.PW.valid
#print axioms ExplicitRIP.Bounded.PW.reduction
