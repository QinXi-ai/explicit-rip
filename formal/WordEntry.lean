import WordIndex

/-! # One bounded program for the actual base sign -/

open ExplicitRIP.Geometry ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.FrameSearch

namespace ExplicitRIP.Bounded

variable {I : Type} {x j E : I → ℕ}

theorem PB.raw [∀ i, NeZero (j i)] [∀ i, NeZero (E i)]
    (a : ∀ i, Admissible (j i) (E i)) (H : Ready x j) (hE : PT x E)
    (hq : PT x (fun i ↦ q (E i))) (p : ∀ i, BaseRow (j i) (E i))
    (w : ∀ i, BaseCol (j i) (E i))
    (hp : PT x (fun i ↦ (rowIndex (a i) (p i)).val))
    (hw : PT x (fun i ↦ (colIndex (a i) (w i)).val)) :
    PB x (fun i ↦ Construction.raw (a i) (p i) (w i) = true) := by
  have ht := (AtomWord.sizes a H.param hE hq).2.2.1.size
  obtain ⟨hz,hc,hn,hr⟩ := PT.unpackRow a p H hq ht hp
  obtain ⟨hg,hs,hτ,hv,hi,hl⟩ := PT.unpackCol a w H hq ht hw
  have hf := PB.frame H (g := fun i ↦ (w i).1) (s := fun i ↦ (w i).2.1)
    (τ := fun i ↦ (w i).2.2.1) (z := fun i ↦ (p i).1) (c := fun i ↦ (w i).2.2.2.2)
    hg hs hτ hz hc hn hi hl
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := PT.atom a (fun i ↦ (p i).2) hq ht hr
  obtain ⟨hv₁,hv₂,hv₃,hv₄⟩ := PT.atom a (fun i ↦ (w i).2.2.2.1) hq ht hv
  let B := fun i ↦ colorMatrix (a i) (w i).1 (w i).2.1 (w i).2.2.1
  refine hf.timesSign (PB.atomBit a H.param hE hq (g := fun i ↦ (w i).1) (B := B)
    (p := fun i ↦ (p i).2) (w := fun i ↦ (w i).2.2.2.1)
    hg hr₁ hr₂ hr₃ hr₄ hv₁ hv₂ hv₃ hv₄ ?_)
  intro J y r hr u v hu hv
  exact PF.colorMatrix (fun t ↦ a (r t)) (H.param.pull r hr) (hE.pull r hr) (hq.pull r hr)
    (g := fun t ↦ (w (r t)).1) (s := fun t ↦ (w (r t)).2.1)
    (τ := fun t ↦ (w (r t)).2.2.1) (v := fun t ↦ (w (r t)).2.2.2.1.1.2.1)
    (u := u) (w := v) (hg.pull r hr) (hs.pull r hr) (hτ.pull r hr)
    (hv₂.pull r hr) hu hv

theorem PB.baseSign (a : ∀ i, Admissible (j i) (E i)) (H : Ready x j)
    (hE : PT x E) (hq : PT x (fun i ↦ q (E i)))
    {p : ∀ i, Fin (2^rowBits (j i) (E i))} {w : ∀ i, Fin (2^colBits (j i) (E i))}
    (hp : PT x (fun i ↦ (p i).val)) (hw : PT x (fun i ↦ (w i).val)) :
    PB x (fun i ↦ Construction.signs (j i) (E i) (p i) (w i) = true) := by
  let : ∀ i, NeZero (j i) := fun i ↦ ⟨(a i).pos.ne'⟩
  let : ∀ i, NeZero (E i) := fun i ↦ ⟨(a i).E_pos.ne'⟩
  have h := PB.raw a H hE hq (fun i ↦ (rowIndex (a i)).symm (p i))
    (fun i ↦ (colIndex (a i)).symm (w i))
    (hp.congr fun _ ↦ by rw [Equiv.apply_symm_apply])
    (hw.congr fun _ ↦ by rw [Equiv.apply_symm_apply])
  exact h.congr fun i ↦ by rw [Construction.signs_eq (a i)]

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PB.raw
#print axioms ExplicitRIP.Bounded.PB.baseSign
