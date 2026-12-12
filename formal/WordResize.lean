import WordSchedule
import WordEntry

/-! # An entry program on the final dimensions, including all small inputs -/

open ExplicitRIP.SignAlgorithm ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.Schedule

namespace ExplicitRIP.Bounded

variable {I : Type} {x n u : I → ℕ}

theorem PB.dyadicBit {v : ∀ i, Fin (2^u i)} {t : ∀ i, Fin (u i)}
    (hv : PT x (fun i ↦ (v i).val)) (hu : PT x (fun i ↦ 2^u i))
    (ht : PT x (fun i ↦ (t i).val)) :
    PB x (fun i ↦ dyadicBits (u i) (v i) (t i) = true) := by
  let w := fun i ↦ (finFunctionFinEquiv (m:=2) (n:=u i)).symm (v i)
  have hw : PT x (fun i ↦ (finFunctionFinEquiv (w i)).val) := hv.congr fun _ ↦ by simp [w]
  refine PB.of_iff (PT.digit (v := w) (t := t) hw (PT.const x 2) hu ht) fun i ↦ ?_
  change (w i (t i)).val = 1 ↔ finTwoEquiv (w i (t i)) = true
  simp [finTwoEquiv,Fin.ext_iff]

theorem PB.walshBit {v w : ∀ i, Fin (2^u i)} (hu : PT x u)
    (hsize : PT x (fun i ↦ 2^u i))
    (hv : PT x (fun i ↦ (v i).val)) (hw : PT x (fun i ↦ (w i).val)) :
    PB x (fun i ↦ Algorithm.walshBit (v i) (w i) = true) := by
  suffices PB x (fun i ↦ SignAlgorithm.walshInt (dyadicBits (u i)) (v i) (w i) = 1) by
    exact this.congr fun _ ↦ by rw [Algorithm.walshBit,decide_eq_true_eq]
  unfold SignAlgorithm.walshInt
  refine PB.prodSigns _ hu (fun _ _ ↦ by split <;> simp) ?_
  intro K y r hr t ht
  have h₁ := PB.dyadicBit (u := u ∘ r) (v := fun k ↦ v (r k)) (t := t)
    (hv.pull r hr) (hsize.pull r hr) ht
  have h₂ := PB.dyadicBit (u := u ∘ r) (v := fun k ↦ w (r k)) (t := t)
    (hw.pull r hr) (hsize.pull r hr) ht
  exact (h₁.and h₂).not.congr fun _ ↦ by simp [Function.comp_apply]

theorem PB.selected (hn : PT x n)
    {p : ∀ i, Fin (2^rowBits (J (n i)) (F (n i)))}
    {w : ∀ i, Fin (2^colBits (J (n i)) (F (n i)))}
    (hp : PT x (fun i ↦ (p i).val)) (hw : PT x (fun i ↦ (w i).val)) :
    PB x (fun i ↦ Construction.signs (J (n i)) (F (n i)) (p i) (w i) = true) := by
  refine PB.byTest (Schedule.admissible hn) ?_ ?_
  · let K := {i // Admissible (J (n i)) (F (n i))}
    let r : K → I := Subtype.val
    have hr := PT.input (x ∘ r)
    have ha : ∀ k : K, Admissible (J (n (r k))) (F (n (r k))) := fun k ↦ k.property
    have H : FrameSearch.Ready (x ∘ r) (fun k ↦ J (n (r k))) :=
      ⟨(Schedule.level hn).pull r hr,(frameSpace hn).pull r hr,fun k ↦ (ha k).level⟩
    exact PB.baseSign ha H ((Schedule.exponent hn).pull r hr) ((fieldSize hn).pull r hr)
      (p := fun k ↦ p (r k)) (w := fun k ↦ w (r k)) (hp.pull r hr) (hw.pull r hr)
  · exact (PB.const _ True).congr fun i ↦ by simp [Construction.signs,i.property]

noncomputable def Construction.table (n : ℕ) : Signs (M n) n :=
  Slow.byColumns multiplier n (Construction.signs (J n) (F n))

theorem PB.table (hn : PT x n) {p : ∀ i, Fin (M (n i))} {w : ∀ i, Fin (n i)}
    (hp : PT x (fun i ↦ (p i).val)) (hw : PT x (fun i ↦ (w i).val)) :
    PB x (fun i ↦ Construction.table (n i) (p i) (w i) = true) := by
  let a := fun i ↦ rowBits (J (n i)) (F (n i))
  let b := fun i ↦ colBits (J (n i)) (F (n i))
  let u := fun i ↦ Schedule.U (n i)
  let r := fun i ↦ splitIndex (u i) (a i) (modulo (p i).val)
  let s := fun i ↦ splitIndex (u i) (b i) (modulo (w i).val)
  have hu := walshOrder hn
  have ha := baseRows hn
  have hb := baseCols hn
  have hr : PT x (fun i ↦ (p i).val % 2^(a i+u i)) :=
    hp.mod ((ha.mul hu).congr fun _ ↦ (pow_add _ _ _).symm)
  have hs : PT x (fun i ↦ (w i).val % 2^(b i+u i)) :=
    hw.mod ((hb.mul hu).congr fun _ ↦ (pow_add _ _ _).symm)
  have h₁ := PB.walshBit (v := fun i ↦ (s i).1) (w := fun i ↦ (r i).1) (tensorBits hn)
    hu (hs.div hb) (hr.div ha)
  have h₂ := PB.selected hn (p := fun i ↦ (r i).2) (w := fun i ↦ (s i).2)
    (hr.mod ha) (hs.mod hb)
  refine (h₁.iff h₂).congr fun i ↦ ?_
  change (_ ↔ _) ↔ (Algorithm.walshBit (s i).1 (r i).1 ==
    Construction.signs (J (n i)) (F (n i)) (r i).2 (s i).2) = true
  simp

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PB.selected
#print axioms ExplicitRIP.Bounded.PB.table
