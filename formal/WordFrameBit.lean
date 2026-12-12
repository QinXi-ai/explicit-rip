import WordInsertion
import WordFrame

/-! # A single entry of the frame, including the insertion product -/

open ExplicitRIP.SignAlgorithm ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.FrameSearch

namespace ExplicitRIP.Bounded

variable {I : Type} {x j : I → ℕ}

private theorem pm {a : ℤ} (h : |(a:ℝ)| = 1) : a = 1 ∨ a = -1 := by
  exact_mod_cast (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h

private theorem local_pm (j : ℕ) (σ : BatchIndex j × FirstSeed j → Bool)
    (a : FrameGroupIndex j) (b : BatchIndex j) (u v : FirstSeed j) :
    localSign j σ a b u v = 1 ∨ localSign j σ a b u v = -1 := by
  apply pm
  simp only [localSign,Int.cast_mul,abs_mul,walshInt_abs,mul_one]
  split
  · cases σ (a.2,u) <;> norm_num [sgn]
  · norm_num

private theorem local_test (j : ℕ) (σ : BatchIndex j × FirstSeed j → Bool)
    (a : FrameGroupIndex j) (b : BatchIndex j) (u v : FirstSeed j) :
    ((b = a.1 → σ (a.2,u) = true) ↔ walshInt (walshLabel j) u v = 1) ↔
      localSign j σ a b u v = 1 := by
  by_cases he : b = a.1 <;> cases hc : σ (a.2,u) <;>
    rcases pm (walshInt_abs (walshLabel j) u v) with hw|hw <;>
    norm_num [localSign,he,hc,hw,sgn]

theorem PB.insertSign (H : Ready x j)
    {a : ∀ i, FrameGroupIndex (j i)} {s : ∀ i, FirstSeed (j i)}
    {p : ∀ i, SeedRow (j i)} {r : ∀ i, InputIndex (j i)}
    (ha : PT x (fun i ↦ (a i).1.val)) (hb : PT x (fun i ↦ (a i).2.val))
    (hs : PT x (fun i ↦ (s i).val)) (hp : PT x (fun i ↦ (finFunctionFinEquiv (p i)).val))
    (hr : PT x (fun i ↦ (r i).val)) :
    PB x (fun i ↦ Algorithm.insertSign (j i) (chosenFrameTables (j i)).first
      (a i) (s i) (p i) (r i) = 1) := by
  unfold Algorithm.insertSign
  refine prodSigns _ H.batchS.run (fun _ _ ↦ local_pm _ _ _ _ _ _) ?_
  intro J y e he b hbt
  have R := H.pull e he
  let v := fun t ↦ insertAt (j (e t)) (a (e t)).1 (s (e t)) (r (e t)) (b t)
  let u := fun t ↦ p (e t) (b t)
  have hu : PT y (fun t ↦ (u t).val) := PT.digit (v := fun t ↦ p (e t)) (t := b)
    (hp.pull e he) R.k R.seedRows hbt
  have hv : PT y (fun t ↦ (v t).val) := PT.insertAt R (a := fun t ↦ (a (e t)).1)
    (t := b) (s := fun t ↦ s (e t)) (r := fun t ↦ r (e t))
    (ha.pull e he) hbt (hs.pull e he) (hr.pull e he)
  have hw := walshInt (u := u) (v := v) R.param R.k hu hv
  have ht := chosenFirst R.param R.big R.enough (a := fun t ↦ (a (e t)).2)
    (s := u) (hb.pull e he) hu
  have hc : PB y (fun t ↦ b t = (a (e t)).1) :=
    (hbt.eq (ha.pull e he)).congr fun _ ↦ Fin.ext_iff.symm
  exact ((hc.imp ht).iff hw).congr fun t ↦ local_test _ _ _ _ _ _

private theorem product_test (p q : Bool) (z : ℤ) (hz : |(z : ℝ)| = 1) :
    ((p = true ↔ z = 1) ↔ q = true) ↔ productBit p z q = true := by
  cases p <;> cases q <;> rcases pm hz with rfl | rfl <;> decide

theorem PB.frame [∀ i, NeZero (j i)] (H : Ready x j)
    {g : ∀ i, Scalar (j i)} {s : ∀ i, FirstSeed (j i)} {τ : ∀ i, SecondSeed (j i)}
    {z : ∀ i, ScalarRow (j i) × SeedRow (j i) × MaskRow (j i)} {c : ∀ i, FrameIndex (j i)}
    (hg : PF x g) (hs : PT x (fun i ↦ (s i).val)) (hτ : PT x (fun i ↦ (τ i).val))
    (hz : PT x (fun i ↦ (z i).1.val))
    (hp : PT x (fun i ↦ (finFunctionFinEquiv (z i).2.1).val))
    (hn : PT x (fun i ↦ (z i).2.2.val))
    (hr : PT x (fun i ↦ (c i).1.val)) (hw : PT x (fun i ↦ (c i).2.val)) :
    PB x (fun i ↦ FrameTables.bit (j i) (chosenFrameTables (j i))
      (g i) (s i) (τ i) (z i) (c i) = true) := by
  let a := fun i ↦ batches (j i) (g i)
  have ha : PT x (fun i ↦ (a i).1.val) := hg.pt.div H.batchS.run
  have hb : PT x (fun i ↦ (a i).2.val) := hg.pt.mod H.batchS.run
  have hu := scalarBit H (a := a) (z := fun i ↦ (z i).1) ha hb hz
  have hv := insertSign H (a := a) (s := s) (p := fun i ↦ (z i).2.1)
    (r := fun i ↦ (c i).1) ha hb hs hp hr
  have ht := chosenSecond H.param H.big H.enough
    (a := fun i ↦ (a i).1) (b := fun i ↦ (a i).2) (n := fun i ↦ (z i).2.2)
    (s := τ) (t := fun i ↦ (c i).2) ha hb hn hτ hw
  exact ((hu.iff hv).iff ht).congr fun _ ↦ product_test _ _ _ (insertSign_abs _ _ _ _ _ _)

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PB.insertSign
#print axioms ExplicitRIP.Bounded.PB.frame
