import WordFrameChoice
import WordFrameSearch

/-!
# The widths of complete frames and the finite tests

Write J for the batch size. Every single array is representable within
2^(J^100) possibilities. Tuple products are bounded by ordinary
multiplication of the corresponding widths.
-/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.FrameSearch

abbrev FirstTrial (j : ℕ) := Trial (BatchIndex j) (FirstSeed j)
abbrev PairX (j : ℕ) := SecondSeed j × BlockIndex j
abbrev GroupTable (j : ℕ) := MaskRow j → PairX j → Bool
abbrev PairL (j : ℕ) := SecondSeed j × SecondSeed j
abbrev Blocks (j : ℕ) := SecondSeed j → Box (BlockIndex j)
abbrev SecondTrial (j : ℕ) := MaskTrial (SecondSeed j) (BlockIndex j)

variable {I J : Type} {x j u v : I → ℕ} {y : J → ℕ} {a b : ℕ}

structure Ready (x j : I → ℕ) : Prop where
  param : PT x j
  big : PT x (fun i ↦ 2^(batch (j i)^100))
  enough : ∀ i, 4 ≤ j i

structure Small (x j : I → ℕ) (a : ℕ) (u : I → ℕ) : Prop where
  run : PT x u
  le : ∀ i, u i ≤ batch (j i)^a

theorem Small.mul (hu : Small x j a u) (hv : Small x j b v) :
    Small x j (a+b) (fun i ↦ u i * v i) := by
  refine ⟨hu.run.mul hv.run,fun i ↦ ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hu.le i) (hv.le i)

namespace Ready

variable (h : Ready x j)
include h

theorem pull (r : J → I) (hr : PT y (fun t ↦ x (r t))) :
    Ready y (fun t ↦ j (r t)) :=
  ⟨h.param.pull r hr,h.big.pull r hr,fun t ↦ h.enough (r t)⟩

theorem Jlarge (i : I) : 17 ≤ batch (j i) := by
  have hj := h.enough i
  exact le_trans (by decide : 17 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))

omit h in
theorem scale {k : ℕ} (hk : k ≤ 100) (i : I) :
    batch (j i)^k ≤ 2^(batch (j i)^100) :=
  (Nat.pow_le_pow_right (batch_pos _) hk).trans Nat.lt_two_pow_self.le

theorem batchS : Small x j 1 (fun i ↦ batch (j i)) := by
  refine ⟨(PT.const x 2).pow ((PT.const x 40).mul h.param) h.big ?_,fun _ ↦ by rw [pow_one]⟩
  exact fun i ↦ by simpa only [pow_one,batch] using scale (j:=j) (k:=1) (by decide) i

theorem powS (k : ℕ) : Small x j k (fun i ↦ batch (j i)^k) :=
  ⟨h.batchS.run.pow_const k,fun _ ↦ le_rfl⟩

theorem rowsS : Small x j 12 (fun i ↦ NF (j i)) := by
  have le (i : I) : NF (j i) ≤ batch (j i)^12 := by
    rw [NF,batch,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨(PT.const x 2).pow ((PT.const x 444).mul h.param) h.big
    (fun i ↦ (le i).trans (scale (j:=j) (by decide) i)),le⟩

theorem bits (hu : Small x j a u) (ha : a ≤ 100) : PT x (fun i ↦ 2 ^ u i) :=
  (PT.const x 2).pow hu.run h.big fun i ↦ Nat.pow_le_pow_right (by decide)
    ((hu.le i).trans (Nat.pow_le_pow_right (batch_pos _) ha))

theorem radix (hu : Small x j a u) (hv : Small x j b v) (hab : a+b ≤ 100) :
    PT x (fun i ↦ u i ^ v i) := by
  refine hu.run.pow hv.run h.big fun i ↦ ?_
  calc
    _ ≤ (2^u i)^v i := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (((hu.mul hv).le i).trans
        (Nat.pow_le_pow_right (batch_pos _) hab))

theorem alphabet (hu : Small x j a u) :
    Small x j (a+1) (fun i ↦ 16*u i+1) := by
  refine ⟨((PT.const x 16).mul hu.run).add (PT.const x 1),fun i ↦ ?_⟩
  rw [pow_succ']
  have hp : 1 ≤ batch (j i)^a := Nat.pow_pos (batch_pos _)
  exact le_trans (by have := hu.le i; omega : 16*u i+1 ≤ 17*batch (j i)^a)
    (Nat.mul_le_mul_right _ (h.Jlarge i))

theorem jbits : PT x (fun i ↦ 80 * j i) := (PT.const x 80).mul h.param

theorem k : PT x (fun i ↦ K (j i)) := (h.powS 2).run
theorem l : PT x (fun i ↦ L (j i)) := (h.powS 7).run
theorem r : PT x (fun i ↦ rF (j i)) := (h.powS 4).run

theorem kl : PT x (fun i ↦ size (BatchIndex (j i) × FirstSeed (j i))) :=
  h.batchS.run.mul h.k

theorem kmask : PT x (fun i ↦ size (FirstSeed (j i) → Bool)) :=
  h.bits (h.powS 2) (by decide)

theorem first : PT x (fun i ↦ size (First (j i))) :=
  h.bits (h.batchS.mul (h.powS 2)) (by decide)

theorem firstTrial : PT x (fun i ↦ size (FirstTrial (j i))) :=
  h.first.mul (h.kmask.mul h.kmask)

theorem group : PT x (fun i ↦ size (FrameGroupIndex (j i))) :=
  h.batchS.run.mul h.batchS.run

theorem pairX : PT x (fun i ↦ size (PairX (j i))) := h.l.mul h.r

theorem pairL : PT x (fun i ↦ size (PairL (j i))) := h.l.mul h.l

theorem rowSigns : PT x (fun i ↦ size (PairX (j i) → Bool)) :=
  h.bits ((h.powS 7).mul (h.powS 4)) (by decide)

theorem groupTable : PT x (fun i ↦ size (GroupTable (j i))) :=
  (h.bits (((h.powS 7).mul (h.powS 4)).mul h.rowsS) (by decide)).congr
    fun _ ↦ pow_mul _ _ _

theorem second : PT x (fun i ↦ size (Second (j i))) :=
  (h.bits ((((h.powS 7).mul (h.powS 4)).mul h.rowsS).mul
    (h.batchS.mul h.batchS)) (by decide)).congr fun i ↦ by
      rw [pow_mul,pow_mul (2:ℕ) _ (NF (j i))]
      rfl

theorem pairCard : Small x j 11 (fun i ↦ Fintype.card (PairX (j i))) := by
  simp only [PairX,SecondSeed,BlockIndex,Fintype.card_prod,Fintype.card_fin]
  exact (h.powS 7).mul (h.powS 4)

theorem blockCard : Small x j 4 (fun i ↦ Fintype.card (BlockIndex (j i))) := by
  simp only [BlockIndex,Fintype.card_fin]
  exact h.powS 4

theorem gramBox : PT x (fun i ↦ size (Box (PairX (j i)))) :=
  h.radix (h.alphabet h.pairCard) ((h.powS 7).mul (h.powS 4)) (by decide)

theorem subBox : PT x (fun i ↦ size (Box (BlockIndex (j i)))) :=
  h.radix (h.alphabet h.blockCard) (h.powS 4) (by decide)

theorem blocks : PT x (fun i ↦ size (Blocks (j i))) :=
  (h.radix (h.alphabet h.blockCard) ((h.powS 4).mul (h.powS 7)) (by decide)).congr
    fun _ ↦ pow_mul _ _ _

theorem lmask : PT x (fun i ↦ size (Finset (SecondSeed (j i)))) :=
  h.bits (h.powS 7) (by decide)

theorem edge : PT x (fun i ↦ size (Finset (PairL (j i)))) :=
  h.bits ((h.powS 7).mul (h.powS 7)) (by decide)

theorem secondTrial : PT x (fun i ↦ size (SecondTrial (j i))) :=
  h.lmask.mul (h.lmask.mul (h.edge.mul (h.blocks.mul h.blocks)))

theorem logCost : PT x (fun i ↦ level (j i)) := (PT.const x 1).add h.l.clog

end Ready
end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.Ready.firstTrial
#print axioms ExplicitRIP.Bounded.FrameSearch.Ready.secondTrial
#print axioms ExplicitRIP.Bounded.FrameSearch.Ready.second
