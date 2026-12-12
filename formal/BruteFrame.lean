import SignAlgorithmAccess
import AccessCostDimensions
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Exhaustive search for the frame at the slower levels

The counted objective scans every full sign array (including dummy bits)
and every full mask. Its value and the final pair of tables agree exactly
with the histogram implementation. The counts measure individual tests.
Machine-level costs lie outside this formalization.
-/

open Finset

namespace ExplicitRIP.SignAlgorithm.Brute

variable {G N I R : Type} [Fintype G] [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R]

/-- Each individual Gram or masked cross test records its loss and one visit. -/
def scan (Y : G → Seeds N I R) (l : ℕ) (b : Partial N I R) : ℕ × ℕ :=
  ∑ x : Seeds N I R,
    ((∑ z ∈ pairGrid I R, (gramLoss N I R (gramInt (fill b x) z), 1)) +
      ∑ g, ∑ P : Finset I, ∑ S : Finset I, ∑ u : Assignment R P, ∑ v : Assignment R S,
        ∑ M : Finset (I × I), (failuresAt l (Y g) (fill b x) P S u v M, 1))

def visits (N I R : Type) [Fintype N] [Fintype I] [Fintype R]
    [LinearOrder I] [LinearOrder R] (g : ℕ) :=
  2^(Fintype.card N * Fintype.card (I × R)) *
    ((pairGrid I R).card + g * (trials I R * 2^(Fintype.card I ^ 2)))

lemma seeds_card :
    Fintype.card (Seeds N I R) = 2^(Fintype.card N * Fintype.card (I × R)) := by
  unfold Seeds
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, ← pow_mul, mul_comm]

/- Each block is absent or carries one lattice point, including zero.
The two labels remain distinct when zero padding gives the same vector. -/
lemma trials_eq (I R : Type) [Fintype I] [Fintype R] [DecidableEq I] [LinearOrder R] :
    trials I R = ((grid R).card + 1)^(2 * Fintype.card I) := by
  have h := Fintype.prod_add (fun _ : I ↦ (grid R).card) (fun _ ↦ (1 : ℕ))
  simp only [prod_const, card_univ, one_pow, mul_one] at h
  simp only [trials, sum_const, card_univ, smul_eq_mul, mul_one, Assignment,
    Fintype.card_fun, Fintype.card_coe]
  rw [mul_comm 2, pow_mul, sq, h, sum_mul_sum]

theorem scan_eq (Y : G → Seeds N I R) (l : ℕ) (b : Partial N I R) :
    scan Y l b = (count Y l b, visits N I R (Fintype.card G)) := by
  apply Prod.ext
  · change _ = count Y l b
    rw [count_correct Y l b]
    simp only [scan, Prod.fst_sum, Prod.fst_add, violations, gramErrors, crossErrors]
  · simp only [scan, Prod.snd_sum, Prod.snd_add, visits, trials, sum_const, card_univ,
      smul_eq_mul, mul_one, seeds_card, Fintype.card_finset, Fintype.card_prod, sq,
      sum_mul, mul_assoc]

omit [LinearOrder N] in
/-- The same raw tests are visited for every partial assignment. -/
theorem visits_bound (g : ℕ) :
    visits N I R g ≤ 2^(countBits g (Fintype.card N) (Fintype.card I) (Fintype.card R)) := by
  have hp : (pairGrid I R).card ≤ 2^(130 * Fintype.card (I × R)) := prefixes_bits _
  have hg : g ≤ 2^g := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add hp
    (Nat.mul_le_mul hg (Nat.mul_le_mul_right _ trials_bits)))).trans ?_
  rw [← pow_add, ← pow_add]
  have h : 130 * Fintype.card (I × R) ≤
      g + (2 * Fintype.card I + 260 * Fintype.card (I × R) + Fintype.card I ^ 2) := by omega
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) _)).trans ?_
  rw [← two_mul, ← pow_succ', ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Fintype.card_prod, countBits]
  omega

/-- Count the tests in both branches before committing to a bit. -/
def greedy (f : Partial N I R → ℕ × ℕ) :
    List (N × I × R) → Partial N I R → Seeds N I R × ℕ
  | [], b => (fill b (fun _ _ ↦ false), 0)
  | a :: s, b =>
    let u := lock b a false
    let v := lock b a true
    let c := f u
    let d := f v
    let p := greedy f s (if c.1 ≤ d.1 then u else v)
    (p.1, p.2 + c.2 + d.2)

omit [Fintype N] [Fintype I] [Fintype R] in
lemma greedy_eq (f : Partial N I R → ℕ) (k : ℕ) (s : List (N × I × R)) (b : Partial N I R) :
    greedy (fun p ↦ (f p, k)) s b = ((counted f s b).1, (counted f s b).2 * k) := by
  induction s generalizing b with
  | nil => simp [greedy, counted]
  | cons a s ih => simp [greedy, counted, ih, add_mul, two_mul, add_assoc]

def oneGroup (Y : G → Seeds N I R) (l : ℕ) :=
  greedy (scan Y l) (indices N ×ˢ (indices I ×ˢ indices R)) (fun _ _ ↦ none)

theorem oneGroup_eq (Y : G → Seeds N I R) (l : ℕ) :
    oneGroup Y l = (chooseNext Y l,
      2 * Fintype.card N * Fintype.card (I × R) * visits N I R (Fintype.card G)) := by
  rw [oneGroup, funext (scan_eq Y l), greedy_eq, counted_search]
  rfl

/-- Across a list of distinct groups, each unordered pair contributes once. -/
def total (N I R : Type) [Fintype N] [Fintype I] [Fintype R]
    [LinearOrder I] [LinearOrder R] (g : ℕ) :=
  2 * Fintype.card N * Fintype.card (I × R) * 2^(Fintype.card N * Fintype.card (I × R)) *
    (g * (pairGrid I R).card + g.choose 2 * (trials I R * 2^(Fintype.card I ^ 2)))

omit [LinearOrder N] in
theorem total_bound (g : ℕ) :
    total N I R g ≤ g * (2 * Fintype.card N * Fintype.card (I × R)) * visits N I R g := by
  unfold total visits
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.choose_le_pow g 2)) _)).trans_eq ?_
  ring

variable [DecidableEq G]

def collect (N I R : Type) [Fintype N] [Fintype I] [Fintype R]
    [LinearOrder N] [LinearOrder I] [LinearOrder R] (l : ℕ) :
    List G → (G → Seeds N I R) × ℕ
  | [] => (fun _ _ _ ↦ false, 0)
  | g :: s =>
    let p := collect N I R l s
    let t := oneGroup (fun a : ↥s.toFinset ↦ p.1 a.val) l
    (Function.update p.1 g t.1, p.2 + t.2)

omit [Fintype G] in
theorem collect_eq (l : ℕ) (s : List G) (hd : s.Nodup) :
    collect N I R l s = (successive N I R l s, total N I R s.length) := by
  induction s with
  | nil => simp [collect, successive, total]
  | cons g s ih =>
    have hs := (List.nodup_cons.mp hd).2
    rw [collect, successive, ih hs]
    dsimp only
    rw [oneGroup_eq, Fintype.card_coe, List.toFinset_card_of_nodup hs, List.length_cons]
    apply Prod.ext
    · rfl
    · dsimp only [total, visits]
      rw [Nat.choose_succ_succ _ 1, Nat.choose_one_right]
      ring

end ExplicitRIP.SignAlgorithm.Brute

#print axioms ExplicitRIP.SignAlgorithm.Brute.trials_eq
#print axioms ExplicitRIP.SignAlgorithm.Brute.scan_eq
#print axioms ExplicitRIP.SignAlgorithm.Brute.visits_bound
#print axioms ExplicitRIP.SignAlgorithm.Brute.oneGroup_eq
#print axioms ExplicitRIP.SignAlgorithm.Brute.total_bound
#print axioms ExplicitRIP.SignAlgorithm.Brute.collect_eq

open Filter ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.RipSize.Algorithm.BruteFrame

open FrameCost

/-- The first term counts ternary words. The second counts all Gram and
masked cross tests, including the repeated calls after fixing each bit. -/
def tests (j : ℕ) :=
  firstVisits j + Brute.total (MaskRow j) (SecondSeed j) (BlockIndex j) (Q j)

theorem tests_eq (j : ℕ) :
    tests j = 2 * 2^(batch j * K j) * 3^K j +
      2 * NF j * mF j * 2^(NF j * mF j) *
        (Q j * gramVisits j + (Q j).choose 2 *
          (((grid (BlockIndex j)).card + 1)^(2 * L j) * 2^(L j ^ 2))) := by
  simp only [tests, firstVisits, firstCandidates_length, ternary_count, Brute.total,
    Brute.trials_eq, Fintype.card_prod, Fintype.card_fin, mF, gramVisits]

/-- Both tables with a counter of individual tests. -/
def generate (j : ℕ) : FrameTables j × ℕ :=
  let p := compared (ternaryWorst (walshInt (walshLabel j))) (fun _ ↦ false)
    (firstCandidates (BatchIndex j) (FirstSeed j))
  let t := Brute.collect (MaskRow j) (SecondSeed j) (BlockIndex j)
    (1 + Nat.clog 2 (L j)) (secondOrder j)
  (⟨p.1, t.1⟩, p.2 * Fintype.card (FirstSeed j → Option Bool) + t.2)

theorem generate_eq (j : ℕ) : generate j = (frameTables j, tests j) := by
  have hd : (secondOrder j).Nodup := by
    simpa [secondOrder] using
      (ordered_nodup (BatchIndex j)).product (ordered_nodup (BatchIndex j))
  rw [generate, compared_eq, Brute.collect_eq _ _ hd, order_length]
  rfl

theorem cached_entry (j : ℕ) [NeZero j] (hj : 4 ≤ j) :
    ∀ a s τ z i, (actualFrame j hj).A a s τ z i =
      entry (T₀ j) (FrameTables.bit j (generate j).1 a s τ z i) := by
  rw [generate_eq]
  exact FrameCost.cached_entry j hj

theorem tests_bound (j : ℕ) : tests j ≤ 2^(272 * batch j^23) := by
  have hp : 0 < batch j^23 := Nat.pow_pos (batch_pos j)
  have mono (k : ℕ) (hk : k ≤ 23) : batch j^k ≤ batch j^23 :=
    Nat.pow_le_pow_right (batch_pos j) hk
  have pow (k : ℕ) (hk : k ≤ 23) : batch j^k ≤ 2^(batch j^23) :=
    (mono k hk).trans Nat.lt_two_pow_self.le
  have ha := (firstVisits_bound j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 4 (mono 3 (by decide))))
  have hb := Brute.visits_bound (N := MaskRow j) (I := SecondSeed j) (R := BlockIndex j) (Q j)
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hb
  have hc := hb.trans (Nat.pow_le_pow_right (by decide) (countBits_bound j))
  have hd := Brute.total_bound (N := MaskRow j) (I := SecondSeed j) (R := BlockIndex j) (Q j)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hd
  have hm : mF j ≤ 2^(batch j^23) := by rw [m_eq]; exact pow 11 (by decide)
  have hn := (n_le j).trans (pow 12 (by decide))
  have hq : Q j ≤ 2^(batch j^23) := pow 2 (by decide)
  have hs := hd.trans (Nat.mul_le_mul
    (Nat.mul_le_mul hq (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hm)) hc)
  rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add] at hs
  have h₁ : firstVisits j ≤ 2^(271 * batch j^23) :=
    ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : Brute.total (MaskRow j) (SecondSeed j) (BlockIndex j) (Q j) ≤
      2^(271 * batch j^23) :=
    hs.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← two_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {x j E D : ℕ}

/-- The extra logarithm in the slow level selection leaves space for
every fixed power of J, and even for J^J. -/
theorem room (hf : Slow.Fit x j E) : batch j ^ batch j ≤ d E := by
  have hj := hf.level
  have h₁ : 40*j * batch j ≤ 2^(40*j + 40*j) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h₂ : 2^(40*j + 40*j + 1) ≤ minimum j :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h₂
  have hp : 0 < (2:ℕ)^(40*j + 40*j) := by positivity
  have hh : 4 * batch j ^ batch j ≤ 2^(minimum j + 1) := by
    rw [show (4:ℕ) = 2^2 by decide, batch, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold batch at h₁
    omega
  have hm := hf.margin
  have ht := hf.tight
  unfold d
  omega

private lemma absorb (hf : Slow.Fit x j E) {c k : ℕ} (hc : c ≤ batch j) (hk : k < batch j) :
    c * batch j^k ≤ d E := by
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (batch_pos j) hk).trans (room hf)

lemma batch_large (hf : Slow.Fit x j E) : 272 ≤ batch j := by
  have hj := hf.level
  exact le_trans (by decide : 272 ≤ (2:ℕ)^9) (Nat.pow_le_pow_right (by decide) (by omega))

theorem tests_le (hf : Slow.Fit x j E) : tests j ≤ q E := by
  have hj := batch_large hf
  exact (tests_bound j).trans (Nat.pow_le_pow_right (by decide) (absorb hf hj (by omega)))

/-- Room for an extra exhaustive loop over *all groups simultaneously*.
The generated table itself only needs the per-group scans above. -/
def arrays (j : ℕ) :=
  Fintype.card (FrameGroupIndex j → Seeds (MaskRow j) (SecondSeed j) (BlockIndex j))

lemma arrays_eq (j : ℕ) : arrays j = 2^(Q j * NF j * mF j) := by
  unfold arrays FrameGroupIndex
  rw [Fintype.card_fun, Brute.seeds_card, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin, Q, mF, ← pow_mul]
  congr 1
  ring

theorem polynomial (hf : Slow.Fit x j E) (a b : ℕ) (hc : 273*b + a ≤ batch j) :
    (arrays j * tests j)^b * d E^a ≤ q E := by
  have hj := hf.level
  have ha : arrays j ≤ 2^(batch j^25) := by
    rw [arrays_eq, Q, m_eq]
    apply Nat.pow_le_pow_right (by decide)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (n_le j))).trans_eq ?_
    rw [← pow_add, ← pow_add]
  have ht : tests j ≤ 2^(272 * batch j^25) :=
    (tests_bound j).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (batch_pos j) (by decide))))
  have hd : d E ≤ 2^(batch j^25) := by
    have hh := hf.fits
    unfold colBits rowBits at hh
    have he : d E ≤ Nat.log 2 x + 1 := by unfold d; omega
    refine (he.trans hf.bit_upper).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [batch, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul ha ht) b)
    (Nat.pow_le_pow_left hd a)).trans ?_
  rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hJ := batch_large hf
  exact le_trans (le_of_eq (by ring)) (absorb hf hc (show 25 < batch j by omega))

/-- The comparison uses the final dimensions in both resize modes. -/
theorem selected (hD : 0 < D) :
    ∀ᶠ x : ℕ in atTop,
      (generate (Slow.level x)).2 ≤ q (Slow.exponent D x) ∧
      q (Slow.exponent D x)^2 ≤ x ∧
      q (Slow.exponent D x)^2 ≤ Slow.rows D x ∧
      q (Slow.exponent D x)^2 ≤ Slow.columns D x := by
  filter_upwards [Slow.eventually_fit hD 4] with x hx
  obtain ⟨_,hf,_,_⟩ := hx
  rw [generate_eq]
  refine ⟨tests_le hf, ?_⟩
  rw [q, ← pow_mul, mul_comm (d _)]
  refine ⟨Access.row_bits hf.pos hf.fits, Access.column_bits _ _ _, ?_⟩
  apply Nat.pow_le_pow_right (by decide)
  unfold colBits rowBits d
  omega

/-- Any fixed number of nested complete scans and polynomial arithmetic
in the field degree still fit in q at the selected levels. -/
theorem selected_polynomial (hD : 0 < D) (a b : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      (arrays (Slow.level x) * (generate (Slow.level x)).2)^b *
        d (Slow.exponent D x)^a ≤ q (Slow.exponent D x) := by
  filter_upwards [Slow.eventually_fit hD (273*b + a)] with x hx
  obtain ⟨hj,hf,_,_⟩ := hx
  rw [generate_eq]
  exact polynomial hf a b (hj.trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))

end ExplicitRIP.RipSize.Algorithm.BruteFrame

#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.tests_eq
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.generate_eq
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.cached_entry
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.tests_bound
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.room
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.tests_le
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.arrays_eq
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.polynomial
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.selected
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.selected_polynomial
