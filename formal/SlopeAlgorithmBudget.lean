import SlopeAlgorithmIterate

/-! # Field degrees and operation counts in one evaluation

Each list element is (binary degree, number of field operations) for
one field setup. A Horner step is one multiplication and one addition,
and a slope uses two additions and a division. This counts arithmetic
calls. A machine-time estimate also needs a bound on field setup,
arithmetic on packed integers and the integer parameter calculations.
-/

open Filter

namespace ExplicitRIP.Slope.Algorithm

def calls (n l₀ : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(l₀,2*chunks n l₀)]
  | b+1 =>
    let m := stageBits l₀ b
    let u := blockFactor b * slopeSplit * l₀
    let v := blockFactor (b+1) * l₀
    let l := leftBits b m
    let l' := rightBits l
    calls n l₀ b ++ [(u,2*chunks n u),(l,2*chunks u l),
      (v,2*chunks n v),(l',2*chunks v l'),(nextBits m,3)]

lemma setups (n l₀ B : ℕ) : (calls n l₀ B).length = 1+5*B := by
  induction B with
  | zero => simp [calls]
  | succ B ih => simp only [calls,List.length_append,List.length_cons,List.length_nil,ih]; omega

structure Budget (n l₀ B : ℕ) : Prop where
  fields : ∀ p ∈ calls n l₀ B, 0 < p.1 ∧ p.1 ≤ n
  work : ((calls n l₀ B).map Prod.snd).sum ≤ 2*n+B*(8*n+3)
  length : stageBits l₀ B ≤ l₀
  lower : l₀ ≤ 2^B*stageBits l₀ B

private lemma work_add {n B w a b c d : ℕ} (hw : w ≤ 2*n+B*(8*n+3))
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n) :
    w + (2*a + (2*b + (2*c + (2*d + (3 + 0))))) ≤ 2*n + (B+1)*(8*n+3) := by
  rw [Nat.succ_mul B]
  omega

private lemma append_calls {n B u v l l' ν : ℕ} (L : List (ℕ × ℕ))
    (hf : ∀ p ∈ L, 0 < p.1 ∧ p.1 ≤ n) (hw : (L.map Prod.snd).sum ≤ 2*n+B*(8*n+3))
    (hu : 0 < u) (hu' : u ≤ n) (hv : 0 < v) (hv' : v ≤ n)
    (hl : 0 < l) (hl' : l ≤ n) (hd : 0 < l') (hd' : l' ≤ n)
    (he : 0 < ν) (he' : ν ≤ n) :
    let K := L ++ [(u,2*chunks n u),(l,2*chunks u l),
      (v,2*chunks n v),(l',2*chunks v l'),(ν,3)]
    (∀ p ∈ K, 0 < p.1 ∧ p.1 ≤ n) ∧ (K.map Prod.snd).sum ≤ 2*n+(B+1)*(8*n+3) := by
  constructor
  · intro p hp
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp|rfl|rfl|rfl|rfl|rfl
    · exact hf _ hp
    · exact ⟨hu,hu'⟩
    · exact ⟨hl,hl'⟩
    · exact ⟨hv,hv'⟩
    · exact ⟨hd,hd'⟩
    · exact ⟨he,he'⟩
  · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]
    exact work_add hw (chunks_self n hu) ((chunks_self _ hl).trans hu')
      (chunks_self n hv) ((chunks_self _ hd).trans hv')

theorem budget (B : ℕ) :
    ∀ᶠ l₀ : ℕ in atTop, ∀ n : ℕ, blockFactor B*l₀ ≤ n → Budget n l₀ B := by
  induction B with
  | zero =>
    filter_upwards [eventually_ge_atTop 1] with l₀ hl
    intro n hn
    simp only [blockFactor,mul_zero,pow_zero,one_mul] at hn
    refine ⟨?_,?_,le_rfl,by simp [stageBits]⟩
    · simpa [calls] using And.intro (show 0 < l₀ from hl) hn
    · simpa [calls] using Nat.mul_le_mul_left 2 (chunks_self n hl)
  | succ B ih =>
    obtain ⟨he,hlo,hhi⟩ := gain_spec B
    obtain ⟨_,_,_,hstep⟩ := eventually_step_scale (rate_range B).1 he hlo hhi
    obtain ⟨M,hM⟩ := eventually_atTop.mp hstep
    filter_upwards [ih,eventually_ge_atTop 1,eventually_ge_atTop (2^B*M)] with l₀ hold h₀ hlarge
    intro n hn
    have hb : blockFactor B ≤ blockFactor (B+1) :=
      Nat.le_of_dvd (block_pos _) (block_step_dvd _)
    have h := hold n ((Nat.mul_le_mul_right _ hb).trans hn)
    have hscale := Nat.le_of_mul_le_mul_left (hlarge.trans h.lower) (by positivity : 0 < 2^B)
    obtain ⟨ν,l,l',N,W,H⟩ := hM _ hscale
    obtain ⟨rfl,rfl,rfl⟩ := scale_eq H
    have hu : 0 < blockFactor B*slopeSplit*l₀ :=
      Nat.mul_pos (Nat.mul_pos (block_pos B) (by unfold slopeSplit; decide)) h₀
    have hv := Nat.mul_pos (block_pos (B+1)) h₀
    have hu' : blockFactor B*slopeSplit*l₀ ≤ n := by
      refine (Nat.mul_le_mul_right _ ?_).trans hn
      rw [block_step]
      exact Nat.le_mul_of_pos_right _ (by decide)
    have hₙ : l₀ ≤ n := (Nat.le_mul_of_pos_left _ (block_pos _)).trans hn
    have hν := H.hshort.trans (h.length.trans hₙ)
    have ha := append_calls _ h.fields h.work hu hu' hv hn H.hl (H.hlu.trans hν)
      H.hl' (H.hlu'.trans hν) (zero_lt_one.trans H.hν) hν
    refine ⟨?_,?_,H.hshort.trans h.length,?_⟩
    · rw [calls]
      exact ha.1
    · rw [calls]
      exact ha.2
    · rw [stageBits,pow_succ,mul_assoc]
      exact h.lower.trans (Nat.mul_le_mul_left _ H.hpad)

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.setups
#print axioms ExplicitRIP.Slope.Algorithm.budget
