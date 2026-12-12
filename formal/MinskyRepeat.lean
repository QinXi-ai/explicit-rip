import MinskyFrame

/-! # Amortized cost of a complete loop

Clearing an old accumulator is charged once to the preceding answer.
In particular a loop of small-cost bodies does not incur a factor equal
to the maximum accumulator value on every iteration.
-/

namespace ExplicitRIP.Bounded.Block

def Costs (p : Block) (s u : Registers) (budget : ℕ) : Prop :=
  ∃ t, Exec p s t u ∧ t ≤ budget

/-- An externally specified sequence of values, together with a bound
on the cost of computing the next value in the three-register frame. -/
structure Schedule (s : Registers) (b : ℕ) (body : Block) (k : ℕ) where
  value : ℕ → ℕ
  work : ℕ → ℕ
  charge : ℕ → ℕ
  start : work 0 = 0
  next : ∀ i, work (i+1) = work i + charge i + 1
  bound : ∀ i, value (i+1) ≤ charge i
  run : ∀ n i, Costs body (frame s b n (value i) i)
    (put (frame s b n (value i) i) (b+3) (value (i+1))) (k * charge i)

variable {s : Registers} {b k : ℕ} {body : Block}

theorem Schedule.value_le (A : Schedule s b body k) (n : ℕ) :
    A.value n ≤ A.value 0 + A.work n := by
  cases n with
  | zero => omega
  | succ n =>
    have := A.bound n
    rw [A.next]
    omega

theorem Schedule.repeat (A : Schedule s b body k) (hs : Clean s b) (n i : ℕ) :
    ∃ t, Exec (.rep b (advance b body)) (frame s b n (A.value i) i) t
      (frame s b 0 (A.value (i+n)) (i+n)) ∧
      t + (k+4)*A.work i ≤ A.value i + (k+4)*A.work (i+n) + 1 := by
  induction n generalizing i with
  | zero =>
    refine ⟨1, .repZero (by rw [frame_count]), ?_⟩
    change 1 + (k+4)*A.work i ≤ A.value i + (k+4)*A.work i + 1
    omega
  | succ n ih =>
    obtain ⟨t,ht,hcost⟩ := A.run n i
    have hbody := exec_advance hs ht
    rw [← frame_dec] at hbody
    obtain ⟨v,hv,hrest⟩ := ih (i+1)
    rw [show i+1+n = i+(n+1) by omega] at hv hrest
    refine ⟨_, .repPos (by rw [frame_count]; omega) hbody hv, ?_⟩
    have := A.bound i
    rw [A.next i] at hrest
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at hrest ⊢
    omega

theorem exec_boundedLoop (A : Schedule s b body k) (hs : Clean s b)
    {count init : Block} {n wn wz kn kz : ℕ}
    (hn : n ≤ wn) (hz : A.value 0 ≤ wz)
    (hcount : Costs count s (put s b n) (kn * wn))
    (hinit : Costs init (put s b n) (put (put s b n) (b+1) (A.value 0)) (kz * wz)) :
    Costs (boundedLoop b count init body) s (put s b (A.value n))
      ((kn+kz+k+6) * (wn+wz+A.work n+1)) := by
  obtain ⟨t,ht,htc⟩ := hcount
  obtain ⟨u,hu,huc⟩ := hinit
  obtain ⟨v,hv,hvc⟩ := A.repeat hs n 0
  rw [frame_start hs, Nat.zero_add] at hv
  rw [A.start, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hvc
  refine ⟨_, ht.seq (hu.seq (hv.seq (exec_finish hs _ _))), ?_⟩
  have := A.value_le n
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at hvc ⊢
  omega

end ExplicitRIP.Bounded.Block

#print axioms ExplicitRIP.Bounded.Block.Schedule.repeat
#print axioms ExplicitRIP.Bounded.Block.exec_boundedLoop
