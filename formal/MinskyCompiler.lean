import MinskyTranslation
import MinskyTable
import MinskyTableFinite

/-! # An explicit finite register-machine compiler

Registers 0, 1 and 2 hold the inputs, register 3 represents the zero tail
of the source store, and execution uses fresh registers starting at 4.
The generated table, number of registers and time multiplier are fixed
by the expression, independently of all three runtime arguments.
-/

namespace ExplicitRIP.Bounded.Counter

def layout (k : ℕ) := min k 3

lemma layout_lt (k : ℕ) : layout k < 4 := Nat.lt_succ_of_le (min_le_right k 3)

lemma input_layout (n i j : ℕ) : input n i j ∘ layout = input n i j := by
  funext k
  rcases k with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rw [Function.comp_apply, layout, min_eq_right (by omega)]
    rfl

lemma input_clean (n i j : ℕ) : Clean (input n i j) 4 := by
  intro k hk
  rw [show k = k-3+3 by omega]
  rfl

def wrapped (p : Counter) : Block :=
  .seq (p.emitBlock layout 4) (.seq (.clear 0) (.transfer 4 0))

def compile (p : Counter) : Machine := p.wrapped.machine

/-- Linear simulation, including erasing the first input and writing the
answer to register zero. The time counts individual machine transitions. -/
theorem compile_linear (p : Counter) (n i j : ℕ) :
    ∃ t : ℕ, t ≤ (p.factor+2) * (p.run (input n i j)).2 + n + 2 ∧
      outputs p.compile n i j t (p.run (input n i j)).1 := by
  obtain ⟨t,he,ht⟩ := p.simulates layout 4 layout_lt _ (input_clean n i j)
  rw [input_layout] at he ht
  let a := (p.run (input n i j)).1
  let s := put (input n i j) 4 a
  have hc := Block.exec_clear s 0
  have hd := Block.exec_transfer (put s 0 0) (show 4 ≠ 0 by decide)
  rw [show s 0 = n by rfl] at hc
  rw [show put s 0 0 4 = a by rfl, put_same, Nat.zero_add] at hd
  obtain ⟨b,hr,hh⟩ := Block.realize (he.seq (hc.seq hd))
  refine ⟨_, ?_, b, _, hr, hh, put_same _ _ _⟩
  have hv : a ≤ (p.run (input n i j)).2 := p.output_le _
  rw [Nat.add_mul]
  omega

theorem compile_bound (p : Counter) (n i j : ℕ) :
    ∃ t : ℕ, t ≤ (n+i+j+(p.run (input n i j)).2+2)^(p.factor+4) ∧
      outputs p.compile n i j t (p.run (input n i j)).1 := by
  obtain ⟨t,ht,hout⟩ := p.compile_linear n i j
  refine ⟨t, Nat.le_trans ht ?_, hout⟩
  let w := (p.run (input n i j)).2
  let B := n+i+j+w+2
  have hB : 2 ≤ B := by unfold B; omega
  have hk : p.factor+3 ≤ B^(p.factor+3) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hB _)
  have hw := Nat.mul_le_mul_left (p.factor+2) (show w ≤ B by unfold B; omega)
  change (p.factor+2)*w+n+2 ≤ B^(p.factor+3+1)
  rw [Nat.pow_succ]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right B hk)
  rw [show (p.factor+3)*B = (p.factor+2)*B + B from Nat.succ_mul _ _]
  have : n+2 ≤ B := by unfold B; omega
  omega

theorem realize (p : Counter) :
    ∃ code : Machine, ∃ d : ℕ, ∀ n i j : ℕ, ∃ t : ℕ,
      t ≤ (n+i+j+(p.run (input n i j)).2+2)^d ∧
      outputs code n i j t (p.run (input n i j)).1 :=
  ⟨p.compile, p.factor+4, p.compile_bound⟩

/-- Both the program counter and all register addresses have finite types. -/
theorem realize_finite (p : Counter) :
    ∃ code : FiniteMachine, ∃ d : ℕ, ∀ n i j : ℕ, ∃ t : ℕ,
      t ≤ (n+i+j+(p.run (input n i j)).2+2)^d ∧
      code.outputs n i j t (p.run (input n i j)).1 := by
  refine ⟨p.compile.finite, p.factor+4, ?_⟩
  intro n i j
  obtain ⟨t,ht,hout⟩ := p.compile_bound n i j
  exact ⟨t, ht, (p.compile.finite_outputs_iff n i j _ _).mpr hout⟩

end ExplicitRIP.Bounded.Counter

#print axioms ExplicitRIP.Bounded.Counter.compile
#print axioms ExplicitRIP.Bounded.Counter.compile_linear
#print axioms ExplicitRIP.Bounded.Counter.compile_bound
#print axioms ExplicitRIP.Bounded.Counter.realize
#print axioms ExplicitRIP.Bounded.Counter.realize_finite
