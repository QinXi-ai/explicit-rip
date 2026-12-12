import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Data.Nat.Size
import RipStatement

/-! # Explicit restricted isometries on a finite-alphabet Turing machine

This specification imports only the mathematical statement and Mathlib.
One distinguished stack carries the entire input and receives the answer.
Its alphabet consists of two digits and a separator. The three numbers
are in ordinary binary, most significant digit first, with a separator
after each. Zero has an empty digit string. All other stacks start empty.
-/

open Turing

namespace ExplicitRIP.Tape

abbrev Symbol := Option Bool

def digits (n : ℕ) : List Symbol := n.bits.map some

def word (n : ℕ) := (digits n).reverse

def packet (x r c : ℕ) := word x ++ (none :: (word r ++ (none :: (word c ++ [none]))))

/-- All data outside the stacks, including the local variables, are finite. -/
structure Machine where
  K : Type
  Λ : Type
  σ : Type
  finiteK : Fintype K
  finiteΛ : Fintype Λ
  finiteσ : Fintype σ
  eqK : DecidableEq K
  start : Inhabited Λ
  initial : Inhabited σ
  io : K
  code : Λ → TM2.Stmt (fun _ : K ↦ Symbol) Λ σ

namespace Machine

abbrev State (P : Machine) := TM2.Cfg (fun _ : P.K ↦ Symbol) P.Λ P.σ

def beginAt (P : Machine) (x r c : ℕ) : P.State :=
  @TM2.init P.K (fun _ ↦ Symbol) P.Λ P.σ P.start P.eqK P.initial P.io (packet x r c)

def tick (P : Machine) (s : Option P.State) : Option P.State :=
  s.bind (@TM2.step P.K (fun _ ↦ Symbol) P.Λ P.σ P.eqK P.code)

def Executes (P : Machine) (x r c out time space : ℕ) : Prop :=
  ∃ t ≤ time, ∃ z : P.State,
    P.tick^[t] (some (P.beginAt x r c)) = some z ∧ z.l = none ∧ z.stk P.io = word out ∧
    ∀ u ≤ t, ∃ y : P.State, P.tick^[u] (some (P.beginAt x r c)) = some y ∧
      ∀ k, (y.stk k).length ≤ space

def Run (P : Machine) (a x r c out : ℕ) : Prop :=
  P.Executes x r c out ((x+2)^a) (a * (x+2).size)

end Machine
end ExplicitRIP.Tape

open ExplicitRIP.Tape

namespace ExplicitRIP.Statement

/-- A single finite program on ordinary binary strings for all column requests. -/
def BitGoal : Prop :=
  (2/3:ℝ) < 640077/960100 ∧
  ∃ (P : Tape.Machine) (a : ℕ) (M K w : ℕ → ℕ)
    (s : ∀ n, Fin (M n) → Fin n → Bool) (C : ℝ),
    0 < C ∧ Guarantee (Real.log ∘ Real.log) C M id K s ∧
    (∀ n, M n ≤ 4*(n+1) ∧ (M n*n+3) * (n+2)^a ≤ (n+2)^(a+4)) ∧
    (∀ n, P.Run a n 0 0 (M n)) ∧ (∀ n, P.Run a n 0 1 (K n)) ∧ (∀ n, P.Run a n 0 2 (w n)) ∧
    (∀ n (i : Fin (M n)) (j : Fin n),
      P.Run a n (i.val+1) j.val (if s n i j then 1 else 0)) ∧
    ∀ n, M n = 4^w n ∧ ∀ i j,
      matrix (s n) i j = if s n i j then ((2:ℂ)^w n)⁻¹ else -((2:ℂ)^w n)⁻¹

/-- The prescribed row count fixes the exact common scale. -/
def BitRowsGoal : Prop :=
  (2/3:ℝ) < 640077/960100 ∧
  ∃ (P : Tape.Machine) (a : ℕ) (N K : ℕ → ℕ)
    (s : ∀ m, Fin m → Fin (N m) → Bool) (C : ℝ),
    0 < C ∧ Guarantee (Real.log ∘ Real.log) C id N K s ∧
    (∀ m, N m ≤ (m+1)^2 ∧ (m*N m+2) * (m+2)^a ≤ (m+2)^(a+4)) ∧
    (∀ m, P.Run a m 0 0 (N m)) ∧ (∀ m, P.Run a m 0 1 (K m)) ∧
    ∀ m (i : Fin m) (j : Fin (N m)),
      P.Run a m (i.val+1) j.val (if s m i j then 1 else 0)

end ExplicitRIP.Statement

/-! ### Numerical output at every requested binary precision -/

namespace ExplicitRIP.Statement

/-- A sign and p+1 magnitude bits represent an integer divided by 2^p.
The bit indexed by zero has weight one in the numerator. -/
noncomputable def approximation (p : ℕ) (positive : Bool) (bits : Fin (p+1) → Bool) : ℂ :=
  let v := ∑ k : Fin (p+1), if bits k then (2:ℂ)^k.val else 0
  (if positive then v else -v) / 2^p

/-- The same program supplies the dimension, order, exponent, signs and
all requested numerator bits. The magnitudes are shared by every entry.
A precision request has address (4(n+1)+p+1,k), outside the range used
by sign requests. The bound for all requests includes p+1 such queries. -/
def NumericGoal : Prop :=
  (2/3:ℝ) < 640077/960100 ∧
  ∃ (P : Tape.Machine) (a : ℕ) (M K w : ℕ → ℕ)
    (s : ∀ n, Fin (M n) → Fin n → Bool) (bits : ∀ _ p : ℕ, Fin (p+1) → Bool) (C : ℝ),
    0 < C ∧ Guarantee (Real.log ∘ Real.log) C M id K s ∧
    (∀ n, M n ≤ 4*(n+1) ∧ M n = 4^w n) ∧
    (∀ n, P.Run a n 0 0 (M n)) ∧ (∀ n, P.Run a n 0 1 (K n)) ∧ (∀ n, P.Run a n 0 2 (w n)) ∧
    (∀ n (i : Fin (M n)) (j : Fin n),
      P.Run a n (i.val+1) j.val (if s n i j then 1 else 0)) ∧
    ∀ n p, (M n*n+3+(p+1)) * (n+p+2)^a ≤ (n+p+2)^(a+4) ∧
      (∀ k : Fin (p+1), P.Executes n (4*(n+1)+p+1) k.val (if bits n p k then 1 else 0)
        ((n+p+2)^a) (a * (n+p+2).size)) ∧
      ∀ i j, ‖approximation p (s n i j) (bits n p) - matrix (s n) i j‖ < ((2:ℝ)^p)⁻¹

end ExplicitRIP.Statement
