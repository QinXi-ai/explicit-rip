import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

/-! # A fixed language of bounded loops on natural numbers

All programs have one natural number as input. Pairs encode multiple
inputs. The only iteration instruction takes both a trip count and
a bound on its accumulator. Both are evaluated before the loop.
The two arms of a conditional may be different programs.
-/

namespace ExplicitRIP.Bounded

inductive Op
  | left | right | log | clog | minFac
  | add | sub | mul | div | mod | xor | eq | le | lt

def Op.run (op : Op) (a : ℕ) : ℕ :=
  let u := (Nat.unpair a).1
  let v := (Nat.unpair a).2
  match op with
  | .left => u
  | .right => v
  | .log => Nat.log 2 a
  | .clog => Nat.clog 2 a
  | .minFac => Nat.minFac a
  | .add => u + v
  | .sub => u - v
  | .mul => u * v
  | .div => u / v
  | .mod => u % v
  | .xor => u ^^^ v
  | .eq => if u = v then 1 else 0
  | .le => if u ≤ v then 1 else 0
  | .lt => if u < v then 1 else 0

inductive Program
  | input
  | const (c : ℕ)
  | op (a : Op) (arg : Program)
  | pair (p q : Program)
  | comp (p q : Program)
  | branch (t p q : Program)
  | loop (n b z step : Program)

namespace Program

def iter (body : ℕ → ℕ) (x b z : ℕ) : ℕ → ℕ
  | 0 => min b z
  | t + 1 => min b (body (Nat.pair x (Nat.pair t (iter body x b z t))))

def eval : Program → ℕ → ℕ
  | .input, x => x
  | .const c, _ => c
  | .op a p, x => a.run (eval p x)
  | .pair p q, x => Nat.pair (eval p x) (eval q x)
  | .comp p q, x => eval p (eval q x)
  | .branch t p q, x => if eval t x = 1 then eval p x else eval q x
  | .loop n b z step, x => iter (eval step) x (eval b x) (eval z x) (eval n x)

end Program

/-- I indexes valid examples. Only the number x i is available to the program. -/
def PT {I : Type} (x f : I → ℕ) : Prop := ∃ p : Program, ∀ i, p.eval (x i) = f i

open Classical in
def PB {I : Type} (x : I → ℕ) (f : I → Prop) : Prop := PT x (fun i ↦ if f i then 1 else 0)

variable {I J : Type} {x f g b n : I → ℕ} {y : J → ℕ} {p q : I → Prop}

namespace PT

theorem input (x : I → ℕ) : PT x x := ⟨.input, fun _ ↦ rfl⟩

theorem const (x : I → ℕ) (c : ℕ) : PT x (fun _ ↦ c) := ⟨.const c, fun _ ↦ rfl⟩

theorem congr (hf : PT x f) (e : ∀ i, f i = g i) : PT x g := funext e ▸ hf

theorem pull (hf : PT x f) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    PT y (fun j ↦ f (r j)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hr
  exact ⟨.comp u v, fun j ↦ by rw [Program.eval, hv, hu]⟩

theorem pair (hf : PT x f) (hg : PT x g) : PT x (fun i ↦ Nat.pair (f i) (g i)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨.pair u v, fun i ↦ by rw [Program.eval, hu, hv]⟩

theorem op (hf : PT x f) (a : Op) : PT x (fun i ↦ a.run (f i)) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨.op a u, fun i ↦ by rw [Program.eval, hu]⟩

theorem left (hf : PT x f) : PT x (fun i ↦ (Nat.unpair (f i)).1) := hf.op .left
theorem right (hf : PT x f) : PT x (fun i ↦ (Nat.unpair (f i)).2) := hf.op .right
theorem log (hf : PT x f) : PT x (fun i ↦ Nat.log 2 (f i)) := hf.op .log
theorem clog (hf : PT x f) : PT x (fun i ↦ Nat.clog 2 (f i)) := hf.op .clog
theorem minFac (hf : PT x f) : PT x (fun i ↦ Nat.minFac (f i)) := hf.op .minFac

theorem add (hf : PT x f) (hg : PT x g) : PT x (fun i ↦ f i + g i) :=
  ((hf.pair hg).op .add).congr fun _ ↦ by simp [Op.run]

theorem sub (hf : PT x f) (hg : PT x g) : PT x (fun i ↦ f i - g i) :=
  ((hf.pair hg).op .sub).congr fun _ ↦ by simp [Op.run]

theorem mul (hf : PT x f) (hg : PT x g) : PT x (fun i ↦ f i * g i) :=
  ((hf.pair hg).op .mul).congr fun _ ↦ by simp [Op.run]

theorem div (hf : PT x f) (hg : PT x g) : PT x (fun i ↦ f i / g i) :=
  ((hf.pair hg).op .div).congr fun _ ↦ by simp [Op.run]

theorem mod (hf : PT x f) (hg : PT x g) : PT x (fun i ↦ f i % g i) :=
  ((hf.pair hg).op .mod).congr fun _ ↦ by simp [Op.run]

theorem xor (hf : PT x f) (hg : PT x g) : PT x (fun i ↦ f i ^^^ g i) :=
  ((hf.pair hg).op .xor).congr fun _ ↦ by simp [Op.run]

theorem eq (hf : PT x f) (hg : PT x g) : PB x (fun i ↦ f i = g i) := by
  unfold PB
  exact ((hf.pair hg).op .eq).congr fun _ ↦ by simp [Op.run]

theorem lt (hf : PT x f) (hg : PT x g) : PB x (fun i ↦ f i < g i) := by
  unfold PB
  exact ((hf.pair hg).op .lt).congr fun _ ↦ by simp [Op.run]

theorem le (hf : PT x f) (hg : PT x g) : PB x (fun i ↦ f i ≤ g i) := by
  unfold PB
  exact ((hf.pair hg).op .le).congr fun _ ↦ by simp [Op.run]

theorem loop (v : I → ℕ → ℕ) (hn : PT x n) (hb : PT x b)
    (hz : PT x (fun i ↦ v i 0)) (hbound : ∀ i t, t ≤ n i → v i t ≤ b i)
    (hs : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
       (t : J → ℕ) → PT y t → (∀ j, t j < n (r j)) →
       PT y (fun j ↦ v (r j) (t j)) → PT y (fun j ↦ v (r j) (t j+1))) :
    PT x (fun i ↦ v i (n i)) := by
  let K := Σ i, Fin (n i)
  let code : K → ℕ := fun k ↦ Nat.pair (x k.1) (Nat.pair k.2.val (v k.1 k.2.val))
  have ha := input code
  have h₁ : PT code (fun k ↦ x k.1) := ha.left.congr fun _ ↦ by simp [code]
  have h₂ : PT code (fun k ↦ k.2.val) := ha.right.left.congr fun _ ↦ by simp [code]
  have h₃ : PT code (fun k ↦ v k.1 k.2.val) := ha.right.right.congr fun _ ↦ by simp [code]
  obtain ⟨P,hP⟩ := hs Sigma.fst h₁ _ h₂ (fun k ↦ k.2.isLt) h₃
  obtain ⟨N,hN⟩ := hn
  obtain ⟨B,hB⟩ := hb
  obtain ⟨Z,hZ⟩ := hz
  refine ⟨.loop N B Z P, fun i ↦ ?_⟩
  rw [Program.eval,hN,hB,hZ]
  suffices ∀ t, t ≤ n i → Program.iter P.eval (x i) (b i) (v i 0) t = v i t from
    this (n i) le_rfl
  intro t ht
  induction t with
  | zero => exact min_eq_right (hbound i _ ht)
  | succ t ih =>
    have step : P.eval (Nat.pair (x i) (Nat.pair t (v i t))) = v i (t+1) :=
      hP ⟨i,⟨t,ht⟩⟩
    rw [Program.iter, ih (Nat.le_of_succ_le ht), step, min_eq_right (hbound i _ ht)]

theorem pow (hf : PT x f) (hg : PT x g) (hb : PT x b) (h : ∀ i, f i ^ g i ≤ b i) :
    PT x (fun i ↦ f i ^ g i) := by
  refine loop (fun i k ↦ f i ^ k) hg (hb.add (const x 1)) ?_ ?_ ?_
  · simpa using (const x 1)
  · intro i t ht
    by_cases hi : f i = 0
    · cases t <;> simp [hi]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hi) ht).trans
      ((h i).trans (Nat.le_succ _))
  · intro K z r hr t _ _ hv
    exact (hv.mul (hf.pull r hr)).congr fun _ ↦ (pow_succ _ _).symm

theorem pow_const (hf : PT x f) (k : ℕ) : PT x (fun i ↦ f i ^ k) := by
  induction k with
  | zero => simpa using (const x 1)
  | succ k ih => exact (ih.mul hf).congr fun _ ↦ (pow_succ _ _).symm

end PT

namespace PB

open Classical

theorem congr (hp : PB x p) (e : ∀ i, p i ↔ q i) : PB x q :=
  (funext fun i ↦ propext (e i)) ▸ hp

theorem of_iff (hf : PT x f) (e : ∀ i, (f i = 1) ↔ p i) : PB x p :=
  (hf.eq (PT.const x 1)).congr e

theorem const (x : I → ℕ) (a : Prop) : PB x (fun _ ↦ a) :=
  PT.const x (if a then 1 else 0)

theorem pull (hp : PB x p) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    PB y (fun j ↦ p (r j)) := PT.pull hp r hr

theorem ite (hp : PB x p) (hf : PT x f) (hg : PT x g) [∀ i, Decidable (p i)] :
    PT x (fun i ↦ if p i then f i else g i) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  obtain ⟨t,ht⟩ := hp
  refine ⟨.branch t u v, fun i ↦ ?_⟩
  rw [Program.eval,ht,hu,hv]
  by_cases h : p i <;> simp [h]

theorem test (hp : PB x p) [∀ i, Decidable (p i)] :
    PT x (fun i ↦ if p i then 1 else 0) := hp.ite (PT.const x 1) (PT.const x 0)

theorem not (hp : PB x p) : PB x (fun i ↦ ¬ p i) := by
  apply of_iff (hp.ite (PT.const x 0) (PT.const x 1))
  intro i
  by_cases h : p i <;> simp [h]

theorem and (hp : PB x p) (hq : PB x q) : PB x (fun i ↦ p i ∧ q i) := by
  apply of_iff (hp.ite hq.test (PT.const x 0))
  intro i
  by_cases h : p i <;> simp [h]

theorem or (hp : PB x p) (hq : PB x q) : PB x (fun i ↦ p i ∨ q i) := by
  apply of_iff (hp.ite (PT.const x 1) hq.test)
  intro i
  by_cases h : p i <;> simp [h]

theorem imp (hp : PB x p) (hq : PB x q) : PB x (fun i ↦ p i → q i) :=
  (hp.not.or hq).congr fun _ ↦ or_iff_not_imp_left.trans (by simp)

theorem iff (hp : PB x p) (hq : PB x q) : PB x (fun i ↦ p i ↔ q i) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ ↦ iff_iff_implies_and_implies.symm

end PB
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PT.loop
#print axioms ExplicitRIP.Bounded.PT.pow
