import CounterMachine
import Mathlib.Data.Nat.Pairing

/-! # Polynomial counter evaluation on families of inputs -/

namespace ExplicitRIP.Bounded

variable {I J : Type} {S f g n b : I → ℕ} {X : I → Store}

def Within (S f : I → ℕ) : Prop := ∃ d : ℕ, ∀ i, f i ≤ (S i+2)^d

namespace Within

theorem val (S : I → ℕ) : Within S S := ⟨1, fun _ ↦ by simp⟩

theorem const (S : I → ℕ) (k : ℕ) : Within S (fun _ ↦ k) :=
  ⟨k, fun i ↦ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem mono (hf : Within S f) (h : ∀ i, g i ≤ f i) : Within S g := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun i ↦ (h i).trans (hd i)⟩

theorem pull (hf : Within S f) (r : J → I) : Within (S ∘ r) (fun j ↦ f (r j)) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun j ↦ hd (r j)⟩

theorem add (hf : Within S f) (hg : Within S g) : Within S (fun i ↦ f i + g i) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨max d e + 1, fun i ↦ ?_⟩
  have h₁ := (hd i).trans (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have h₂ := (he i).trans (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  rw [Nat.pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans ((Nat.mul_two _).ge.trans (Nat.mul_le_mul_left _ (by omega)))

theorem mul (hf : Within S f) (hg : Within S g) : Within S (fun i ↦ f i * g i) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e, fun i ↦ by rw [Nat.pow_add]; exact Nat.mul_le_mul (hd i) (he i)⟩

theorem pow (hf : Within S f) (k : ℕ) : Within S (fun i ↦ f i ^ k) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d*k, fun i ↦ by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (hd i) k⟩

end Within

/-- An expression is uniform on the whole family X. Only X i is
passed to the evaluator. S is used exclusively in the work bound. -/
def PC (X : I → Store) (S f : I → ℕ) : Prop :=
  ∃ p : Counter, (∀ i, (p.run (X i)).1 = f i) ∧ Within S (fun i ↦ (p.run (X i)).2)

open Classical in
def Pub (X : I → Store) (S : I → ℕ) (p : I → Prop) : Prop :=
  PC X S (fun i ↦ if p i then 1 else 0)

namespace PC

theorem bound (hf : PC X S f) : Within S f := by
  obtain ⟨p,hp,hw⟩ := hf
  exact hw.mono fun i ↦ by rw [← hp]; exact p.output_le _

theorem congr (hf : PC X S f) (e : ∀ i, f i = g i) : PC X S g := funext e ▸ hf

theorem read (X : I → Store) (S : I → ℕ) (slot : ℕ)
    (h : Within S (fun i ↦ X i slot)) : PC X S (fun i ↦ X i slot) :=
  ⟨.read slot,fun _ ↦ rfl,h.add (Within.const S 1)⟩

theorem succ (hf : PC X S f) : PC X S (fun i ↦ f i + 1) := by
  obtain ⟨p,hp,hw⟩ := hf
  exact ⟨.inc p,fun i ↦ congrArg Nat.succ (hp i),hw.add (Within.const S 1)⟩

theorem pred (hf : PC X S f) : PC X S (fun i ↦ f i - 1) := by
  obtain ⟨p,hp,hw⟩ := hf
  exact ⟨.dec p,fun i ↦ congrArg (fun a ↦ a-1) (hp i),hw.add (Within.const S 1)⟩

theorem const (X : I → Store) (S : I → ℕ) (k : ℕ) : PC X S (fun _ ↦ k) := by
  induction k with
  | zero => exact ⟨.zero,fun _ ↦ rfl,Within.const S 1⟩
  | succ k ih => exact ih.succ

theorem branch {u : I → ℕ} (ht : PC X S u) (hf : PC X S f) (hg : PC X S g) :
    PC X S (fun i ↦ if u i = 0 then f i else g i) := by
  obtain ⟨p,hp,hp'⟩ := ht
  obtain ⟨q,hq,hq'⟩ := hf
  obtain ⟨r,hr,hr'⟩ := hg
  refine ⟨.ifZero p q r,fun i ↦ ?_,?_⟩
  · simp only [Counter.run,hp]
    split
    · exact hq i
    · exact hr i
  · refine ((hp'.add (hq'.add hr')).add (Within.const S 1)).mono ?_
    intro i
    simp only [Counter.run]
    split <;> omega

theorem isZero (hf : PC X S f) : Pub X S (fun i ↦ f i = 0) := by
  unfold Pub
  exact (hf.branch (const X S 1) (const X S 0)).congr fun i ↦ by simp

theorem lift {t a : J → ℕ} (hf : PC X S f) (r : J → I) :
    PC (fun j ↦ push (X (r j)) (t j) (a j)) (S ∘ r) (fun j ↦ f (r j)) := by
  obtain ⟨p,hp,hw⟩ := hf
  exact ⟨.up p,fun j ↦ hp (r j),(hw.pull r).add (Within.const _ 1)⟩

theorem loop (v : I → ℕ → ℕ) (hn : PC X S n)
    (hz : PC X S (fun i ↦ v i 0)) (hb : Within S b) (hbound : ∀ i t, t ≤ n i → v i t ≤ b i)
    (hs : ∀ {J : Type} {Y : J → Store} (r : J → I),
      (∀ {f : I → ℕ}, PC X S f → PC Y (S ∘ r) (fun j ↦ f (r j))) →
      (t : J → ℕ) → PC Y (S ∘ r) t → (∀ j, t j < n (r j)) →
      PC Y (S ∘ r) (fun j ↦ v (r j) (t j)) → PC Y (S ∘ r) (fun j ↦ v (r j) (t j+1))) :
    PC X S (fun i ↦ v i (n i)) := by
  let K := Σ i, Fin (n i)
  let r : K → I := Sigma.fst
  let t : K → ℕ := fun k ↦ k.2.val
  let a : K → ℕ := fun k ↦ v (r k) (t k)
  let Y : K → Store := fun k ↦ push (X (r k)) (t k) (a k)
  have h₁ : PC Y (S ∘ r) t := read Y _ 0 ((hn.bound.pull r).mono fun k ↦ k.2.isLt.le)
  have h₂ : PC Y (S ∘ r) a := read Y _ 1
    ((hb.pull r).mono fun k ↦ hbound _ _ k.2.isLt.le)
  obtain ⟨p,hp,d,hd⟩ := hs r (fun h ↦ h.lift r) t h₁ (fun k ↦ k.2.isLt) h₂
  have step (i : I) (u : ℕ) (hu : u ≤ n i) :
      let m := Counter.steps p.run (X i) (v i 0) u
      m.1 = v i u ∧ m.2 ≤ u * ((S i+2)^d+1) := by
    induction u with
    | zero => exact ⟨rfl,Nat.zero_le _⟩
    | succ u ih =>
      obtain ⟨he,hw⟩ := ih (Nat.le_of_succ_le hu)
      have hs₁ : (p.run (push (X i) u (v i u))).1 = v i (u+1) := hp ⟨i,⟨u,hu⟩⟩
      have hs₂ : (p.run (push (X i) u (v i u))).2 ≤ (S i+2)^d := hd ⟨i,⟨u,hu⟩⟩
      simp only [Counter.steps, he, hs₁, Nat.succ_mul]
      exact ⟨trivial,by omega⟩
  have hn' := hn.bound
  obtain ⟨N,hN,cN⟩ := hn
  obtain ⟨Z,hZ,cZ⟩ := hz
  refine ⟨.loop N Z p,fun i ↦ ?_,?_⟩
  · simp only [Counter.run,hN,hZ]
    exact (step i _ le_rfl).1
  · have hw := (((Within.val S).add (Within.const S 2)).pow d).add (Within.const S 1)
    refine (((cN.add cZ).add (hn'.mul hw)).add (Within.const S 1)).mono ?_
    intro i
    simp only [Counter.run,hN,hZ]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (step i _ le_rfl).2) le_rfl

end PC
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PC.loop
