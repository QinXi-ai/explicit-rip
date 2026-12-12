import BitSimulation
import CounterSimulation
import MinskyCompiler

/-! # Three-input programs with a common bound

The parameter b controls both resource estimates. The machine receives
only n, r and c, so the same input works for every admissible bound.
-/

namespace ExplicitRIP.Bounded

private structure Triple where
  b : ℕ
  n : ℕ
  r : ℕ
  c : ℕ
  hn : n ≤ b
  hr : r ≤ 5*(b+1)
  hc : c ≤ b+2

private def store (u : Triple) := input u.n u.r u.c

private theorem stack_bound {y b d a : ℕ} (h : y ≤ (b+2)^(d+1)) :
    a * y.size ≤ ((d+1)*a) * (b+2).size := by
  have hl : y.size ≤ (b+2).size * (d+1) := by
    rw [Nat.size_le, pow_mul]
    exact h.trans_lt (Nat.pow_lt_pow_left (Nat.lt_size_self _) (Nat.succ_ne_zero _))
  rw [Nat.mul_comm (d+1), Nat.mul_assoc, Nat.mul_comm (d+1)]
  exact Nat.mul_le_mul_left _ hl

theorem ternary {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ {I : Type} {x n r c : I → ℕ},
      PT x n → PT x r → PT x c → PT x (fun i ↦ f (n i) (r i) (c i))) :
    ∃ (P : Tape.Machine) (a : ℕ), ∀ b n r c : ℕ, n ≤ b → r ≤ 5*(b+1) → c ≤ b+2 →
      P.Executes n r c (f n r c) ((b+2)^a) (a * (b+2).size) := by
  have hn : Within Triple.b Triple.n := (Within.val Triple.b).mono Triple.hn
  have hr : Within Triple.b Triple.r :=
    ((Within.const Triple.b 5).mul ((Within.val Triple.b).add (Within.const Triple.b 1))).mono
      Triple.hr
  have hc : Within Triple.b Triple.c :=
    ((Within.val Triple.b).add (Within.const Triple.b 2)).mono Triple.hc
  let x := fun u : Triple ↦ Nat.pair u.n (Nat.pair u.r u.c)
  have hx := PT.input x
  have pn : PT x Triple.n := hx.left.congr fun _ ↦ by simp [x]
  have pr : PT x Triple.r := hx.right.left.congr fun _ ↦ by simp [x]
  have pc : PT x Triple.c := hx.right.right.congr fun _ ↦ by simp [x]
  have gn : PC store Triple.b Triple.n := PC.read store Triple.b 0 hn
  have gr : PC store Triple.b Triple.r := PC.read store Triple.b 1 hr
  have gc : PC store Triple.b Triple.c := PC.read store Triple.b 2 hc
  obtain ⟨p,hp,hw⟩ := (h pn pr pc).counter (gn.pair (gr.pair gc))
  obtain ⟨F,k,hF⟩ := p.realize_finite
  obtain ⟨P,a,hP⟩ := Tape.simulation F
  have hi := (hn.add hr).add hc
  have ht := ((hi.add hw).add (Within.const Triple.b 2)).pow k
  obtain ⟨d,hd⟩ := (hi.add ht).add (Within.const Triple.b 2)
  refine ⟨P,(d+1)*a,fun b n r c hn hr hc ↦ ?_⟩
  let u : Triple := ⟨b,n,r,c,hn,hr,hc⟩
  obtain ⟨t,ht,he⟩ := hF n r c
  have eq : (p.run (input n r c)).1 = f n r c := hp u
  rw [eq] at he
  have hsize : n+r+c+t+2 ≤ (b+2)^(d+1) := by
    refine (Nat.add_le_add_right (Nat.add_le_add_left ht (n+r+c)) 2).trans ?_
    exact (hd u).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  obtain ⟨v,hv,z,hz,hl,ho,htrace⟩ := hP n r c t _ he
  rw [pow_mul]
  refine ⟨v,hv.trans (Nat.pow_le_pow_left hsize _),z,hz,hl,ho,fun i hi ↦ ?_⟩
  obtain ⟨w,hw,hs⟩ := htrace i hi
  exact ⟨w,hw,fun j ↦ (hs j).trans (stack_bound hsize)⟩

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.ternary
