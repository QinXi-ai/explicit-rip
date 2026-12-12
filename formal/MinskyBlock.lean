import MinskyMachine

/-! # Structured control flow with exact instruction counts

The conditional and the repetition test both consume one unit on the
positive branch. Skip makes no transition.
-/

namespace ExplicitRIP.Bounded

inductive Block
  | skip
  | inc (r : ℕ)
  | dec (r : ℕ)
  | seq (p q : Block)
  | cond (r : ℕ) (p q : Block)
  | rep (r : ℕ) (p : Block)

namespace Block

inductive Exec : Block → Registers → ℕ → Registers → Prop
  | skip (s : Registers) : Exec .skip s 0 s
  | inc (s : Registers) (r : ℕ) : Exec (.inc r) s 1 (incAt s r)
  | dec (s : Registers) (r : ℕ) : Exec (.dec r) s 1 (decAt s r)
  | seq {s u w : Registers} {t v : ℕ} {p q : Block}
      (hp : Exec p s t u) (hq : Exec q u v w) : Exec (.seq p q) s (t+v) w
  | condZero {s u : Registers} {r t : ℕ} {p q : Block}
      (h : s r = 0) (hp : Exec p s t u) : Exec (.cond r p q) s (1+t) u
  | condPos {s u : Registers} {r t : ℕ} {p q : Block}
      (h : 0 < s r) (hq : Exec q (decAt s r) t u) : Exec (.cond r p q) s (1+t) u
  | repZero {s : Registers} {r : ℕ} {p : Block} (h : s r = 0) : Exec (.rep r p) s 1 s
  | repPos {s u w : Registers} {r t v : ℕ} {p : Block}
      (h : 0 < s r) (hp : Exec p (decAt s r) t u) (hh : Exec (.rep r p) u v w) :
      Exec (.rep r p) s (1+t+v) w

end Block
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Block.Exec
