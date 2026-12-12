import ReferenceFieldCost
import ReferenceSampler

/-! Compare the linear test against independent trial division in F₂[X].
A word r represents X^s + r. The divisor is monic of degree e.
All candidates through degree ten are checked, including X and X+1.
-/

open ExplicitRIP.RipSize.Algorithm
open Binary.Reference

namespace ExplicitRIP.Examples.Fields

def divides (s e f g : ℕ) : Bool :=
  let steps := (List.range (s-e+1)).reverse
  (steps.foldl (fun a i ↦ if a.testBit (i+e) then a ^^^ (g <<< i) else a) f) == 0

def byDivision (s r : ℕ) : Bool :=
  let f := (1 <<< s) + r
  ((List.range (s/2)).map (· + 1)).all fun e ↦
    (List.range (1 <<< e)).all fun u ↦ !(divides s e f ((1 <<< e)+u))

def check (s : ℕ) : Bool × ℕ × ℕ :=
  if h : 0 < s then
    let counts := (List.range (2^s)).map fun r ↦
      let v := (Binary.index s).symm ⟨r % (2^s),Nat.mod_lt _ (by positivity)⟩
      let c := fieldTestCost h v
      (fieldTest h v == c.1 && c.1 == byDivision s r && c.2 ≤ 4*s^3, c.1)
    (counts.all Prod.fst, counts.countP Prod.snd, (Binary.index s (selectReduction h)).val)
  else (false,0,0)

#guard ((List.range 10).map fun s ↦ check (s+1)) ==
  [(true,2,0), (true,1,3), (true,2,3), (true,3,3), (true,6,5),
   (true,9,3), (true,18,3), (true,30,27), (true,56,3), (true,99,9)]

end ExplicitRIP.Examples.Fields
