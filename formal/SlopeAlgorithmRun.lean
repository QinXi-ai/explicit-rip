import SlopeAlgorithmLengths
import SlopeAlgorithmEval
import SlopeOutputBase

/-! # The deterministic two-index slope map

One call reads one word and two integer seeds. Both seeds are reused at
every step. No input law or intermediate deletion is an argument.
-/

open Finset

namespace ExplicitRIP.Slope.Algorithm

variable {m n s l l' : ℕ}

/-- Slope at the padded point, with the two evaluated shifts zero-extended
to the slope field. In a valid implementation division by zero returns zero. -/
def quotient (D : Library) (s : ℕ) (z : Word m) (u : Word l) (v : Word l') : Word s :=
  let p := pair s z
  let A := D s
  A.div (A.add p.2 (word s u.val)) (A.add p.1 (word s v.val))

def update (D : Library) (ν b₁ b₂ l₁ l₂ i j : ℕ) (z : Word m) (x : Word n) : Word ν :=
  let u := evaluate D l₁ j (evaluate D b₁ i x)
  let v := evaluate D l₂ j (evaluate D b₂ i x)
  quotient D ν z u v

def run (D : Library) (l₀ i j : ℕ) (x : Word n) : (b : ℕ) → Word (stageBits l₀ b)
  | 0 => evaluate D l₀ i x
  | b+1 =>
    let m := stageBits l₀ b
    let l := leftBits b m
    update D (nextBits m) (blockFactor b * slopeSplit * l₀) (blockFactor (b+1) * l₀)
      l (rightBits l) i j (run D l₀ i j x b) x

/-- Output the first t bits in the same low-bit-first convention.
The pair of seeds is encoded by i*k+j. -/
def table (D : Library) (b t k : ℕ) (seed : ℕ) (x : Word n) : Word t :=
  word t (run D (2^b*t) (seed/k) (seed%k) x b).val

def first (D : Library) (b J n₀ : ℕ) (seed : Fin (J^2)) (x : Word n₀) :
    Word (n₀ / samplerM₁ b) :=
  table D b _ J seed.val x

def second (D : Library) (b J n₀ : ℕ) (seed : Fin (J^7)) (x : Word (samplerB J*n₀)) :
    Word (n₀ / samplerM₂ b) :=
  table D b _ (J^3) seed.val x

variable {D : Library} {F : Type} [Field F]

lemma quotient_eq (H : Model (D s) F) (z : Word m) (u : Word l) (v : Word l') :
    H.code (quotient D s z u v) = slope (H.code (pair s z).1, H.code (pair s z).2)
      (H.code (word s u.val)) (H.code (word s v.val)) := by
  simp only [quotient,slope,H.add,H.div]

lemma quotient_zero (H : Model (D s) F) (z : Word m) (u : Word l) (v : Word l')
    (h : (D s).add (pair s z).1 (word s v.val) = word s 0) :
    quotient D s z u v = word s 0 := by
  apply H.code.injective
  simp only [quotient,h,H.div,H.zero,div_zero]

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.quotient_eq
#print axioms ExplicitRIP.Slope.Algorithm.quotient_zero
