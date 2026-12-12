import PencilCostArithmetic

/-! # Computing the same ordered embedding using integer operation tables -/

open Module ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

theorem pick_congr {A : Type} [Zero A] (X : Listing A) {p q : A → Prop}
    [d : DecidablePred p] [e : DecidablePred q] (h : ∀ x, p x ↔ q x) :
    X.pick p = X.pick q := by
  have he : p = q := funext (fun x ↦ propext (h x))
  subst q
  have hd : d = e := Subsingleton.elim _ _
  subst e
  rfl

namespace Arithmetic

variable {F E : Type} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E]
  {X : Listing F} {Y : Listing E} (R : Arithmetic X) (S : Arithmetic Y)

def start (s : ℕ) : F :=
  X.pick fun a ↦
    (∀ x y : Fin s → ZMod 2, R.binaryValue a x = R.binaryValue a y → x = y) ∧
    ∀ z : F, ∃ x : Fin s → ZMod 2, R.binaryValue a x = z

def source (s : ℕ) : Table X (Listing.prime.words s) :=
  let a := R.start s
  table X (Listing.prime.words s) fun z ↦
    (Listing.prime.words s).pick fun x ↦ R.binaryValue a x = z

def images {s : ℕ} (v : Table X (Listing.prime.words s)) (a : E) : Table X Y :=
  table X Y fun x ↦ S.binaryValue a (v.read x)

def check (f : F → E) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧
    (∀ x y, f (R.plus.read (x,y)) = S.plus.read (f x,f y)) ∧
    (∀ x y, f (R.times.read (x,y)) = S.times.read (f x,f y))

instance (f : F → E) : Decidable (check R S f) := by unfold check; infer_instance

/-- Cache each image on the whole source before testing the homomorphism laws. -/
def select (s : ℕ) : Table X Y :=
  let src := R.source s
  let p := fun a ↦ check R S (S.images src a).read
  S.images src (Y.pick p)

variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) E]

theorem start_eq (s : ℕ) : R.start s = generator (ZMod 2) s X := by
  refine pick_congr X fun a ↦ ?_
  simp only [Generates,binaryValue_eq]

theorem source_eq (s : ℕ) : R.source s = coordinates X s := by
  unfold source coordinates
  rw [start_eq]
  refine congrArg (table X (Listing.prime.words s)) (funext fun z ↦ ?_)
  exact pick_congr _ (fun x ↦ by rw [binaryValue_eq])

omit [Fintype E] [DecidableEq E] in
theorem images_eq (s : ℕ) (a : E) : S.images (R.source s) a = imageTable X Y s (coordinates X s) a := by
  simp only [images,source_eq,binaryValue_eq,imageTable]

omit [Fintype E] in
theorem select_eq (s : ℕ) : select R S s = selectedTable X Y s := by
  unfold select selectedTable
  dsimp only
  rw [images_eq]
  refine congrArg (imageTable X Y s (coordinates X s)) (pick_congr _ fun a ↦ ?_)
  simp only [check,images_eq,plus_eq,times_eq,Preserves]

theorem read_select {s : ℕ} (hs : finrank (ZMod 2) F = s) (hd : s ∣ finrank (ZMod 2) E) :
    (select R S s).read = (embedding X Y hs hd : F → E) := by
  rw [select_eq,selectedTable_eq X Y hs hd]

end Arithmetic

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.start_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.source_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.select_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.read_select
