import PencilAlgorithmEmbedding

/-! # Tabulating finite functions by their integer codes

A table stores codes so that a function-valued field element cannot retain
a reference to a long expression for its bits. Correctness is extensional.
-/

open Module ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {A B : Type}

structure Table (X : Listing A) (Y : Listing B) where
  codes : Vector (Fin Y.size) X.size

def table (X : Listing A) (Y : Listing B) (f : A → B) : Table X Y :=
  ⟨Vector.ofFn fun i ↦ Y.index (f (X.index.symm i))⟩

def Table.read {X : Listing A} {Y : Listing B} (t : Table X Y) (a : A) : B :=
  Y.index.symm (t.codes[(X.index a).val]'(X.index a).isLt)

@[simp] theorem read_table (X : Listing A) (Y : Listing B) (f : A → B) :
    (table X Y f).read = f := by
  funext a
  simp [Table.read,table]

theorem table_size [Fintype A] (X : Listing A) (Y : Listing B) (f : A → B) :
    (table X Y f).codes.toArray.size = Fintype.card A :=
  (table X Y f).codes.size_toArray.trans
    ((Fintype.card_congr X.index).trans (Fintype.card_fin _)).symm

def pairs (X : Listing A) (Y : Listing B) : Listing (A × B) :=
  ⟨X.size * Y.size,(Equiv.prodCongr X.index Y.index).trans finProdFinEquiv⟩

def binaryTable (X : Listing A) (f : A → A → A) :=
  table (pairs X X) X (Function.uncurry f)

@[simp] theorem read_binaryTable (X : Listing A) (f : A → A → A) (x y : A) :
    (binaryTable X f).read (x,y) = f x y := by rw [binaryTable,read_table]; rfl

variable {F E : Type} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] {s : ℕ}

/-- Fix the source generator only once and represent all coordinate vectors
by integers smaller than 2^s. -/
def coordinates (X : Listing F) (s : ℕ) : Table X (Listing.prime.words s) :=
  let g := generator (ZMod 2) s X
  table X (Listing.prime.words s) (expand Listing.prime s g)

def imageTable (X : Listing F) (Y : Listing E) (s : ℕ)
    (v : Table X (Listing.prime.words s)) (a : E) : Table X Y :=
  table X Y fun x ↦ value a (v.read x)

omit [Fintype E] [DecidableEq E] in
theorem read_imageTable (X : Listing F) (Y : Listing E) (s : ℕ) (a : E) :
    (imageTable X Y s (coordinates X s) a).read = trial X s a := by
  rw [imageTable,coordinates,read_table,read_table]
  rfl

/-- The same ordered test with source coordinates and candidate images
available as integer tables. -/
def selectedTable (X : Listing F) (Y : Listing E) (s : ℕ) : Table X Y :=
  let v := coordinates X s
  let p := fun a ↦ Preserves (imageTable X Y s v a).read
  imageTable X Y s v (Y.pick p)

theorem selectedTable_eq (X : Listing F) (Y : Listing E) (hs : finrank (ZMod 2) F = s)
    (hd : s ∣ finrank (ZMod 2) E) :
    (selectedTable X Y s).read = (embedding X Y hs hd : F → E) := by
  unfold selectedTable
  simp only [read_imageTable]
  rfl

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.read_table
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.table_size
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.read_binaryTable
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.read_imageTable
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.selectedTable_eq
