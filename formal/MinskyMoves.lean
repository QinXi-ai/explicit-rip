import MinskyBlock

/-! # Clearing, transferring and copying registers

Each of these operations uses only the unit instructions of a block.
The cost includes the final zero test of every repetition.
-/

namespace ExplicitRIP.Bounded.Block

def clear (r : ℕ) := rep r skip
def transfer (r a : ℕ) := rep r (inc a)
def duplicate (r a b : ℕ) := rep r (seq (inc a) (inc b))
def copy (r a b : ℕ) := seq (duplicate r a b) (transfer b r)

theorem exec_clear (s : Registers) (r : ℕ) :
    Exec (clear r) s (s r+1) (put s r 0) := by
  generalize he : s r = n
  induction n generalizing s with
  | zero =>
    rw [show put s r 0 = s from he ▸ put_self s r]
    exact .repZero he
  | succ n ih =>
    have h := ih (decAt s r) (by simp [decAt,he])
    rw [decAt, put_put] at h
    rw [show n+1+1 = 1+0+(n+1) by omega]
    exact .repPos (by omega) (.skip _) h

theorem exec_transfer (s : Registers) {r a : ℕ} (hra : r ≠ a) :
    Exec (transfer r a) s (2*s r+1) (put (put s r 0) a (s a+s r)) := by
  generalize he : s r = n
  induction n generalizing s with
  | zero =>
    rw [show put s r 0 = s from he ▸ put_self s r]
    simp only [Nat.add_zero, put_self]
    exact .repZero he
  | succ n ih =>
    let u := incAt (decAt s r) a
    have hu : u r = n := by simp [u,incAt,decAt,put,hra,he]
    have hz : put (put u r 0) a (u a + n) = put (put s r 0) a (s a + (n+1)) := by
      funext k
      simp [u,incAt,decAt,put,Ne.symm hra]
      split_ifs <;> omega
    rw [← hz, show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact .repPos (by omega) (.inc _ _) (ih u hu)

theorem exec_duplicate (s : Registers) {r a b : ℕ} (hra : r ≠ a) (hrb : r ≠ b)
    (hab : a ≠ b) :
    Exec (duplicate r a b) s (3*s r+1)
      (put (put (put s r 0) a (s a+s r)) b (s b+s r)) := by
  generalize he : s r = n
  induction n generalizing s with
  | zero =>
    rw [show put s r 0 = s from he ▸ put_self s r]
    simp only [Nat.add_zero, put_self]
    exact .repZero he
  | succ n ih =>
    let u := incAt (incAt (decAt s r) a) b
    have hu : u r = n := by simp [u,incAt,decAt,put,hra,hrb,he]
    have hz : put (put (put u r 0) a (u a+n)) b (u b+n) =
        put (put (put s r 0) a (s a+(n+1))) b (s b+(n+1)) := by
      funext k
      simp [u,incAt,decAt,put,Ne.symm hra,Ne.symm hrb,hab,Ne.symm hab]
      split_ifs <;> omega
    rw [← hz, show 3*(n+1)+1 = 1+(1+1)+(3*n+1) by omega]
    exact .repPos (by omega) (.seq (.inc _ _) (.inc _ _)) (ih u hu)

/-- Copy into a fresh register and return the temporary register to zero. -/
theorem exec_copy (s : Registers) {r a b : ℕ} (hra : r ≠ a) (hrb : r ≠ b)
    (hab : a ≠ b) (ha : s a = 0) (hb : s b = 0) :
    Exec (copy r a b) s (5*s r+2) (put s a (s r)) := by
  have h := (exec_duplicate s hra hrb hab).seq (exec_transfer _ (Ne.symm hrb))
  have he : put (put (put (put (put s r 0) a (s a+s r)) b (s r)) b 0) r (s r) =
      put s a (s r) := by
    funext k
    simp [put,ha]
    split_ifs <;> grind
  simp only [put_same, put_other _ _ hrb, put_other _ _ hra, hb, Nat.zero_add] at h
  rw [he, show 3*s r+1+(2*s r+1) = 5*s r+2 by omega] at h
  exact h

end ExplicitRIP.Bounded.Block

#print axioms ExplicitRIP.Bounded.Block.exec_clear
#print axioms ExplicitRIP.Bounded.Block.exec_transfer
#print axioms ExplicitRIP.Bounded.Block.exec_duplicate
#print axioms ExplicitRIP.Bounded.Block.exec_copy
