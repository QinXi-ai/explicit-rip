import MinskyMoves

/-! # Register layout of a bounded loop

Starting at slot b, three registers hold the remaining count, the current
value, and the index. Each invocation of the body leaves its answer in
slot b+3. Returning all higher slots to zero permits reuse of the same
finite scratch space at every iteration.
-/

namespace ExplicitRIP.Bounded

def Clean (s : Registers) (b : ℕ) : Prop := ∀ k, b ≤ k → s k = 0

theorem Clean.write {s : Registers} {b : ℕ} (hs : Clean s b) (v : ℕ) :
    Clean (put s b v) (b+1) := by
  intro k hk
  exact (put_other _ _ (by omega)).trans (hs k (by omega))

theorem Clean.reset {s : Registers} {b : ℕ} (hs : Clean s b) : put s b 0 = s :=
  hs b (Nat.le_refl _) ▸ put_self s b

namespace Block

def frame (s : Registers) (b count value index : ℕ) : Registers :=
  put (put (put s b count) (b+1) value) (b+2) index

def advance (b : ℕ) (body : Block) : Block :=
  seq body (seq (clear (b+1)) (seq (transfer (b+3) (b+1)) (inc (b+2))))

def finish (b : ℕ) : Block := seq (clear (b+2)) (transfer (b+1) b)

def boundedLoop (b : ℕ) (count init body : Block) : Block :=
  seq count (seq init (seq (rep b (advance b body)) (finish b)))

variable {s : Registers} {b : ℕ}

theorem frame_start (hs : Clean s b) (n z : ℕ) :
    frame s b n z 0 = put (put s b n) (b+1) z :=
  ((hs.write n).write z).reset

theorem frame_clean (hs : Clean s b) (n v i : ℕ) : Clean (frame s b n v i) (b+3) :=
  ((hs.write n).write v).write i

@[simp] lemma frame_count (s : Registers) (b n v i : ℕ) : frame s b n v i b = n := by
  simp [frame, put]

@[simp] lemma frame_value (s : Registers) (b n v i : ℕ) : frame s b n v i (b+1) = v := by
  simp [frame, put]

@[simp] lemma frame_index (s : Registers) (b n v i : ℕ) : frame s b n v i (b+2) = i := by
  simp [frame, put]

lemma frame_lower (s : Registers) (b n v i k : ℕ) (h : k < b) :
    frame s b n v i k = s k := by
  simp only [frame, put]
  split_ifs <;> omega

lemma frame_dec (s : Registers) (b n v i : ℕ) :
    decAt (frame s b (n+1) v i) b = frame s b n v i := by
  funext k
  simp only [decAt, frame, put]
  split_ifs <;> omega

private lemma advance_state (hs : Clean s b) (n v i w : ℕ) :
    let u := put (frame s b n v i) (b+3) w
    incAt (put (put (put u (b+1) 0) (b+3) 0) (b+1) w) (b+2) = frame s b n w (i+1) := by
  funext k
  have h := hs (b+3) (by omega)
  simp only [incAt, frame, put]
  split_ifs <;> grind

theorem exec_advance (hs : Clean s b) {body : Block} {n v i w t : ℕ}
    (hbody : Exec body (frame s b n v i) t (put (frame s b n v i) (b+3) w)) :
    Exec (advance b body) (frame s b n v i) (t+((v+1)+((2*w+1)+1)))
      (frame s b n w (i+1)) := by
  let u := put (frame s b n v i) (b+3) w
  have hc := exec_clear u (b+1)
  have ht := exec_transfer (put u (b+1) 0) (show b+3 ≠ b+1 by omega)
  have h₁ : u (b+1) = v := by
    rw [show u (b+1) = frame s b n v i (b+1) from put_other _ _ (by omega), frame_value]
  have h₂ : put u (b+1) 0 (b+3) = w := by
    rw [put_other _ _ (by omega)]
    exact put_same _ _ _
  rw [h₁] at hc
  rw [h₂, put_same, Nat.zero_add] at ht
  rw [← advance_state hs n v i w]
  exact hbody.seq (hc.seq (ht.seq (.inc _ _)))

theorem exec_finish (hs : Clean s b) (v i : ℕ) :
    Exec (finish b) (frame s b 0 v i) ((i+1)+(2*v+1)) (put s b v) := by
  have hc := exec_clear (frame s b 0 v i) (b+2)
  have he : put (frame s b 0 v i) (b+2) 0 = put s (b+1) v := by
    rw [frame, put_put]
    exact (frame_start hs 0 v).trans (by rw [hs.reset])
  rw [frame_index,he] at hc
  have ht := exec_transfer (put s (b+1) v) (show b+1 ≠ b by omega)
  rw [put_same, put_other _ _ (by omega), hs b (Nat.le_refl _), Nat.zero_add, put_put,
    show put s (b+1) 0 = s from (hs (b+1) (by omega)) ▸ put_self s (b+1)] at ht
  exact hc.seq ht

end Block
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Block.exec_advance
#print axioms ExplicitRIP.Bounded.Block.exec_finish
