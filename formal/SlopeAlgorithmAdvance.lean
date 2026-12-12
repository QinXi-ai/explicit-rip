import SlopeAlgorithmRun

/-! # A slope step for the specified word map

The prefix below is only a proof witness for the dependent-block estimate.
The evaluation routine retains the old output and the two seeds.
-/

open Finset

namespace ExplicitRIP.Slope.Algorithm

variable {Ω : Type} [Fintype Ω]
variable {i j s n m : ℕ} {u v L : ℝ} {D : Library}

def Prepared (Z : Fin i → Fin j → Ω → Word m) (s : ℕ) (u r L : ℝ) : Prop :=
  (∃ p : Fin i → Ω → Word s, ∀ i j x y, p i x = p i y → Z i j x = Z i j y) ∧
  Smooth Z u (atom r m) L

lemma reflect_smooth {F : Type} [DecidableEq F] (e : Word m ≃ F)
    {Z : Fin i → Fin j → Ω → Word m} (h : Smooth (fun i j x ↦ e (Z i j x)) u v L) :
    Smooth Z u v L := by
  intro μ hn hs hm
  obtain ⟨ξ,hξ,hξle,hcost,hcap⟩ := h μ hn hs hm
  refine ⟨ξ,hξ,hξle,hcost,fun i j t ↦ ?_⟩
  simpa only [fiberMass, e.injective.eq_iff] using hcap i j (e t)

lemma evaluate_input (hD : Valid D) (enc : Ω ≃ Word n) {b a : ℕ} (hb : 0 < b)
    (hi : Fintype.card (Fin i) ≤ 2^b) (hx : Fintype.card Ω ≤ (2^b)^a) :
    Recovers (fun (i : Fin i) x ↦ evaluate D b i.val (enc x)) a := by
  rw [Fintype.card_fin] at hi
  rw [Fintype.card_congr enc, Fintype.card_fin] at hx
  exact fun p x y he ↦ enc.injective (evaluate_recovers hD hb hi hx p (enc x) (enc y) he)

omit [Fintype Ω] in
lemma joined_prefix {b₁ b₂ ν l₁ l₂ : ℕ}
    (enc : Ω ≃ Word n) (Z : Fin i → Fin j → Ω → Word m)
    (p : Fin i → Ω → Word s) (hp : ∀ i j x y, p i x = p i y → Z i j x = Z i j y) :
    ∃ q : Fin i → Ω → Word (s+b₁+b₂), ∀ i j x y, q i x = q i y →
      update D ν b₁ b₂ l₁ l₂ i.val j.val (Z i j x) (enc x) =
      update D ν b₁ b₂ l₁ l₂ i.val j.val (Z i j y) (enc y) := by
  let X := (Word s × Word b₁) × Word b₂
  let e : X ≃ Word (s+b₁+b₂) := Fintype.equivOfCardEq (by
    simp only [X,Word,Fintype.card_prod,Fintype.card_fin,pow_add])
  refine ⟨fun i x ↦ e ((p i x,evaluate D b₁ i.val (enc x)),evaluate D b₂ i.val (enc x)),?_⟩
  intro i j x y he
  have hxy := e.injective he
  have h₀ := hp i j x y (congrArg (fun z ↦ z.1.1) hxy)
  have h₁ : evaluate D b₁ i.val (enc x) = evaluate D b₁ i.val (enc y) :=
    congrArg (fun z ↦ z.1.2) hxy
  have h₂ : evaluate D b₂ i.val (enc x) = evaluate D b₂ i.val (enc y) :=
    congrArg Prod.snd hxy
  unfold update
  rw [h₀,h₁,h₂]

set_option maxHeartbeats 900000 in
theorem Prepared.advance {l₀ w ν b₁ b₂ l₁ l₂ A a₁ a₂ d₁ d₂ N C C' C₀ : ℕ}
    {W r e c : ℝ} (hD : Valid D) (enc : Ω ≃ Word (w*l₀))
    {Z : Fin i → Fin j → Ω → Word m}
    (h : Prepared Z s (atom slopeInput (w*l₀)) r
      ((C:ℝ)*((w:ℝ)*Fintype.card (Fin j) + Fintype.card (Fin i))))
    (scale : StepScale r e C₀ c m ν l₁ l₂ N W)
    (h₁ : Trial Ω (Fin i) (Fin j) s l₀ w b₁ l₁ A a₁ d₁)
    (h₂ : Trial Ω (Fin i) (Fin j) (s+b₁) l₀ w b₂ l₂ A a₂ d₂)
    (hres : (Fintype.card (Fin j) : ℝ)*atom c m ≤ 1)
    (hC : C+2*A+3 ≤ C') :
    Prepared (fun i j x ↦ update D ν b₁ b₂ l₁ l₂ i.val j.val (Z i j x) (enc x))
      (s+b₁+b₂) (atom slopeInput (w*l₀)) (r+e)
      ((C':ℝ)*((w:ℝ)*Fintype.card (Fin j) + Fintype.card (Fin i))) := by
  classical
  obtain ⟨⟨p,hp⟩,hS⟩ := h
  refine ⟨joined_prefix enc Z p hp,?_⟩
  obtain ⟨F,_,_,_,⟨H⟩⟩ := hD ν (zero_lt_one.trans scale.hν)
  have sizes := scale.sizes F H.card
  let pad : Word m ↪ F × F := (⟨pair ν, pair_inj scale.hpad⟩ :
    Word m ↪ Word ν × Word ν).trans (H.code.prodCongr H.code).toEmbedding
  let f : Word l₁ ↪ F := ⟨fun z ↦ H.code (word ν z.val),
    H.code.injective.comp (word_inj (Nat.pow_le_pow_right (by decide) scale.hlu))⟩
  let g : Word l₂ ↪ F := ⟨fun z ↦ H.code (word ν z.val),
    H.code.injective.comp (word_inj (Nat.pow_le_pow_right (by decide) scale.hlu'))⟩
  have hE := evaluate_input hD enc h₁.hb h₁.hI h₁.hΩ
  have hD' := evaluate_input hD enc h₂.hb h₂.hI h₂.hΩ
  have hG := evaluate_input hD (Equiv.refl (Word b₁)) scale.hl h₁.hJ
    (a:=d₁) (by rw [Fintype.card_fin]; exact h₁.hd)
  have hH := evaluate_input hD (Equiv.refl (Word b₂)) scale.hl' h₂.hJ
    (a:=d₂) (by rw [Fintype.card_fin]; exact h₂.hd)
  apply reflect_smooth H.code
  simp only [update, quotient_eq H]
  have hx := hS.advance p hp pad f g _ _ _ _ hE hD' hG hH sizes.fourLists sizes.hW
    (atom_pos _ _).le (atom_pos _ _).le (atom_pos slopeInitial b₁) (atom_pos slopeInitial b₂)
    (atom_pos slopeSigma l₁) (atom_pos slopeSigma l₂) (atom_pos (r+e) ν) scale.heavy
    (ε:=atom c m) (by
      simp only [Word, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add,
        Nat.mul_comm l₁ 3, Nat.mul_comm l₂ 2]
      exact scale.error)
  refine hx.mono le_rfl le_rfl ?_
  have hsum := trial_sum (i:=Fintype.card (Fin i))
    h₁.first h₂.first h₁.second h₂.second hres le_rfl hC
  simpa only [evalCost, Word, Fintype.card_prod, Fintype.card_fin, pow_add] using hsum

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.Prepared.advance
