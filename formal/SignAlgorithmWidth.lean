import SignAlgorithmMass
import Mathlib.Data.Int.Interval

/-! # Number of bins retained by every intermediate convolution -/

open Finset

namespace ExplicitRIP.SignAlgorithm.Hist

variable {A I : Type} [DecidableEq A]

def Distinct (h : Table A) : Prop := Set.InjOn Prod.fst (↑h : Set (A × ℕ))

lemma distinct_pack (s : Finset I) (g : I → A) (w : I → ℕ) :
    Distinct (pack s g w) := by
  intro x hx y hy he
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  change a = b at he
  rw [he]

lemma key_pack {s : Finset I} {g : I → A} {w : I → ℕ} {p : A × ℕ}
    (hp : p ∈ pack s g w) : ∃ x ∈ s, g x = p.1 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact mem_image.mp ha

lemma Distinct.card {h : Table A} (hd : Distinct h) {S : Finset A} (hs : ∀ p ∈ h, p.1 ∈ S) :
    h.card ≤ S.card := by
  rw [← card_image_of_injOn hd]
  exact card_le_card (image_subset_iff.mpr hs)

lemma Distinct.int {h : Table ℤ} (hd : Distinct h) {k : ℕ} (hs : ∀ p ∈ h, p.1.natAbs ≤ k) :
    h.card ≤ 2*k+1 := by
  have hx (p) (hp : p ∈ h) : p.1 ∈ Icc (-(k:ℤ)) k := by
    rw [mem_Icc]
    have := hs _ hp
    omega
  exact (hd.card hx).trans (by rw [Int.card_Icc]; omega)

lemma Distinct.pair {h : Table (ℤ × ℕ)} (hd : Distinct h) {k e : ℕ}
    (hs : ∀ p ∈ h, p.1.1.natAbs ≤ k) (he : ∀ p ∈ h, p.1.2 ≤ e) :
    h.card ≤ (2*k+1)*(e+1) := by
  have hx (p) (hp : p ∈ h) : p.1 ∈ Icc (-(k:ℤ)) k ×ˢ range (e+1) := by
    rw [mem_product,mem_Icc,mem_range]
    have := hs _ hp
    have := he _ hp
    omega
  refine (hd.card hx).trans ?_
  rw [card_product,Int.card_Icc,card_range]
  exact Nat.mul_le_mul_right _ (by omega)

variable [AddCommMonoid A]

theorem distinct_combine (h : I → Table A) (l : List I) : Distinct (combine h l) := by
  cases l with
  | nil =>
    simp only [combine,pointMass]
    intro x hx y hy _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  | cons i l => exact distinct_pack _ _ _

theorem size_combine (w : A → ℕ) (h0 : w 0 = 0) (ha : ∀ x y, w (x+y) ≤ w x + w y)
    (h : I → Table A) {d : ℕ} (hs : ∀ i, ∀ p ∈ h i, w p.1 ≤ d) (l : List I) :
    ∀ p ∈ combine h l, w p.1 ≤ l.length * d := by
  induction l with
  | nil => simp [combine,pointMass,h0]
  | cons i l ih =>
    intro p hp
    obtain ⟨⟨u,v⟩,hv,he⟩ := key_pack hp
    obtain ⟨hu,hv⟩ := mem_product.mp hv
    rw [← he,List.length_cons,Nat.succ_mul,add_comm (l.length*d)]
    exact (ha u.1 v.1).trans (Nat.add_le_add (hs _ _ hu) (ih _ hv))

end ExplicitRIP.SignAlgorithm.Hist

#print axioms ExplicitRIP.SignAlgorithm.Hist.Distinct.int
#print axioms ExplicitRIP.SignAlgorithm.Hist.Distinct.pair
#print axioms ExplicitRIP.SignAlgorithm.Hist.size_combine
