import RipBase
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Short linear dependencies and failure of a restricted isometry -/

open Finset
open scoped Classical

namespace ExplicitRIP.Kernel

variable {M N I Z : Type} [Fintype M] [Fintype N] [Fintype I] [Fintype Z]
  {A : M → N → ℂ} {k : ℕ} {δ : ℝ}

/-- A witness is given in the original column indexing. -/
def NullAt (A : M → N → ℂ) (k : ℕ) : Prop :=
  ∃ S : Finset N, S.card ≤ k ∧ ∃ x : N → ℂ, (∃ i, x i ≠ 0) ∧
    (∀ i ∉ S, x i = 0) ∧ (∀ p, ∑ i, A p i * x i = 0)

omit [Fintype M] in
lemma NullAt.witness (h : NullAt A k) :
    ∃ x : N → ℂ, x ≠ 0 ∧ (univ.filter fun i ↦ x i ≠ 0).card ≤ k ∧
      ∀ p, ∑ i, A p i * x i = 0 := by
  obtain ⟨S,hs,x,⟨i,hi⟩,hx,he⟩ := h
  refine ⟨x,fun hz ↦ hi (congrFun hz i), (card_le_card ?_).trans hs,he⟩
  intro j hj
  exact by_contra fun h ↦ (mem_filter.mp hj).2 (hx j h)

theorem NullAt.distortion (h : NullAt A k) (hr : FlatRIP A k δ) : 1 ≤ δ := by
  obtain ⟨S,hs,x,⟨i,hi⟩,hx,he⟩ := h
  have hp : 0 < ∑ j, ‖x j‖^2 :=
    sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩
  have ht := hr.bounds S hs x hx
  simp only [he,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,
    zero_sub,abs_neg,abs_of_pos hp] at ht
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hp

/-- Any prescribed set of one more column than the row dimension is dependent. -/
theorem dependency_on (A : M → N → ℂ) (e : Fin (Fintype.card M+1) ↪ N) :
    NullAt A (Fintype.card M+1) := by
  let v := fun i p ↦ A p (e i)
  have hl : ¬ LinearIndependent ℂ v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi] at h
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hl
  let x := Function.extend e g (fun _ ↦ 0)
  have hx (j) : x (e j) = g j := e.injective.extend_apply _ _ _
  have hz (j) (hj : j ∉ Set.range e) : x j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨univ.map e, by simp, x, ⟨e i,by rwa [hx]⟩,?_,?_⟩
  · intro j hj
    exact hz j (fun ⟨i,he⟩ ↦ hj (mem_map.mpr ⟨i,mem_univ _,he⟩))
  · intro p
    have he := congrFun hg p
    rw [Finset.sum_apply] at he
    refine Eq.trans (Fintype.sum_of_injective e e.injective
      (fun i ↦ (g i • v i) p) (fun j ↦ A p j*x j) ?_ ?_).symm he
    · intro j hj
      rw [hz j hj,mul_zero]
    · intro j
      rw [hx,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem dependency (A : M → N → ℂ) (h : Fintype.card M < Fintype.card N) :
    NullAt A (Fintype.card M+1) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (Fintype.card M+1)) (β:=N)
    (by rw [Fintype.card_fin]; exact h)
  exact dependency_on A e

omit [Fintype M] in
/-- If a single sparse input has the same image under every right factor,
its tensor product with a frame dependency is again a dependency. -/
theorem NullAt.tensor {B : M → I → ℂ} (h : NullAt B k)
    (D : I → Z → Z → ℂ) (e : I × Z ≃ N)
    (Ψ : M × Z → N → ℂ) (he : ∀ p i z, Ψ p (e (i,z)) = B p.1 i * D i p.2 z)
    (S : Finset Z) (w : Z → ℂ) (hw : ∃ z, w z ≠ 0) (hs : ∀ z ∉ S, w z = 0)
    (v : Z → ℂ) (hv : ∀ i p, ∑ z, D i p z * w z = v p) :
    NullAt Ψ (k*S.card) := by
  obtain ⟨L,hL,x,⟨i,hi⟩,hx,hn⟩ := h
  obtain ⟨z,hz⟩ := hw
  let y := fun c ↦ x (e.symm c).1 * w (e.symm c).2
  have hy (i z) : y (e (i,z)) = x i*w z := by simp [y]
  refine ⟨(L ×ˢ S).map e.toEmbedding, by rw [card_map,card_product]; gcongr,
    y, ⟨e (i,z), by rw [hy]; exact mul_ne_zero hi hz⟩, ?_, ?_⟩
  · intro c hc
    by_cases h₁ : (e.symm c).1 ∈ L
    · have h₂ : (e.symm c).2 ∉ S := fun h₂ ↦ hc
        (mem_map.mpr ⟨e.symm c,mem_product.mpr ⟨h₁,h₂⟩,e.apply_symm_apply c⟩)
      simp [y,hs _ h₂]
    · simp [y,hx _ h₁]
  · intro p
    rw [← e.sum_comp,Fintype.sum_prod_type]
    calc
      _ = ∑ i, (B p.1 i*x i) * v p.2 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← hv i,mul_sum]
        exact sum_congr rfl fun z _ ↦ by rw [he,hy]; ring
      _ = 0 := by rw [← sum_mul,hn,zero_mul]

end ExplicitRIP.Kernel

#print axioms ExplicitRIP.Kernel.NullAt.distortion
#print axioms ExplicitRIP.Kernel.dependency
#print axioms ExplicitRIP.Kernel.NullAt.tensor
