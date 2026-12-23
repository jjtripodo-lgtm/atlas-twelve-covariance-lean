module

public import PSDCompletion.Sewing
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-! Physical block realization underlying row-square sewing. -/
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section

variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]

/-- Extend a base covariance G by an independent identity block and shear it.
The correction PPᵀ is independent of the choice of sheet G. -/
def physical (G : Matrix M M ℝ) (P : Matrix M N ℝ) :
    Matrix (M ⊕ N) (M ⊕ N) ℝ := fromBlocks (G + P*Pᴴ) P Pᴴ 1

omit [Fintype M] in
/-- Taking the Schur complement of the identity block recovers the original
physical covariance G, including at singular PSD sheets. -/
theorem physical_psd_iff (G : Matrix M M ℝ) (P : Matrix M N ℝ) :
    (physical G P).PosSemidef ↔ G.PosSemidef := by
  have hI : (1 : Matrix N N ℝ).PosDef := Matrix.PosDef.one
  let : Invertible (1 : Matrix N N ℝ) := invertibleOne
  simpa [physical] using Matrix.PosDef.fromBlocks₂₂ (G+P*Pᴴ) P hI

/-- Full kernel: restricting a null vector to old coordinates recovers the base
kernel vector, while all new coordinates are forced to equal −Pᵀ z. -/
theorem physical_kernel_iff (G : Matrix M M ℝ) (P : Matrix M N ℝ)
    (x : M ⊕ N → ℝ) :
    physical G P *ᵥ x = 0 ↔
    G *ᵥ (x ∘ Sum.inl) = 0 ∧ x ∘ Sum.inr = -(Pᴴ *ᵥ (x ∘ Sum.inl)) := by
  let z := x ∘ Sum.inl
  let w := x ∘ Sum.inr
  have hfirst : (physical G P *ᵥ x) ∘ Sum.inl = G *ᵥ z + P *ᵥ (Pᴴ *ᵥ z + w) := by
    ext i
    simp [physical,fromBlocks_mulVec,z,w,add_mulVec,mulVec_add,mulVec_mulVec,add_assoc]
  have hsecond : (physical G P *ᵥ x) ∘ Sum.inr = Pᴴ *ᵥ z + w := by
    ext i
    simp [physical,fromBlocks_mulVec,z,w]
  constructor
  · intro h
    have hs : Pᴴ *ᵥ z + w = 0 := by rw [← hsecond,h]; rfl
    refine ⟨?_, eq_neg_of_add_eq_zero_right hs⟩
    change G *ᵥ z = 0
    rw [h,hs,mulVec_zero,add_zero] at hfirst
    exact hfirst.symm.trans (by rfl)
  · rintro ⟨hG, hw⟩
    change w = -(Pᴴ *ᵥ z) at hw
    change G *ᵥ z = 0 at hG
    have hs : Pᴴ *ᵥ z + w = 0 := by rw [hw,add_neg_cancel]
    have hf : (physical G P *ᵥ x) ∘ Sum.inl = 0 := by rw [hfirst,hG,hs,mulVec_zero,add_zero]
    have ht : (physical G P *ᵥ x) ∘ Sum.inr = 0 := hsecond.trans hs
    funext i
    rcases i with i | i
    · exact congrFun hf i
    · exact congrFun ht i

/-- The kernel equivalence itself (not just equal dimensions). -/
def kernelEquiv (G : Matrix M M ℝ) (P : Matrix M N ℝ) :
    LinearMap.ker (physical G P).mulVecLin ≃ₗ[ℝ] LinearMap.ker G.mulVecLin where
  toFun x := ⟨(x : M ⊕ N → ℝ) ∘ Sum.inl, ((physical_kernel_iff G P x).mp x.property).1⟩
  invFun z := ⟨Sum.elim (z : M → ℝ) (-(Pᴴ *ᵥ (z : M → ℝ))),
    (physical_kernel_iff G P _).mpr ⟨z.property, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rcases i with i | i
    · rfl
    · exact congrFun ((physical_kernel_iff G P _).mp x.property).2.symm i
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem physical_nullity (G : Matrix M M ℝ) (P : Matrix M N ℝ) :
    Module.finrank ℝ (LinearMap.ker (physical G P).mulVecLin) =
    Module.finrank ℝ (LinearMap.ker G.mulVecLin) := (kernelEquiv G P).finrank_eq

omit [Fintype M] in
/-- The extension preserves the whole diagonal-completion observation and is injective. -/
theorem physical_same_off {G H : Matrix M M ℝ} (P : Matrix M N ℝ)
    (hs : ∀ i j, i ≠ j → G i j = H i j) :
    ∀ i j, i ≠ j → physical G P i j = physical H P i j := by
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · simp only [physical, fromBlocks_apply₁₁, Matrix.add_apply]
    rw [hs i j (fun he => hij (congrArg Sum.inl he))]
  · rfl
  · rfl
  · rfl

omit [Fintype M] in
theorem physical_injective (P : Matrix M N ℝ) : Function.Injective (physical · P) := by
  intro G H h
  ext i j
  have h1 := congrArg (fun Q : Matrix (M ⊕ N) (M ⊕ N) ℝ => Q (Sum.inl i) (Sum.inl j)) h
  simpa [physical] using h1

end
end PSDCompletion.Sewing
