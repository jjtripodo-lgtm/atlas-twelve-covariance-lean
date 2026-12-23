module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace AtlasComplexBordered
open Matrix
open scoped Matrix
variable {r k : Type*} [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]

def adaptedBasis (W : Matrix r k ℂ) : Matrix (r ⊕ k) (r ⊕ k) ℂ :=
  fromBlocks 1 W 0 1

def splitKernelFrame (W : Matrix r k ℂ) : Matrix (r ⊕ k) k ℂ :=
  fun i j => Sum.elim (fun a => W a j) (fun b => (1 : Matrix k k ℂ) b j) i

theorem adaptedBasis_rightInverse (W : Matrix r k ℂ) :
    adaptedBasis W * adaptedBasis (-W) = 1 := by
  unfold adaptedBasis
  rw [fromBlocks_multiply]
  simp [fromBlocks_one]

theorem adaptedBasis_det_ne_zero (W : Matrix r k ℂ) :
    (adaptedBasis W).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (adaptedBasis_rightInverse W)

theorem adaptedBasis_normalBlock (W : Matrix r k ℂ)
    (H : Matrix (r ⊕ k) (r ⊕ k) ℂ) :
    ((adaptedBasis W)ᵀ * H * adaptedBasis W).submatrix Sum.inr Sum.inr =
      (splitKernelFrame W)ᵀ * H * splitKernelFrame W := by
  have he (i : r ⊕ k) (j : k) :
      adaptedBasis W i (Sum.inr j) = splitKernelFrame W i j := by
    cases i <;> rfl
  ext i j
  change (((adaptedBasis W)ᵀ * H) * adaptedBasis W) (Sum.inr i) (Sum.inr j) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [he t j, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [Matrix.transpose_apply, he]

theorem adaptedBasis_blockDiagonal
    (A : Matrix r r ℂ) (B W : Matrix r k ℂ) (C : Matrix k k ℂ)
    (hA : Aᵀ = A)
    (hTop : A * W + B = 0) (hBottom : Bᵀ * W + C = 0) :
    (adaptedBasis W)ᵀ * fromBlocks A B Bᵀ C * adaptedBasis W =
      fromBlocks A (0 : Matrix r k ℂ) (0 : Matrix k r ℂ) (0 : Matrix k k ℂ) := by
  rw [Matrix.mul_assoc]
  unfold adaptedBasis
  rw [fromBlocks_transpose, fromBlocks_multiply]
  have ht : Wᵀ * A + Bᵀ = 0 := by
    simpa [Matrix.transpose_add, Matrix.transpose_mul, hA] using congrArg Matrix.transpose hTop
  simp [fromBlocks_multiply, hTop, hBottom, ht]

#print axioms adaptedBasis_det_ne_zero
#print axioms adaptedBasis_normalBlock
#print axioms adaptedBasis_blockDiagonal
end AtlasComplexBordered
