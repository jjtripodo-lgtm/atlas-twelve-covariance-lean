module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace AtlasFlagship
open Matrix
open scoped Matrix

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Field K]

/-- The row and column order on a bordered minor: first the pivot, then the specified
single complementary row/column. Off-diagonal borders may use different row and column indices. -/
def borderIndex (i : n) : m ⊕ Unit → m ⊕ n := Sum.elim Sum.inl (fun _ => Sum.inr i)

/-- Bordered determinant equals the pivot determinant times the corresponding Schur entry. -/
theorem bordered_det_eq_pivot_mul_schur
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)
    (hA : A.det ≠ 0) (i j : n) :
    ((fromBlocks A B C D).submatrix (borderIndex i) (borderIndex j)).det =
        A.det * (D - C * A⁻¹ * B) i j := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hA)
  let b : Matrix m Unit K := fun x _ => B x j
  let c : Matrix Unit m K := fun _ y => C i y
  let d : Matrix Unit Unit K := fun _ _ => D i j
  have hf : (fromBlocks A B C D).submatrix (borderIndex i) (borderIndex j) =
      fromBlocks A b c d := by
    ext x y
    cases x <;> cases y <;> rfl
  rw [hf, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 1
  exact det_unique _

variable [Fintype n]
/-- Schur zero gives exact rank equal to the pivot size, over an arbitrary field and
without any symmetry or positivity assumptions. -/
theorem block_rank_eq_of_schur_zero
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)
    (hA : A.det ≠ 0) (hD : D - C * A⁻¹ * B = 0) :
    (fromBlocks A B C D).rank = Fintype.card m := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hA)
  let L : Matrix (m ⊕ n) m K := fun i j => Sum.elim (fun k => (1 : Matrix m m K) k j)
        (fun k => (C * A⁻¹) k j) i
  let R : Matrix m (m ⊕ n) K := fun i j => Sum.elim (A i) (B i) j
  have hc : (C * A⁻¹) * A = C := by
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hf : L * R = fromBlocks A B C D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact congrFun (congrFun (Matrix.one_mul A) i) j
    · exact congrFun (congrFun (Matrix.one_mul B) i) j
    · exact congrFun (congrFun hc i) j
    · exact congrFun (congrFun (sub_eq_zero.mp hD).symm i) j
  apply le_antisymm
  · rw [← hf]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · have hh := Matrix.rank_submatrix_le (fromBlocks A B C D)
        (Sum.inl : m → m ⊕ n) (Sum.inl : m → m ⊕ n)
    exact (Matrix.rank_of_det_ne_zero hA).symm.le.trans hh


/-- On the invertible pivot chart the complete collection of bordered determinants
cuts out exact pivot rank, with no hidden lower-rank points. -/
theorem block_rank_eq_iff_all_borders_zero
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)
    (hA : A.det ≠ 0) :
    (fromBlocks A B C D).rank = Fintype.card m ↔
      ∀ i j, ((fromBlocks A B C D).submatrix (borderIndex i) (borderIndex j)).det = 0 := by
  constructor
  · intro hr i j
    by_contra h
    have hle := Matrix.rank_submatrix_le (fromBlocks A B C D) (borderIndex i) (borderIndex j)
    rw [Matrix.rank_of_det_ne_zero h, hr, Fintype.card_sum, Fintype.card_unit] at hle
    omega
  · intro h
    apply block_rank_eq_of_schur_zero A B C D hA
    ext i j
    have hz := h i j
    rw [bordered_det_eq_pivot_mul_schur A B C D hA] at hz
    exact (mul_eq_zero.mp hz).resolve_left hA

/-- Equivalent formulation directly in terms of the Schur complement. -/
theorem block_rank_eq_iff_schur_zero
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)
    (hA : A.det ≠ 0) :
    (fromBlocks A B C D).rank = Fintype.card m ↔ D - C * A⁻¹ * B = 0 := by
  rw [block_rank_eq_iff_all_borders_zero A B C D hA]
  constructor
  · intro h
    ext i j
    have hz := h i j
    rw [bordered_det_eq_pivot_mul_schur A B C D hA] at hz
    exact (mul_eq_zero.mp hz).resolve_left hA
  · intro h i j
    rw [bordered_det_eq_pivot_mul_schur A B C D hA, h, Matrix.zero_apply, mul_zero]

/-- The chart can be selected in the original index space by any ordered permutation
of the pivot and complementary coordinates. No rank assertion depends on that enumeration. -/
theorem rank_eq_iff_indexed_borders_zero {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (e : m ⊕ n ≃ ι)
    (hp : ((M.submatrix e e).toBlocks₁₁).det ≠ 0) :
    M.rank = Fintype.card m ↔
      ∀ i j, (M.submatrix (e ∘ borderIndex i) (e ∘ borderIndex j)).det = 0 := by
  let N := M.submatrix e e
  have h := block_rank_eq_iff_all_borders_zero N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁
    N.toBlocks₂₂ hp
  rw [Matrix.fromBlocks_toBlocks] at h
  unfold N at h
  rw [Matrix.rank_submatrix M e e] at h
  simpa only [Matrix.submatrix_submatrix] using h

/-- For a symmetric matrix, just one border for each unordered complementary pair is
enough. This is the square system of six bordered equations for a three-coordinate complement. -/
theorem rank_eq_iff_indexed_upper_borders_zero {ι : Type*} [Fintype ι] [LinearOrder n]
    (M : Matrix ι ι K) (e : m ⊕ n ≃ ι) (hM : M.IsSymm)
    (hp : ((M.submatrix e e).toBlocks₁₁).det ≠ 0) :
    M.rank = Fintype.card m ↔
      ∀ i j, i ≤ j → (M.submatrix (e ∘ borderIndex i) (e ∘ borderIndex j)).det = 0 := by
  rw [rank_eq_iff_indexed_borders_zero M e hp]
  constructor
  · intro h i j _
    exact h i j
  · intro h i j
    by_cases hij : i ≤ j
    · exact h i j hij
    · have he : (M.submatrix (e ∘ borderIndex i) (e ∘ borderIndex j))ᵀ =
          M.submatrix (e ∘ borderIndex j) (e ∘ borderIndex i) := by
        ext x y
        exact hM.apply _ _
      rw [← Matrix.det_transpose, he]
      exact h j i (le_of_not_ge hij)

end AtlasFlagship

#print axioms AtlasFlagship.bordered_det_eq_pivot_mul_schur
#print axioms AtlasFlagship.block_rank_eq_of_schur_zero
#print axioms AtlasFlagship.block_rank_eq_iff_all_borders_zero
#print axioms AtlasFlagship.block_rank_eq_iff_schur_zero

#print axioms AtlasFlagship.rank_eq_iff_indexed_borders_zero

#print axioms AtlasFlagship.rank_eq_iff_indexed_upper_borders_zero
