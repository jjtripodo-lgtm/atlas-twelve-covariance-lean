module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open Matrix
open scoped Matrix

namespace AtlasLoadingRotation

/-- Full-column-rank real loadings give the same Gram matrix exactly when
    they differ by a right orthogonal change of loading coordinates. -/
theorem gram_eq_iff_orthogonal {K n r : Type*} [Field K] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] (L M : Matrix n r K)
    (hL : L.rank = Fintype.card r) (hM : M.rank = Fintype.card r) :
    L * Lᵀ = M * Mᵀ ↔ ∃ U : Matrix r r K, M = L * U ∧ U * Uᵀ = 1 := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
      (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hL)
    obtain ⟨Q, hQ⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
      (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hM)
    have hQt : Mᵀ * Qᵀ = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hQ
    let U := Lᵀ * Qᵀ
    have hMU : M = L * U := calc
      M = M * (Mᵀ * Qᵀ) := by rw [hQt, Matrix.mul_one]
      _ = (M * Mᵀ) * Qᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (L * Lᵀ) * Qᵀ := by rw [h]
      _ = L * U := Matrix.mul_assoc _ _ _
    have hPt : Lᵀ * Pᵀ = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hP
    have hG : L * Lᵀ = L * (U * Uᵀ) * Lᵀ := by
      calc
        L * Lᵀ = M * Mᵀ := h
        _ = (L * U) * (L * U)ᵀ := by rw [← hMU]
        _ = L * (U * Uᵀ) * Lᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hh := congrArg (fun G : Matrix n n K => P * G * Pᵀ) hG
    have hleft : P * (L * Lᵀ) * Pᵀ = 1 := by
      rw [← Matrix.mul_assoc P L, hP, Matrix.one_mul, hPt]
    have hright : P * (L * (U * Uᵀ) * Lᵀ) * Pᵀ = U * Uᵀ := by
      calc
        _ = (P * L) * (U * Uᵀ) * (Lᵀ * Pᵀ) := by simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hP,hPt,Matrix.one_mul,Matrix.mul_one]
    rw [hleft,hright] at hh
    exact ⟨U,hMU,hh.symm⟩
  · rintro ⟨U,rfl,hU⟩
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc (L * U) Uᵀ Lᵀ,
      Matrix.mul_assoc L U Uᵀ, hU, Matrix.mul_one]

#print axioms gram_eq_iff_orthogonal
end AtlasLoadingRotation
