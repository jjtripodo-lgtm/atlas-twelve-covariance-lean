module

public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace AtlasLoadingRotation

/-- A PSD real covariance component of rank r admits an r-column loading. -/
theorem exists_rank_loading {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    ∃ L : Matrix n (Fin A.rank) ℝ, L * Lᵀ = A ∧ L.rank = A.rank := by
  classical
  let S := {i // hA.1.eigenvalues i ≠ 0}
  have hc : Fintype.card S = A.rank := hA.1.rank_eq_card_non_zero_eigs.symm
  let e : Fin A.rank ≃ S := (Fintype.equivFinOfCardEq hc).symm
  let U : Matrix n n ℝ := hA.1.eigenvectorUnitary
  let B : Matrix n S ℝ := fun i j => U i j.1 * Real.sqrt (hA.1.eigenvalues j.1)
  have hB : B * Bᵀ = A := by
    have hs := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    change A = U * diagonal (hA.1.eigenvalues) * Uᵀ at hs
    ext i j
    have hsij := congrArg (fun X : Matrix n n ℝ => X i j) hs
    calc
      (B * Bᵀ) i j = ∑ k : S, U i k.1 * hA.1.eigenvalues k.1 * U j k.1 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k hk
        change (U i k.1 * Real.sqrt _) * (U j k.1 * Real.sqrt _) = _
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hA.eigenvalues_nonneg k.1)]
        ring
      _ = ∑ k : n, U i k * hA.1.eigenvalues k * U j k := by
        have hh := Fintype.sum_subtype_add_sum_subtype
          (fun k : n => hA.1.eigenvalues k ≠ 0)
          (fun k => U i k * hA.1.eigenvalues k * U j k)
        have hz : (∑ k : {k : n // ¬ hA.1.eigenvalues k ≠ 0},
            U i k.1 * hA.1.eigenvalues k.1 * U j k.1) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk0 : hA.1.eigenvalues k.1 = 0 := not_ne_iff.mp k.2
          rw [hk0, mul_zero,zero_mul]
        rw [hz,add_zero] at hh
        exact hh
      _ = A i j := by
        rw [hsij,Matrix.mul_apply]
        simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  let L : Matrix n (Fin A.rank) ℝ := B.submatrix id e
  have hL : L * Lᵀ = A := by
    calc
      L * Lᵀ = B * Bᵀ := by
        ext i j
        simp only [Matrix.mul_apply,Matrix.transpose_apply,L,Matrix.submatrix_apply,id_eq]
        exact Equiv.sum_comp e (fun k => B i k * B j k)
      _ = A := hB
  refine ⟨L,hL,?_⟩
  have hr := congrArg Matrix.rank hL
  simpa only [Matrix.rank_self_mul_transpose] using hr

#print axioms exists_rank_loading
end AtlasLoadingRotation
