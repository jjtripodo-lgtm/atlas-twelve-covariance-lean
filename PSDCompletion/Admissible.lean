module

public import PSDCompletion.Amplify

@[expose] public section
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Every nonempty finite family with common off-diagonals admits a *single*
positive definite observed covariance, each proof accompanied by a strictly
positive diagonal noise vector. This is not a separate choice per member. -/
theorem regularFamily_common_observation {S I K : Type*}
    [Fintype S] [Nonempty S] [Fintype I] [DecidableEq I] [Fintype K]
    (A : RegularFamily S I K) :
    ∃ Sigma : Matrix I I ℝ, Sigma.PosDef ∧ ∀ s, ∃ u : I → ℝ,
      (∀ i, 0 < u i) ∧ Sigma = A.G s + Matrix.diagonal u := by
  classical
  let σ (i : I) := 1 + ∑ s, |A.G s i i|
  let u (s : S) (i : I) := σ i - A.G s i i
  have hu (s : S) (i : I) : 0 < u s i := by
    have h := Finset.single_le_sum (f:=fun t => |A.G t i i|) (fun t _ => abs_nonneg _) (Finset.mem_univ s)
    unfold u σ
    linarith [le_abs_self (A.G s i i)]
  let s₀ : S := Classical.choice ‹Nonempty S›
  refine ⟨A.G s₀ + Matrix.diagonal (u s₀), ?_, ?_⟩
  · exact Matrix.PosDef.posSemidef_add (A.psd _) (Matrix.posDef_diagonal_iff.mpr (hu _))
  · intro s
    refine ⟨u s,hu s,?_⟩
    ext i j
    by_cases h : i = j
    · subst j
      simp [u]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]
      exact A.sameOff _ _ i j h

end
end PSDCompletion.Sewing
