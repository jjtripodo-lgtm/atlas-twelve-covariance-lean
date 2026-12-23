module

public import AtlasComplexBorderedBasis
public import AtlasBorderedRank
public import AtlasComplexBorderedDerivative
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace AtlasComplexBordered
open Matrix ContinuousLinearMap
open AtlasFlagship (borderIndex rank_eq_iff_indexed_upper_borders_zero)
open scoped Matrix
variable {r k : Type*} [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]

noncomputable def borderRestrictCLM (W : Matrix r k ℂ) (i j : k) :
    Matrix (r ⊕ k) (r ⊕ k) ℂ →L[ℂ] Matrix (r ⊕ Unit) (r ⊕ Unit) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => ((adaptedBasis W)ᵀ * H * adaptedBasis W).submatrix (borderIndex i) (borderIndex j)
      map_add' := fun H G => by
        rw [Matrix.mul_add, Matrix.add_mul]
        rfl
      map_smul' := fun t H => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }

theorem borderRestrictCLM_apply (W : Matrix r k ℂ) (i j : k) (H : Matrix (r ⊕ k) (r ⊕ k) ℂ) :
    borderRestrictCLM W i j H =
      ((adaptedBasis W)ᵀ * H * adaptedBasis W).submatrix (borderIndex i) (borderIndex j) := rfl

theorem borderRestrict_bottomEntry (W : Matrix r k ℂ) (i j : k) (H : Matrix (r ⊕ k) (r ⊕ k) ℂ) :
    AtlasComplexBordered.borderEntry (borderRestrictCLM W i j H) =
      ((splitKernelFrame W)ᵀ * H * splitKernelFrame W) i j := by
  rw [AtlasComplexBordered.borderEntry_apply, borderRestrictCLM_apply]
  exact congrFun (congrFun (adaptedBasis_normalBlock W H) i) j

theorem hasStrictFDerivAt_adapted_border
    (A : Matrix r r ℂ) (B W : Matrix r k ℂ) (C : Matrix k k ℂ)
    (hA : Aᵀ = A)
    (hTop : A * W + B = 0) (hBottom : Bᵀ * W + C = 0) (i j : k) :
    HasStrictFDerivAt
      (fun H => (borderRestrictCLM W i j H).det)
      ((A.det • AtlasComplexBordered.borderEntry).comp (borderRestrictCLM W i j))
      (fromBlocks A B Bᵀ C) := by
  have hbase : borderRestrictCLM W i j (fromBlocks A B Bᵀ C) = AtlasComplexBordered.borderBase A := by
    rw [borderRestrictCLM_apply, adaptedBasis_blockDiagonal _ _ _ _ hA hTop hBottom]
    ext x y
    cases x <;> cases y <;> rfl
  have hD := AtlasComplexBordered.hasStrictFDerivAt_det_border A
  rw [← hbase] at hD
  have hL : HasStrictFDerivAt (fun H => borderRestrictCLM W i j H) (borderRestrictCLM W i j) (fromBlocks A B Bᵀ C) := (borderRestrictCLM W i j).hasStrictFDerivAt
  exact HasStrictFDerivAt.comp (E := (r ⊕ k) → (r ⊕ k) → ℂ)
    (F := (r ⊕ Unit) → (r ⊕ Unit) → ℂ)
    (f := fun x u v => borderRestrictCLM W i j x u v)
    (g := fun M => Matrix.det M) (fromBlocks A B Bᵀ C) hD hL

#print axioms borderRestrict_bottomEntry
#print axioms hasStrictFDerivAt_adapted_border

/-- Within the adapted pivot chart, these same polynomial constraints cut out the
exact-rank set, not merely its tangent space. -/
theorem adapted_border_rank_iff [LinearOrder k]
    (W : Matrix r k ℂ) (H : Matrix (r ⊕ k) (r ⊕ k) ℂ) (hH : H.IsSymm)
    (hp : (((adaptedBasis W)ᵀ * H * adaptedBasis W).toBlocks₁₁).det ≠ 0) :
    H.rank = Fintype.card r ↔
      ∀ i j, i ≤ j → (borderRestrictCLM W i j H).det = 0 := by
  let T := adaptedBasis W
  have hsym : (Tᵀ * H * T).IsSymm := by
    change (Tᵀ * H * T)ᵀ = Tᵀ * H * T
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
      Matrix.mul_assoc]
  have hr : (Tᵀ * H * T).rank = H.rank := by
    have hT : T.det ≠ 0 := adaptedBasis_det_ne_zero W
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero T _ hT,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by simpa only [Matrix.det_transpose] using hT)]
  have hre : (Tᵀ * H * T).submatrix (Equiv.refl _) (Equiv.refl _) = Tᵀ * H * T := by
    ext i j
    rfl
  rw [← hr]
  simpa only [Equiv.refl_apply, Equiv.coe_refl, Function.id_comp, Matrix.submatrix_id_id,
    borderRestrictCLM_apply, T] using
      (rank_eq_iff_indexed_upper_borders_zero (Tᵀ * H * T) (Equiv.refl _) hsym
        (by rw [hre]; exact hp))

#print axioms adapted_border_rank_iff


/-- One coordinate per unordered pair, including the diagonal. -/
abbrev UpperPair (k : Type*) [LE k] := {p : k × k // p.1 ≤ p.2}

noncomputable def adaptedConstraints [LinearOrder k] (W : Matrix r k ℂ)
    (H : Matrix (r ⊕ k) (r ⊕ k) ℂ) : UpperPair k → ℂ :=
  fun j => (borderRestrictCLM W j.1.1 j.1.2 H).det

noncomputable def adaptedConstraintDeriv [LinearOrder k]
    (A : Matrix r r ℂ) (W : Matrix r k ℂ) :
    Matrix (r ⊕ k) (r ⊕ k) ℂ →L[ℂ] (UpperPair k → ℂ) :=
  ContinuousLinearMap.pi (fun j =>
    (A.det • AtlasComplexBordered.borderEntry).comp (borderRestrictCLM W j.1.1 j.1.2))

theorem adaptedConstraintDeriv_apply [LinearOrder k]
    (A : Matrix r r ℂ) (W : Matrix r k ℂ) (H : Matrix (r ⊕ k) (r ⊕ k) ℂ)
    (j : UpperPair k) :
    adaptedConstraintDeriv A W H j =
      A.det * ((splitKernelFrame W)ᵀ * H * splitKernelFrame W) j.1.1 j.1.2 := by
  change A.det * AtlasComplexBordered.borderEntry (borderRestrictCLM W j.1.1 j.1.2 H) = _
  rw [borderRestrict_bottomEntry]

theorem hasStrictFDerivAt_adaptedConstraints [LinearOrder k]
    (A : Matrix r r ℂ) (B W : Matrix r k ℂ) (C : Matrix k k ℂ)
    (hA : Aᵀ = A) (hTop : A * W + B = 0) (hBottom : Bᵀ * W + C = 0) :
    HasStrictFDerivAt (adaptedConstraints W) (adaptedConstraintDeriv A W)
      (fromBlocks A B Bᵀ C) := by
  unfold adaptedConstraints adaptedConstraintDeriv
  apply (hasStrictFDerivAt_pi (E := (r ⊕ k) → (r ⊕ k) → ℂ)
    (F' := fun _ : UpperPair k => ℂ)
    (φ := fun j H => (borderRestrictCLM W j.1.1 j.1.2 H).det)).mpr
  intro j
  exact hasStrictFDerivAt_adapted_border A B W C hA hTop hBottom j.1.1 j.1.2

theorem adaptedConstraints_zero_iff_rank [LinearOrder k]
    (W : Matrix r k ℂ) (H : Matrix (r ⊕ k) (r ⊕ k) ℂ) (hH : H.IsSymm)
    (hp : (((adaptedBasis W)ᵀ * H * adaptedBasis W).toBlocks₁₁).det ≠ 0) :
    adaptedConstraints W H = 0 ↔ H.rank = Fintype.card r := by
  rw [adapted_border_rank_iff W H hH hp]
  constructor
  · intro h i j hij
    exact congrFun h ⟨(i,j),hij⟩
  · intro h
    funext j
    exact h j.1.1 j.1.2 j.2

#print axioms adaptedConstraintDeriv_apply
#print axioms hasStrictFDerivAt_adaptedConstraints
#print axioms adaptedConstraints_zero_iff_rank

end AtlasComplexBordered
