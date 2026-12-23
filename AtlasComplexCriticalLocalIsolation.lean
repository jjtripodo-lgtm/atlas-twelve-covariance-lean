module

public import AtlasCriticalRegularityPolynomial
public import AtlasComplexBorderedTransport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace AtlasGraphSym
open Matrix Filter
open scoped Matrix Topology
variable {r k : ℕ}

def criticalPivotRowEquiv (e : UpperPair k ≃ Fin r) : KernelRows k ≃ Fin r ⊕ Fin k :=
  Equiv.sumCongr e (Equiv.refl _)

noncomputable def pivotDiagonalVariation (e : UpperPair k ≃ Fin r) :
    ((KernelRows k) → ℂ) →L[ℂ] Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => diagonal (x ∘ (criticalPivotRowEquiv e).symm)
      map_add' := by
        intro x y
        have he : (x+y) ∘ (criticalPivotRowEquiv e).symm =
            (x ∘ (criticalPivotRowEquiv e).symm) + (y ∘ (criticalPivotRowEquiv e).symm) := rfl
        change diagonal ((x+y) ∘ (criticalPivotRowEquiv e).symm) =
          diagonal (x ∘ (criticalPivotRowEquiv e).symm) +
          diagonal (y ∘ (criticalPivotRowEquiv e).symm)
        exact (diagonal_add _ _).symm
      map_smul' := by
        intro c x
        have he : (c • x) ∘ (criticalPivotRowEquiv e).symm =
            c • (x ∘ (criticalPivotRowEquiv e).symm) := rfl
        rw [he,diagonal_smul]
        rfl }

theorem pivotDiagonalVariation_apply (e : UpperPair k ≃ Fin r) (x : KernelRows k → ℂ) :
    pivotDiagonalVariation e x = diagonal (x ∘ (criticalPivotRowEquiv e).symm) := rfl

noncomputable def localRankSystem (e : UpperPair k ≃ Fin r)
    (W : Matrix (Fin r) (Fin k) ℂ) (X : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (x : KernelRows k → ℂ) : KernelRows k → ℂ :=
  fun q => (AtlasComplexBordered.borderRestrictCLM W
    (normalRowIndex k q).1 (normalRowIndex k q).2 (X + pivotDiagonalVariation e x)).det

noncomputable def localRankJacobian (e : UpperPair k ≃ Fin r)
    (A : Matrix (Fin r) (Fin r) ℂ) (W : Matrix (Fin r) (Fin k) ℂ) :
    (KernelRows k → ℂ) →L[ℂ] (KernelRows k → ℂ) :=
  ContinuousLinearMap.pi fun q =>
    ((A.det • AtlasComplexBordered.borderEntry).comp
      (AtlasComplexBordered.borderRestrictCLM W
        (normalRowIndex k q).1 (normalRowIndex k q).2)).comp (pivotDiagonalVariation e)

theorem localRankSystem_strict_derivative (e : UpperPair k ≃ Fin r)
    (A : Matrix (Fin r) (Fin r) ℂ) (B W : Matrix (Fin r) (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ)
    (hs : Aᵀ = A) (hTop : A * W + B = 0) (hBot : Bᵀ * W + D = 0) :
    HasStrictFDerivAt (localRankSystem e W (fromBlocks A B Bᵀ D)) (localRankJacobian e A W)
      (0 : KernelRows k → ℂ) := by
  unfold localRankSystem localRankJacobian
  apply (hasStrictFDerivAt_pi).mpr
  intro q
  have hb := AtlasComplexBordered.hasStrictFDerivAt_adapted_border A B W D hs hTop hBot
    (normalRowIndex k q).1 (normalRowIndex k q).2
  let X : (Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → ℂ := fromBlocks A B Bᵀ D
  have hL := ((pivotDiagonalVariation e).hasStrictFDerivAt
    (x := (0 : KernelRows k → ℂ))).const_add X
  apply HasStrictFDerivAt.comp (F := (Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → ℂ)
    (x := (0 : KernelRows k → ℂ)) (f := fun x =>
    X + (show (Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → ℂ from pivotDiagonalVariation e x)) (g := fun M =>
      (AtlasComplexBordered.borderRestrictCLM W
        (normalRowIndex k q).1 (normalRowIndex k q).2 M).det) _ hL
  have hzero : X + (show (Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → ℂ from
      pivotDiagonalVariation e 0) = X := by
    funext i j
    change X i j + pivotDiagonalVariation e 0 i j = X i j
    rw [map_zero]
    exact add_zero _
  rw [hzero]
  exact hb

theorem reindexed_normal_compression (e : UpperPair k ≃ Fin r)
    (W : Matrix (Fin r) (Fin k) ℂ) (x : KernelRows k → ℂ) :
    let Q := AtlasComplexBordered.splitKernelFrame W
    let U := Q.submatrix (criticalPivotRowEquiv e) _root_.id
    Qᵀ * pivotDiagonalVariation e x * Q = Uᵀ * diagonal x * U := by
  intro Q U
  rw [pivotDiagonalVariation_apply]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply (M := Qᵀ * diagonal _) (N := Q),
    Matrix.mul_apply (M := Uᵀ * diagonal _) (N := U)]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,
    U,Matrix.submatrix_apply,id_eq]
  exact (Equiv.sum_comp (criticalPivotRowEquiv e)
    (fun p => Q p i * x ((criticalPivotRowEquiv e).symm p) * Q p j)).symm.trans
      (Finset.sum_congr rfl (fun p _ => by simp))

theorem localRankJacobian_injective (e : UpperPair k ≃ Fin r)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin k) ℂ)
    (hA : A.det ≠ 0)
    (hJ : (normalCoordinateMatrix k (numeratorFrame r k e A B)).det ≠ 0) :
    Function.Injective (localRankJacobian e A (-(A⁻¹ * B))) := by
  let W := -(A⁻¹ * B)
  let Q := AtlasComplexBordered.splitKernelFrame W
  let U := Q.submatrix (criticalPivotRowEquiv e) _root_.id
  let N := numeratorFrame r k e A B
  have hN : N = A.det • U := by
    rw [show N = numeratorFrame r k e A B from rfl,numeratorFrame_normalized r k e A B hA]
    congr 1
    apply Matrix.ext
    intro a i
    cases a <;> rfl
  have hmat (x : KernelRows k → ℂ) :
      Nᵀ * diagonal x * N = (A.det * A.det) • (Uᵀ * diagonal x * U) := by
    rw [hN,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have hJac (x : KernelRows k → ℂ) :
      A.det • (localRankJacobian e A W x) = normalCoordinateMatrix k N *ᵥ x := by
    funext q
    rw [normalCoordinateMatrix_apply]
    change A.det * (A.det * AtlasComplexBordered.borderEntry
      (AtlasComplexBordered.borderRestrictCLM W (normalRowIndex k q).1 (normalRowIndex k q).2
        (pivotDiagonalVariation e x))) = _
    rw [AtlasComplexBordered.borderRestrict_bottomEntry,reindexed_normal_compression,hmat]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  intro x y hxy
  apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hJ)))
  rw [← hJac,← hJac]
  exact congrArg (fun t : KernelRows k → ℂ => A.det • t) hxy

theorem localRankSystem_eq_zero_of_rank_le (e : UpperPair k ≃ Fin r)
    (W : Matrix (Fin r) (Fin k) ℂ) (X : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (x : KernelRows k → ℂ) (hx : (X + pivotDiagonalVariation e x).rank ≤ r) :
    localRankSystem e W X x = 0 := by
  funext q
  change (AtlasComplexBordered.borderRestrictCLM W
    (normalRowIndex k q).1 (normalRowIndex k q).2 (X + pivotDiagonalVariation e x)).det = 0
  rw [AtlasComplexBordered.borderRestrictCLM_apply]
  let H := X + pivotDiagonalVariation e x
  let T := AtlasComplexBordered.adaptedBasis W
  have hle : (Tᵀ * H * T).rank ≤ r :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hx)
  by_contra hdet
  have hrk := (Matrix.rank_submatrix_le (Tᵀ * H * T)
    (AtlasFlagship.borderIndex (normalRowIndex k q).1)
    (AtlasFlagship.borderIndex (normalRowIndex k q).2)).trans hle
  rw [Matrix.rank_of_det_ne_zero hdet] at hrk
  simp at hrk

/-- A regular affine diagonal completion is isolated, with no assumptions on
other completions of the same data. Uses the actual bordered constraints. -/
theorem complex_fixed_pivot_diagonal_isolated (e : UpperPair k ≃ Fin r)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ) (hAs : A.IsSymm) (hA : A.det ≠ 0)
    (hRank : (fromBlocks A B Bᵀ D).rank = r)
    (hJ : (normalCoordinateMatrix k (numeratorFrame r k e A B)).det ≠ 0) :
    ∃ U : Set (KernelRows k → ℂ), IsOpen U ∧ 0 ∈ U ∧
      ∀ x ∈ U, (fromBlocks A B Bᵀ D + pivotDiagonalVariation e x).rank ≤ r → x = 0 := by
  let W := -(A⁻¹ * B)
  let X := fromBlocks A B Bᵀ D
  have hA' := isUnit_iff_ne_zero.mpr hA
  have hTop : A * W + B = 0 := by
    rw [show W = -(A⁻¹ * B) from rfl, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hA', Matrix.one_mul,neg_add_cancel]
  have hD : D = Bᵀ * A⁻¹ * B := by
    apply sub_eq_zero.mp
    apply (AtlasFlagship.block_rank_eq_iff_schur_zero A B Bᵀ D hA).mp
    simpa using hRank
  have hBot : Bᵀ * W + D = 0 := by
    rw [show W = -(A⁻¹ * B) from rfl, Matrix.mul_neg, ← Matrix.mul_assoc, hD,neg_add_cancel]
  let L := localRankJacobian e A W
  have hL : Function.Injective L := localRankJacobian_injective e A B hA hJ
  let J : (KernelRows k → ℂ) ≃L[ℂ] (KernelRows k → ℂ) :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hL, (LinearMap.injective_iff_surjective).mp hL⟩).toContinuousLinearEquiv
  let F := localRankSystem e W X
  have hF : HasStrictFDerivAt F (J : _ →L[ℂ] _) 0 :=
    localRankSystem_strict_derivative e A B W D hAs.eq hTop hBot
  let g := hF.toOpenPartialHomeomorph F
  have hg0 : 0 ∈ g.source := hF.mem_toOpenPartialHomeomorph_source
  refine ⟨g.source,g.open_source,hg0,?_⟩
  intro x hx hr
  apply g.injOn hx hg0
  change localRankSystem e W X x = localRankSystem e W X 0
  rw [localRankSystem_eq_zero_of_rank_le e W X x hr]
  exact (localRankSystem_eq_zero_of_rank_le e W X 0 (by
    simpa only [map_zero,add_zero] using hRank.le)).symm

end AtlasGraphSym
#print axioms AtlasGraphSym.localRankSystem_strict_derivative
#print axioms AtlasGraphSym.localRankJacobian_injective
#print axioms AtlasGraphSym.complex_fixed_pivot_diagonal_isolated
