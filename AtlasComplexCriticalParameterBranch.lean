module

public import AtlasComplexCriticalLocalIsolation
public import AtlasLocalBranch

@[expose] public section

namespace AtlasGraphSym
open Matrix Filter
open scoped Matrix Topology

variable {r k : ℕ}

abbrev PivotMatrix (r k : ℕ) := (Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → ℂ

noncomputable def adaptedBorderCoordinates (W : Matrix (Fin r) (Fin k) ℂ)
    (X : PivotMatrix r k) : KernelRows k → ℂ :=
  fun q => (AtlasComplexBordered.borderRestrictCLM W
    (normalRowIndex k q).1 (normalRowIndex k q).2 X).det

noncomputable def adaptedBorderCoordinateDerivative
    (A : Matrix (Fin r) (Fin r) ℂ) (W : Matrix (Fin r) (Fin k) ℂ) :
    PivotMatrix r k →L[ℂ] (KernelRows k → ℂ) :=
  ContinuousLinearMap.pi fun q =>
    (A.det • AtlasComplexBordered.borderEntry).comp
      (AtlasComplexBordered.borderRestrictCLM W
        (normalRowIndex k q).1 (normalRowIndex k q).2)

theorem adaptedBorderCoordinates_strict_derivative
    (A : Matrix (Fin r) (Fin r) ℂ) (B W : Matrix (Fin r) (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ)
    (hs : Aᵀ = A) (hTop : A * W + B = 0) (hBot : Bᵀ * W + D = 0) :
    HasStrictFDerivAt (adaptedBorderCoordinates W) (adaptedBorderCoordinateDerivative A W)
      (fromBlocks A B Bᵀ D) := by
  apply (hasStrictFDerivAt_pi).mpr
  intro q
  exact AtlasComplexBordered.hasStrictFDerivAt_adapted_border A B W D hs hTop hBot
    (normalRowIndex k q).1 (normalRowIndex k q).2

theorem adaptedBorderCoordinates_zero_iff_rank
    (W : Matrix (Fin r) (Fin k) ℂ) (X : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (hs : X.IsSymm)
    (hp : (((AtlasComplexBordered.adaptedBasis W)ᵀ * X *
      AtlasComplexBordered.adaptedBasis W).toBlocks₁₁).det ≠ 0) :
    adaptedBorderCoordinates W X = 0 ↔ X.rank = r := by
  have hx := AtlasComplexBordered.adapted_border_rank_iff W X hs hp
  rw [Fintype.card_fin] at hx
  rw [hx]
  constructor
  · intro h i j hij
    rcases lt_or_eq_of_le hij with hlt|heq
    · exact congrFun h (.inl ⟨(i,j),hlt⟩)
    · subst j
      exact congrFun h (.inr i)
  · intro h
    funext q
    rcases q with q|q
    · exact h q.val.1 q.val.2 q.property.le
    · exact h q q le_rfl

/-- A regular critical pivot gives a genuine local graph when arbitrary
linearly parameterized symmetric observed entries vary. This supplies both
local uniqueness and existence, in contrast with fixed-fiber isolation. -/
theorem complex_fixed_pivot_parameter_branch {O : Type} [NormedAddCommGroup O]
    [NormedSpace ℂ O] [CompleteSpace O]
    (e : UpperPair k ≃ Fin r) (P : O →L[ℂ] PivotMatrix r k)
    (hP : ∀ y, Matrix.IsSymm (show Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ from P y))
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ) (hAs : A.IsSymm) (hDs : D.IsSymm) (hA : A.det ≠ 0)
    (hRank : (fromBlocks A B Bᵀ D).rank = r)
    (hJ : (normalCoordinateMatrix k (numeratorFrame r k e A B)).det ≠ 0) :
    let G (z : O × (KernelRows k → ℂ)) : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
      fromBlocks A B Bᵀ D + (show Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ from P z.1) + pivotDiagonalVariation e z.2
    ∃ ψ : O → (KernelRows k → ℂ), ψ 0 = 0 ∧ ContinuousAt ψ 0 ∧
      (∀ᶠ y in 𝓝 0, (G (y,ψ y)).rank = r) ∧
      (∀ᶠ z in 𝓝 ((0 : O),(0 : KernelRows k → ℂ)), (G z).rank = r ↔ ψ z.1 = z.2) := by
  intro G
  let W := -(A⁻¹ * B)
  let X : PivotMatrix r k := fromBlocks A B Bᵀ D
  let L : (O × (KernelRows k → ℂ)) →L[ℂ] PivotMatrix r k :=
    P.coprod (pivotDiagonalVariation e)
  have hA' := isUnit_iff_ne_zero.mpr hA
  have hTop : A * W + B = 0 := by
    rw [show W = -(A⁻¹ * B) from rfl, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hA',Matrix.one_mul,neg_add_cancel]
  have hD : D = Bᵀ * A⁻¹ * B := by
    apply sub_eq_zero.mp
    apply (AtlasFlagship.block_rank_eq_iff_schur_zero A B Bᵀ D hA).mp
    simpa using hRank
  have hBot : Bᵀ * W + D = 0 := by
    rw [show W = -(A⁻¹ * B) from rfl, Matrix.mul_neg,← Matrix.mul_assoc,hD,neg_add_cancel]
  have hG : (fun z => (G z : PivotMatrix r k)) = fun z => X + L z := by
    funext z i j
    change (fromBlocks A B Bᵀ D i j + P z.1 i j) + pivotDiagonalVariation e z.2 i j = _
    change _ = X i j + (P z.1 i j + pivotDiagonalVariation e z.2 i j)
    exact add_assoc _ _ _
  have hG0 : (G ((0 : O), (0 : KernelRows k → ℂ)) : PivotMatrix r k) = X := by
    have he := congrFun hG ((0 : O), (0 : KernelRows k → ℂ))
    have hzero : L ((0 : O), (0 : KernelRows k → ℂ)) = 0 := L.map_zero
    rw [hzero] at he
    exact he.trans (add_zero X)
  have hdG : HasStrictFDerivAt (fun z => (G z : PivotMatrix r k)) L
      ((0 : O),(0 : KernelRows k → ℂ)) := by rw [hG]; exact L.hasStrictFDerivAt.const_add X
  let T := adaptedBorderCoordinateDerivative A W
  let F := fun z => adaptedBorderCoordinates W (G z)
  have hb := adaptedBorderCoordinates_strict_derivative A B W D hAs.eq hTop hBot
  have hd : HasStrictFDerivAt F (T.comp L) ((0 : O),(0 : KernelRows k → ℂ)) := by
    have hh : HasStrictFDerivAt (adaptedBorderCoordinates W) T (G ((0 : O),(0 : KernelRows k → ℂ))) := by
      rw [hG0]
      exact hb
    exact hh.comp _ hdG
  have hB : Function.Injective (localRankJacobian e A W) :=
    localRankJacobian_injective e A B hA hJ
  let J : (KernelRows k → ℂ) ≃L[ℂ] (KernelRows k → ℂ) :=
    (LinearEquiv.ofBijective (localRankJacobian e A W).toLinearMap
      ⟨hB,(LinearMap.injective_iff_surjective).mp hB⟩).toContinuousLinearEquiv
  have hsplit : T.comp L = (T.comp P).coprod (J : _ →L[ℂ] _) := by
    apply ContinuousLinearMap.ext
    intro z
    change T (P z.1 + (show PivotMatrix r k from pivotDiagonalVariation e z.2)) =
      T (P z.1) + localRankJacobian e A W z.2
    rw [map_add]
    rfl
  rw [hsplit] at hd
  obtain ⟨ψ,hψ,hdψ,hsol,hunique⟩ := AtlasLocal.local_branch hd
  let G' := AtlasComplexBordered.adaptedBasis W
  have hGcont : Continuous G := by
    change Continuous (fun z => (G z : PivotMatrix r k))
    rw [hG]
    exact continuous_const.add L.continuous
  have hcp : Continuous (fun z => (G'ᵀ * G z * G').toBlocks₁₁) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply_apply (Sum.inl i : Fin r ⊕ Fin k) (Sum.inl j : Fin r ⊕ Fin k)).comp
      ((continuous_const.matrix_mul hGcont).matrix_mul continuous_const)
  have hpivot : ∀ᶠ z in 𝓝 ((0 : O),(0 : KernelRows k → ℂ)),
      (((G'ᵀ * G z * G').toBlocks₁₁).det) ≠ 0 := by
    have hb' : ((G'ᵀ * G ((0 : O),(0 : KernelRows k → ℂ)) * G').toBlocks₁₁).det = A.det := by
      rw [hG0,show X = fromBlocks A B Bᵀ D from rfl,
        AtlasComplexBordered.adaptedBasis_blockDiagonal _ _ _ _ hAs.eq hTop hBot,
        Matrix.toBlocks_fromBlocks₁₁]
    exact hcp.matrix_det.continuousAt.tendsto.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (hb'.symm ▸ hA))
  have hSym (z : O × (KernelRows k → ℂ)) : (G z).IsSymm := by
    change (fromBlocks A B Bᵀ D + (show Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ from P z.1) + pivotDiagonalVariation e z.2)ᵀ = _
    rw [transpose_add,transpose_add,fromBlocks_transpose,hAs.eq,hDs.eq,
      transpose_transpose,(hP z.1).eq,pivotDiagonalVariation_apply,diagonal_transpose]
    rfl
  have hnear : ∀ᶠ z in 𝓝 ((0 : O),(0 : KernelRows k → ℂ)), (G z).rank = r ↔ F z = 0 :=
    hpivot.mono (fun z hp => (adaptedBorderCoordinates_zero_iff_rank W (G z) (hSym z) hp).symm)
  have hF0 : F ((0 : O),(0 : KernelRows k → ℂ)) = 0 := by
    change adaptedBorderCoordinates W (G ((0 : O),(0 : KernelRows k → ℂ))) = 0
    exact hnear.self_of_nhds.mp (by rw [hG0]; exact hRank)
  rw [hF0] at hsol hunique
  refine ⟨ψ,hψ,hdψ.continuousAt,?_,?_⟩
  · have ht : Tendsto (fun y => (y,ψ y)) (𝓝 (0 : O))
        (𝓝 ((0 : O),(0 : KernelRows k → ℂ))) := by
      have hh : Tendsto (fun y => (y,ψ y)) (𝓝 (0 : O)) (𝓝 ((0 : O),ψ 0)) :=
        continuousAt_id.prodMk hdψ.continuousAt
      rw [show ψ 0 = 0 from hψ] at hh
      exact hh
    filter_upwards [ht.eventually hnear,hsol] with y hy hFy
    exact hy.mpr hFy
  · exact (hnear.and hunique).mono fun _ h => h.1.trans h.2

end AtlasGraphSym
#print axioms AtlasGraphSym.complex_fixed_pivot_parameter_branch
