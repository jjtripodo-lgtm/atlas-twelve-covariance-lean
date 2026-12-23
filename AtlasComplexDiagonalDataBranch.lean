module

public import AtlasComplexCriticalParameterBranch
public import AtlasProjectiveFiberCompact

@[expose] public section

namespace AtlasGraphSym
open Matrix Filter
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def completionAt {O : Type} [NormedAddCommGroup O] [NormedSpace ℂ O]
    (M : O →L[ℂ] (ι → ι → ℂ)) (y : O) (d : ι → ℂ) : Matrix ι ι ℂ :=
  (show Matrix ι ι ℂ from M y) + diagonal d

theorem complex_diagonal_data_branch {O : Type} [NormedAddCommGroup O]
    [NormedSpace ℂ O] [CompleteSpace O]
    (M : O →L[ℂ] (ι → ι → ℂ))
    (hM : ∀ y, Matrix.IsSymm (show Matrix ι ι ℂ from M y))
    (r k : ℕ) (er : UpperPair k ≃ Fin r)
    (y : O) (d : ι → ℂ) (E : Fin r ⊕ Fin k ≃ ι)
    (hr : (completionAt M y d).rank = r)
    (hA : ((completionAt M y d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)).det ≠ 0)
    (hJ : (normalCoordinateMatrix k (numeratorFrame r k er
      ((completionAt M y d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl))
      ((completionAt M y d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)))).det ≠ 0) :
    ∃ ψ : O → (ι → ℂ), ψ y = d ∧ ContinuousAt ψ y ∧
      (∀ᶠ v in 𝓝 y, (completionAt M v (ψ v)).rank = r) ∧
      (∀ᶠ z in 𝓝 (y,d), (completionAt M z.1 z.2).rank = r → ψ z.1 = z.2) := by
  let N := (completionAt M y d).submatrix E E
  let A := N.toBlocks₁₁
  let B := N.toBlocks₁₂
  let D := N.toBlocks₂₂
  have hsM : (completionAt M y d).IsSymm :=
    (hM y).add (diagonal_transpose d)
  have hAs : A.IsSymm := by
    apply Matrix.ext
    intro i j
    exact hsM.apply _ _
  have hDs : D.IsSymm := by
    apply Matrix.ext
    intro i j
    exact hsM.apply _ _
  have hN : fromBlocks A B Bᵀ D = N := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · exact hsM.apply _ _
    · rfl
  have hNr : (fromBlocks A B Bᵀ D).rank = r := by
    rw [hN,show N = (completionAt M y d).submatrix E E from rfl,Matrix.rank_submatrix,hr]
  let R : (ι → ι → ℂ) →L[ℂ] ((Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X i j => X (E i) (E j)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  let P := R.comp M
  have hP (x : O) : Matrix.IsSymm
      (show Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ from P x) := by
    apply Matrix.ext
    intro i j
    exact (hM x).apply _ _
  obtain ⟨ψ,hψ,hψc,hsol,huniq⟩ := complex_fixed_pivot_parameter_branch er P hP
    A B D hAs hDs hA hNr hJ
  let Q := criticalPivotRowEquiv er
  let J := Q.trans E
  let f (v : O) := v - y
  let g (x : ι → ℂ) (i : KernelRows k) := x (J i) - d (J i)
  let φ (v : O) (i : ι) := d i + ψ (f v) (J.symm i)
  have hf : Continuous f := continuous_id.sub continuous_const
  have hfy : f y = 0 := sub_self _
  have hg : Continuous g := continuous_pi fun i => (continuous_apply _).sub continuous_const
  have hgd : g d = 0 := by funext i; exact sub_self _
  have hφy : φ y = d := by funext i; simp [φ,hfy,hψ]
  have hφc : ContinuousAt φ y := by
    apply continuousAt_pi.mpr
    intro i
    have hh : ContinuousAt (fun v => ψ (f v)) y :=
      (show ContinuousAt ψ (f y) from hfy.symm ▸ hψc).comp hf.continuousAt
    exact continuousAt_const.add ((continuous_apply (J.symm i)).continuousAt.comp hh)
  have hi (v : O) : g (φ v) = ψ (f v) := by
    funext i
    simp [g,φ]
  have hrecover (v : O) (x : ι → ℂ) (he : ψ (f v) = g x) : φ v = x := by
    funext i
    obtain ⟨j,rfl⟩ := J.surjective i
    simp [φ,he,g]
  have hmat (v : O) (x : ι → ℂ) :
      fromBlocks A B Bᵀ D +
        (show Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ from P (f v)) +
        pivotDiagonalVariation er (g x) =
      (completionAt M v x).submatrix E E := by
    rw [hN,pivotDiagonalVariation_apply]
    have hsub : P (f v) = P v - P y := P.map_sub v y
    rw [hsub]
    apply Matrix.ext
    intro i j
    change M y (E i) (E j) + diagonal d (E i) (E j) +
      (M v (E i) (E j) - M y (E i) (E j)) + diagonal (g x ∘ Q.symm) i j =
        M v (E i) (E j) + diagonal x (E i) (E j)
    by_cases h : i = j
    · subst j
      simp [g,J]
      ring
    · have hh : E i ≠ E j := E.injective.ne h
      simp [h,hh]
  refine ⟨φ,hφy,hφc,?_,?_⟩
  · have ht : Tendsto f (𝓝 y) (𝓝 0) := hfy ▸ hf.continuousAt
    filter_upwards [ht.eventually hsol] with v hv
    rw [← hi v,hmat,Matrix.rank_submatrix] at hv
    exact hv
  · let fpair : O × (ι → ℂ) → O × (KernelRows k → ℂ) := fun z => (f z.1,g z.2)
    have hfpair : Continuous fpair := (hf.comp continuous_fst).prodMk (hg.comp continuous_snd)
    have hzero : fpair (y,d) = (0,0) := Prod.ext hfy hgd
    have ht : Tendsto fpair (𝓝 (y,d)) (𝓝 ((0 : O),(0 : KernelRows k → ℂ))) :=
      hzero ▸ hfpair.continuousAt
    filter_upwards [ht.eventually huniq] with z hz hRank
    change _ ↔ ψ (f z.1) = g z.2 at hz
    rw [hmat,Matrix.rank_submatrix] at hz
    exact hrecover _ _ (hz.mp hRank)

end AtlasGraphSym
#print axioms AtlasGraphSym.complex_diagonal_data_branch
