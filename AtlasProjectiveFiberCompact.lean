module

public import AtlasDiagonalHomogeneousBoundary
public import AtlasPSDFiberCompact
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace AtlasGraphSym
open Matrix Set
open scoped Matrix Topology
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isClosed_complex_rank_le (r : ℕ) :
    IsClosed {X : Matrix ι ι ℂ | X.rank ≤ r} := by
  let T : Matrix ι ι ℂ →ₗ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    { toFun := fun A => LinearMap.toContinuousLinearMap A.mulVecLin
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.add_mulVec A B v
      map_smul' := by
        intro a A
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.smul_mulVec a A v }
  have hT : Continuous T := (LinearMap.toContinuousLinearMap T).continuous
  have he : {X : Matrix ι ι ℂ | X.rank ≤ r} =
      (T ⁻¹' {F : (ι → ℂ) →L[ℂ] (ι → ℂ) |
        ((r + 1 : ℕ) : Cardinal) ≤ (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).rank })ᶜ := by
    ext X
    change X.rank ≤ r ↔ ¬ ((r+1 : ℕ) : Cardinal) ≤ X.mulVecLin.rank
    rw [LinearMap.rank, ← Submodule.finrank_eq_rank]
    have hi : X.rank ≤ r ↔ ¬ r+1 ≤ X.rank := by omega
    exact_mod_cast hi
  rw [he]
  exact ((isOpen_setOfPred_nat_le_rank (r+1)).preimage hT).isClosed_compl

abbrev ProjectiveTape (ι : Type) := ι → (ℂ × ℂ)

def pencilMatrix (M : Matrix ι ι ℂ) (w : ProjectiveTape ι) : Matrix ι ι ℂ :=
  M * diagonal (fun i => (w i).1) + diagonal (fun i => (w i).2)

noncomputable def tapeSphere : Set (ProjectiveTape ι) :=
  univ.pi (fun _ => Metric.sphere (0 : ℂ × ℂ) 1)

noncomputable def projectiveRankFiber (M : Matrix ι ι ℂ) (r : ℕ) : Set (ProjectiveTape ι) :=
  tapeSphere ∩ {w | (pencilMatrix M w).rank ≤ r}

def affineDiagonalFiber (M : Matrix ι ι ℂ) (r : ℕ) : Set (ι → ℂ) :=
  {d | (M + diagonal d).rank ≤ r}

noncomputable def tapeRatio (w : ProjectiveTape ι) (i : ι) : ℂ := (w i).2 / (w i).1

theorem continuous_pencilMatrix (M : Matrix ι ι ℂ) : Continuous (pencilMatrix M) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun w : ProjectiveTape ι => ((M * diagonal (fun i => (w i).1)) i j) +
    diagonal (fun i => (w i).2) i j)
  simp only [Matrix.mul_diagonal, diagonal_apply]
  by_cases hij : i = j <;> simp only [hij,ite_true,ite_false] <;> fun_prop

theorem isCompact_projectiveRankFiber (M : Matrix ι ι ℂ) (r : ℕ) :
    IsCompact (projectiveRankFiber M r) := by
  apply (isCompact_univ_pi fun _ => isCompact_sphere (0 : ℂ × ℂ) 1).inter_right
  exact (isClosed_complex_rank_le r).preimage (continuous_pencilMatrix M)

private theorem diagonal_det_isUnit (s : ι → ℂ) (hs : ∀ i, s i ≠ 0) :
    IsUnit (diagonal s).det := by
  rw [Matrix.det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hs i

theorem pencil_rank_ratio (M : Matrix ι ι ℂ) (w : ProjectiveTape ι)
    (hw : ∀ i, (w i).1 ≠ 0) :
    (pencilMatrix M w).rank = (M + diagonal (tapeRatio w)).rank := by
  have he : pencilMatrix M w =
      (M + diagonal (tapeRatio w)) * diagonal (fun i => (w i).1) := by
    rw [pencilMatrix, add_mul, Matrix.diagonal_mul_diagonal]
    have h : (fun i => (w i).2) = (fun i => tapeRatio w i * (w i).1) := by
      funext i
      exact (div_mul_cancel₀ _ (hw i)).symm
    exact congrArg (fun v : ι → ℂ => M * diagonal (fun i => (w i).1) + diagonal v) h
  rw [he]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ (diagonal_det_isUnit _ hw)

theorem affineDiagonalFiber_compact_of_no_boundary (M : Matrix ι ι ℂ) (r : ℕ)
    (hfree : ∀ w ∈ projectiveRankFiber M r, ∀ i, (w i).1 ≠ 0) :
    IsCompact (affineDiagonalFiber M r) := by
  suffices h : affineDiagonalFiber M r = tapeRatio '' projectiveRankFiber M r by
    rw [h]
    apply (isCompact_projectiveRankFiber M r).image_of_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact ((continuous_snd.comp (continuous_apply i)).continuousOn).div
      ((continuous_fst.comp (continuous_apply i)).continuousOn) (fun w hw => hfree w hw i)
  ext d
  constructor
  · intro hd
    let c (i : ι) : ℂ := (‖((1 : ℂ), d i)‖ : ℂ)⁻¹
    let w : ProjectiveTape ι := fun i => c i • ((1 : ℂ), d i)
    have hc0 (i : ι) : ‖((1 : ℂ), d i)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      intro hz
      exact one_ne_zero (congrArg Prod.fst hz)
    have hc (i : ι) : c i ≠ 0 := inv_ne_zero (by exact_mod_cast hc0 i)
    have hw (i : ι) : (w i).1 ≠ 0 := by
      change c i * 1 ≠ 0
      simpa using hc i
    have hrat : tapeRatio w = d := by
      funext i
      change (c i * d i) / (c i * 1) = d i
      field_simp [hc i]
    have hS : w ∈ tapeSphere := by
      apply mem_pi.mpr
      intro i _
      rw [Metric.mem_sphere, dist_zero_right]
      change ‖c i • ((1 : ℂ), d i)‖ = 1
      rw [norm_smul]
      change ‖((‖((1 : ℂ), d i)‖ : ℂ)⁻¹)‖ * ‖((1 : ℂ), d i)‖ = 1
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (hc0 i)]
    refine ⟨w,⟨hS,?_⟩,hrat⟩
    have hd' : (M + diagonal d).rank ≤ r := hd
    rwa [show w ∈ {w | (pencilMatrix M w).rank ≤ r} ↔
        (pencilMatrix M w).rank ≤ r from Iff.rfl, pencil_rank_ratio M w hw, hrat]
  · rintro ⟨w,hw,rfl⟩
    have h := hw.2
    change (pencilMatrix M w).rank ≤ r at h
    rw [pencil_rank_ratio M w (hfree w hw)] at h
    exact h

/-- Reordering the raw homogeneous tape and its off-diagonal data preserves
the incidence pencil, including at zero leading coordinates. -/
theorem pencilMatrix_submatrix {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : Matrix ι ι ℂ) (w : ProjectiveTape ι) (E : σ ≃ ι) :
    pencilMatrix (M.submatrix E E) (w ∘ E) = (pencilMatrix M w).submatrix E E := by
  have hdiag (f : ι → ℂ) : (diagonal f).submatrix E E = diagonal (f ∘ E) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply, E.injective.eq_iff]
  unfold pencilMatrix
  change M.submatrix E E * diagonal ((fun i => (w i).1) ∘ E) +
    diagonal ((fun i => (w i).2) ∘ E) = _
  rw [← hdiag (fun i => (w i).1), ← hdiag (fun i => (w i).2),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_add]
  rfl

theorem critical_boundary_no_infinite_tape_polynomial (n k : ℕ)
    (hc : Fintype.card ι = n) (hn : n = (k+1).choose 2) (hk : k ≤ n) :
    ∃ p : MvPolynomial (OffDiag ι) ℂ, p ≠ 0 ∧
      ∀ (M : Matrix ι ι ℂ) (hs : M.IsSymm),
        MvPolynomial.eval (offDiagData M hs) p ≠ 0 →
        ∀ w ∈ projectiveRankFiber M (n-k), ∀ i, (w i).1 ≠ 0 := by
  classical
  obtain ⟨p,hp,hex⟩ := all_projective_boundary_observation_hypersurface
    (K := ℂ) (ι := ι) n k hn
  refine ⟨p,hp,?_⟩
  intro M hs hgood w hw j hj
  let s := fun i => (w i).1
  let t := fun i => (w i).2
  have hpair (i : ι) (hi : s i = 0) : t i ≠ 0 := by
    intro ht
    have hzero : w i = 0 := Prod.ext hi ht
    have hnz := (mem_pi.mp hw.1) i (mem_univ i)
    rw [hzero,Metric.mem_sphere,dist_self] at hnz
    exact zero_ne_one hnz
  obtain ⟨a,E,hsa,hz,ht⟩ := exists_homogeneous_boundary_order n hc s t hpair ⟨j,hj⟩
  let N := M.submatrix E E
  let A := N.toBlocks₁₁
  let B := N.toBlocks₁₂
  let C := N.toBlocks₂₁
  let D := N.toBlocks₂₂
  let d (i : Fin a.val) := t (E (.inl i)) / s (E (.inl i))
  obtain ⟨c,hcU,hcs,hct⟩ := boundary_homogeneous_normalization (s ∘ E) (t ∘ E) hsa hz ht
  have hN : fromBlocks A B C D = N := fromBlocks_toBlocks N
  have he : pencilMatrix N (w ∘ E) = boundaryResidual A C d * diagonal c := by
    change N * diagonal (s ∘ E) + diagonal (t ∘ E) = _
    rw [hcs,hct, ← Matrix.mul_assoc, ← Matrix.add_mul,← hN,boundary_data_shear]
    rfl
  have hU : IsUnit (diagonal c).det := (Matrix.isUnit_iff_isUnit_det _).mp hcU
  have hR : (boundaryResidual A C d).rank ≤ n-k := by
    have h := hw.2
    change (pencilMatrix M w).rank ≤ n-k at h
    rwa [← Matrix.rank_submatrix (pencilMatrix M w) E E, ← pencilMatrix_submatrix M w E,
      he, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU] at h
  have hh := LinearMap.finrank_range_add_finrank_ker (boundaryResidual A C d).mulVecLin
  rw [← Matrix.rank,Module.finrank_pi_fintype] at hh
  simp at hh
  have hdim : k ≤ Module.finrank ℂ (LinearMap.ker (boundaryResidual A C d).mulVecLin) := by
    have ha : a.val ≤ n := a.isLt.le
    omega
  exact hgood (hex a E M hs d hdim)

end AtlasGraphSym
#print axioms AtlasGraphSym.isClosed_complex_rank_le
#print axioms AtlasGraphSym.isCompact_projectiveRankFiber
#print axioms AtlasGraphSym.pencil_rank_ratio
#print axioms AtlasGraphSym.affineDiagonalFiber_compact_of_no_boundary
#print axioms AtlasGraphSym.critical_boundary_no_infinite_tape_polynomial
