module

public import AtlasProjectiveSeedCalibration
public import AtlasComplexGenericPositiveCount

@[expose] public section

namespace AtlasGraphSym
open Matrix Set Filter
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An exact full-rank diagonal-completion seed with nonsingular pivot
normal at each solution evaluates the generic constant, provided its projective
fiber has no point at infinity. No particular generic polynomial need be tested
at the seed. -/
theorem generic_count_calibrated_by_regular_seed
    (r k : ℕ) (er : UpperPair k ≃ Fin r)
    (p : MvPolynomial (OffDiag ι) ℂ) (hp : p ≠ 0) (N : ℕ)
    (hgen : ∀ y, MvPolynomial.eval y p ≠ 0 →
      (affineDiagonalFiber (offDiagLoad y) r).ncard = N)
    (y : OffDiag ι → ℂ) (hfree : ∀ w ∈ projectiveRankFiber (offDiagLoad y) r,
      ∀ i, (w i).1 ≠ 0)
    (hreg : ∀ d ∈ affineDiagonalFiber (offDiagLoad y) r,
      (offDiagLoad y + diagonal d).rank = r ∧
      ∃ E : Fin r ⊕ Fin k ≃ ι,
        let A := (offDiagLoad y + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
        let B := (offDiagLoad y + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
        A.det ≠ 0 ∧ (normalCoordinateMatrix k (numeratorFrame r k er A B)).det ≠ 0) :
    (affineDiagonalFiber (offDiagLoad y) r).ncard = N := by
  apply affine_diagonal_count_of_calibration offDiagLoad (offDiagLoadCLM (ι := ι)).continuous
    r p hp N hgen y hfree
  intro d hd
  obtain ⟨hr,E,hA,hJ⟩ := hreg d hd
  obtain ⟨ψ,hψ,hc,hsol,huniq⟩ := complex_diagonal_data_branch (offDiagLoadCLM (ι := ι))
    offDiagLoad_symm r k er y d E hr hA hJ
  refine ⟨ψ,hψ,hc,hsol.mono (fun _ h => h.le),?_⟩
  let C (z : (OffDiag ι → ℂ) × (ι → ℂ)) := offDiagLoad z.1 + diagonal z.2
  have hC : Continuous C := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hM (i j : ι) : Continuous
        (fun z : (OffDiag ι → ℂ) × (ι → ℂ) => offDiagLoad z.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        ((offDiagLoadCLM (ι := ι)).continuous.comp continuous_fst))
    have hD (i j : ι) : Continuous (fun z : (OffDiag ι → ℂ) × (ι → ℂ) => diagonal z.2 i j) := by
      by_cases hij : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        exact (continuous_apply i).comp continuous_snd
      · simp only [Matrix.diagonal_apply_ne _ hij]
        exact continuous_const
    exact (continuous_add : Continuous (fun t : ℂ × ℂ => t.1 + t.2)).comp
      ((hM i j).prodMk (hD i j))
  let A (z : (OffDiag ι → ℂ) × (ι → ℂ)) := (C z).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
  have hcA : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply_apply (E (.inl i)) (E (.inl j))).comp hC
  have hpiv : ∀ᶠ z in 𝓝 (y,d), (A z).det ≠ 0 :=
    hcA.matrix_det.continuousAt.tendsto.eventually (isClosed_singleton.isOpen_compl.mem_nhds hA)
  filter_upwards [huniq,hpiv] with z hz hpz hzr
  have hrle : (C z).rank ≤ r := hzr
  have hrge := Matrix.rank_submatrix_le (C z) (E ∘ Sum.inl) (E ∘ Sum.inl)
  change (A z).rank ≤ (C z).rank at hrge
  rw [Matrix.rank_of_det_ne_zero hpz,Fintype.card_fin] at hrge
  exact hz (le_antisymm hrle hrge)

end AtlasGraphSym
#print axioms AtlasGraphSym.generic_count_calibrated_by_regular_seed
