module

public import AtlasK4SeedRegularLift
public import AtlasK4FinalComplexPencil

@[expose] public section

namespace AtlasK4SeedCalibration
open AtlasK4SeedRegular AtlasK4PolynomialOrbit AtlasK4LiteralSeeds
open AtlasGraphSym Matrix Set Filter
open scoped Matrix Topology

def observed : Matrix Idx Idx ℂ := fun i j => (fixture i j : ℂ)

theorem fixture_symm : ∀ i j, fixture i j = fixture j i := by decide
theorem fixture_diag : ∀ i, fixture i i = 0 := by decide +kernel

theorem observed_symm : observed.IsSymm := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun x : ℤ => (x : ℂ)) (fixture_symm j i)

noncomputable def datum : OffDiag Idx → ℂ := offDiagData observed observed_symm

theorem observed_load : offDiagLoad datum = observed := by
  have h := offDiagLoad_restore observed observed_symm
  have hz : (fun i => observed i i) = 0 := by
    funext i
    simp [observed,fixture_diag]
  rw [hz] at h
  change offDiagLoad datum + diagonal (fun _ : Idx => (0 : ℂ)) = observed at h
  simpa only [Matrix.diagonal_zero,add_zero] using h

theorem pencil_eq (w : Idx → ℂ × ℂ) :
    pencilMatrix observed w = projectiveFixture ℂ w := by
  apply Matrix.ext
  intro i j
  rw [pencilMatrix,Matrix.add_apply,Matrix.mul_diagonal]
  by_cases e : i=j <;> simp [observed,projectiveFixture,e]

theorem affine_eq (d : Idx → ℂ) :
    observed + diagonal d = projectiveFixture ℂ (fun i => (1,d i)) := by
  rw [← pencil_eq]
  simp [pencilMatrix, diagonal_one]

theorem proper_of_sphere {w : ProjectiveTape Idx} (hw : w ∈ tapeSphere) :
    ∀ i, (w i).1 ≠ 0 ∨ (w i).2 ≠ 0 := by
  intro i
  by_contra! hz
  have hw0 : w i = 0 := Prod.ext hz.1 hz.2
  have hi := (Set.mem_pi.mp hw) i (Set.mem_univ i)
  simp [hw0] at hi

theorem no_boundary : ∀ w ∈ projectiveRankFiber (offDiagLoad datum) 6, ∀ i, (w i).1 ≠ 0 := by
  intro w hw i
  rw [observed_load] at hw
  have hr : (pencilMatrix observed w).rank ≤ 6 := hw.2
  rw [pencil_eq] at hr
  obtain ⟨r,h⟩ := (AtlasK4FixedPencil.actual_complex_projective_iff w (proper_of_sphere hw.1)).mp hr
  exact (h i).1

theorem affine_fiber_eq :
    affineDiagonalFiber (offDiagLoad datum) 6 = Set.range (seedValue ℂ) := by
  ext d
  rw [observed_load]
  change (observed + diagonal d).rank ≤ 6 ↔ _
  rw [affine_eq]
  have h := AtlasK4FixedPencil.actual_complex_projective_iff (fun i => (1,d i))
    (fun _ => Or.inl one_ne_zero)
  rw [h]
  simp [Set.mem_range,funext_iff]
  exact exists_congr fun s => forall_congr' fun i => eq_comm

theorem count12 : (affineDiagonalFiber (offDiagLoad datum) 6).ncard = 12 := by
  rw [affine_fiber_eq,Set.ncard_range_of_injective (AtlasK4LiteralQuadrics.literal_seeds_distinct ℂ)]
  simp

theorem physical_regular (d : Idx → ℂ) (hd : d ∈ affineDiagonalFiber (offDiagLoad datum) 6) :
    (offDiagLoad datum + diagonal d).rank = 6 ∧
    ∃ E : Fin 6 ⊕ Fin 4 ≃ Idx,
      let A := (offDiagLoad datum + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
      let B := (offDiagLoad datum + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
      A.det ≠ 0 ∧ (normalCoordinateMatrix 4 (numeratorFrame 6 4 pairE A B)).det ≠ 0 := by
  rw [affine_fiber_eq] at hd
  obtain ⟨s,rfl⟩ := hd
  rw [observed_load,affine_eq]
  change (affineSeed ℂ s).rank = 6 ∧ _
  refine ⟨le_antisymm (affine_rank_le_six ℂ s) ?_,pivot s,physical_pivot_det s,physical_normal_det s⟩
  have h := Matrix.rank_submatrix_le (affineSeed ℂ s) (pivot s ∘ Sum.inl) (pivot s ∘ Sum.inl)
  change (Ap ℂ s).rank ≤ _ at h
  rwa [Matrix.rank_of_det_ne_zero (physical_pivot_det s),Fintype.card_fin] at h

/-- Exact generic complex count, calibrated at the regular literal fixture. -/
theorem generic_complex_count_twelve :
    ∃ p : MvPolynomial (OffDiag Idx) ℂ, p ≠ 0 ∧
      ∀ y : OffDiag Idx → ℂ, MvPolynomial.eval y p ≠ 0 →
        (affineDiagonalFiber (offDiagLoad y) 6).ncard = 12 := by
  obtain ⟨p,N,hp,hcount⟩ := generic_critical_complex_count_constant (ι := Idx) 10 4
    (by decide) (by decide) (by decide)
  have hk := generic_count_calibrated_by_regular_seed 6 4 pairE p hp N hcount
    datum no_boundary physical_regular
  refine ⟨p,hp,?_⟩
  rw [count12] at hk
  simpa [← hk] using hcount

#print axioms physical_regular
#print axioms generic_complex_count_twelve

/-- On a nonempty Zariski-open set, all twelve completions have exact rank six. -/
theorem generic_complex_twelve_rank_six :
    ∃ p : MvPolynomial (OffDiag Idx) ℂ, p ≠ 0 ∧
      (∃ y : OffDiag Idx → ℂ, MvPolynomial.eval y p ≠ 0) ∧
      ∀ y : OffDiag Idx → ℂ, MvPolynomial.eval y p ≠ 0 →
        (affineDiagonalFiber (offDiagLoad y) 6).ncard = 12 ∧
          ∀ d ∈ affineDiagonalFiber (offDiagLoad y) 6, (offDiagLoad y + diagonal d).rank = 6 := by
  obtain ⟨p,hp,hcount⟩ := generic_complex_count_twelve
  obtain ⟨er,q,hq,_,hrank⟩ := generic_critical_complex_diagonal_fiber (ι:=Idx)
    10 4 (by decide) (by decide) (by decide)
  have hnon : p*q ≠ 0 := mul_ne_zero hp hq
  refine ⟨p*q,hnon,?_,?_⟩
  · by_contra! h
    apply hnon
    apply MvPolynomial.funext
    intro y
    simpa using h y
  · intro y hy
    rw [map_mul] at hy
    refine ⟨hcount y (left_ne_zero_of_mul hy),?_⟩
    have hq' : MvPolynomial.eval (offDiagData (offDiagLoad y) (offDiagLoad_symm y)) q ≠ 0 := by
      rw [offDiagLoad_data]
      exact right_ne_zero_of_mul hy
    intro d hd
    exact ((hrank (offDiagLoad y) (offDiagLoad_symm y) hq').2.2 d hd).1

#print axioms generic_complex_twelve_rank_six

end AtlasK4SeedCalibration
