module

public import AtlasK4LiteralQuadrics
public import AtlasK4ActualRankUnion
public import AtlasSegreExhaustionCriterion

@[expose] public section

namespace AtlasK4LiteralQuadrics
open AtlasK4LiteralSeeds AtlasK4PolynomialOrbit AtlasK4SmallSegre Matrix
open scoped BigOperators

/-- Actual rank-six-or-less projective points of the fixed corank-four
pencil are exactly the corresponding homogeneous versions of the
twelve supplied seeds, once the literal row span reaches rank 1012.
In particular no point lies at infinity. -/
theorem projective_exhaustion_of_rank (K : Type) [Field K] [CharZero K]
    (hr : 1012 ≤ Module.finrank K (spanRows K))
    (w : Idx → K×K) (hw : (projectiveFixture K w).rank ≤ 6)
    (hProper : ∀ i, (w i).1 ≠ 0 ∨ (w i).2 ≠ 0) :
    ∃ r : Fin 12, ∀ i, (w i).1 ≠ 0 ∧ (w i).2 = (w i).1 * seedValue K r i := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (actual_projective_tape_in_seed_span K hr w hw)
  have hc' (b : Idx → Bool) : tapeProd K w b = ∑ r, c r * affineBoolEval K b r := by
    have h := congrArg (fun f : Module.Dual K (multilinearAmbient K) => f (monoPoint K b)) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, seedEval_at_monoPoint] at h
    rw [h]
    exact (tapeFunctional_boolMonomial K w b).symm
  apply AtlasSegreExhaust.exhaust_of_mixed_zero (seedValue K) w hProper c _
    (mixed_zero_of_tape_combo K w c hc')
  intro u
  simpa [AtlasSegreExhaust.segre, AtlasSegreExhaust.affineTape, tapeProd, tapeCoordinate, affineBoolEval]
    using hc' (fun i => decide (i ∈ u))

/-- One fixed projective pencil, one explicit list of all its projective
rank-at-most-six completions. The premises are the three literal modular
nonsingularity checks, not abstract dimensions or a generic degree. -/
theorem actual_projective_exhaustion (K : Type) [Field K] [CharZero K] (z : K)
    (hz : IsPrimitiveRoot z 5)
    (ho : (actualOddTestMat F).det ≠ 0)
    (he : (actualEvenTestMat F).det ≠ 0)
    (hf : (AtlasK4Phase202.actualPhaseSpecialization F 36).det ≠ 0)
    (w : Idx → K×K) (hw : (projectiveFixture K w).rank ≤ 6)
    (hProper : ∀ i, (w i).1 ≠ 0 ∨ (w i).2 ≠ 0) :
    ∃ r : Fin 12, ∀ i, (w i).1 ≠ 0 ∧ (w i).2 = (w i).1 * seedValue K r i :=
  projective_exhaustion_of_rank K (actual_rank_ge_1012 z hz ho he hf) w hw hProper

theorem literal_seeds_distinct (K : Type) [Field K] [CharZero K] :
    Function.Injective (seedValue K) := by
  intro r s he
  apply (actual_seed_independent K).injective
  have ht : affineSeedTape K r = affineSeedTape K s := by
    funext i
    exact Prod.ext rfl (congrFun he i)
  exact congrArg (tapeFunctional K) ht

theorem actual_projective_iff (K : Type) [Field K] [CharZero K] (z : K)
    (hz : IsPrimitiveRoot z 5)
    (ho : (actualOddTestMat F).det ≠ 0)
    (he : (actualEvenTestMat F).det ≠ 0)
    (hf : (AtlasK4Phase202.actualPhaseSpecialization F 36).det ≠ 0)
    (w : Idx → K×K) (hProper : ∀ i, (w i).1 ≠ 0 ∨ (w i).2 ≠ 0) :
    (projectiveFixture K w).rank ≤ 6 ↔
      ∃ r : Fin 12, ∀ i, (w i).1 ≠ 0 ∧ (w i).2 = (w i).1 * seedValue K r i := by
  refine ⟨fun h => actual_projective_exhaustion K z hz ho he hf w h hProper, ?_⟩
  rintro ⟨r,hr⟩
  have hX : projectiveFixture K w =
      projectiveFixture K (affineSeedTape K r) * diagonal (fun j => (w j).1) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    by_cases h : i=j <;> simp [projectiveFixture, affineSeedTape, (hr j).2, h, mul_comm]
    ring
  rw [hX]
  exact (Matrix.rank_mul_le_left _ _).trans (affine_rank_le_six K r)

#print axioms actual_projective_iff
#print axioms literal_seeds_distinct
#print axioms projective_exhaustion_of_rank
#print axioms actual_projective_exhaustion
end AtlasK4LiteralQuadrics
