module

public import AtlasK4FourierUnion
public import AtlasK4MultilinearAmbient
public import AtlasK4ActualRankTests
public import AtlasOrderFiveCyclotomicTransfer

@[expose] public section

namespace AtlasK4PolynomialOrbit
open AtlasK4FourierUnion MvPolynomial
open scoped BigOperators

private theorem det_cast_charZero_ne_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : (A.map (Int.castRingHom (ZMod 101))).det ≠ 0) :
    (A.map (Int.castRingHom K)).det ≠ 0 := by
  change ((Int.castRingHom (ZMod 101)).mapMatrix A).det ≠ 0 at h
  change ((Int.castRingHom K).mapMatrix A).det ≠ 0
  rw [← (Int.castRingHom (ZMod 101)).map_det] at h
  rw [← (Int.castRingHom K).map_det]
  intro hz
  have hê : A.det = 0 := by
    apply Int.cast_injective (α := K)
    change ((A.det : ℤ) : K) = 0 at hz
    simpa only [Int.cast_zero] using hz
  exact h (by rw [hê,map_zero])

private def phaseRoot {K : Type*} [Field K] (z : K) (k : Fin 4) : K :=
  z ^ (k.val+1)

private theorem phaseRoot_primitive {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 5)
    (k : Fin 4) : IsPrimitiveRoot (phaseRoot z k) 5 := by
  apply hz.pow_of_coprime
  fin_cases k <;> decide

private theorem phaseRoot_inj {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 5) :
    Function.Injective (phaseRoot z) := by
  intro i j h
  have hi : i.val+1 < 5 := by omega
  have hj : j.val+1 < 5 := by omega
  exact Fin.ext (Nat.add_right_cancel (hz.pow_inj hi hj h))

private noncomputable def blockRow (K : Type*) [Field K] :
    (s : Sector) → Block s → MvPolynomial Vars K
  | .inl false => fun i => rowPoly K (oddPhysicalRow i)
  | .inl true => fun i => rowPoly K (evenPhysicalRow i)
  | .inr _ => fun i => rowPoly K (AtlasK4Phase202.physicalRow i)

private noncomputable def blockTest (K : Type*) [Field K] (z : K) :
    (s : Sector) → MvPolynomial Vars K →ₗ[K] (Block s → K)
  | .inl false => oddTest K
  | .inl true => evenTest K
  | .inr k => phaseTestLin K (phaseRoot z k)

private theorem blockRow_mem (K : Type*) [Field K] (s : Sector) (i : Block s) :
    blockRow K s i ∈ spanRows K := by
  cases s with
  | inl b =>
    cases b with
    | false => exact Submodule.subset_span ⟨oddPhysicalRow i,rfl⟩
    | true => exact Submodule.subset_span ⟨evenPhysicalRow i,rfl⟩
  | inr k => exact Submodule.subset_span ⟨AtlasK4Phase202.physicalRow i,rfl⟩

private theorem blockTest_rotation (K : Type*) [Field K] (z : K) (hz : IsPrimitiveRoot z 5)
    (s : Sector) (w : MvPolynomial Vars K) :
    blockTest K z s (renameOp gp w) = character (phaseRoot z) s • blockTest K z s w := by
  cases s with
  | inl b =>
    cases b with
    | false =>
      change oddTest K (renameOp gp w) = (1 : K) • oddTest K w
      rw [one_smul, actual_odd_test_rotation]
    | true =>
      change evenTest K (renameOp gp w) = (1 : K) • evenTest K w
      rw [one_smul, actual_even_test_rotation]
  | inr k => exact actual_phase_test_covariance K _ (phaseRoot_primitive hz k).pow_eq_one w

private theorem blockTest_reflection (K : Type*) [Field K] (z : K) (b : Bool)
    (w : MvPolynomial Vars K) :
    blockTest K z (.inl b) (renameOp hp w) = parity (K:=K) b • blockTest K z (.inl b) w := by
  cases b with
  | false =>
    change oddTest K (renameOp hp w) = (-1 : K) • oddTest K w
    rw [neg_one_smul, actual_odd_test_reflection]
  | true =>
    change evenTest K (renameOp hp w) = (1 : K) • evenTest K w
    rw [one_smul, actual_even_test_reflection]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
/-- The literal mod-101 determinant premises, if verified against the same
physical coefficient rows, certify rank at least 1012 in characteristic zero.
One 202 by 202 polynomial minor suffices for all four primitive characters. -/
theorem actual_rank_ge_1012 {K : Type*} [Field K] [CharZero K] (z : K)
    (hz : IsPrimitiveRoot z 5)
    (ho : (actualOddTestMat (ZMod 101)).det ≠ 0)
    (he : (actualEvenTestMat (ZMod 101)).det ≠ 0)
    (hphase : (AtlasK4Phase202.actualPhaseSpecialization (ZMod 101) 36).det ≠ 0) :
    1012 ≤ Module.finrank K (spanRows K) := by
  have hOdd : (actualOddTestMat K).det ≠ 0 := by
    rw [← actualOddTestMat_map (ZMod 101)] at ho
    rw [← actualOddTestMat_map K]
    exact det_cast_charZero_ne_zero _ ho
  have hEven : (actualEvenTestMat K).det ≠ 0 := by
    rw [← actualEvenTestMat_map (ZMod 101)] at he
    rw [← actualEvenTestMat_map K]
    exact det_cast_charZero_ne_zero _ he
  have hPh (k : Fin 4) : (AtlasK4Phase202.actualPhaseSpecialization K (phaseRoot z k)).det ≠ 0 := by
    rw [← AtlasK4Phase202.actualPhaseDet_eval (ZMod 101) 36] at hphase
    rw [← AtlasK4Phase202.actualPhaseDet_eval K (phaseRoot z k)]
    exact ATLAS.OrderFive.eval₂_primitive_five_ne_zero_of_mod101_at_36
      _ _ (phaseRoot_primitive hz k) hphase
  have hD (s : Sector) : LinearIndependent K (fun i => blockTest K z s (blockRow K s i)) := by
    cases s with
    | inl b =>
      cases b with
      | false => exact Matrix.linearIndependent_rows_of_det_ne_zero hOdd
      | true => exact Matrix.linearIndependent_rows_of_det_ne_zero hEven
    | inr k =>
      have h :
          (fun i => blockTest K z (.inr k) (blockRow K (.inr k) i)) =
            (AtlasK4Phase202.actualPhaseSpecialization K (phaseRoot z k)).row := by
        funext i j
        exact phaseTestLin_literal K _ i j
      rw [h]
      exact Matrix.linearIndependent_rows_of_det_ne_zero (hPh k)
  obtain ⟨v,hv⟩ := independent_six_blocks (renameOp gp) (renameOp hp) (spanRows K)
    (fun w hw => rotation_span K ⟨w,hw,rfl⟩)
    (fun w hw => reflection_span K ⟨w,hw,rfl⟩)
    (phaseRoot z) (fun k => (phaseRoot_primitive hz k).pow_eq_one)
    (fun k => (phaseRoot_primitive hz k).ne_one (by decide))
    (phaseRoot_inj hz) (blockRow K) (blockRow_mem K) (blockTest K z)
    (blockTest_rotation K z hz) (blockTest_reflection K z) hD
  simpa only [block_count] using hv.fintype_card_le_finrank

#print axioms actual_rank_ge_1012
end AtlasK4PolynomialOrbit
