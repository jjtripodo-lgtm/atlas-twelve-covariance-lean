module

public import AtlasK4ActualExhaustion
public import AtlasK4PhysicalParity
public import AtlasK4EvenActual
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace AtlasK4FixedPencil
open AtlasK4PolynomialOrbit AtlasK4SmallSegre AtlasK4LiteralSeeds Matrix
open scoped BigOperators

theorem physical_odd_nonsingular : (actualOddTestMat F).det ≠ 0 := by
  rw [AtlasK4PhysicalParity.actual_odd_test_eq]
  intro h
  have e := congrArg Matrix.det AtlasK4OddMinorSparse.actual_odd_inverse
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at e
  exact zero_ne_one e

theorem physical_even_nonsingular : (actualEvenTestMat F).det ≠ 0 := by
  rw [AtlasK4PhysicalParity.actual_even_test_eq]
  intro h
  have e := congrArg Matrix.det AtlasK4EvenMinor.actual_even_inverse
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at e
  exact zero_ne_one e

theorem physical_rank_upper_1012 (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (spanRows K) ≤ 1012 := by
  let A := (placedRows K).dualAnnihilator
  let v (r : Fin 12) : A :=
    ⟨seedEval K r, tape_mem_annihilator K _ (affine_rank_le_six K r)⟩
  have hv : LinearIndependent K v :=
    (show LinearIndependent K (A.subtype ∘ v) from actual_seed_independent K).of_comp _
  have ha := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at ha
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (placedRows K)
  rw [placedRows_rank, multilinear_finrank_eq_1024] at h
  change 12 ≤ Module.finrank K (placedRows K).dualAnnihilator at ha
  omega

/-- A fifth root without any analytic theorem about the complex exponential. -/
theorem exists_complex_primitive_five : ∃ z : ℂ, IsPrimitiveRoot z 5 := by
  let a : ℝ := (Real.sqrt 5 - 1)/2
  have ha : a^2+a-1=0 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    dsimp [a]
    nlinarith
  have ha' : 0 ≤ 4-a^2 := by
    have hs := Real.sqrt_nonneg (5:ℝ)
    have h : -1/2 ≤ a := by dsimp [a]; linarith
    linarith
  let b : ℝ := Real.sqrt (4-a^2)
  have hab : a^2+b^2=4 := by dsimp [b]; rw [Real.sq_sqrt ha']; ring
  have hac : (a:ℂ)^2+(a:ℂ)-1=0 := by exact_mod_cast ha
  have habc : (a:ℂ)^2+(b:ℂ)^2=4 := by exact_mod_cast hab
  let z : ℂ := ((a:ℂ)+(b:ℂ)*Complex.I)/2
  have hquad : z^2-(a:ℂ)*z+1=0 := by
    dsimp [z]
    linear_combination ((b:ℂ)^2/4)*Complex.I_sq - habc/4
  have hPhi : z^4+z^3+z^2+z+1=0 := by
    linear_combination (z^2+((a:ℂ)+1)*z+1)*hquad + z^2*hac
  have hz5 : z^5=1 := by linear_combination (z-1)*hPhi
  have hzne : z ≠ 1 := by
    intro h
    rw [h] at hPhi
    norm_num at hPhi
  refine ⟨z,?_⟩
  rcases (Nat.dvd_prime (show Nat.Prime 5 by decide)).mp (orderOf_dvd_of_pow_eq_one hz5) with h|h
  · exact False.elim (hzne (orderOf_eq_one_iff.mp h))
  · rw [← h]
    exact IsPrimitiveRoot.orderOf z

/-- Exact dimension and projective list for one fixed literal complex
pencil, dependent solely on the one remaining physical phase minor receipt. -/
theorem complex_classification_given_phase
    (hf : (AtlasK4Phase202.actualPhaseSpecialization F 36).det ≠ 0) :
    Module.finrank ℂ (spanRows ℂ) = 1012 ∧
    (∀ (w : Idx → ℂ × ℂ), (∀ i, (w i).1 ≠ 0 ∨ (w i).2 ≠ 0) →
      ((projectiveFixture ℂ w).rank ≤ 6 ↔
        ∃ r : Fin 12, ∀ i, (w i).1 ≠ 0 ∧ (w i).2 = (w i).1 * seedValue ℂ r i)) := by
  obtain ⟨z,hz⟩ := exists_complex_primitive_five
  exact ⟨le_antisymm (physical_rank_upper_1012 ℂ)
      (actual_rank_ge_1012 z hz physical_odd_nonsingular physical_even_nonsingular hf),
    fun w hw => AtlasK4LiteralQuadrics.actual_projective_iff
      ℂ z hz physical_odd_nonsingular physical_even_nonsingular hf w hw⟩

#print axioms physical_odd_nonsingular
#print axioms physical_even_nonsingular
#print axioms physical_rank_upper_1012
#print axioms exists_complex_primitive_five
#print axioms complex_classification_given_phase
end AtlasK4FixedPencil
