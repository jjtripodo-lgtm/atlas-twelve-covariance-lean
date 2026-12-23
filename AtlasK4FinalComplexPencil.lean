module

public import AtlasK4FixedPencil
public import AtlasK4Phase202Actual

@[expose] public section

namespace AtlasK4FixedPencil
open AtlasK4PolynomialOrbit AtlasK4LiteralSeeds

/-- The pinned ten-coordinate complex pencil has exactly the twelve
given projective rank-at-most-six points and no points at infinity.
Its polarized seven-minor span has dimension 1012. This result only
concerns this literal fixed observation, not other or generic fibres. -/
theorem actual_complex_classification :
    Module.finrank ℂ (spanRows ℂ) = 1012 ∧
    (∀ (w : Idx → ℂ × ℂ), (∀ i, (w i).1 ≠ 0 ∨ (w i).2 ≠ 0) →
      ((projectiveFixture ℂ w).rank ≤ 6 ↔
        ∃ r : Fin 12, ∀ i, (w i).1 ≠ 0 ∧ (w i).2 = (w i).1 * seedValue ℂ r i)) :=
  complex_classification_given_phase AtlasK4Phase202.actual_phase202_nonsingular

theorem actual_complex_rank_1012 :
    Module.finrank ℂ (spanRows ℂ) = 1012 :=
  actual_complex_classification.1

theorem actual_complex_projective_iff (w : Idx → ℂ × ℂ)
    (hProper : ∀ i, (w i).1 ≠ 0 ∨ (w i).2 ≠ 0) :
    (projectiveFixture ℂ w).rank ≤ 6 ↔
      ∃ r : Fin 12, ∀ i, (w i).1 ≠ 0 ∧ (w i).2 = (w i).1 * seedValue ℂ r i :=
  actual_complex_classification.2 w hProper

#print axioms actual_complex_classification
#print axioms actual_complex_rank_1012
#print axioms actual_complex_projective_iff
end AtlasK4FixedPencil
