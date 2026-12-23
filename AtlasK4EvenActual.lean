module

public import AtlasK4EvenCoefficients
public import AtlasK4EvenProjection
public import AtlasK4EvenPackedInverse

@[expose] public section

namespace AtlasK4EvenMinor
open Matrix Finset AtlasPackedDot
open scoped Matrix

theorem actual_even_inverse : T * actualEven = 1 := by
  have he : Q = actualEven := by
    ext i j
    have h := projection_exact i j
    rw [coeff_exact (source i), orbit_exact j] at h
    exact congrArg (fun x : ℕ => (x : F)) h
  rw [← he, packed_inverse]

#print axioms coeff_exact
#print axioms actual_even_inverse
#print axioms row_shape
#print axioms orbit_representatives
end AtlasK4EvenMinor
