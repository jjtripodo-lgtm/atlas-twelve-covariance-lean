module

public import AtlasK4EvenProjectionData

@[expose] public section

namespace AtlasK4EvenMinor
open Matrix Finset AtlasPackedDot
open scoped Matrix

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_0 : let i : Fin sourceCount := 0; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_1 : let i : Fin sourceCount := 1; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_2 : let i : Fin sourceCount := 2; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_3 : let i : Fin sourceCount := 3; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_4 : let i : Fin sourceCount := 4; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_5 : let i : Fin sourceCount := 5; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_6 : let i : Fin sourceCount := 6; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_7 : let i : Fin sourceCount := 7; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_8 : let i : Fin sourceCount := 8; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_9 : let i : Fin sourceCount := 9; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_10 : let i : Fin sourceCount := 10; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by exact AtlasK4OddMinorSparse.coeff_certificate 10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_11 : let i : Fin sourceCount := 11; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_12 : let i : Fin sourceCount := 12; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_13 : let i : Fin sourceCount := 13; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_14 : let i : Fin sourceCount := 14; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_15 : let i : Fin sourceCount := 15; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_16 : let i : Fin sourceCount := 16; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem coeff_17 : let i : Fin sourceCount := 17; literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by decide +kernel

theorem coeff_exact : ∀ i : Fin sourceCount, literalCoeffs[i.val]! = AtlasK4OddMinorSparse.coeffs (rawSource i).1 (rawSource i).2 := by
  intro i
  fin_cases i
  · exact coeff_0
  · exact coeff_1
  · exact coeff_2
  · exact coeff_3
  · exact coeff_4
  · exact coeff_5
  · exact coeff_6
  · exact coeff_7
  · exact coeff_8
  · exact coeff_9
  · exact coeff_10
  · exact coeff_11
  · exact coeff_12
  · exact coeff_13
  · exact coeff_14
  · exact coeff_15
  · exact coeff_16
  · exact coeff_17


end AtlasK4EvenMinor
