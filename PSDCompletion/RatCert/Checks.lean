module

public import PSDCompletion.RatCert.Reflection

@[expose] public section
namespace PSDCompletion.RatCert
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I K A : Type*} [Fintype I] [Fintype K]

omit [Fintype K] in
/-- A square invertible table of selected row-square entries certifies regularity;
no determinant expansion is needed. -/
theorem regular_of_observation {U : Matrix I K ℝ} (p q : I → K)
    (E : Matrix I I ℝ) [DecidableEq I]
    (hE : E * (Matrix.of (fun i j => U j (p i) * U j (q i))) = 1) :
    Sewing.RegularRows U := by
  intro d hd
  let M : Matrix I I ℝ := Matrix.of (fun i j => U j (p i) * U j (q i))
  have hz : M *ᵥ d = 0 := by
    funext i
    have h := congrArg (fun Q : Matrix K K ℝ => Q (p i) (q i)) hd
    change ∑ j, (U j (p i) * U j (q i))*d j = 0
    change ∑ j, d j*U j (p i)*U j (q i) = 0 at h
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  have z := congrArg (fun x => E *ᵥ x) hz
  simp only [mulVec_mulVec, Matrix.mulVec_zero] at z
  change (E * Matrix.of (fun i j => U j (p i)*U j (q i))) *ᵥ d = 0 at z
  simpa only [hE,Matrix.one_mulVec] using z

namespace Rep
variable [DecidableEq I] [DecidableEq K]
/-- Rational real Gram assembly and true kernel-frame certificates. -/
theorem frame_of_close (g : Rep I I) (u : Rep I K) (c : Rep K I) (r : Rep I I)
    (hcu : close (mm c u) ident) (hgu : close (mm g u) zero)
    (hproj : close (plus (mm u c) (mm r g)) ident) :
    Sewing.KernelFrame (real g) (real u) := by
  apply Sewing.kernelFrame_of_certificates (real c) (real r)
  · simpa only [real_mm,real_ident] using eq_real_of_close hcu
  · simpa only [real_mm,real_zero] using eq_real_of_close hgu
  · simpa only [real_mm,real_plus,real_ident] using eq_real_of_close hproj

omit [DecidableEq K] [Fintype K] in
theorem regular_of_close (u : Rep I K) (p q : I → K) (E : Rep I I)
    (hE : close (mm E (row u p q)) ident) :
    Sewing.RegularRows (real u) := by
  apply regular_of_observation p q (real E)
  have h := eq_real_of_close hE
  rw [real_mm,real_ident] at h
  convert h using 2
  ext i j
  exact (real_row u p q i j).symm

omit [Fintype K] [DecidableEq I] [DecidableEq K] [Fintype I] in
theorem psd_of_gram_close [Fintype A] (g : Rep I I) (b : Rep A I) (w : Rep A A)
    (hw : (real w).PosSemidef)
    (he : close g (mm (mm b.trans w) b)) : (real g).PosSemidef := by
  classical
  have H := eq_real_of_close he
  simp only [real_mm,real_trans] at H
  rw [H]
  exact hw.conjTranspose_mul_mul_same _

end Rep
end
end PSDCompletion.RatCert

namespace PSDCompletion.RatCert
noncomputable section
/-- Flattened exact arrays are indexed in row-major order. The soundness proofs
depend only on the realized matrix values, not on trusting the code generator. -/
def table {m n : ℕ} (z : Array ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => z[i.val*n+j.val]?.getD 0

/-- Ten entries exhaust the unordered pairs of four kernel coordinates, including
the diagonal. The verifier only needs the displayed left inverse, not exhaustiveness. -/
def pi4 : Fin 10 → Fin 4 := ![0,0,0,0,1,1,1,2,2,3]
def qi4 : Fin 10 → Fin 4 := ![0,1,2,3,1,2,3,2,3,3]

end
end PSDCompletion.RatCert
