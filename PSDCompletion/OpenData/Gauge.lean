module

public import PSDCompletion.Admissible

@[expose] public section
/-! Gauge-fixed first-order Gram data separate every factor perturbation. -/
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I R K : Type*} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

theorem rowSquare_eq (U : Matrix I K ℝ) (d : I → ℝ) :
    rowSquareMap U d = Uᵀ * (diagonal d * U) := by
  ext i j
  change (∑ t, d t*U t i*U t j) = ∑ t, U t i*(diagonal d*U) t j
  simp only [Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The physical differential and gauge imply that all perturbations vanish.
Here S is a fixed invertible symmetric weight (e.g. positive diagonal rational
LDL pivots), C is a left inverse, and U is an independent row-square system in
the left kernel of L. No generic-rank assumption enters this calculation. -/
theorem gram_gauge_injective {L H : Matrix I R ℝ} {U : Matrix I K ℝ} {C : Matrix R I ℝ}
    {S : Matrix R R ℝ} (hu : Uᵀ*L=0) (hr : RegularRows U) (hc : C*L=1)
    (hs : Sᵀ=S) (hsu : IsUnit S)
    {d : I → ℝ} (hd : H*S*Lᵀ + L*S*Hᵀ = diagonal d)
    (hg : C*H*S = (C*H*S)ᵀ) : H=0 := by
  have hlu : Lᵀ*U=0 := by
    have ht := congrArg Matrix.transpose hu
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using ht
  have hsquare : rowSquareMap U d = 0 := by
    rw [rowSquare_eq, ← hd]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hlu,Matrix.mul_zero,zero_add]
    rw [← Matrix.mul_assoc, hu,Matrix.zero_mul]
  have hd0 := hr _ hsquare
  rw [hd0] at hd
  change H*S*Lᵀ + L*S*Hᵀ = diagonal (fun _ => 0) at hd
  rw [Matrix.diagonal_zero] at hd
  have hlct : Lᵀ*Cᵀ = 1 := by
    have ht := congrArg Matrix.transpose hc
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using ht
  have hfirst : C*(H*S*Lᵀ)*Cᵀ = C*H*S := by
    calc
      _ = (C*H*S)*(Lᵀ*Cᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hlct,Matrix.mul_one]
  have hsecond : C*(L*S*Hᵀ)*Cᵀ = (C*H*S)ᵀ := by
    calc
      _ = ((C*L)*S)*(Hᵀ*Cᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc,Matrix.one_mul,Matrix.transpose_mul,Matrix.transpose_mul,hs]
  have htwo : C*H*S + (C*H*S)ᵀ = 0 := by
    have h := congrArg (fun M : Matrix I I ℝ => C*M*Cᵀ) hd
    simpa only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_add,Matrix.add_mul,hfirst,hsecond] using h
  have hg0 : C*H*S=0 := by
    ext i j
    have h := congrArg (fun X : Matrix R R ℝ => X i j) htwo
    rw [← hg] at h
    change (C*H*S) i j + (C*H*S) i j = 0 at h
    exact (by linarith : (C*H*S) i j = 0)
  have hh : H*S=0 := by
    have hsecond' : (L*S*Hᵀ)*Cᵀ = L*(C*H*S)ᵀ := by
      simp only [Matrix.transpose_mul,hs,Matrix.mul_assoc]
    have hfirst' : (H*S*Lᵀ)*Cᵀ = H*S := by rw [Matrix.mul_assoc _ Lᵀ Cᵀ,hlct,Matrix.mul_one]
    have h := congrArg (fun M : Matrix I I ℝ => M*Cᵀ) hd
    simpa only [Matrix.add_mul,Matrix.zero_mul,hfirst',hsecond',hg0,Matrix.transpose_zero,Matrix.mul_zero,add_zero] using h
  have h := congrArg (fun M : Matrix I R ℝ => M*S⁻¹) hh
  simpa only [Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hsu), Matrix.mul_one] using h

end
end PSDCompletion.Sewing
