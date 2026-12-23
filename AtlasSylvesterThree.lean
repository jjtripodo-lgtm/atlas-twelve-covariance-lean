module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AtlasFlagship
open Matrix
open scoped Matrix

/-- The real, three-dimensional Sylvester implication used by the frozen data
certificates, proved by completing the three squares. -/
theorem symmetricThree_posDef (a b c d e f : ℝ)
    (ha : 0 < a) (hd : 0 < a*d-b*b)
    (ht : 0 < a*(d*f-e*e)-b*(b*f-e*c)+c*(b*e-c*d)) :
    (!![a,b,c; b,d,e; c,e,f] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  · intro x hx
    let Δ := a*d-b*b
    let T := a*(d*f-e*e)-b*(b*f-e*c)+c*(b*e-c*d)
    have hΔ : 0 < Δ := hd
    have hT : 0 < T := ht
    have heq :
        (star x ⬝ᵥ ((!![a,b,c; b,d,e; c,e,f] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)) =
        a * (x 0 + b/a*x 1 + c/a*x 2)^2 +
        Δ/a * (x 1 + (a*e-b*c)/Δ*x 2)^2 + T/Δ * (x 2)^2 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec, Pi.star_apply, star_trivial]
      change
        x 0 * (a * x 0 + b * x 1 + c * x 2) +
        x 1 * (b * x 0 + d * x 1 + e * x 2) +
        x 2 * (c * x 0 + e * x 1 + f * x 2) = _
      dsimp [Δ,T]
      have hd2 : a*d-b^2 ≠ 0 := by simpa [pow_two] using hd.ne'
      field_simp [ha.ne', hd.ne', hd2]
      ring
    rw [heq]
    have h₀ : 0 ≤ a * (x 0 + b/a*x 1 + c/a*x 2)^2 :=
      mul_nonneg ha.le (sq_nonneg _)
    have h₁ : 0 ≤ Δ/a * (x 1 + (a*e-b*c)/Δ*x 2)^2 :=
      mul_nonneg (div_nonneg hΔ.le ha.le) (sq_nonneg _)
    by_cases h2 : x 2 = 0
    · simp only [h2, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      by_cases h1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          funext i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        simpa [h1] using (mul_pos ha (sq_pos_of_ne_zero hx0))
      · have hp := mul_pos (div_pos hΔ ha) (sq_pos_of_ne_zero h1)
        rw [h2, mul_zero, add_zero] at h₀
        linarith
    · exact add_pos_of_nonneg_of_pos (add_nonneg h₀ h₁)
        (mul_pos (div_pos hT hΔ) (sq_pos_of_ne_zero h2))

#print axioms symmetricThree_posDef
end AtlasFlagship
