module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The mixed-coordinate independence mechanism for multiplying PSD completion
sheets. The proof uses the physical row squares of the sewn kernel basis. -/
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- A diagonal perturbation restricted to the column span of U. -/
def rowSquareMap {I K : Type*} [Fintype I] (U : Matrix I K ℝ) (d : I → ℝ) :
    Matrix K K ℝ := fun p q => ∑ i, d i * U i p * U i q

/-- Full row-square independence. At triangular size this is the usual
nonsingularity criterion for the diagonal-completion Jacobian. This declaration
avoids using differential regularity as an unverified assumption in the algebraic step. -/
def RegularRows {I K : Type*} [Fintype I] (U : Matrix I K ℝ) : Prop :=
  ∀ d : I → ℝ, rowSquareMap U d = 0 → d = 0

def sewnRows {I J K L : Type*} (U : Matrix I K ℝ) (V : Matrix J L ℝ)
    (E : Matrix K K ℝ) (F : Matrix L L ℝ) : Matrix (I ⊕ (J ⊕ K × L)) (K ⊕ L) ℝ
  | .inl i, .inl k => U i k
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl j), .inr l => V j l
  | .inr (.inr (a,_)), .inl k => E a k
  | .inr (.inr (_,b)), .inr l => F b l

def mixedWeights {I J K L : Type*} (d : (I ⊕ (J ⊕ K × L)) → ℝ) : Matrix K L ℝ :=
  fun a b => d (.inr (.inr (a,b)))

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The mixed block reads exactly Eᵀ D F, where D is the entire rectangle of
new weights. Neither old family contaminates this block. -/
theorem mixed_block (U : Matrix I K ℝ) (V : Matrix J L ℝ) (E : Matrix K K ℝ)
    (F : Matrix L L ℝ) (d : (I ⊕ (J ⊕ K × L)) → ℝ) (p : K) (q : L) :
    rowSquareMap (sewnRows U V E F) d (.inl p) (.inr q) =
    (E.transpose * (mixedWeights d * F)) p q := by
  simp only [rowSquareMap, Fintype.sum_sum_type, sewnRows, mul_zero,
    zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.transpose_apply, mixedWeights, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Products of regular row-square systems stay regular after adjoining the
full k×ℓ set of cross rows, provided the two mixing matrices are invertible.
No genericity hypothesis, rank counting, or numerical determinant is used. -/
theorem regular_sewn [DecidableEq K] [DecidableEq L]
    {U : Matrix I K ℝ} {V : Matrix J L ℝ} {E : Matrix K K ℝ} {F : Matrix L L ℝ}
    (hU : RegularRows U) (hV : RegularRows V) (hE : IsUnit E) (hF : IsUnit F) :
    RegularRows (sewnRows U V E F) := by
  intro d hz
  have hrect : E.transpose * (mixedWeights d * F) = 0 := by
    ext a b
    rw [← mixed_block U V E F d a b, hz]; rfl
  have hTF : IsUnit E.transpose.det := E.isUnit_det_transpose (E.isUnit_iff_isUnit_det.mp hE)
  have hright : mixedWeights d * F = 0 := by
    have h := congrArg (fun Q : Matrix K L ℝ => E.transpose⁻¹ * Q) hrect
    simpa only [Matrix.zero_mul, Matrix.mul_zero, Matrix.nonsing_inv_mul_cancel_left _ _ hTF] using h
  have hweights : mixedWeights d = 0 := by
    have h := congrArg (fun Q : Matrix K L ℝ => Q * F⁻¹) hright
    simpa only [Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv F (F.isUnit_iff_isUnit_det.mp hF), Matrix.mul_one] using h
  have hzrect (a : K) (b : L) : d (.inr (.inr (a,b))) = 0 :=
    congrArg (fun M : Matrix K L ℝ => M a b) hweights
  have hleft : (fun i => d (.inl i)) = 0 := by
    apply hU
    ext p q
    have h := congrArg (fun M : Matrix (K ⊕ L) (K ⊕ L) ℝ => M (.inl p) (.inl q)) hz
    simpa [rowSquareMap, Fintype.sum_sum_type, Fintype.sum_prod_type, sewnRows, hzrect] using h
  have hright' : (fun j => d (.inr (.inl j))) = 0 := by
    apply hV
    ext p q
    have h := congrArg (fun M : Matrix (K ⊕ L) (K ⊕ L) ℝ => M (.inr p) (.inr q)) hz
    simpa [rowSquareMap, Fintype.sum_sum_type, Fintype.sum_prod_type, sewnRows, hzrect] using h
  funext i
  rcases i with i | (j | ⟨a,b⟩)
  · exact congrFun hleft i
  · exact congrFun hright' j
  · exact hzrect a b

end
end PSDCompletion.Sewing
