module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
namespace AtlasComplexBordered
open Matrix ContinuousLinearMap
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def detRows (n : Type*) [Fintype n] [DecidableEq n] :
    ContinuousMultilinearMap ℂ (fun _ : n => n → ℂ) ℂ :=
  { (Matrix.detRowAlternating : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ).toMultilinearMap with
    cont := continuous_id.matrix_det }

theorem hasStrictFDerivAt_detRows (A : Matrix ι ι ℂ) :
    HasStrictFDerivAt Matrix.det ((detRows ι).linearDeriv A) A :=
  (detRows ι).hasStrictFDerivAt A

def borderBase (A : Matrix ι ι ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.fromBlocks A 0 0 0

noncomputable def borderEntry : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ⊕ Unit => ℂ) (Sum.inr ())).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ⊕ Unit => (ι ⊕ Unit → ℂ)) (Sum.inr ()))

omit [Fintype ι] [DecidableEq ι] in
theorem borderEntry_apply (E : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) :
    borderEntry E = E (Sum.inr ()) (Sum.inr ()) := by
  rfl

theorem det_row_update_border_base (A : Matrix ι ι ℂ)
    (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) :
    Matrix.det (Function.update (borderBase A) (Sum.inr ()) (H (Sum.inr ()))) =
      A.det * H (Sum.inr ()) (Sum.inr ()) := by
  have h : (Function.update (fun i j => borderBase A i j) (Sum.inr ())
      (fun j => H (Sum.inr ()) j) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) =
      Matrix.fromBlocks A 0 (fun _ (j : ι) => H (Sum.inr ()) (Sum.inl j))
        (fun _ _ : Unit => H (Sum.inr ()) (Sum.inr ())) := by
    ext i j
    change Function.update (fun i j => borderBase A i j) (Sum.inr ())
      (fun j => H (Sum.inr ()) j) i j = _
    cases i with
    | inl i =>
      rw [Function.update_of_ne (by simp)]
      cases j <;> rfl
    | inr i =>
      cases i
      rw [Function.update_self]
      cases j <;> rfl
  change Matrix.det (Function.update (fun i j => borderBase A i j) (Sum.inr ())
    (fun j => H (Sum.inr ()) j)) = _
  rw [h]
  exact (Matrix.det_fromBlocks_zero₁₂ A _ _).trans (congrArg (A.det * ·) (Matrix.det_unique _))

theorem hasStrictFDerivAt_det_border (A : Matrix ι ι ℂ) :
    HasStrictFDerivAt Matrix.det (A.det • borderEntry) (borderBase A) := by
  have he : (A.det • borderEntry : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ →L[ℂ] ℂ) =
      (detRows (ι ⊕ Unit)).linearDeriv (borderBase A) := by
    ext H
    change (A.det • borderEntry) H = (detRows (ι ⊕ Unit)).linearDeriv
      (fun i j => borderBase A i j) (fun i j => H i j)
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    have h0 : ∀ i : ι,
        (detRows (ι ⊕ Unit)) (Function.update (fun i j => borderBase A i j) (Sum.inl i)
          (fun j => H (Sum.inl i) j)) = 0 := by
      intro i
      change Matrix.det (Function.update (fun i j => borderBase A i j) (Sum.inl i)
        (fun j => H (Sum.inl i) j)) = 0
      apply Matrix.det_eq_zero_of_row_eq_zero (Sum.inr ())
      intro j
      change Function.update (fun i j => borderBase A i j) (Sum.inl i)
        (fun j => H (Sum.inl i) j) (Sum.inr ()) j = 0
      rw [Function.update_of_ne (by simp)]
      cases j <;> rfl
    rw [Fintype.sum_sum_type]
    simp only [h0, Finset.sum_const_zero, zero_add, Fintype.sum_unique]
    change A.det * H (Sum.inr ()) (Sum.inr ()) =
      Matrix.det (Function.update (borderBase A) (Sum.inr ()) (H (Sum.inr ())))
    exact (det_row_update_border_base A H).symm
  rw [he]
  exact hasStrictFDerivAt_detRows (borderBase A)

#print axioms hasStrictFDerivAt_det_border
end AtlasComplexBordered
