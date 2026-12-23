module

public import PSDCompletion.OpenData.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
/-! Differential of the gauge-augmented weighted-Gram observation. -/
namespace PSDCompletion.Sewing.Gauge
open Matrix Set Filter
open scoped BigOperators Matrix Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {I R : Type*} [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R]
abbrev Edge (A : Type*) [LT A] := {p : A × A // p.1 < p.2}
abbrev Factor (I R : Type*) := I → R → ℝ
abbrev Obs (I R : Type*) [LT I] [LT R] := Edge I ⊕ Edge R → ℝ

def toM (A : Factor I R) : Matrix I R ℝ := Matrix.of A
@[simp] theorem toM_apply (A : Factor I R) (i : I) (k : R) : toM A i k = A i k := rfl

def co (i : I) (k : R) : Factor I R →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : R => ℝ) k).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => R → ℝ) i)
@[simp] theorem co_apply (i : I) (k : R) (M : Factor I R) : co i k M = M i k := rfl

def gram (w : R→ℝ) (A : Factor I R) : Matrix I I ℝ :=
  (toM A)*diagonal w*(toM A)ᵀ

def gramDeriv (w : R→ℝ) (L : Factor I R) (i j : I) : Factor I R →L[ℝ] ℝ :=
  ∑ k, w k • (L i k • co j k + L j k • co i k)

def gaugeRow (w : R→ℝ) (C : Matrix R I ℝ) (i j : R) : Factor I R →L[ℝ] ℝ :=
  ∑ a, ((C i a*w j) • co a j - (C j a*w i) • co a i)

def data (w : R→ℝ) (C : Matrix R I ℝ) (A : Factor I R) : Obs I R :=
  Sum.elim (fun ij => gram w A ij.1.1 ij.1.2) (fun ij => gaugeRow w C ij.1.1 ij.1.2 A)

def derivData (w : R→ℝ) (C : Matrix R I ℝ) (L : Factor I R) : Factor I R →L[ℝ] Obs I R :=
  ContinuousLinearMap.pi (Sum.elim (fun ij => gramDeriv w L ij.1.1 ij.1.2) (fun ij => gaugeRow w C ij.1.1 ij.1.2))

theorem gram_apply (w : R→ℝ) (A : Factor I R) (i j : I) :
    gram w A i j = ∑ k, w k*(A i k*A j k) := by
  change ∑ k, ((toM A)*diagonal w) i k * A j k = _
  simp only [Matrix.mul_diagonal,toM_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gram_strict (w : R→ℝ) (L : Factor I R) (i j : I) :
    HasStrictFDerivAt (fun A => gram w A i j) (gramDeriv w L i j) L := by
  simp_rw [gram_apply]
  apply HasStrictFDerivAt.fun_sum
  intro k _
  have hi : HasStrictFDerivAt (fun A : Factor I R => A i k) (co i k) L := (co i k).hasStrictFDerivAt
  have hj : HasStrictFDerivAt (fun A : Factor I R => A j k) (co j k) L := (co j k).hasStrictFDerivAt
  exact (hi.mul hj).const_smul (w k)

theorem data_strict (w : R→ℝ) (C : Matrix R I ℝ) (L : Factor I R) :
    HasStrictFDerivAt (data w C) (derivData w C L) L := by
  apply hasStrictFDerivAt_pi.mpr
  intro e
  cases e with
  | inl ij => exact gram_strict w L _ _
  | inr ij => exact (gaugeRow w C _ _).hasStrictFDerivAt

theorem gramDeriv_apply (w : R→ℝ) (L H : Factor I R) (i j : I) :
    gramDeriv w L i j H = ((toM H)*diagonal w*(toM L)ᵀ + (toM L)*diagonal w*(toM H)ᵀ) i j := by
  change (∑ k, w k • (L i k • co j k + L j k • co i k)) H = _
  rw [_root_.sum_apply, Matrix.add_apply, Matrix.mul_apply,Matrix.mul_apply]
  simp only [_root_.smul_apply,_root_.add_apply,co_apply,smul_eq_mul, Matrix.mul_diagonal, Matrix.transpose_apply,toM_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gaugeRow_apply (w : R→ℝ) (C : Matrix R I ℝ) (A : Factor I R) (i j : R) :
    gaugeRow w C i j A = (C*(toM A)*diagonal w) i j - (C*(toM A)*diagonal w) j i := by
  rw [Matrix.mul_diagonal,Matrix.mul_diagonal,Matrix.mul_apply,Matrix.mul_apply]
  simp only [gaugeRow,_root_.sum_apply,_root_.sub_apply,
    _root_.smul_apply,co_apply,toM_apply,smul_eq_mul,Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end
end PSDCompletion.Sewing.Gauge
