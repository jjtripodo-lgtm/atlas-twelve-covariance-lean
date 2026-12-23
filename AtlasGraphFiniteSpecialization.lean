module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

@[expose] public section

namespace AtlasGraph

open scoped BigOperators
variable {K : Type*} [Field K]

theorem exists_eval_ne_zero_all {σ : Type*} {ι : Type*} [Fintype ι] [Infinite K]
    (p : ι → MvPolynomial σ K) (hp : ∀ i, p i ≠ 0) :
    ∃ t : σ → K, ∀ i, MvPolynomial.eval t (p i) ≠ 0 := by
  classical
  let P := ∏ i : ι, p i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have ht : ∃ t : σ → K, MvPolynomial.eval t P ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hP
    exact MvPolynomial.funext (fun t => by simpa using hn t)
  obtain ⟨t, ht⟩ := ht
  refine ⟨t, ?_⟩
  have hprod : (∏ i : ι, MvPolynomial.eval t (p i)) ≠ 0 := by
    simpa only [P, map_prod] using ht
  intro i
  exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)

noncomputable def residualDeterminant {v w : Type*} [Fintype v] [Fintype w] [DecidableEq w]
    (A : Matrix v w K) (B : Matrix w w K) : MvPolynomial (w × v) K :=
  (B.map MvPolynomial.C - Matrix.mvPolynomialX w v K * A.map MvPolynomial.C).det

theorem eval_residualDeterminant {v w : Type*} [Fintype v] [Fintype w] [DecidableEq w]
    (A : Matrix v w K) (B : Matrix w w K) (F : Matrix w v K) :
    MvPolynomial.eval (fun x : w × v => F x.1 x.2) (residualDeterminant A B) =
      (B - F * A).det := by
  let ev := MvPolynomial.eval (fun x : w × v => F x.1 x.2)
  change ev (B.map MvPolynomial.C - Matrix.mvPolynomialX w v K * A.map MvPolynomial.C).det = _
  rw [ev.map_det]
  congr 1
  ext i j
  simp [ev, Matrix.mul_apply, Matrix.mvPolynomialX]

theorem exists_simultaneous_graph_transversal
    {v w ι : Type*} [Fintype v] [Fintype w] [DecidableEq w] [Fintype ι] [Infinite K]
    (A : ι → Matrix v w K) (B : ι → Matrix w w K)
    (h : ∀ i, ∃ F : Matrix w v K, (B i - F * A i).det ≠ 0) :
    ∃ F : Matrix w v K, ∀ i, (B i - F * A i).det ≠ 0 := by
  have hn : ∀ i, residualDeterminant (A i) (B i) ≠ 0 := by
    intro i hz
    obtain ⟨F, hF⟩ := h i
    apply hF
    rw [← eval_residualDeterminant (A i) (B i) F, hz, map_zero]
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_all _ hn
  let F : Matrix w v K := Matrix.of fun i j => t (i,j)
  refine ⟨F, fun i => ?_⟩
  rw [← eval_residualDeterminant]
  exact ht i

end AtlasGraph
#print axioms AtlasGraph.exists_eval_ne_zero_all
#print axioms AtlasGraph.eval_residualDeterminant
#print axioms AtlasGraph.exists_simultaneous_graph_transversal

