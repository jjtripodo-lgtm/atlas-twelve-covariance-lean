module

public import SignSound
public import Mathlib.Data.Matrix.Basic

@[expose] public section

noncomputable def evalGram (D : Rat) (X : List (List Quad)) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => ((X[i.val]!)[j.val]!).evalReal D

def observedRat (Obs : List (List Rat)) : Matrix (Fin 6) (Fin 6) Rat :=
  fun i j => (Obs[i.val]!)[j.val]!

noncomputable def evalResidual (D : Rat) (X : List (List Quad)) (i : Fin 6) : ℝ :=
  1 - evalGram D X i i

def BoundaryFacts (D : Rat) (Obs : List (List Rat)) (X : List (List Quad)) : Prop :=
  (∀ i : Fin 6, observedRat Obs i i = 1) ∧
  (∀ i j : Fin 6, evalGram D X i j = evalGram D X j i) ∧
  (∀ i j : Fin 6, i ≠ j → evalGram D X i j = (observedRat Obs i j : ℝ)) ∧
  (∀ i : Fin 6, 0 < evalResidual D X i)

theorem certificate_boundary (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat)
    (hc : cert D Obs X U V I J = true) :
    BoundaryFacts D Obs X := by
  have hc0 := hc
  unfold cert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hRows : ((List.range 6).all fun i =>
      decide ((Obs[i]!)[i]! = 1) && positive D (minus (rq 1) ((X[i]!)[i]!)) &&
      (List.range 6).all (fun j => decide ((X[i]!)[j]! = (X[j]!)[i]!) &&
       (i == j || decide ((X[i]!)[j]! = rq (Obs[i]!)[j]!)))) = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using (show _ from hc.1.1.1.1.2)
  have hrow (i : Fin 6) :=
    List.all_eq_true.mp hRows i.val (List.mem_range.mpr i.isLt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have h := hrow i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  · intro i j
    have hi := hrow i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have hij := List.all_eq_true.mp hi.2 j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
    unfold evalGram
    rw [hij.1]
  · intro i j hne
    have hi := hrow i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have hij := List.all_eq_true.mp hi.2 j.val (List.mem_range.mpr j.isLt)
    have hv : i.val ≠ j.val := fun e => hne (Fin.ext e)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hij
    unfold evalGram observedRat
    rw [hij.2.resolve_left hv]
    simp [Quad.evalReal, rq]
  · intro i
    exact certificate_residuals_real D Obs X U V I J hc0 i.val i.isLt

theorem data_boundary00 : BoundaryFacts D0 Obs0 X00 :=
  certificate_boundary _ _ _ _ _ _ _ branch00
theorem data_boundary01 : BoundaryFacts D0 Obs0 X01 :=
  certificate_boundary _ _ _ _ _ _ _ branch01
theorem data_boundary10 : BoundaryFacts D1 Obs1 X10 :=
  certificate_boundary _ _ _ _ _ _ _ branch10
theorem data_boundary11 : BoundaryFacts D1 Obs1 X11 :=
  certificate_boundary _ _ _ _ _ _ _ branch11
theorem data_boundary20 : BoundaryFacts D2 Obs2 X20 :=
  certificate_boundary _ _ _ _ _ _ _ branch20
theorem data_boundary21 : BoundaryFacts D2 Obs2 X21 :=
  certificate_boundary _ _ _ _ _ _ _ branch21

#print axioms data_boundary00
#print axioms data_boundary01
#print axioms data_boundary10
#print axioms data_boundary11
#print axioms data_boundary20
#print axioms data_boundary21

def observedReal (Obs : List (List Rat)) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => (observedRat Obs i j : ℝ)

theorem boundary_decomposition {D Obs X} (h : BoundaryFacts D Obs X) :
    evalGram D X + Matrix.diagonal (evalResidual D X) = observedReal Obs := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, evalResidual, observedReal,
      h.1 i, Rat.cast_one]
    ring
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ e, add_zero, observedReal, h.2.2.1 i j e]

theorem data_pair0 : evalGram D0 X00 ≠ evalGram D0 X01 := by
  intro he
  apply real_distinct0
  exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) he

theorem data_pair1 : evalGram D1 X10 ≠ evalGram D1 X11 := by
  intro he
  apply real_distinct1
  exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) he

theorem data_pair2 : evalGram D2 X20 ≠ evalGram D2 X21 := by
  intro he
  apply real_distinct2
  exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) he

#print axioms boundary_decomposition
#print axioms data_pair0
#print axioms data_pair1
#print axioms data_pair2
