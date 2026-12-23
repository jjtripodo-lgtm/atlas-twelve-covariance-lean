module

public import SignSound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace AtlasFlagship
open Matrix
open scoped BigOperators

noncomputable def evalMatrix (D : Rat) (M : List (List Quad)) (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ := fun i j => ((M[i.val]!)[j.val]!).evalReal D

private theorem evalFold (D : Rat) (hD : 0 ≤ D) (f g : ℕ → Quad)
    (L : List ℕ) (init : Quad) :
    (L.foldl (fun z t => plus z (mul D (f t) (g t))) init).evalReal D =
      init.evalReal D + (L.map (fun t => (f t).evalReal D * (g t).evalReal D)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons t L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalReal_plus, evalReal_mul _ _ _ hD, add_assoc]

/-- The finite exact Boolean product check denotes a real matrix identity at the specified
row, inner, and column orders. -/
theorem mmCheck_sound (D : Rat) (hD : 0 ≤ D) (M N : List (List Quad))
    (n k m : ℕ) (id : Bool) (h : mmCheck D M N n k m id = true) :
    evalMatrix D M n k * evalMatrix D N k m =
      fun i j => if id = true ∧ i.val = j.val then 1 else 0 := by
  ext i j
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have hj := of_decide_eq_true (List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt))
  have hr := congrArg (Quad.evalReal D) hj
  rw [evalFold D hD] at hr
  simp only [Quad.evalReal, rq, Rat.cast_zero, zero_mul, add_zero, zero_add] at hr
  rw [Matrix.mul_apply]
  change (∑ t : Fin k, ((M[i.val]!)[t.val]!).evalReal D * ((N[t.val]!)[j.val]!).evalReal D) = _
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => ((M[i.val]!)[t]!).evalReal D * ((N[t]!)[j.val]!).evalReal D) k]
  rw [← List.toFinset_range, List.sum_toFinset _ (List.nodup_range)]
  simp only [Quad.evalReal, rq] at *
  rw [hr]
  by_cases hi : id <;> by_cases hij : i.val = j.val <;> simp [hi,hij]

/-- Order of the six stored entries of a symmetric three-by-three matrix, by rows. -/
def upper3i : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
def upper3j : Fin 6 → Fin 3 := ![0,1,2,1,2,2]

private theorem outer_index (D : Rat) (u : List Quad) (j : Fin 6) :
    (outer D u)[j.val]! = mul D u[(upper3i j).val]! u[(upper3j j).val]! := by
  fin_cases j <;> rfl

theorem evalOuter_eq (D : Rat) (hD : 0 ≤ D) (U : List (List Quad)) (hl : U.length = 6) (i j : Fin 6) :
    evalMatrix D (U.map (outer D)) 6 6 i j =
      evalMatrix D U 6 3 i (upper3i j) * evalMatrix D U 6 3 i (upper3j j) := by
  unfold evalMatrix
  have h : (U.map (outer D))[i.val]! = outer D U[i.val]! := by
    have hi : i.val < U.length := by simp [hl]
    rw [getElem!_pos (U.map (outer D)) i.val (by simpa using hi), List.getElem_map, getElem!_pos U i.val hi]
  rw [h,outer_index,evalReal_mul _ _ _ hD]

/-- The upper-triangular coordinates of Uᵀ diag(d) U equal the transposed matrix of row
outer products applied to d. -/
theorem compression_entry (D : Rat) (hD : 0 ≤ D) (U : List (List Quad))
    (hl : U.length = 6) (d : Fin 6 → ℝ) (j : Fin 6) :
    ((evalMatrix D U 6 3)ᵀ * diagonal d * evalMatrix D U 6 3) (upper3i j) (upper3j j) =
      ((evalMatrix D (U.map (outer D)) 6 6)ᵀ *ᵥ d) j := by
  rw [Matrix.mul_apply]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro t _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, evalOuter_eq _ hD _ hl]
  ring

/-- No nonzero diagonal perturbation is tangent in the verified kernel frame. -/
theorem certificate_compression_injective (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat) (h : cert D Obs X U V I J = true) :
    Function.Injective (fun d : Fin 6 → ℝ =>
      (evalMatrix D U 6 3)ᵀ * diagonal d * evalMatrix D U 6 3) := by
  have hD : 0 ≤ D := by
    unfold cert at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : 0 < D := by tauto
    exact hd.le
  have hm : mmCheck D (U.map (outer D)) V 6 6 6 true = true := by
    unfold cert at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  have hl : U.length = 6 := by
    unfold cert at h
    dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    tauto
  have hV : evalMatrix D (U.map (outer D)) 6 6 * evalMatrix D V 6 6 = 1 := by
    rw [mmCheck_sound _ hD _ _ _ _ _ _ hm]
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  have hVt : (evalMatrix D V 6 6)ᵀ * (evalMatrix D (U.map (outer D)) 6 6)ᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hV
  intro d e heq
  change (evalMatrix D U 6 3)ᵀ * diagonal d * evalMatrix D U 6 3 = _ at heq
  have hde : (evalMatrix D (U.map (outer D)) 6 6)ᵀ *ᵥ d =
      (evalMatrix D (U.map (outer D)) 6 6)ᵀ *ᵥ e := by
    funext j
    rw [← compression_entry D hD U hl d j, ← compression_entry D hD U hl e j, heq]
  simpa [Matrix.mulVec_mulVec, hVt] using
    congrArg (Matrix.mulVec (evalMatrix D V 6 6)ᵀ) hde

/-- A frame checked by the certificate is annihilated by the real Gram. -/
theorem certificate_kernel (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat) (h : cert D Obs X U V I J = true) :
    evalMatrix D X 6 6 * evalMatrix D U 6 3 = 0 := by
  have hD : 0 ≤ D := by
    unfold cert at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : 0 < D := by tauto
    exact hd.le
  have hm : mmCheck D X U 6 6 3 false = true := by
    unfold cert at h
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  rw [mmCheck_sound _ hD _ _ _ _ _ _ hm]
  ext i j
  simp

/-- The identity rows at the ordered list of free indices certify an independent real frame. -/
theorem certificate_frame_injective (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat) (h : cert D Obs X U V I J = true) :
    Function.Injective (evalMatrix D U 6 3).mulVec := by
  unfold cert at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hJlen : J.length = 3 := by tauto
  have hbound : ((I++J).all (fun k => k < 6)) = true := by tauto
  have hrows : ((List.range 3).all (fun i => (List.range 3).all (fun j =>
      decide ((U[J[i]!]!)[j]! = rq (if i = j then 1 else 0))))) = true := by
    simpa only [decide_eq_true_eq] using (show _ from h.1.1.1.2)
  let idx : Fin 3 → Fin 6 := fun i => ⟨J[i.val]!, by
    have hi : i.val < J.length := by simp [hJlen]
    have hm : J[i.val]! ∈ I ++ J := by
      rw [getElem!_pos J i.val hi]
      exact List.mem_append_right _ (List.getElem_mem _)
    exact of_decide_eq_true (List.all_eq_true.mp hbound _ hm)⟩
  let S : Matrix (Fin 3) (Fin 6) ℝ := fun i j => if idx i = j then 1 else 0
  have hSU : S * evalMatrix D U 6 3 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [S, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hi := List.all_eq_true.mp hrows i.val (List.mem_range.mpr i.isLt)
    have hj := of_decide_eq_true (List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt))
    simp only [evalMatrix, idx, hj, Quad.evalReal, rq, Rat.cast_zero, zero_mul, add_zero]
    by_cases hij : i = j
    · subst j
      simp
    · have hn : i.val ≠ j.val := fun hc => hij (Fin.ext hc)
      simp [hij, hn]
  intro d e heq
  simpa [Matrix.mulVec_mulVec, hSU] using congrArg (Matrix.mulVec S) heq

theorem real_normal_injective00 :
    Function.Injective (fun d : Fin 6 → ℝ =>
      (evalMatrix D0 U00 6 3)ᵀ * diagonal d * evalMatrix D0 U00 6 3) :=
  certificate_compression_injective _ _ _ _ _ _ _ branch00

theorem real_normal_injective01 :
    Function.Injective (fun d : Fin 6 → ℝ =>
      (evalMatrix D0 U01 6 3)ᵀ * diagonal d * evalMatrix D0 U01 6 3) :=
  certificate_compression_injective _ _ _ _ _ _ _ branch01

theorem real_normal_injective10 :
    Function.Injective (fun d : Fin 6 → ℝ =>
      (evalMatrix D1 U10 6 3)ᵀ * diagonal d * evalMatrix D1 U10 6 3) :=
  certificate_compression_injective _ _ _ _ _ _ _ branch10

theorem real_normal_injective11 :
    Function.Injective (fun d : Fin 6 → ℝ =>
      (evalMatrix D1 U11 6 3)ᵀ * diagonal d * evalMatrix D1 U11 6 3) :=
  certificate_compression_injective _ _ _ _ _ _ _ branch11

theorem real_normal_injective20 :
    Function.Injective (fun d : Fin 6 → ℝ =>
      (evalMatrix D2 U20 6 3)ᵀ * diagonal d * evalMatrix D2 U20 6 3) :=
  certificate_compression_injective _ _ _ _ _ _ _ branch20

theorem real_normal_injective21 :
    Function.Injective (fun d : Fin 6 → ℝ =>
      (evalMatrix D2 U21 6 3)ᵀ * diagonal d * evalMatrix D2 U21 6 3) :=
  certificate_compression_injective _ _ _ _ _ _ _ branch21

end AtlasFlagship

#print axioms AtlasFlagship.mmCheck_sound
#print axioms AtlasFlagship.compression_entry
#print axioms AtlasFlagship.certificate_compression_injective

#print axioms AtlasFlagship.certificate_kernel
#print axioms AtlasFlagship.certificate_frame_injective
#print axioms AtlasFlagship.real_normal_injective00
#print axioms AtlasFlagship.real_normal_injective01
#print axioms AtlasFlagship.real_normal_injective10
#print axioms AtlasFlagship.real_normal_injective11
#print axioms AtlasFlagship.real_normal_injective20
#print axioms AtlasFlagship.real_normal_injective21
