module

public import AtlasSylvesterThree
public import Mathlib.LinearAlgebra.Matrix.Notation
public import AtlasDataRegularity
public import AtlasDataNormalEquiv
public import AtlasDataKernelExact
public import DataMatrix
public import SchurExactRank
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace AtlasFlagship
open Matrix
open scoped Matrix

abbrev e33 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
abbrev left3 : Fin 3 → Fin 6 := fun i => e33 (Sum.inl i)
abbrev right3 : Fin 3 → Fin 6 := fun i => e33 (Sum.inr i)

theorem pivot_posDef (D : Rat) (X : List (List Quad)) (hD : 0 < D)
    (hsym : ∀ i j : Fin 6, evalGram D X i j = evalGram D X j i)
    (hpos : sylvester D ([0,1,2].map fun i => [0,1,2].map fun j => (X[i]!)[j]!) = true) :
    ((evalGram D X).submatrix left3 left3).PosDef := by
  have hp := sylvester_certificate_real D _ hD hpos
  dsimp at hp
  have he : (evalGram D X).submatrix left3 left3 =
    !![((X[0]!)[0]!).evalReal D, ((X[0]!)[1]!).evalReal D, ((X[0]!)[2]!).evalReal D;
      ((X[0]!)[1]!).evalReal D, ((X[1]!)[1]!).evalReal D, ((X[1]!)[2]!).evalReal D;
      ((X[0]!)[2]!).evalReal D, ((X[1]!)[2]!).evalReal D, ((X[2]!)[2]!).evalReal D] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact hsym _ _
  rw [he]
  exact symmetricThree_posDef _ _ _ _ _ _ hp.1 hp.2.1 hp.2.2

theorem psd_rank_of_split_kernel
    (G : Matrix (Fin 6) (Fin 6) ℝ) (U : Matrix (Fin 6) (Fin 3) ℝ)
    (hsym : ∀ i j, G i j = G j i)
    (hp : (G.submatrix left3 left3).PosDef)
    (hU : U.submatrix right3 id = 1)
    (hGU : G * U = 0) :
    G.PosSemidef ∧ G.rank = 3 := by
  let A := G.submatrix left3 left3
  let B := G.submatrix left3 right3
  let C := G.submatrix right3 right3
  let W := U.submatrix left3 id
  have hG : G.submatrix e33 e33 = fromBlocks A B Bᴴ C := by
    ext i j
    cases i <;> cases j
    all_goals first
      | rfl
      | simpa [Matrix.conjTranspose, B, left3, right3] using hsym _ _
  have hm (i : Fin 3 ⊕ Fin 3) (j : Fin 3) :
      ∑ t : Fin 3 ⊕ Fin 3, G (e33 i) (e33 t) * U (e33 t) j = 0 := by
    have h : (G.submatrix e33 e33) * (U.submatrix e33 id) = 0 := by
      rw [Matrix.submatrix_mul_equiv, hGU]; rfl
    exact congrFun (congrFun h i) j
  have hTop : A * W + B = 0 := by
    ext i j
    have q := hm (Sum.inl i) j
    rw [Fintype.sum_sum_type] at q
    have hu (t : Fin 3) : U (right3 t) j = (1 : Matrix (Fin 3) (Fin 3) ℝ) t j :=
      congrFun (congrFun hU t) j
    change ((∑ t, A i t * W t j) + ∑ t, B i t * U (right3 t) j) = 0 at q
    simp_rw [hu] at q
    change (A * W) i j + (B * (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j = 0 at q
    simpa using q
  have hBot : Bᴴ * W + C = 0 := by
    ext i j
    have q := hm (Sum.inr i) j
    rw [Fintype.sum_sum_type] at q
    have hu (t : Fin 3) : U (right3 t) j = (1 : Matrix (Fin 3) (Fin 3) ℝ) t j :=
      congrFun (congrFun hU t) j
    have hb (t : Fin 3) : G (right3 i) (left3 t) = Bᴴ i t := by
      simpa [Matrix.conjTranspose, B, left3, right3] using hsym (right3 i) (left3 t)
    change ((∑ t, G (right3 i) (left3 t) * W t j) + ∑ t, C i t * U (right3 t) j) = 0 at q
    simp_rw [hu,hb] at q
    change (Bᴴ * W) i j + (C * (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j = 0 at q
    simpa using q
  have hAw : A * W = -B := eq_neg_of_add_eq_zero_left hTop
  have hInv : IsUnit A.det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hW : W = -(A⁻¹ * B) := by
    calc
      W = A⁻¹ * (A * W) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hInv, Matrix.one_mul]
      _ = -(A⁻¹ * B) := by rw [hAw, Matrix.mul_neg]
  have hC : C = Bᴴ * A⁻¹ * B := by
    rw [hW, Matrix.mul_neg, ← Matrix.mul_assoc] at hBot
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hBot)
  have h := AtlasPSD.schur_zero_psd_exactRank A B C hp hC
  rw [← hG, Matrix.posSemidef_submatrix_equiv, Matrix.rank_submatrix] at h
  simpa using h


/-- Completing the real rank/PSD bridge for the frozen pivot convention.
The Boolean oracles are interpreted by ordinary Lean theorems. -/
theorem certificate_rankThreePSD
    (D : Rat) (Obs : List (List Rat)) (X U V : List (List Quad))
    (h : cert D Obs X U V [0,1,2] [3,4,5] = true) :
    (evalGram D X).PosSemidef ∧ (evalGram D X).rank = 3 := by
  have hs := (certificate_boundary _ _ _ _ _ _ _ h).2.1
  have hk : evalGram D X * evalMatrix D U 6 3 = 0 :=
    certificate_kernel _ _ _ _ _ _ _ h
  unfold cert at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hD : 0 < D := by tauto
  have hp : sylvester D ([0,1,2].map fun i => [0,1,2].map fun j => (X[i]!)[j]!) = true :=
    h.1.1.2
  have hRows : ((List.range 3).all fun i => (List.range 3).all fun j =>
      decide ((U[([3,4,5][i]!)]!)[j]! = rq (if i = j then 1 else 0))) = true := by
    simpa only [decide_eq_true_eq, beq_iff_eq] using (show _ from h.1.1.1.2)
  have hBottom : (evalMatrix D U 6 3).submatrix right3 id = 1 := by
    ext i j
    have hi := List.all_eq_true.mp hRows i.val (List.mem_range.mpr i.isLt)
    have hj := of_decide_eq_true (List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt))
    have hr : (right3 i).val = [3,4,5][i.val]! := by fin_cases i <;> rfl
    change (((U[(right3 i).val]!)[j.val]!).evalReal D) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [hr, hj, Matrix.one_apply]
    by_cases hEq : i = j
    · subst j; simp [Quad.evalReal, rq]
    · have hv : i.val ≠ j.val := fun h => hEq (Fin.ext h)
      simp [Quad.evalReal, rq, hEq, hv]
  exact psd_rank_of_split_kernel _ _ hs (pivot_posDef _ _ hD hs hp) hBottom hk

/-- Algebraic regularity at a rank-three Gram: an exact kernel frame gives
an isomorphism from missing diagonals to the symmetric normal coordinates. -/
def RegularDiagonal (G : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∃ U : Matrix (Fin 6) (Fin 3) ℝ,
    LinearMap.range U.mulVecLin = LinearMap.ker G.mulVecLin ∧
    Function.Bijective (symmNormal U)

theorem certificate_regularDiagonal
    (D : Rat) (Obs : List (List Rat)) (X U V : List (List Quad))
    (h : cert D Obs X U V [0,1,2] [3,4,5] = true) :
    RegularDiagonal (evalGram D X) :=
  ⟨evalMatrix D U 6 3,
    certificate_frame_exact_of_rank _ _ _ _ _ _ _ h
      ((certificate_rankThreePSD _ _ _ _ _ h).2),
    certificate_normal_bijective _ _ _ _ _ _ _ h⟩

def AdmissiblePair (Obs : List (List Rat)) : Prop :=
  ∃ X Y : Matrix (Fin 6) (Fin 6) ℝ, ∃ ψ φ : Fin 6 → ℝ,
    X ≠ Y ∧ X.PosSemidef ∧ Y.PosSemidef ∧ X.rank = 3 ∧ Y.rank = 3 ∧
    RegularDiagonal X ∧ RegularDiagonal Y ∧
    (∀ i, 0 < ψ i ∧ 0 < φ i) ∧
    X + diagonal ψ = observedReal Obs ∧ Y + diagonal φ = observedReal Obs

theorem checkedPair
    (D : Rat) (Obs : List (List Rat)) (X Y U W V Z : List (List Quad))
    (hx : cert D Obs X U V [0,1,2] [3,4,5] = true)
    (hy : cert D Obs Y W Z [0,1,2] [3,4,5] = true)
    (hne : evalGram D X ≠ evalGram D Y) :
    AdmissiblePair Obs := by
  have hX := certificate_rankThreePSD _ _ _ _ _ hx
  have hY := certificate_rankThreePSD _ _ _ _ _ hy
  have hx' := certificate_boundary _ _ _ _ _ _ _ hx
  have hy' := certificate_boundary _ _ _ _ _ _ _ hy
  exact ⟨evalGram D X, evalGram D Y, evalResidual D X, evalResidual D Y, hne,
    hX.1, hY.1, hX.2, hY.2, certificate_regularDiagonal _ _ _ _ _ hx,
    certificate_regularDiagonal _ _ _ _ _ hy, (fun i => ⟨hx'.2.2.2 i, hy'.2.2.2 i⟩),
    boundary_decomposition hx', boundary_decomposition hy'⟩

theorem data_admissible_pair0 : AdmissiblePair Obs0 :=
  checkedPair _ _ _ _ _ _ _ _ branch00 branch01 data_pair0
theorem data_admissible_pair1 : AdmissiblePair Obs1 :=
  checkedPair _ _ _ _ _ _ _ _ branch10 branch11 data_pair1
theorem data_admissible_pair2 : AdmissiblePair Obs2 :=
  checkedPair _ _ _ _ _ _ _ _ branch20 branch21 data_pair2

#print axioms pivot_posDef
#print axioms psd_rank_of_split_kernel
#print axioms certificate_rankThreePSD
#print axioms certificate_regularDiagonal
#print axioms data_admissible_pair0
#print axioms data_admissible_pair1
#print axioms data_admissible_pair2
end AtlasFlagship
