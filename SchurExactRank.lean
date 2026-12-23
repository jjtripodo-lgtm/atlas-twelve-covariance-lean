module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AtlasPSD
open Matrix
open scoped Matrix
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- A vanishing Schur complement with positive pivot gives a PSD completion
with rank exactly the size of the chosen pivot. -/
theorem schur_zero_psd_exactRank
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hA : A.PosDef)
    (hC : C = Bᴴ * A⁻¹ * B) :
    (fromBlocks A B Bᴴ C).PosSemidef ∧
      (fromBlocks A B Bᴴ C).rank = Fintype.card m := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  constructor
  · apply (Matrix.PosDef.fromBlocks₁₁ B C hA).mpr
    rw [hC, sub_self]
    exact Matrix.PosSemidef.zero
  · let L : Matrix (m ⊕ n) m ℝ := fun i j => Sum.elim (fun k => (1 : Matrix m m ℝ) k j)
        (fun k => (Bᴴ * A⁻¹) k j) i
    let R : Matrix m (m ⊕ n) ℝ := fun i j => Sum.elim (A i) (B i) j
    have hc : (Bᴴ * A⁻¹) * A = Bᴴ := by
      rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have hf : L * R = fromBlocks A B Bᴴ C := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · exact congrFun (congrFun (Matrix.one_mul A) i) j
      · exact congrFun (congrFun (Matrix.one_mul B) i) j
      · exact congrFun (congrFun hc i) j
      · exact congrFun (congrFun hC.symm i) j
    apply le_antisymm
    · rw [← hf]
      exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
    · have hh := Matrix.rank_submatrix_le (fromBlocks A B Bᴴ C)
          (Sum.inl : m → m ⊕ n) (Sum.inl : m → m ⊕ n)
      exact (Matrix.rank_of_det_ne_zero hA.det_pos.ne').symm.le.trans hh

/-- Explicit checked factor data suffices; no symbolic eigenvalues are needed. -/
theorem ldlt_schur_zero_psd_exactRank
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (U : Matrix m m ℝ) (d : m → ℝ)
    (hU : Function.Injective U.mulVec) (hd : ∀ i, 0 < d i)
    (hL : A = Uᴴ * Matrix.diagonal d * U)
    (hC : C = Bᴴ * A⁻¹ * B) :
    (fromBlocks A B Bᴴ C).PosSemidef ∧
      (fromBlocks A B Bᴴ C).rank = Fintype.card m := by
  apply schur_zero_psd_exactRank A B C _ hC
  rw [hL]
  exact (Matrix.posDef_diagonal_iff.mpr hd).conjTranspose_mul_mul_same hU

/-- The strict coordinate test used by the exact certificate really separates
closed boxes (including all boundary points). -/
theorem ne_of_separated_closed_boxes {ι : Type*} [Fintype ι]
    {x y c d : ι → ℝ} {r s : ℝ}
    (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall d s)
    (hsep : ∃ k, r+s < |c k-d k|) : x ≠ y := by
  intro he
  subst y
  obtain ⟨k, hk⟩ := hsep
  have h1 := (dist_le_pi_dist x c k).trans (Metric.mem_closedBall.mp hx)
  have h2 := (dist_le_pi_dist x d k).trans (Metric.mem_closedBall.mp hy)
  have ht := dist_triangle (c k) (x k) (d k)
  rw [dist_comm (c k) (x k), Real.dist_eq (c k) (d k)] at ht
  linarith

/-- Assemble any boxwise root witnesses (e.g. the exact secant certificate) into
distinct PSD completions of the advertised rank. The diagonal read-back law
can additionally distinguish the completed matrices themselves. -/
theorem assemble_distinct_schur_roots {ι K : Type*} [Fintype ι]
    (c : K → ι → ℝ) (rad : K → ℝ)
    (A : K → (ι → ℝ) → Matrix m m ℝ)
    (B : K → (ι → ℝ) → Matrix m n ℝ)
    (C : K → (ι → ℝ) → Matrix n n ℝ)
    (hroot : ∀ k, ∃ x ∈ Metric.closedBall (c k) (rad k),
      (A k x).PosDef ∧ C k x = (B k x)ᴴ * (A k x)⁻¹ * B k x)
    (hsep : ∀ i j, i ≠ j → ∃ l, rad i + rad j < |c i l-c j l|) :
    ∃ roots : K → ι → ℝ, Function.Injective roots ∧
      ∀ k, roots k ∈ Metric.closedBall (c k) (rad k) ∧
        (fromBlocks (A k (roots k)) (B k (roots k)) (B k (roots k))ᴴ (C k (roots k))).PosSemidef ∧
        (fromBlocks (A k (roots k)) (B k (roots k)) (B k (roots k))ᴴ (C k (roots k))).rank =
          Fintype.card m := by
  choose roots hb hp hs using hroot
  refine ⟨roots, ?_, fun k => ⟨hb k, schur_zero_psd_exactRank _ _ _ (hp k) (hs k)⟩⟩
  intro i j he
  by_contra hn
  exact ne_of_separated_closed_boxes (hb i) (hb j) (hsep i j hn) he

/-- Different pivot reorderings cannot introduce duplicate completions once
the unreordered matrices have the certified diagonal read-back. -/
theorem injective_completion_of_readBack {ι K M : Type*}
    (roots : K → ι → ℝ) (complete : K → M) (readDiagonal : M → ι → ℝ)
    (hroot : Function.Injective roots)
    (hdiag : ∀ k, readDiagonal (complete k) = roots k) :
    Function.Injective complete := by
  intro i j h
  apply hroot
  rw [← hdiag i, ← hdiag j, h]

end AtlasPSD

#print axioms AtlasPSD.schur_zero_psd_exactRank

#print axioms AtlasPSD.ldlt_schur_zero_psd_exactRank

#print axioms AtlasPSD.ne_of_separated_closed_boxes
#print axioms AtlasPSD.assemble_distinct_schur_roots

#print axioms AtlasPSD.injective_completion_of_readBack
