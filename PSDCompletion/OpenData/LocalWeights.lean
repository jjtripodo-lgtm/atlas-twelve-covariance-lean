module

public import PSDCompletion.OpenData.OpenGauge
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
namespace PSDCompletion.Sewing.Gauge
open Matrix Set Filter
open scoped BigOperators Matrix Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {I R K : Type*} [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R]
/-- The measured part, without the auxiliary gauge. -/
def physicalData (w : R→ℝ) (A : Factor I R) : Edge I → ℝ :=
  fun ij => gram w A ij.1.1 ij.1.2

/-- Every parameter neighborhood above this physical sheet covers a neighborhood
of the measured off-diagonals. The skew gauge is held at its baseline value,
never made into an extra observation assumption. -/
theorem locally_covers (w : R→ℝ) (C : Matrix R I ℝ) (L : Factor I R) {U : Matrix I K ℝ}
    (hw : ∀i,0<w i) (hc : C*toM L=1) (hu : Uᵀ*toM L=0) (hr : RegularRows U)
    (dim : Fintype.card I*Fintype.card R = Fintype.card (Edge I)+Fintype.card (Edge R))
    {V : Set (Factor I R)} (hV : V ∈ 𝓝 L) :
     ∀ᶠ o in 𝓝 (physicalData w L), ∃ A ∈ V, physicalData w A=o := by
  let embed (o : Edge I → ℝ) : Obs I R :=
    Sum.elim o (fun ab => data w C L (Sum.inr ab))
  have he : embed (physicalData w L)=data w C L := by funext e; cases e <;> rfl
  have cont : Continuous embed := by
    apply continuous_pi
    intro e
    cases e with
    | inl ij => exact continuous_apply ij
    | inr ab => exact continuous_const
  have ht : (data w C) '' V ∈ 𝓝 (data w C L) := by
    rw [← map_nhds_data w C L hw hc hu hr dim]
    exact Filter.image_mem_map hV
  rw [← he] at ht
  filter_upwards [cont.continuousAt.preimage_mem_nhds ht] with o ho
  obtain ⟨A,hA,he⟩ := ho
  refine ⟨A,hA,?_⟩
  exact funext fun ij => congrFun he (Sum.inl ij)

/-- A nearby factor retaining an invertible compressed left block realizes
exact rank. The proof uses only rank inequalities and an explicit left inverse. -/
theorem gram_rank_of_mixer (w : R→ℝ) (C : Matrix R I ℝ) (A : Factor I R)
    (hw : ∀i,0<w i) (hC : IsUnit (C*toM A)) : (gram w A).rank = Fintype.card R := by
  let T := (C*toM A)⁻¹*C
  have hT : T*toM A=1 := by
    rw [show T*toM A = (C*toM A)⁻¹*(C*toM A) by simp only [T,Matrix.mul_assoc]]
    exact Matrix.nonsing_inv_mul _ ((C*toM A).isUnit_iff_isUnit_det.mp hC)
  have ht : (toM A)ᵀ*Tᵀ=1 := by
    have h := congrArg Matrix.transpose hT; simpa only [Matrix.transpose_mul, Matrix.transpose_one] using h
  have hS : T * gram w A * Tᵀ = diagonal w := by
    calc
      _ = (T*toM A)*diagonal w*((toM A)ᵀ*Tᵀ) := by simp only [gram,Matrix.mul_assoc]
      _ = _ := by rw [hT,ht,Matrix.one_mul,Matrix.mul_one]
  have hSr : (diagonal w).rank = Fintype.card R := by
    exact Matrix.rank_of_isUnit _ (Matrix.PosDef.diagonal hw).isUnit
  have lower : (diagonal w).rank ≤ (gram w A).rank := by
    rw [←hS]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have upper : (gram w A).rank ≤ Fintype.card R :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  omega

/-- The observed diagonal can be fixed at any strictly admissible baseline
and does not participate in local solvability of the off-diagonal equations. -/
theorem good_near (w : R→ℝ) (C : Matrix R I ℝ) (L : Factor I R) (sigma : I→ℝ)
    (hw : ∀i,0<w i) (hc : C*toM L=1) (hs : ∀i, gram w L i i < sigma i) :
    ∀ᶠ A in 𝓝 L, (gram w A).PosSemidef ∧ (gram w A).rank=Fintype.card R ∧ ∀i, gram w A i i < sigma i := by
  have ev_gram (i j : I) : Continuous (fun A : Factor I R => gram w A i j) := by
    simp_rw [gram_apply]
    fun_prop
  have ev_block : Continuous (fun A : Factor I R => C*toM A) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    simp only [Matrix.mul_apply,toM_apply]
    fun_prop
  have hdet : (fun A : Factor I R => (C*toM A).det) L ≠ 0 := by simp [hc]
  have hmix := ev_block.matrix_det.continuousAt.eventually_ne hdet
  have hcoords : ∀ᶠ A in 𝓝 L, ∀ i, gram w A i i < sigma i := by
    rw [Filter.eventually_all]; intro i
    exact ((ev_gram i i).continuousAt.tendsto.eventually_lt_const (hs i))
  filter_upwards [hmix,hcoords] with A hA ha
  have hsym : (gram w A).PosSemidef := by
    simpa only [gram,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.diagonal hw).posSemidef.mul_mul_conjTranspose_same (toM A)
  exact ⟨hsym,gram_rank_of_mixer w C A hw ((C*toM A).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)),ha⟩
end
end PSDCompletion.Sewing.Gauge
