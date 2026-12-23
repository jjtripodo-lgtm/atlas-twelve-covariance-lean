module

public import PSDCompletion.OpenData.GaugeCalc

@[expose] public section
namespace PSDCompletion.Sewing.Gauge
open Matrix Set Filter
open scoped BigOperators Matrix Topology
noncomputable section
variable {I R K : Type*} [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R]

/-- Row-square independence at a genuine factor forces injectivity of the
differential after appending the skew part of the fixed left-inverse gauge.
No spectral or generic full-rank assertion is used. -/
theorem deriv_injective (w : R→ℝ) (C : Matrix R I ℝ) (L : Factor I R) {U : Matrix I K ℝ}
    (hw : ∀i, 0<w i) (hc : C*(toM L)=1) (hu : Uᵀ*(toM L)=0) (hr : RegularRows U) :
    Function.Injective (derivData w C L) := by
  have hker (H : Factor I R) (h : derivData w C L H=0) : H=0 := by
    let M := (toM H)*diagonal w*(toM L)ᵀ + (toM L)*diagonal w*(toM H)ᵀ
    have hMs : Mᵀ=M := by
      simp only [M,Matrix.transpose_add, Matrix.transpose_mul,Matrix.diagonal_transpose, Matrix.transpose_transpose,Matrix.mul_assoc, add_comm]
    have hM0 (i j : I) (hij : i<j) : M i j = 0 := by
      have h₁ := congrFun h (Sum.inl (⟨(i,j),hij⟩ : Edge I))
      change gramDeriv w L i j H = 0 at h₁
      exact (gramDeriv_apply w L H i j).symm.trans h₁
    have hMd : M = diagonal (fun i => M i i) := by
      ext i j
      rcases lt_trichotomy i j with hij|hij|hij
      · rw [Matrix.diagonal_apply_ne _ hij.ne, hM0 i j hij]
      · subst j; simp
      · rw [Matrix.diagonal_apply_ne _ hij.ne']; exact (congrArg (fun X : Matrix I I ℝ => X i j) hMs).symm.trans (hM0 j i hij)
    have hCs (a b : R) (hab : a<b) :
        (C*(toM H)*diagonal w) a b = (C*(toM H)*diagonal w) b a := by
      have h₁ := congrFun h (Sum.inr (⟨(a,b),hab⟩ : Edge R))
      change gaugeRow w C a b H = 0 at h₁
      rw [gaugeRow_apply] at h₁; exact sub_eq_zero.mp h₁
    have hg : C*(toM H)*diagonal w = (C*(toM H)*diagonal w)ᵀ := by
      ext a b
      rcases lt_trichotomy a b with h|h|h
      · exact hCs a b h
      · subst b; rfl
      · exact (hCs b a h).symm
    apply gram_gauge_injective hu hr hc (Matrix.diagonal_transpose _) (Matrix.PosDef.diagonal hw).isUnit hMd hg
  intro X Y he
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,he,sub_self]

/-- The true Euclidean open-map conclusion. Every sufficiently nearby data
vector has a genuine nearby factor whenever the triangular dimensions match. -/
theorem map_nhds_data (w : R→ℝ) (C : Matrix R I ℝ) (L : Factor I R) {U : Matrix I K ℝ}
    (hw : ∀i, 0<w i) (hc : C*(toM L)=1) (hu : Uᵀ*(toM L)=0) (hr : RegularRows U)
    (dim : Fintype.card I*Fintype.card R = Fintype.card (Edge I)+Fintype.card (Edge R)) :
    Filter.map (data w C) (𝓝 L) = 𝓝 (data w C L) := by
  have hdim : Module.finrank ℝ (Factor I R) = Module.finrank ℝ (Obs I R) := by
    change Module.finrank ℝ (I → R → ℝ) = Module.finrank ℝ (Edge I ⊕ Edge R → ℝ)
    rw [Module.finrank_pi_fintype,Module.finrank_pi]
    simpa [Module.finrank_pi] using dim
  apply (data_strict w C L).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (deriv_injective w C L hw hc hu hr)

end
end PSDCompletion.Sewing.Gauge
