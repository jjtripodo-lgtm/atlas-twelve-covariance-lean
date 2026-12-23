module

public import PSDCompletion.OpenData.ManyOpen
public import PSDCompletion.RatCert.Twelve

@[expose] public section
/-! A full-dimensional open set of observed off-diagonals, all with
twelve distinct admissible PSD completions of rank six. The fixed observed
diagonal is also certified. No isolation or exhaustion of the other sheets is
assumed. -/
namespace PSDCompletion.RatCert.Twelve.OpenData
open PSDCompletion.Sewing PSDCompletion.Sewing.Gauge PSDCompletion.RatCert
open Matrix Set Filter
open scoped BigOperators Matrix Topology
noncomputable section
set_option maxRecDepth 120000
set_option maxHeartbeats 9000000
def br : Fin 12 → Rep (Fin 6) (Fin 10) := ![S00.b,S01.b,S02.b,S03.b,S04.b,S05.b,S06.b,S07.b,S08.b,S09.b,S10.b,S11.b]
def wr : Fin 12 → Rep (Fin 6) (Fin 6) := ![S00.w,S01.w,S02.w,S03.w,S04.w,S05.w,S06.w,S07.w,S08.w,S09.w,S10.w,S11.w]
def L (s : Fin 12) : Factor (Fin 10) (Fin 6) := (br s).realᵀ
def w (s : Fin 12) (i : Fin 6) : ℝ := (wr s).real i i
def o₀ : Edge (Fin 10) → ℝ := fun e => (g 0).real e.1.1 e.1.2

theorem weight_pos (s : Fin 12) (i : Fin 6) : 0<w s i := by
  have h : ∀ s : Fin 12, ∀ i : Fin 6, 0 < (wr s).num i i := by decide +kernel
  change 0 < ((wr s).den:ℝ)⁻¹*((wr s).num i i:ℝ)
  exact mul_pos (inv_pos.mpr (by exact_mod_cast (wr s).pos)) (by exact_mod_cast h s i)

theorem weight_diag (s : Fin 12) : diagonal (w s) = (wr s).real := by
  have h : ∀ s : Fin 12, ∀ i j : Fin 6, i≠j → (wr s).num i j=0 := by
    intro s i j he
    fin_cases s <;> exact Matrix.diagonal_apply_ne _ he
  ext i j
  by_cases he : i=j
  · subst j; simp [w]
  · simp only [Matrix.diagonal_apply_ne _ he,Rep.real,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,h s i j he,Int.cast_zero,mul_zero]

theorem gram_eq (s : Fin 12) : gram (w s) (L s) = (g s).real := by
  have h : ∀ t : Fin 12, Rep.close (g t) (Rep.mm (Rep.mm (Rep.trans (br t)) (wr t)) (br t)) := by
    intro t; fin_cases t <;> decide +kernel
  have hh := (Rep.eq_real_of_close (h s)).symm
  rw [Rep.real_mm,Rep.real_mm,Rep.real_trans,Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  change (br s).realᵀ * diagonal (w s) * ((br s).realᵀ)ᵀ=_
  simpa only [weight_diag, Matrix.transpose_transpose] using hh

theorem perp (s : Fin 12) : (u s).realᵀ * toM (L s)=0 := by
  have h : ∀ t : Fin 12, Rep.close (Rep.mm (br t) (u t)) Rep.zero := by
    intro t; fin_cases t <;> decide +kernel
  have hh := congrArg Matrix.transpose (Rep.eq_real_of_close (h s))
  change (u s).realᵀ * (br s).realᵀ=0
  simpa only [Rep.real_mm,Rep.real_zero,Matrix.transpose_mul,Matrix.transpose_zero] using hh

theorem margin (s : Fin 12) (i : Fin 10) : (g s).real i i < 13598512 := by
  obtain ⟨v,hv,he⟩ := explicit_observation s
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M i i) he
  change (if i=i then 13598512 else family.G 0 i i)=_ at h
  simp only [ite_true,Matrix.add_apply,Matrix.diagonal_apply_eq,eq_self] at h
  change (13598512:ℝ)=(g s).real i i + v i at h
  linarith [hv i]

/-- Every observation in a neighborhood of the stated rational off-diagonals
has twelve distinct rank-six PSD completions with positive uniquenesses. -/
theorem eventually_twelve :
    ∀ᶠ o in 𝓝 o₀, AdmissibleSheets (Fin 12) (Fin 10) 6 (fun _=>13598512) o := by
  apply nearby_family w L (fun s=>(u s).real) _ o₀ weight_pos perp regular
  · intro s; funext e
    change gram (w s) (L s) e.1.1 e.1.2 = _
    rw [gram_eq]; exact sameOff _ _ _ _ e.2.ne
  · simpa only [gram_eq] using distinct
  · intro s; rw [gram_eq]; exact rank_six s
  · intro s i; rw [gram_eq]; exact margin s i
  · decide +kernel

theorem open_twelve : ∃ V : Set (Edge (Fin 10)→ℝ), IsOpen V ∧ o₀∈V ∧
    ∀ o∈V, AdmissibleSheets (Fin 12) (Fin 10) 6 (fun _=>13598512) o := by
  obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp eventually_twelve
  exact ⟨V,ho,hm, fun _ h => hV h⟩

end
end PSDCompletion.RatCert.Twelve.OpenData
