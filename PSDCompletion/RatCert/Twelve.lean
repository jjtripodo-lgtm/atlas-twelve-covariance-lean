module

public import PSDCompletion.RatCert.Sheet00
public import PSDCompletion.RatCert.Sheet01
public import PSDCompletion.RatCert.Sheet02
public import PSDCompletion.RatCert.Sheet03
public import PSDCompletion.RatCert.Sheet04
public import PSDCompletion.RatCert.Sheet05
public import PSDCompletion.RatCert.Sheet06
public import PSDCompletion.RatCert.Sheet07
public import PSDCompletion.RatCert.Sheet08
public import PSDCompletion.RatCert.Sheet09
public import PSDCompletion.RatCert.Sheet10
public import PSDCompletion.RatCert.Sheet11
public import Mathlib.Tactic.FinCases

@[expose] public section
/-!
# Twelve physical, rational, exact multiplicative seeds

The twelve matrices below are actual distinct real positive-semidefinite
completions of one 10-coordinate observation, all of rank six. Their explicit
kernel bases have independent row squares. Every arithmetic hypothesis is
evaluated in the trusted Lean kernel from integer certificate arrays.
-/
namespace PSDCompletion.RatCert.Twelve
open PSDCompletion.Sewing PSDCompletion.RatCert
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 120000
set_option maxHeartbeats 5000000
def g : Fin 12 → Rep (Fin 10) (Fin 10) := ![S00.g,S01.g,S02.g,S03.g,S04.g,S05.g,S06.g,S07.g,S08.g,S09.g,S10.g,S11.g]
def u : Fin 12 → Rep (Fin 10) (Fin 4) := ![S00.u,S01.u,S02.u,S03.u,S04.u,S05.u,S06.u,S07.u,S08.u,S09.u,S10.u,S11.u]
theorem psd : ∀ s, (g s).real.PosSemidef := by
  intro s
  fin_cases s
  · exact S00.psd
  · exact S01.psd
  · exact S02.psd
  · exact S03.psd
  · exact S04.psd
  · exact S05.psd
  · exact S06.psd
  · exact S07.psd
  · exact S08.psd
  · exact S09.psd
  · exact S10.psd
  · exact S11.psd
theorem frame : ∀ s, KernelFrame (g s).real (u s).real := by
  intro s
  fin_cases s
  · exact S00.frame
  · exact S01.frame
  · exact S02.frame
  · exact S03.frame
  · exact S04.frame
  · exact S05.frame
  · exact S06.frame
  · exact S07.frame
  · exact S08.frame
  · exact S09.frame
  · exact S10.frame
  · exact S11.frame
theorem regular : ∀ s, RegularRows (u s).real := by
  intro s
  fin_cases s
  · exact S00.regular
  · exact S01.regular
  · exact S02.regular
  · exact S03.regular
  · exact S04.regular
  · exact S05.regular
  · exact S06.regular
  · exact S07.regular
  · exact S08.regular
  · exact S09.regular
  · exact S10.regular
  · exact S11.regular

/-- Different sheets possess different actual diagonal entries. -/
theorem distinct : Function.Injective (fun s => (g s).real) := by
  have h : ∀ a b : Fin 12, a ≠ b → ∃ i : Fin 10,
      ((g b).den:ℤ)*(g a).num i i ≠ ((g a).den:ℤ)*(g b).num i i := by decide +kernel
  intro a b he
  by_contra hne
  obtain ⟨i,hi⟩ := h a b hne
  exact hi ((Rep.entry_eq_iff _ _ i i).mp (congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M i i) he))

/-- No precision-dependent equality test: the complete off-diagonal observations
are equal as integers after clearing denominators. -/
theorem sameOff : ∀ a b i j, i ≠ j → (g a).real i j = (g b).real i j := by
  have h : ∀ b : Fin 12, ∀ i j : Fin 10, i ≠ j →
      ((g 0).den:ℤ)*(g b).num i j = ((g b).den:ℤ)*(g 0).num i j := by decide +kernel
  intro a b i j hij
  exact ((Rep.entry_eq_iff _ _ i j).mpr (h a i j hij)).trans ((Rep.entry_eq_iff _ _ i j).mpr (h b i j hij)).symm

def family : RegularFamily (Fin 12) (Fin 10) (Fin 4) :=
  ⟨fun s => (g s).real, fun s => (u s).real, psd, frame, regular, distinct, sameOff⟩

theorem seed : HasRegularAt 4 12 :=
  ⟨Fin 12,Fin 10,Fin 4,inferInstance,inferInstance,inferInstance,by decide,by decide,by decide,⟨family⟩⟩

/-- Unconditional for every k, including the literal 10×10 twelve-sheet seed.
No assertion of exhaustion or of topological stability is made here. -/
theorem twelve_exponential (k : ℕ) : HasRegularAt k (12^(k/4)) :=
  twelve_floor seed k

theorem rank_six (s : Fin 12) : (family.G s).rank = 6 := by
  have hn := kernelFrame_finrank (family.frame s)
  have hr := (family.G s).mulVecLin.finrank_range_add_finrank_ker
  change (family.G s).rank + Module.finrank ℝ (LinearMap.ker (family.G s).mulVecLin) = _ at hr
  rw [Module.finrank_pi, Fintype.card_fin,hn, Fintype.card_fin] at hr
  omega

/-- Strict positivity for the exact rational observed variance 13,598,512. -/
def sigma : Matrix (Fin 10) (Fin 10) ℝ :=
  fun i j => if i=j then 13598512 else family.G 0 i j
theorem explicit_observation (s : Fin 12) :
    ∃ v : Fin 10 → ℝ, (∀ i, 0 < v i) ∧ sigma = family.G s + Matrix.diagonal v := by
  have h : ∀ s : Fin 12, ∀ i : Fin 10, (g s).num i i < 13598512*((g s).den:ℤ) := by decide +kernel
  refine ⟨fun i => 13598512-family.G s i i,?_,?_⟩
  · intro i
    apply sub_pos.mpr
    change ((g s).den:ℝ)⁻¹*((g s).num i i:ℝ) < 13598512
    rw [inv_mul_eq_div,div_lt_iff₀ (by exact_mod_cast (g s).pos)]
    exact_mod_cast h s i
  · ext i j
    by_cases hij : i=j
    · subst j; simp [sigma]
    · simp only [sigma,ite_eq_right hij,Matrix.add_apply,Matrix.diagonal_apply_ne _ hij,add_zero]
      exact family.sameOff _ _ _ _ hij

theorem sigma_posDef : sigma.PosDef := by
  obtain ⟨v,hv,he⟩ := explicit_observation 0
  rw [he]
  exact PosDef.posSemidef_add (family.psd _) (.diagonal hv)
end
end PSDCompletion.RatCert.Twelve
