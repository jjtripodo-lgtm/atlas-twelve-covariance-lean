module

public import AtlasK4RealComplexBridge
public import PSDCompletion.OpenData.TwelveOpen

@[expose] public section

namespace AtlasK4RealChamber
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4LiteralSeeds Matrix Filter Set
open scoped Matrix Topology
namespace Legacy
export PSDCompletion.RatCert.Twelve (g)
export PSDCompletion.RatCert.Twelve.OpenData (o₀ eventually_twelve)
export PSDCompletion.Sewing.Gauge (Edge AdmissibleSheets)
end Legacy

def observedR : Matrix Idx Idx ℝ := fun i j => (fixture i j : ℝ)

theorem observedR_symm : observedR.IsSymm := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun x : ℤ => (x : ℝ)) (AtlasK4SeedCalibration.fixture_symm j i)

noncomputable def center : OffDiag Idx → ℝ := offDiagData observedR observedR_symm

theorem lift_center : liftReal center = AtlasK4SeedCalibration.datum := by
  funext q
  obtain ⟨i,j,he⟩ := Sym2.exists.mp (show ∃ s : Sym2 Idx, s = q.val from ⟨_,rfl⟩)
  simp only [liftReal,center,AtlasK4SeedCalibration.datum,offDiagData,← he,Sym2.lift_mk]
  exact Complex.ofReal_intCast _

def edgeLabel (e : Legacy.Edge Idx) : OffDiag Idx := ⟨Sym2.mk e.1.1 e.1.2, by
  exact Sym2.mk_isDiag_iff.not.mpr e.2.ne⟩

def sortRestriction (y : OffDiag Idx → ℝ) : Legacy.Edge Idx → ℝ := y ∘ edgeLabel

theorem sortRestriction_cont : Continuous sortRestriction :=
  continuous_pi fun e => continuous_apply (edgeLabel e)

set_option maxRecDepth 15000 in
theorem legacy_off_entries : ∀ i j : Idx, i ≠ j →
    (Legacy.g 0).num i j = fixture i j * ((Legacy.g 0).den : ℤ) := by
  have h : ∀ i j : Idx, (if i = j then 0 else (Legacy.g 0).num i j) =
      fixture i j * ((Legacy.g 0).den : ℤ) := by decide +kernel
  intro i j hij
  simpa only [ite_eq_right hij] using h i j

theorem restrict_center : sortRestriction center = Legacy.o₀ := by
  funext e
  change (offDiagData observedR observedR_symm ⟨Sym2.mk e.1.1 e.1.2,_⟩) =
      (Legacy.g 0).real e.1.1 e.1.2
  simp only [offDiagData,Sym2.lift_mk,observedR,
    PSDCompletion.RatCert.Rep.real,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    legacy_off_entries _ _ e.2.ne,Int.cast_mul,Int.cast_natCast]
  have hne : ((Legacy.g 0).den : ℝ) ≠ 0 := by exact_mod_cast (Legacy.g 0).pos.ne'
  field_simp

set_option maxRecDepth 15000 in
theorem legacy_diag_entries : ∀ s : Fin 12, ∀ i : Idx,
    (Legacy.g s).num i i * (den s i : ℤ) = num s i * ((Legacy.g s).den : ℤ) := by
  decide +kernel

theorem legacy_seed_diag (s : Fin 12) (i : Idx) :
    (Legacy.g s).real i i = seedValue ℝ s i := by
  change ((Legacy.g s).den : ℝ)⁻¹ * ((Legacy.g s).num i i : ℝ) =
      (num s i : ℝ) / (den s i : ℝ)
  rw [inv_mul_eq_div,div_eq_div_iff]
  · exact_mod_cast legacy_diag_entries s i
  · exact_mod_cast (Legacy.g s).pos.ne'
  · exact_mod_cast seedDen_ne_zero s i

theorem real_sheet_decomposition (y : OffDiag Idx → ℝ) (M : Matrix Idx Idx ℝ)
    (hM : M.PosSemidef) (hdata : ∀ e : Legacy.Edge Idx, M e.1.1 e.1.2 = sortRestriction y e) :
    M = loadReal y + diagonal (fun i => M i i) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j; simp [loadReal]
  have hn : ¬(Sym2.mk i j).IsDiag := Sym2.mk_isDiag_iff.not.mpr hij
  simp only [Matrix.add_apply,diagonal_apply_ne _ hij,add_zero,loadReal,dite_eq_left hn]
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact hdata ⟨(i,j),hlt⟩
  · have he := hdata ⟨(j,i),hgt⟩
    have hsym : M i j = M j i := by
      simpa only [conjTranspose_apply,star_trivial] using (hM.isHermitian.apply j i)
    rw [hsym,he]
    exact congrArg y (Subtype.ext Sym2.eq_swap)

/-- On a full real neighborhood of the actual fixture, all the complex
solutions are exactly twelve distinct PSD rank-six real completions. -/
theorem eventually_all_twelve_psd :
    ∀ᶠ y in 𝓝 center, ∃ d : Fin 12 → Idx → ℝ, Function.Injective d ∧
      (∀ s, (loadReal y + diagonal (d s)).PosSemidef ∧
        (loadReal y + diagonal (d s)).rank = 6 ∧ ∀ i, d s i < 13598512) ∧
      affineDiagonalFiber (offDiagLoad (liftReal y)) 6 = Set.range (liftReal ∘ d) ∧
      realPSD y 6 = Set.range d := by
  have hr : Tendsto sortRestriction (𝓝 center) (𝓝 Legacy.o₀) := by
    rw [← restrict_center]
    exact sortRestriction_cont.continuousAt
  have hc : Tendsto (@liftReal (OffDiag Idx)) (𝓝 center) (𝓝 AtlasK4SeedCalibration.datum) := by
    rw [← lift_center]
    exact lift_continuous.continuousAt
  filter_upwards [hr.eventually Legacy.eventually_twelve,
    hc.eventually AtlasK4SeedCalibration.local_complex_count_twelve] with y hy hyC
  obtain ⟨G,hGi,hG⟩ := hy
  let d (s : Fin 12) (i : Idx) := G s i i
  have hD (s : Fin 12) : G s = loadReal y + diagonal (d s) :=
    real_sheet_decomposition y (G s) (hG s).1 (hG s).2.2.2
  have hd : Function.Injective d := by
    intro a b he
    apply hGi
    rw [hD a,hD b,he]
  have hp (s : Fin 12) : (loadReal y + diagonal (d s)).PosSemidef ∧
      (loadReal y + diagonal (d s)).rank = 6 ∧ ∀ i, d s i < 13598512 := by
    rw [← hD]
    exact ⟨(hG s).1,(hG s).2.1,(hG s).2.2.1⟩
  have hcr : Set.range (liftReal ∘ d) ⊆ affineDiagonalFiber (offDiagLoad (liftReal y)) 6 := by
    rintro _ ⟨s,rfl⟩
    change (offDiagLoad (liftReal y) + diagonal (liftReal (d s))).rank ≤ 6
    rw [← lift_completion, rank_ofReal,(hp s).2.1]
  have hcf : (affineDiagonalFiber (offDiagLoad (liftReal y)) 6).Finite := by
    by_contra! h
    have hz := h.ncard
    omega
  have hC : affineDiagonalFiber (offDiagLoad (liftReal y)) 6 = Set.range (liftReal ∘ d) := by
    symm
    apply eq_of_subset_of_ncard_le hcr _ hcf
    rw [hyC, Set.ncard_range_of_injective (lift_injective.comp hd)]
    simp
  refine ⟨d,hd,hp,hC,?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hm : liftReal x ∈ affineDiagonalFiber (offDiagLoad (liftReal y)) 6 := by
      change (offDiagLoad (liftReal y) + diagonal (liftReal x)).rank ≤ 6
      rw [← lift_completion,rank_ofReal]
      exact hx.2
    rw [hC] at hm
    obtain ⟨s,hs⟩ := hm
    exact ⟨s,lift_injective hs⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨(hp s).1,(hp s).2.1.le⟩

theorem open_exactly_twelve_psd :
    ∃ U : Set (OffDiag Idx → ℝ), IsOpen U ∧ center ∈ U ∧
      ∀ y ∈ U, (realPSD y 6).ncard = 12 ∧
        ∀ d ∈ realPSD y 6, (loadReal y + diagonal d).rank = 6 ∧ ∀ i, d i < 13598512 := by
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp eventually_all_twelve_psd
  refine ⟨U,ho,hm,?_⟩
  intro y hy
  obtain ⟨d,hd,hp,_,hr⟩ := hU hy
  rw [hr,Set.ncard_range_of_injective hd]
  refine ⟨by simp,?_⟩
  rintro _ ⟨s,rfl⟩
  exact (hp s).2

#print axioms legacy_seed_diag
#print axioms lift_center
#print axioms eventually_all_twelve_psd
#print axioms open_exactly_twelve_psd

/-- Diagonal coordinates of the PSD completions with positive uniqueness. -/
def covariancePSD (y : OffDiag Idx → ℝ) (t : Idx → ℝ) : Set (Idx → ℝ) :=
  { d | d ∈ realPSD y 6 ∧ ∀ i, 0 < t i - d i }

theorem covariance_factorization (y : OffDiag Idx → ℝ) (t d : Idx → ℝ) :
    loadReal y + diagonal t =
      (loadReal y + diagonal d) + diagonal (fun i => t i - d i) := by
  apply Matrix.ext
  intro i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.add_apply,Matrix.diagonal_apply_eq]
    ring
  · simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ e,add_zero]

/-- Arbitrarily and independently perturb the observed diagonal in the open
orthant above the certified threshold. All twelve sheets stay admissible. -/
theorem covariance_of_psd_chamber (U : Set (OffDiag Idx → ℝ)) (hU : IsOpen U)
    (hc : center ∈ U)
    (h : ∀ y ∈ U, (realPSD y 6).ncard = 12 ∧
        ∀ d ∈ realPSD y 6, (loadReal y + diagonal d).rank = 6 ∧ ∀ i, d i < 13598512) :
    ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
      (center,fun _ => 13598513) ∈ V ∧
      (∀ y ∈ U, ∀ t : Idx → ℝ, (∀ i, 13598512 < t i) → (y,t) ∈ V) ∧
      ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
        (covariancePSD w.1 w.2).ncard = 12 ∧
        ∀ d ∈ covariancePSD w.1 w.2,
          (loadReal w.1 + diagonal d).rank = 6 ∧
          (∀ i, 0 < w.2 i - d i) ∧
          loadReal w.1 + diagonal w.2 =
            (loadReal w.1 + diagonal d) + diagonal (fun i => w.2 i - d i) := by
  let W : Set (Idx → ℝ) := ⋂ i : Idx, { t | (13598512 : ℝ) < t i }
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hm (t : Idx → ℝ) : t ∈ W ↔ ∀ i, 13598512 < t i := by simp [W]
  refine ⟨U ×ˢ W,hU.prod hW,⟨hc,(hm _).2 (fun _ => by norm_num)⟩,
    fun y hy t ht => ⟨hy,(hm t).2 ht⟩,?_⟩
  intro w hw
  have hy := h w.1 hw.1
  have ht := (hm w.2).1 hw.2
  have hpos (d : Idx → ℝ) (hd : d ∈ realPSD w.1 6) (i : Idx) : 0 < w.2 i - d i :=
    sub_pos.mpr (lt_trans ((hy.2 d hd).2 i) (ht i))
  have he : covariancePSD w.1 w.2 = realPSD w.1 6 := by
    ext d
    exact ⟨And.left,fun hd => ⟨hd,hpos d hd⟩⟩
  have hf := finite_of_ncard_ne_zero (show (realPSD w.1 6).ncard ≠ 0 by rw [hy.1]; decide)
  obtain ⟨d,hd⟩ := (ncard_pos hf).mp (by rw [hy.1]; decide)
  refine ⟨?_,he ▸ hy.1,fun d hd => ⟨(hy.2 d hd.1).1,hd.2,
      covariance_factorization w.1 w.2 d⟩⟩
  rw [covariance_factorization w.1 w.2 d]
  exact Matrix.PosDef.posSemidef_add (show (loadReal w.1 + diagonal d).PosSemidef from hd.1)
    (Matrix.PosDef.diagonal (hpos d hd))

#print axioms covariance_of_psd_chamber

/-- A full positive-definite covariance chamber with exactly twelve rank-six
PSD decompositions and strictly positive uniqueness residuals. -/
theorem open_covariance_exactly_twelve :
    ∃ U : Set (OffDiag Idx → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
        (center,fun _ => 13598513) ∈ V ∧
        (∀ y ∈ U, ∀ t : Idx → ℝ, (∀ i, 13598512 < t i) → (y,t) ∈ V) ∧
        ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
          (covariancePSD w.1 w.2).ncard = 12 ∧
          ∀ d ∈ covariancePSD w.1 w.2,
            (loadReal w.1 + diagonal d).rank = 6 ∧
            (∀ i, 0 < w.2 i - d i) ∧
            loadReal w.1 + diagonal w.2 =
              (loadReal w.1 + diagonal d) + diagonal (fun i => w.2 i - d i) := by
  obtain ⟨U,ho,hc,h⟩ := open_exactly_twelve_psd
  exact ⟨U,ho,hc,covariance_of_psd_chamber U ho hc h⟩

#print axioms open_covariance_exactly_twelve
end AtlasK4RealChamber
