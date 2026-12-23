module

public import AtlasProjectiveFiberCountTransport
public import AtlasComplexPolynomialDensity
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace AtlasGraphSym
open Matrix Set Filter
open scoped Matrix Topology
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A boundary-free datum has a neighborhood of boundary-free data. Work over
one compact metric ball and the compact normalized tape space, so the full
boundary incidence image is closed near the datum. -/
theorem eventually_no_projective_boundary {O : Type} [MetricSpace O] [ProperSpace O]
    (M : O → Matrix ι ι ℂ) (hM : Continuous M) (r : ℕ) (y : O)
    (hfree : ∀ w ∈ projectiveRankFiber (M y) r, ∀ i, (w i).1 ≠ 0) :
    ∀ᶠ x in 𝓝 y, ∀ w ∈ projectiveRankFiber (M x) r, ∀ i, (w i).1 ≠ 0 := by
  classical
  let B := Metric.closedBall y 1
  let C₁ : Set (O × ProjectiveTape ι) := {z | (pencilMatrix (M z.1) z.2).rank ≤ r}
  let C₂ : Set (O × ProjectiveTape ι) := ⋃ i : ι, {z | (z.2 i).1 = 0}
  have hc₁ : IsClosed C₁ := (isClosed_complex_rank_le r).preimage
    (continuous_pencil_family M hM)
  have hc₂ : IsClosed C₂ := isClosed_iUnion_of_finite fun i => isClosed_eq
    (continuous_fst.comp ((continuous_apply i).comp continuous_snd)) continuous_const
  have hT : IsCompact (tapeSphere : Set (ProjectiveTape ι)) :=
    isCompact_univ_pi fun _ => isCompact_sphere (0 : ℂ × ℂ) 1
  let C := (B ×ˢ tapeSphere) ∩ (C₁ ∩ C₂)
  have hC : IsCompact C := ((isCompact_closedBall y 1).prod hT).inter_right (hc₁.inter hc₂)
  let bad : Set O := Prod.fst '' C
  have hbad : IsClosed bad := (hC.image continuous_fst).isClosed
  have hnot : y ∉ bad := by
    rintro ⟨⟨v,w⟩,⟨⟨hv,hw⟩,h₁,h₂⟩,hvy⟩
    have hvy' : v = y := hvy
    subst v
    obtain ⟨i,hi⟩ := mem_iUnion.mp h₂
    exact hfree w ⟨hw,h₁⟩ i hi
  have h₁ : ∀ᶠ x in 𝓝 y, x ∉ bad := hbad.isOpen_compl.mem_nhds hnot
  have h₂ : ∀ᶠ x in 𝓝 y, x ∈ B := Metric.closedBall_mem_nhds _ zero_lt_one
  filter_upwards [h₁,h₂] with x hx hxB w hw i hi
  exact hx ⟨(x,w),⟨⟨hxB,hw.1⟩,hw.2,mem_iUnion.mpr ⟨i,hi⟩⟩,rfl⟩

/-- A seed that is projectively proper and has local sheets for all of its
roots calibrates the count in a full Euclidean neighborhood of that seed,
even when arbitrary generic cutout polynomials vanish at the seed itself. -/
theorem affine_diagonal_count_near_seed {O : Type} [MetricSpace O] [ProperSpace O]
    (M : O → Matrix ι ι ℂ) (hM : Continuous M) (r : ℕ)
    (y : O) (hfree : ∀ w ∈ projectiveRankFiber (M y) r, ∀ i, (w i).1 ≠ 0)
    (hbranch : ∀ d ∈ affineDiagonalFiber (M y) r,
      ∃ ψ : O → (ι → ℂ), ψ y = d ∧ ContinuousAt ψ y ∧
        (∀ᶠ v in 𝓝 y, ψ v ∈ affineDiagonalFiber (M v) r) ∧
        (∀ᶠ z in 𝓝 (y,d), z.2 ∈ affineDiagonalFiber (M z.1) r → ψ z.1 = z.2)) :
    ∀ᶠ v in 𝓝 y, (affineDiagonalFiber (M v) r).ncard =
        (affineDiagonalFiber (M y) r).ncard := by
  let G := {x | ∀ w ∈ projectiveRankFiber (M x) r, ∀ i, (w i).1 ≠ 0}
  have hG : G ∈ 𝓝 y := eventually_no_projective_boundary M hM r y hfree
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hG
  let B := Metric.closedBall y (ε / 2)
  have hbpos : 0 < ε / 2 := half_pos hε
  have hBne : B ∈ 𝓝 y := Metric.closedBall_mem_nhds y hbpos
  have hyB : y ∈ B := Metric.mem_closedBall_self hbpos.le
  have hBG : B ⊆ G := fun _ hz =>
    hball (Metric.closedBall_subset_ball (half_lt_self hε) hz)
  let S := {z : O × (ι → ℂ) | z.1 ∈ B ∧ z.2 ∈ affineDiagonalFiber (M z.1) r}
  have hS : IsCompact S := compact_affine_family_of_no_boundary M hM r B
    (isCompact_closedBall _ _) (fun x hx => hBG hx)
  have hl (a : O × (ι → ℂ)) (ha : a ∈ AtlasFiber.fiber S Prod.fst y) :
      AtlasFiber.LocalSheet S Prod.fst y a := by
    rcases a with ⟨x,d⟩
    have he : x = y := ha.2
    subst x
    obtain ⟨ψ,hψ,hψc,hψs,hψu⟩ := hbranch d ha.1.2
    apply AtlasFiber.localSheet_of_productGraph S (y,d) ψ hψ hψc
    · filter_upwards [hBne,hψs] with v hv hvs
      exact ⟨hv,hvs⟩
    · exact hψu.mono (fun z hz hzs => hz hzs.2)
  have hfinite := AtlasFiber.finite_fiber_of_localSheets S Prod.fst y hS continuous_fst hl
  have he := AtlasFiber.eventually_fiber_count S Prod.fst y hS continuous_fst hfinite hl
  let equiv (x : O) (hx : x ∈ B) :
      AtlasFiber.fiber S Prod.fst x ≃ affineDiagonalFiber (M x) r :=
    { toFun := fun z => ⟨z.val.2,
        (congrArg (fun u => z.val.2 ∈ affineDiagonalFiber (M u) r) z.property.2).mp
          z.property.1.2⟩
      invFun := fun z => ⟨(x,z.val), ⟨⟨hx,z.property⟩,rfl⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext z.property.2.symm rfl)
      right_inv := fun _ => rfl }
  filter_upwards [he,hBne] with v hv hvB
  exact (Set.ncard_congr' (equiv v hvB)).symm.trans
    (hv.trans (Set.ncard_congr' (equiv y hyB)))

/-- A generic constant complex count equals any fully controlled calibration
fiber, even when the calibration falls on the chosen algebraic cutout. -/
theorem affine_diagonal_count_of_calibration {σ : Type} [Fintype σ]
    (M : (σ → ℂ) → Matrix ι ι ℂ) (hM : Continuous M) (r : ℕ)
    (p : MvPolynomial σ ℂ) (hp : p ≠ 0) (N : ℕ)
    (hgen : ∀ y, MvPolynomial.eval y p ≠ 0 → (affineDiagonalFiber (M y) r).ncard = N)
    (y : σ → ℂ) (hfree : ∀ w ∈ projectiveRankFiber (M y) r, ∀ i, (w i).1 ≠ 0)
    (hbranch : ∀ d ∈ affineDiagonalFiber (M y) r,
      ∃ ψ : (σ → ℂ) → (ι → ℂ), ψ y = d ∧ ContinuousAt ψ y ∧
        (∀ᶠ v in 𝓝 y, ψ v ∈ affineDiagonalFiber (M v) r) ∧
        (∀ᶠ z in 𝓝 (y,d), z.2 ∈ affineDiagonalFiber (M z.1) r → ψ z.1 = z.2)) :
    (affineDiagonalFiber (M y) r).ncard = N := by
  have hnear := affine_diagonal_count_near_seed M hM r y hfree hbranch
  have hdense := AtlasFlagship.complex_nonvanishing_dense p hp
  have hgood := mem_closure_iff_frequently.mp (hdense y)
  obtain ⟨v,hv,hv'⟩ := (hgood.and_eventually hnear).exists
  exact hv'.symm.trans (hgen v hv)

end AtlasGraphSym
#print axioms AtlasGraphSym.eventually_no_projective_boundary
#print axioms AtlasGraphSym.affine_diagonal_count_near_seed
#print axioms AtlasGraphSym.affine_diagonal_count_of_calibration
