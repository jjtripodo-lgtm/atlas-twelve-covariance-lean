module

public import AtlasUniformProjectiveHull
public import AtlasFiberCount

@[expose] public section

namespace AtlasGraphSym
open Matrix Set Filter
open scoped Matrix Topology
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def affineFamilyHull {O : Type} (M : O → Matrix ι ι ℂ) (r : ℕ) (B : Set O) :
    Set (O × (ι → ℂ)) :=
  {z | z.1 ∈ B ∧ z.2 ∈ affineDiagonalFiber (M z.1) r}

private def affineHullFiberEquiv {O : Type} (M : O → Matrix ι ι ℂ) (r : ℕ)
    (B : Set O) (x : O) (hx : x ∈ B) :
    AtlasFiber.fiber (affineFamilyHull M r B) Prod.fst x ≃ affineDiagonalFiber (M x) r where
  toFun z := ⟨z.val.2, by
    have h := z.property
    exact (congrArg (fun u => z.val.2 ∈ affineDiagonalFiber (M u) r) h.2).mp h.1.2⟩
  invFun d := ⟨(x,d.val), ⟨⟨hx,d.property⟩,rfl⟩⟩
  left_inv z := Subtype.ext (Prod.ext z.property.2.symm rfl)
  right_inv _ := rfl

/-- A compact projective tape space supplies the missing uniform compactness
for global sheet counts on open connected good data loci. -/
theorem affine_diagonal_count_locally_constant_of_no_boundary_and_sheets
    {O : Type} [MetricSpace O] [ProperSpace O]
    (M : O → Matrix ι ι ℂ) (hM : Continuous M) (r : ℕ)
    (G : Set O) (hG : IsOpen G)
    (hfree : ∀ y ∈ G, ∀ w ∈ projectiveRankFiber (M y) r, ∀ i, (w i).1 ≠ 0)
    (hbranch : ∀ y ∈ G, ∀ d ∈ affineDiagonalFiber (M y) r,
      ∃ ψ : O → (ι → ℂ), ψ y = d ∧ ContinuousAt ψ y ∧
        (∀ᶠ v in 𝓝 y, ψ v ∈ affineDiagonalFiber (M v) r) ∧
        (∀ᶠ z in 𝓝 (y,d), z.2 ∈ affineDiagonalFiber (M z.1) r → ψ z.1 = z.2)) :
    ∀ y ∈ G, ∀ᶠ v in 𝓝 y, (affineDiagonalFiber (M v) r).ncard =
        (affineDiagonalFiber (M y) r).ncard := by
  intro y hy
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hG y hy
  let B := Metric.closedBall y (ε / 2)
  have hbpos : 0 < ε / 2 := half_pos hε
  have hBne : B ∈ 𝓝 y := Metric.closedBall_mem_nhds y hbpos
  have hyB : y ∈ B := Metric.mem_closedBall_self hbpos.le
  have hBG : B ⊆ G := fun _ hz =>
    hball (Metric.closedBall_subset_ball (half_lt_self hε) hz)
  let S := affineFamilyHull M r B
  have hS : IsCompact S := compact_affine_family_of_no_boundary M hM r B
    (isCompact_closedBall _ _) (fun x hx => hfree x (hBG hx))
  have hl (a : O × (ι → ℂ)) (ha : a ∈ AtlasFiber.fiber S Prod.fst y) :
      AtlasFiber.LocalSheet S Prod.fst y a := by
    rcases a with ⟨x,d⟩
    have he : x = y := ha.2
    subst x
    obtain ⟨ψ,hψ,hψc,hψs,hψu⟩ := hbranch y hy d ha.1.2
    apply AtlasFiber.localSheet_of_productGraph S (y,d) ψ hψ hψc
    · filter_upwards [hBne,hψs] with v hv hvs
      exact ⟨hv,hvs⟩
    · exact hψu.mono (fun z hz hzs => hz hzs.2)
  have hfinite := AtlasFiber.finite_fiber_of_localSheets S Prod.fst y hS continuous_fst hl
  have he := AtlasFiber.eventually_fiber_count S Prod.fst y hS continuous_fst hfinite hl
  filter_upwards [he,hBne] with v hv hvB
  exact (Set.ncard_congr' (affineHullFiberEquiv M r B v hvB)).symm.trans
    (hv.trans (Set.ncard_congr' (affineHullFiberEquiv M r B y hyB)))

/-- A compact projective tape space supplies the missing uniform compactness
for global sheet counts on open connected good data loci. -/
theorem affine_diagonal_count_constant_of_no_boundary_and_sheets
    {O : Type} [MetricSpace O] [ProperSpace O]
    (M : O → Matrix ι ι ℂ) (hM : Continuous M) (r : ℕ)
    (G : Set O) (hG : IsOpen G) (hcon : IsPreconnected G)
    (hfree : ∀ y ∈ G, ∀ w ∈ projectiveRankFiber (M y) r, ∀ i, (w i).1 ≠ 0)
    (hbranch : ∀ y ∈ G, ∀ d ∈ affineDiagonalFiber (M y) r,
      ∃ ψ : O → (ι → ℂ), ψ y = d ∧ ContinuousAt ψ y ∧
        (∀ᶠ v in 𝓝 y, ψ v ∈ affineDiagonalFiber (M v) r) ∧
        (∀ᶠ z in 𝓝 (y,d), z.2 ∈ affineDiagonalFiber (M z.1) r → ψ z.1 = z.2)) :
    ∀ x ∈ G, ∀ y ∈ G, (affineDiagonalFiber (M x) r).ncard =
        (affineDiagonalFiber (M y) r).ncard := by
  let F : G → ℕ := fun d => (affineDiagonalFiber (M d.val) r).ncard
  have hlocal := affine_diagonal_count_locally_constant_of_no_boundary_and_sheets
    M hM r G hG hfree hbranch
  have hf : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    exact continuous_subtype_val.continuousAt.tendsto.eventually (hlocal y.val y.property)
  have hU : IsPreconnected (univ : Set G) := (Subtype.preconnectedSpace hcon).isPreconnected_univ
  intro x hx y hy
  have hh := hf.apply_eq_of_isPreconnected hU (mem_univ (⟨x,hx⟩ : G))
    (mem_univ (⟨y,hy⟩ : G))
  exact hh

end AtlasGraphSym
#print axioms AtlasGraphSym.affine_diagonal_count_constant_of_no_boundary_and_sheets
