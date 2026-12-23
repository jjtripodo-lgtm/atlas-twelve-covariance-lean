module

public import AtlasK4SeedCalibration

@[expose] public section

namespace AtlasK4SeedCalibration

open AtlasK4SeedRegular AtlasK4PolynomialOrbit AtlasGraphSym Matrix Set Filter
open scoped Matrix Topology

/-- Literal regular rank-six completion at a possibly exceptional datum.
The Jacobian is the diagonal-variation normal matrix in an invertible
principal pivot. No assertion about the regularity of other sheets. -/
def RegularRankSix (y : OffDiag Idx → ℂ) (d : Idx → ℂ) : Prop :=
  (offDiagLoad y + diagonal d).rank = 6 ∧
  ∃ E : Fin 6 ⊕ Fin 4 ≃ Idx,
    let A := (offDiagLoad y + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
    let B := (offDiagLoad y + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
    A.det ≠ 0 ∧ (normalCoordinateMatrix 4 (numeratorFrame 6 4 pairE A B)).det ≠ 0

private theorem eventually_pairwise_distinct {O V I : Type*}
    [TopologicalSpace O] [TopologicalSpace V] [T2Space V] [Finite I]
    (f : I → O → V) (y : O) (hf : ∀ i, ContinuousAt (f i) y)
    (hinj : Function.Injective (fun i => f i y)) :
    ∀ᶠ v in 𝓝 y, Function.Injective (fun i => f i v) := by
  have hne : ∀ i j : I, ∀ᶠ v in 𝓝 y, i ≠ j → f i v ≠ f j v := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    · have hc := (hf i).prodMk (hf j)
      have hy : (f i y, f j y) ∈ {z : V × V | z.1 ≠ z.2} :=
        fun h => hij (hinj h)
      exact (hc.tendsto.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hy)).mono
        (fun _ h _ => h)
  have hne' : ∀ᶠ v in 𝓝 y, ∀ i j : I, i ≠ j → f i v ≠ f j v := by
    apply Filter.eventually_all.mpr
    intro i
    exact Filter.eventually_all.mpr (hne i)
  filter_upwards [hne'] with v hv i j he
  exact not_ne_iff.mp (fun hij => hv i j hij he)

/-- No datum, even on the exceptional algebraic set, has thirteen distinct
regular rank-six completions. Only the selected local sheets are followed. -/
theorem no_thirteen_regular_rank_six (y : OffDiag Idx → ℂ)
    (d : Fin 13 → Idx → ℂ) (hd : ∀ i, RegularRankSix y (d i))
    (hi : Function.Injective d) : False := by
  have hb (i : Fin 13) : ∃ f : (OffDiag Idx → ℂ) → (Idx → ℂ),
      f y = d i ∧ ContinuousAt f y ∧
      (∀ᶠ v in 𝓝 y, f v ∈ affineDiagonalFiber (offDiagLoad v) 6) := by
    obtain ⟨hr,E,hA,hJ⟩ := hd i
    obtain ⟨f,hf,hc,hs,_⟩ :=
      complex_diagonal_data_branch (offDiagLoadCLM (ι := Idx))
        offDiagLoad_symm 6 4 pairE y (d i) E hr hA hJ
    exact ⟨f,hf,hc,hs.mono (fun _ h => h.le)⟩
  choose f hf hc hs using hb
  have hci : Function.Injective (fun i => f i y) :=
    fun i j h => hi ((hf i).symm.trans (h.trans (hf j)))
  have hdist := eventually_pairwise_distinct f y hc hci
  have hmem := Filter.eventually_all.mpr hs
  obtain ⟨p,hp,hcount⟩ := generic_complex_count_twelve
  have hgood := mem_closure_iff_frequently.mp
    ((AtlasFlagship.complex_nonvanishing_dense p hp) y)
  obtain ⟨v,hv,hv'⟩ := (hgood.and_eventually (hdist.and hmem)).exists
  have hn := hcount v hv
  have hfin := Set.finite_of_ncard_ne_zero (show (affineDiagonalFiber
    (offDiagLoad v) 6).ncard ≠ 0 by rw [hn]; decide)
  have hsubset : Set.range (fun i => f i v) ⊆ affineDiagonalFiber (offDiagLoad v) 6 := by
    rintro _ ⟨i,rfl⟩
    exact hv'.2 i
  have hle := Set.ncard_le_ncard hsubset hfin
  rw [Set.ncard_range_of_injective hv'.1, Nat.card_eq_fintype_card,
    Fintype.card_fin, hn] at hle
  exact (by decide : ¬ (13 : ℕ) ≤ 12) hle

/-- An unconditional finite cap for the regular stratum of every datum. -/
theorem regular_rank_six_fiber_bound (y : OffDiag Idx → ℂ) :
    {d | RegularRankSix y d}.Finite ∧ {d | RegularRankSix y d}.ncard ≤ 12 := by
  let S := {d | RegularRankSix y d}
  have hno : ¬ (13 : ℕ∞) ≤ S.encard := by
    intro h
    have hc : (↑(13 : ℕ) : ℕ∞) ≤ S.encard := by exact_mod_cast h
    obtain ⟨d,hd,hi⟩ := (Set.le_encard_iff_exists_fin_injective S 13).mp hc
    exact no_thirteen_regular_rank_six y d hd hi
  have hfinite : S.Finite := by
    by_contra he
    have hi : S.Infinite := he
    exact hno (by rw [hi.encard_eq]; exact le_top)
  refine ⟨hfinite,?_⟩
  by_contra! h
  have h13 : 13 ≤ S.ncard := h
  apply hno
  rw [← hfinite.cast_ncard_eq]
  exact_mod_cast h13

theorem regular_rank_six_seed_attains :
    {d | RegularRankSix datum d}.ncard = 12 := by
  have he : {d | RegularRankSix datum d} = affineDiagonalFiber (offDiagLoad datum) 6 := by
    ext d
    exact ⟨fun h => h.1.le, fun h => physical_regular d h⟩
  rw [he, count12]

#print axioms no_thirteen_regular_rank_six
#print axioms regular_rank_six_fiber_bound
#print axioms regular_rank_six_seed_attains

end AtlasK4SeedCalibration
