module

public import AtlasProjectiveFiberCompact

@[expose] public section

namespace AtlasGraphSym
open Matrix Set
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem exists_unit_tape_ratio (d : ι → ℂ) :
    ∃ w : ProjectiveTape ι, w ∈ tapeSphere ∧ (∀ i, (w i).1 ≠ 0) ∧ tapeRatio w = d := by
  let c (i : ι) : ℂ := (‖((1 : ℂ), d i)‖ : ℂ)⁻¹
  let w : ProjectiveTape ι := fun i => c i • ((1 : ℂ), d i)
  have hc0 (i : ι) : ‖((1 : ℂ), d i)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro hz
    exact one_ne_zero (congrArg Prod.fst hz)
  have hc (i : ι) : c i ≠ 0 := inv_ne_zero (by exact_mod_cast hc0 i)
  refine ⟨w,?_,?_,?_⟩
  · apply mem_pi.mpr
    intro i _
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖c i • ((1 : ℂ), d i)‖ = 1
    rw [norm_smul]
    change ‖((‖((1 : ℂ), d i)‖ : ℂ)⁻¹)‖ * ‖((1 : ℂ), d i)‖ = 1
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (hc0 i)]
  · intro i
    change c i * 1 ≠ 0
    simpa using hc i
  · funext i
    change (c i * d i) / (c i * 1) = d i
    field_simp [hc i]

theorem continuous_pencil_family {O : Type} [TopologicalSpace O]
    (M : O → Matrix ι ι ℂ) (hM : Continuous M) :
    Continuous (fun z : O × ProjectiveTape ι => pencilMatrix (M z.1) z.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun z : O × ProjectiveTape ι =>
    ((M z.1 * diagonal (fun t => (z.2 t).1)) i j) + diagonal (fun t => (z.2 t).2) i j)
  simp only [Matrix.mul_diagonal, diagonal_apply]
  have hF : Continuous (fun z : O × ProjectiveTape ι => M z.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hM.comp continuous_fst))
  have hS : Continuous (fun z : O × ProjectiveTape ι => (z.2 j).1) :=
    continuous_fst.comp ((continuous_apply j).comp continuous_snd)
  have hT : Continuous (fun z : O × ProjectiveTape ι => (z.2 i).2) :=
    continuous_snd.comp ((continuous_apply i).comp continuous_snd)
  have hmul : Continuous (fun z : O × ProjectiveTape ι => M z.1 i j * (z.2 j).1) :=
    (continuous_mul : Continuous (fun t : ℂ × ℂ => t.1 * t.2)).comp (hF.prodMk hS)
  by_cases hij : i = j
  · have hp := (continuous_add : Continuous (fun t : ℂ × ℂ => t.1 + t.2)).comp (hmul.prodMk hT)
    convert hp using 1
    funext z
    exact congrArg (fun g => M z.1 i j * (z.2 j).1 + g) (ite_eq_left hij)
  · simp only [hij,ite_false,add_zero]
    exact hmul

/-- A compact set of good observations gives a compact hull of *all* affine
completions, by compact normalized tapes and continuous recovery. This is the
uniform properness input for local fiber-count constancy. -/
theorem compact_affine_family_of_no_boundary {O : Type} [TopologicalSpace O]
    (M : O → Matrix ι ι ℂ) (hM : Continuous M) (r : ℕ)
    (B : Set O) (hB : IsCompact B)
    (hfree : ∀ x ∈ B, ∀ w ∈ projectiveRankFiber (M x) r, ∀ i, (w i).1 ≠ 0) :
    IsCompact {z : O × (ι → ℂ) | z.1 ∈ B ∧ z.2 ∈ affineDiagonalFiber (M z.1) r} := by
  let C : Set (O × ProjectiveTape ι) :=
    B ×ˢ tapeSphere ∩ {z | (pencilMatrix (M z.1) z.2).rank ≤ r}
  have hC : IsCompact C := by
    have hS : IsCompact (tapeSphere : Set (ProjectiveTape ι)) :=
      isCompact_univ_pi fun _ => isCompact_sphere (0 : ℂ × ℂ) 1
    exact (hB.prod hS).inter_right ((isClosed_complex_rank_le r).preimage (continuous_pencil_family M hM))
  have hR : ContinuousOn (fun z : O × ProjectiveTape ι => tapeRatio z.2) C := by
    apply continuousOn_pi.mpr
    intro i
    have hfst : Continuous (fun z : O × ProjectiveTape ι => (z.2 i).1) :=
      continuous_fst.comp ((continuous_apply i).comp continuous_snd)
    have hsnd : Continuous (fun z : O × ProjectiveTape ι => (z.2 i).2) :=
      continuous_snd.comp ((continuous_apply i).comp continuous_snd)
    exact hsnd.continuousOn.div hfst.continuousOn
      (fun z hz => hfree z.1 hz.1.1 z.2 ⟨hz.1.2,hz.2⟩ i)
  let F := fun z : O × ProjectiveTape ι => (z.1,tapeRatio z.2)
  have hI : F '' C = {z : O × (ι → ℂ) | z.1 ∈ B ∧ z.2 ∈ affineDiagonalFiber (M z.1) r} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hw.1.1,?_⟩
      have h := hw.2
      change (pencilMatrix (M w.1) w.2).rank ≤ r at h
      rw [pencil_rank_ratio _ _ (hfree w.1 hw.1.1 w.2 ⟨hw.1.2,hw.2⟩)] at h
      exact h
    · intro hz
      obtain ⟨w,hw,hwn,hrat⟩ := exists_unit_tape_ratio z.2
      refine ⟨(z.1,w),⟨⟨hz.1,hw⟩,?_⟩,Prod.ext rfl hrat⟩
      change (pencilMatrix (M z.1) w).rank ≤ r
      rw [pencil_rank_ratio (M z.1) w hwn,hrat]
      exact hz.2
  rw [← hI]
  exact hC.image_of_continuousOn (continuous_fst.continuousOn.prodMk hR)

end AtlasGraphSym
#print axioms AtlasGraphSym.compact_affine_family_of_no_boundary
