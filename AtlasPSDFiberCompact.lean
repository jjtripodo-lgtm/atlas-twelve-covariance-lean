module

public import AtlasDataPSD
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace AtlasFlagship
open Matrix Set
open scoped Matrix
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem eval_continuous (i j : ι) :
    Continuous (fun X : Matrix ι ι ℝ => X i j) :=
  (continuous_apply j).comp (continuous_apply i)

theorem isClosed_psd_set : IsClosed {X : Matrix ι ι ℝ | X.PosSemidef} := by
  have he : {X : Matrix ι ι ℝ | X.PosSemidef} =
      {X : Matrix ι ι ℝ | ∀ i j, X i j = X j i} ∩
      {X : Matrix ι ι ℝ | ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (X *ᵥ v)} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i j
        have hpos := h.1.eq
        exact (congrFun (congrFun hpos j) i)
      · simpa using h.2
    · intro h
      refine ⟨?_, ?_⟩
      · ext i j
        exact h.1 j i
      · simpa using h.2
  rw [he]
  have hs : {X : Matrix ι ι ℝ | ∀ i j, X i j = X j i} =
      ⋂ i : ι, ⋂ j : ι, {X : Matrix ι ι ℝ | X i j = X j i} := by ext X; simp
  have hq : {X : Matrix ι ι ℝ | ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (X *ᵥ v)} =
      ⋂ v : ι → ℝ, {X : Matrix ι ι ℝ | 0 ≤ v ⬝ᵥ (X *ᵥ v)} := by ext X; simp
  rw [hs,hq]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (isClosed_iInter fun v => ?_)
  · exact isClosed_eq (eval_continuous i j) (eval_continuous j i)
  · apply isClosed_le continuous_const
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_finsetSum _ fun j _ => (eval_continuous i j).mul continuous_const))

theorem psd_entry_bound {X : Matrix ι ι ℝ} (hx : X.PosSemidef) (i j : ι) :
    |X i j| ≤ (X i i + X j j) / 2 := by
  have hdiag : 0 ≤ X i i := hx.diag_nonneg
  rcases eq_or_ne i j with e | hne
  · subst j
    rw [abs_of_nonneg hdiag]
    linarith
  · have he : X j i = X i j := by
      exact congrFun (congrFun hx.1.eq i) j
    have h (a : ℝ) :
        0 ≤ X i i + a * X i j + a * X i j + a * (X j j * a) := by
      have hh := hx.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j a)
      simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_single, add_dotProduct,
        single_dotProduct, Pi.add_apply, Pi.smul_apply, one_mul] at hh
      change 0 ≤ X i i * 1 + X i j * a + a * (X j i * 1 + X j j * a) at hh
      rw [he] at hh
      linarith
    rw [abs_le]
    constructor <;> linarith [h 1,h (-1)]

theorem isClosed_diag_cap (c : ι → ℝ) :
    IsClosed {X : Matrix ι ι ℝ | ∀ i, X i i ≤ c i} := by
  have he : {X : Matrix ι ι ℝ | ∀ i, X i i ≤ c i} =
      ⋂ i : ι, {X : Matrix ι ι ℝ | X i i ≤ c i} := by ext X; simp
  rw [he]
  exact isClosed_iInter fun i : ι => isClosed_le (eval_continuous i i) continuous_const

theorem isClosed_diag_exact (c : ι → ℝ) :
    IsClosed {X : Matrix ι ι ℝ | ∀ i, X i i = c i} := by
  have he : {X : Matrix ι ι ℝ | ∀ i, X i i = c i} =
      ⋂ i : ι, {X : Matrix ι ι ℝ | X i i = c i} := by ext X; simp
  rw [he]
  exact isClosed_iInter fun i : ι => isClosed_eq (eval_continuous i i) continuous_const

theorem isCompact_psd_diag_cap (c : ι → ℝ) :
    IsCompact {X : Matrix ι ι ℝ | X.PosSemidef ∧ ∀ i, X i i ≤ c i} := by
  let m (i j : ι) := (c i + c j) / 2
  let box : Set (Matrix ι ι ℝ) :=
    univ.pi fun i => univ.pi fun j => Icc (-m i j) (m i j)
  have hb : IsCompact box :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  apply hb.of_isClosed_subset (isClosed_psd_set.inter (isClosed_diag_cap c))
  intro X hx
  refine mem_pi.mpr fun i _ => mem_pi.mpr fun j _ => ?_
  apply abs_le.mp
  apply (psd_entry_bound hx.1 i j).trans
  dsimp only [m]
  linarith [hx.2 i,hx.2 j]

theorem isCompact_psd_diag_exact (c : ι → ℝ) :
    IsCompact {X : Matrix ι ι ℝ | X.PosSemidef ∧ ∀ i, X i i = c i} := by
  apply (isCompact_psd_diag_cap c).of_isClosed_subset
    (isClosed_psd_set.inter (isClosed_diag_exact c))
  exact fun X h => ⟨h.1,fun i => (h.2 i).le⟩

#print axioms isClosed_psd_set
#print axioms psd_entry_bound
#print axioms isCompact_psd_diag_cap
#print axioms isCompact_psd_diag_exact

theorem isClosed_rank_le (r : Nat) :
    IsClosed {X : Matrix ι ι ℝ | X.rank ≤ r} := by
  let T : Matrix ι ι ℝ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    { toFun := fun A => LinearMap.toContinuousLinearMap A.mulVecLin
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.add_mulVec A B v
      map_smul' := by
        intro a A
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.smul_mulVec a A v }
  have hT : Continuous T := (LinearMap.toContinuousLinearMap T).continuous
  have he : {X : Matrix ι ι ℝ | X.rank ≤ r} =
      (T ⁻¹' { F : (ι → ℝ) →L[ℝ] (ι → ℝ) |
        ((r + 1 : ℕ) : Cardinal) ≤ (F : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).rank })ᶜ := by
    ext X
    change X.rank ≤ r ↔ ¬ ((r + 1 : ℕ) : Cardinal) ≤ X.mulVecLin.rank
    rw [LinearMap.rank, ← Submodule.finrank_eq_rank]
    have hi : X.rank ≤ r ↔ ¬ r + 1 ≤ X.rank := by omega
    exact_mod_cast hi
  rw [he]
  exact ((isOpen_setOfPred_nat_le_rank (r+1)).preimage hT).isClosed_compl

/-- Compact rank-capped PSD completions with fixed observed entries and diagonal upper bounds.
The bounds are non-strict; this does not assert compactness when residuals must be positive. -/
def cappedFiber (r : Nat) (c : ι → ℝ) (O : Set (ι × ι)) (Y : Matrix ι ι ℝ) :
    Set (Matrix ι ι ℝ) :=
  {X | X.PosSemidef ∧ (∀ i, X i i ≤ c i) ∧ X.rank ≤ r ∧
    ∀ ij ∈ O, X ij.1 ij.2 = Y ij.1 ij.2}

theorem isCompact_cappedFiber (r : Nat) (c : ι → ℝ) (O : Set (ι × ι)) (Y : Matrix ι ι ℝ) :
    IsCompact (cappedFiber r c O Y) := by
  have hO : IsClosed {X : Matrix ι ι ℝ | ∀ ij ∈ O, X ij.1 ij.2 = Y ij.1 ij.2} := by
    have he : {X : Matrix ι ι ℝ | ∀ ij ∈ O, X ij.1 ij.2 = Y ij.1 ij.2} =
        ⋂ ij : O, {X : Matrix ι ι ℝ | X ij.val.1 ij.val.2 = Y ij.val.1 ij.val.2} := by
      ext X
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [he]
    exact isClosed_iInter fun ij : O =>
      isClosed_eq (eval_continuous ij.val.1 ij.val.2) continuous_const
  convert ((isCompact_psd_diag_cap c).inter_right (isClosed_rank_le r)).inter_right hO using 1
  ext X
  simp only [cappedFiber,mem_ofPred_eq,mem_inter_iff]
  tauto

/-- If every point is isolated inside the compact closed fiber, the whole fiber is finite.
One way to discharge isolation at an exact-rank point is the local rank graph theorem. -/
theorem cappedFiber_finite_of_isolated (r : Nat) (c : ι → ℝ)
    (O : Set (ι × ι)) (Y : Matrix ι ι ℝ)
    (h : ∀ X ∈ cappedFiber r c O Y,
      ∃ U, IsOpen U ∧ X ∈ U ∧ U ∩ cappedFiber r c O Y = {X}) :
    (cappedFiber r c O Y).Finite := by
  exact (isCompact_cappedFiber r c O Y).finite
    (isDiscrete_iff_forall_mem_exists_isOpen.mpr (fun X hX => by
      obtain ⟨U, hU, _, he⟩ := h X hX
      exact ⟨U, hU, he⟩))

#print axioms isClosed_rank_le
#print axioms isCompact_cappedFiber
#print axioms cappedFiber_finite_of_isolated

theorem isCompact_fixedDiag_cappedFiber (r : Nat) (c : ι → ℝ)
    (O : Set (ι × ι)) (Y : Matrix ι ι ℝ) :
    IsCompact {X ∈ cappedFiber r c O Y | ∀ i, X i i = c i} :=
  (isCompact_cappedFiber r c O Y).inter_right (isClosed_diag_exact c)

/-- Changing observations cannot create lower-rank PSD roots arbitrarily close
to a value that has no such roots in the fixed compact hull. -/
theorem isClosed_capped_observation_image {T : Type*} [TopologicalSpace T] [T2Space T]
    (r : Nat) (c : ι → ℝ) (O : Set (ι × ι)) (Y : Matrix ι ι ℝ)
    (f : Matrix ι ι ℝ → T) (hf : Continuous f) :
    IsClosed (f '' cappedFiber r c O Y) :=
  ((isCompact_cappedFiber r c O Y).image hf).isClosed

open Filter
open scoped Topology

/-- Compactness turns local exact-rank isolation into finiteness, provided
the closed fiber contains no lower-rank points. -/
theorem cappedFiber_finite_of_regular_exactRank (r : Nat) (c : ι → ℝ)
    (O : Set (ι × ι)) (Y : Matrix ι ι ℝ)
    (hNoLower : ∀ X ∈ cappedFiber r c O Y, X.rank = r)
    (hExactLocal : ∀ X ∈ cappedFiber r c O Y,
      ∀ᶠ Z in 𝓝 X, Z.rank = r → (∀ ij ∈ O, Z ij.1 ij.2 = Y ij.1 ij.2) → Z = X) :
    (cappedFiber r c O Y).Finite := by
  apply cappedFiber_finite_of_isolated r c O Y
  intro X hX
  obtain ⟨U,hsub,hU,hXU⟩ := mem_nhds_iff.mp (hExactLocal X hX)
  refine ⟨U,hU,hXU,?_⟩
  ext Z
  simp only [mem_inter_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hZU,hZ⟩
    exact hsub hZU (hNoLower Z hZ) hZ.2.2.2
  · rintro rfl
    exact ⟨hXU,hX⟩

#print axioms isCompact_fixedDiag_cappedFiber
#print axioms isClosed_capped_observation_image
#print axioms cappedFiber_finite_of_regular_exactRank

end AtlasFlagship
