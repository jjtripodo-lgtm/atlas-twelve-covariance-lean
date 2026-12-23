module

public import AtlasAnchoredCovarianceFull
public import AtlasFullSupportCertified

@[expose] public section

open Matrix Filter Set
open scoped Matrix Topology
namespace AtlasAllowedMinor
theorem allowed_entry_iff {m : Type*} [Fintype m] [DecidableEq m] {n k : ℕ}
    (h : k+1 ≤ n) (e : Fin n ↪ m) (r : m) (L : Matrix m (Fin n) ℝ)
    (ht : ∀ i j, i < j → L (e i) j = 0)
    (hd : ∀ i, L (e i) i ≠ 0) :
    ((L*Lᵀ).submatrix (rowSelect h e r) (fun j => e (Fin.castLE h j))).det ≠ 0 ↔
      L r (Fin.castLE h (Fin.last k)) ≠ 0 := by
  let c : Fin (k+1) ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective _⟩
  let q := rowSelect h e r
  let B := L.submatrix q c
  let C := L.submatrix (e ∘ c) c
  have hB : B.IsLowerTriangular := by
    intro i j hij
    have hin : i ≠ Fin.last k := by intro he; subst i; exact (not_lt_of_ge (Fin.le_last _)) hij
    change L (rowSelect h e r i) (c j) = _
    simp only [rowSelect, ite_eq_right hin]
    exact ht _ _ hij
  have hC : C.IsLowerTriangular := by
    intro i j hij
    exact ht _ _ hij
  have hCd : C.det ≠ 0 := hC.det_ne_zero_iff.mpr (fun i => hd (c i))
  have hmul : (L*Lᵀ).submatrix q (e ∘ c) = B*Cᵀ := by
    ext i j
    change (∑ l : Fin n, L (q i) l * L (e (c j)) l) =
      ∑ u : Fin (k+1), L (q i) (c u) * L (e (c j)) (c u)
    have hs := Finset.sum_map (Finset.univ : Finset (Fin (k+1))) c (fun l => L (q i) l * L (e (c j)) l)
    rw [← hs]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l hl hn
    have hlt : (c j) < l := by
      by_contra! hle
      apply hn
      apply Finset.mem_map.mpr
      refine ⟨⟨l.val, ?_⟩, Finset.mem_univ _, ?_⟩
      · exact lt_of_le_of_lt hle j.isLt
      · exact Fin.ext rfl
    rw [ht _ _ hlt, mul_zero]
  change ((L*Lᵀ).submatrix q (e ∘ c)).det ≠ 0 ↔ _
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_ne_zero_iff]
  constructor
  · intro hh
    have hp := hB.det_ne_zero_iff.mp hh.1
    simpa [B,q,rowSelect,c] using hp (Fin.last k)
  · intro hn
    refine ⟨hB.det_ne_zero_iff.mpr ?_, hCd⟩
    intro i
    change L (rowSelect h e r i) (c i) ≠ _
    by_cases hi : i = Fin.last k
    · subst i
      simpa [rowSelect,c] using hn
    · simp [rowSelect,hi,c,hd]
#print axioms allowed_entry_iff

open Set
open scoped Topology
def allPermitted {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (perm : Fin n → m → Prop) : Set (Matrix m m ℝ) :=
  { A | ∀ j : Fin n, ∀ r : m, perm j r →
    (A.submatrix (rowSelect j.isLt e r) (fun u : Fin (j.val+1) => e (Fin.castLE j.isLt u))).det ≠ 0 }

theorem allPermitted_open {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (perm : Fin n → m → Prop) : IsOpen (allPermitted e perm) := by
  classical
  have he : allPermitted e perm =
      ⋂ j : Fin n, ⋂ r : m, {A | perm j r →
        (A.submatrix (rowSelect j.isLt e r) (fun u : Fin (j.val+1) => e (Fin.castLE j.isLt u))).det ≠ 0} := by
    ext A
    simp [allPermitted]
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro r
  have hc : Continuous (fun A : Matrix m m ℝ =>
      A.submatrix (rowSelect j.isLt e r) (fun u : Fin (j.val+1) => e (Fin.castLE j.isLt u))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro l
    exact (continuous_apply (e (Fin.castLE j.isLt l))).comp (continuous_apply (rowSelect j.isLt e r i))
  by_cases hp : perm j r
  · simpa [hp] using isOpen_ne_fun hc.matrix_det continuous_const
  · simp [hp]
theorem allPermitted_iff {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (perm : Fin n → m → Prop) (L : Matrix m (Fin n) ℝ)
    (ht : ∀ i j, i < j → L (e i) j = 0) (hd : ∀ i, L (e i) i ≠ 0) :
    L * Lᵀ ∈ allPermitted e perm ↔ ∀ j : Fin n, ∀ r : m, perm j r → L r j ≠ 0 := by
  change (∀ j : Fin n, ∀ r : m, perm j r → _) ↔ _
  constructor <;> intro h j r hp
  · have hh := (allowed_entry_iff j.isLt e r L ht hd).mp (h j r hp)
    convert hh
    exact Fin.ext rfl
  · apply (allowed_entry_iff j.isLt e r L ht hd).mpr
    convert h j r hp
    exact Fin.ext rfl
#print axioms allPermitted_open
#print axioms allPermitted_iff
end AtlasAllowedMinor

namespace AtlasK4RealChamber
open PSDCompletion.RatCert.Twelve PSDCompletion.RatCert.Twelve.OpenData PSDCompletion.Sewing.Gauge
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4LiteralSeeds Matrix Filter Set
open scoped Matrix Topology
theorem eventually_open_property (O : Set (Matrix Idx Idx ℝ)) (hO : IsOpen O)
    (hseed : ∀ s : Fin 12, (Legacy.g s).real ∈ O) :
    ∀ᶠ y in 𝓝 center, (realPSD y 6).ncard = 12 ∧
      ∀ d ∈ realPSD y 6, (loadReal y + diagonal d).rank = 6 ∧
        (∀ i, d i < 13598512) ∧ (loadReal y + diagonal d) ∈ O := by
  have hov : ∀ᶠ o in 𝓝 PSDCompletion.RatCert.Twelve.OpenData.o₀,
      ∃ G : Fin 12 → Matrix Idx Idx ℝ, Function.Injective G ∧
      ∀ s, (G s).PosSemidef ∧ (G s).rank = 6 ∧ (∀ i, G s i i < 13598512) ∧
       (∀ q : Legacy.Edge Idx, G s q.1.1 q.1.2 = o q) ∧ G s ∈ O := by
    apply nearby_family_open w L (fun s => (u s).real) _ o₀ weight_pos perp regular
    · intro s; funext q
      change gram (w s) (L s) q.1.1 q.1.2 = _
      rw [gram_eq]; exact sameOff _ _ _ _ q.2.ne
    · simpa only [gram_eq] using distinct
    · intro s; rw [gram_eq]; exact rank_six s
    · intro s i; rw [gram_eq]; exact margin s i
    · decide +kernel
    · exact hO
    · intro s
      rw [gram_eq]
      exact hseed s
  have hr : Tendsto sortRestriction (𝓝 center) (𝓝 Legacy.o₀) := by
    rw [← restrict_center]
    exact sortRestriction_cont.continuousAt
  have hc : Tendsto (@liftReal (OffDiag Idx)) (𝓝 center) (𝓝 AtlasK4SeedCalibration.datum) := by
    rw [← lift_center]
    exact lift_continuous.continuousAt
  filter_upwards [hr.eventually hov,
    hc.eventually AtlasK4SeedCalibration.local_complex_count_twelve] with y hy hyC
  obtain ⟨G,hGi,hG⟩ := hy
  let d (s : Fin 12) (i : Idx) := G s i i
  have hD (s : Fin 12) : G s = loadReal y + diagonal (d s) :=
    real_sheet_decomposition y (G s) (hG s).1 (hG s).2.2.2.1
  have hd : Function.Injective d := by
    intro a b he
    apply hGi
    rw [hD a,hD b,he]
  have hp (s : Fin 12) : (loadReal y + diagonal (d s)).PosSemidef ∧
      (loadReal y + diagonal (d s)).rank = 6 ∧ (∀ i, d s i < 13598512) ∧
      (loadReal y + diagonal (d s)) ∈ O := by
    rw [← hD]
    exact ⟨(hG s).1,(hG s).2.1,(hG s).2.2.1,(hG s).2.2.2.2⟩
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
  have he : realPSD y 6 = Set.range d := by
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
  rw [he,Set.ncard_range_of_injective hd]
  refine ⟨by simp,?_⟩
  rintro _ ⟨s,rfl⟩
  exact (hp s).2
#print axioms eventually_open_property

end AtlasK4RealChamber

namespace AtlasAnchoredCovarianceFullSupport
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4LiteralSeeds AtlasK4RealChamber AtlasAnchoredCovariance AtlasAllowedMinor Matrix Filter Set
open scoped Matrix Topology
def permitted (j : Fin 6) (r : Idx) : Prop := j.val ≤ r.val
noncomputable def fullSupportCovariance (y : OffDiag Idx → ℝ) (t : Idx → ℝ) :
    Set (Matrix Idx (Fin 6) ℝ) :=
  anchoredCovariance AtlasCommonAnchor.anchor y t ∩ {L | ∀ j r, permitted j r → L r j ≠ 0}

/-- Full open covariance chamber with exactly 768 anchored loadings, every
permitted entry nonzero in addition to the structural triangular zeros and
strictly positive uniqueness residuals. -/
theorem covariance_exact_768_full_support :
    ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
      (AtlasK4RealChamber.center,fun _ => 13598513) ∈ V ∧
      ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
        (fullSupportCovariance w.1 w.2).ncard = 768 := by
  let O := allPermitted AtlasCommonAnchor.anchor permitted
  have ho : IsOpen O := allPermitted_open _ _
  have hs (s : Fin 12) : (AtlasK4RealChamber.Legacy.g s).real ∈ O := by
    rw [legacy_literal]
    intro j r hj
    exact AtlasFullSupport.real_minor_nonzero s j.isLt r hj
  have he := eventually_open_property O ho hs
  obtain ⟨U,hU0,hU,hUc⟩ := mem_nhds_iff.mp he
  obtain ⟨V,hV,hVc,hcount⟩ := covariance_exact_768_anchored
  refine ⟨V ∩ (U ×ˢ (Set.univ : Set (Idx → ℝ))), hV.inter (hU.prod isOpen_univ),
    ⟨hVc,hUc,Set.mem_univ _⟩,?_⟩
  intro w hw
  have hy := hU0 hw.2.1
  have hc := hcount w hw.1
  refine ⟨hc.1,?_⟩
  have hsub : anchoredCovariance AtlasCommonAnchor.anchor w.1 w.2 ⊆
      {L | ∀ j r, permitted j r → L r j ≠ 0} := by
    rintro L ⟨htri,hdiag,d,hG,_⟩
    have hd : d ∈ realPSD w.1 6 := by
      refine ⟨?_,?_⟩
      · rw [← hG]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose L
      · rw [← hG,Matrix.rank_self_mul_transpose]
        simpa using Matrix.rank_le_card_width L
    have hO := (hy.2 d hd).2.2
    rw [← hG] at hO
    exact (allPermitted_iff AtlasCommonAnchor.anchor permitted L htri hdiag).mp hO
  rw [fullSupportCovariance,Set.inter_eq_left.mpr hsub,hc.2]
#print axioms covariance_exact_768_full_support
end AtlasAnchoredCovarianceFullSupport
