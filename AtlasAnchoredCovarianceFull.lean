module

public import AtlasK4LiteralSeeds
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Basic
public import AtlasK4RealChamber
public import AtlasLoadingExists
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open AtlasK4LiteralSeeds AtlasK4PolynomialOrbit AtlasK4SmallSegre Matrix
open scoped Matrix
namespace AtlasCommonAnchor
def anchor : Fin 6 ↪ Idx := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
def intPivot (r : Fin 12) : Matrix (Fin 6) (Fin 6) ℤ :=
  (intSeedMatrix r).submatrix anchor anchor
def invData : Array (Array (Array ℤ)) := #[#[#[30, 93, 21, 21, 93, 12], #[31, 6, 34, 69, 59, 95], #[42, 2, 91, 14, 10, 31], #[42, 10, 14, 91, 2, 31], #[31, 59, 69, 34, 6, 95], #[8, 89, 44, 44, 89, 35]], #[#[17, 4, 76, 33, 44, 74], #[24, 100, 15, 40, 93, 85], #[52, 15, 41, 95, 16, 100], #[33, 74, 100, 20, 40, 21], #[31, 97, 8, 19, 57, 24], #[10, 97, 25, 82, 12, 58]], #[#[84, 10, 35, 68, 56, 34], #[10, 41, 1, 73, 2, 51], #[90, 17, 72, 75, 27, 7], #[34, 87, 23, 0, 64, 62], #[43, 34, 27, 55, 20, 40], #[52, 78, 88, 53, 70, 59]], #[#[84, 56, 68, 35, 10, 34], #[43, 20, 55, 27, 34, 40], #[34, 64, 0, 23, 87, 62], #[90, 27, 75, 72, 17, 7], #[10, 2, 73, 1, 41, 51], #[52, 70, 53, 88, 78, 59]], #[#[17, 44, 33, 76, 4, 74], #[31, 57, 19, 8, 97, 24], #[33, 40, 20, 100, 74, 21], #[52, 16, 95, 41, 15, 100], #[24, 93, 40, 15, 100, 85], #[10, 12, 82, 25, 97, 58]], #[#[45, 39, 0, 0, 39, 81], #[39, 33, 6, 53, 28, 34], #[0, 6, 16, 65, 53, 56], #[0, 53, 65, 16, 6, 56], #[39, 28, 53, 6, 33, 34], #[81, 34, 56, 56, 34, 38]], #[#[20, 20, 6, 6, 20, 32], #[20, 70, 68, 69, 10, 29], #[6, 68, 39, 79, 69, 91], #[6, 69, 79, 39, 68, 91], #[20, 10, 69, 68, 70, 29], #[78, 77, 64, 64, 77, 21]], #[#[87, 55, 45, 45, 55, 19], #[25, 46, 91, 83, 79, 46], #[7, 28, 11, 31, 10, 72], #[7, 10, 31, 11, 28, 72], #[25, 79, 83, 91, 46, 46], #[70, 22, 68, 68, 22, 69]], #[#[11, 86, 60, 41, 54, 23], #[42, 20, 45, 8, 35, 89], #[34, 45, 67, 59, 16, 81], #[41, 26, 15, 89, 90, 86], #[38, 23, 74, 97, 79, 19], #[16, 8, 47, 73, 10, 68]], #[#[77, 46, 18, 28, 34, 11], #[46, 67, 97, 96, 41, 7], #[8, 88, 82, 74, 100, 32], #[79, 40, 82, 55, 27, 50], #[60, 7, 100, 49, 89, 81], #[71, 36, 24, 40, 86, 63]], #[#[77, 34, 28, 18, 46, 11], #[60, 89, 49, 100, 7, 81], #[79, 27, 55, 82, 40, 50], #[8, 100, 74, 82, 88, 32], #[46, 41, 96, 97, 67, 7], #[71, 86, 40, 24, 36, 63]], #[#[11, 54, 41, 60, 86, 23], #[38, 79, 97, 74, 23, 19], #[41, 90, 89, 15, 26, 86], #[34, 16, 59, 67, 45, 81], #[42, 35, 8, 45, 20, 89], #[16, 10, 73, 47, 8, 68]]]
def invPivot (r : Fin 12) : Matrix (Fin 6) (Fin 6) F :=
  fun i j => (((invData[r.val]!)[i.val]!)[j.val]! : ℤ)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem inv_pivot (r : Fin 12) :
    invPivot r * (intPivot r).map (Int.castRingHom F) = 1 := by
  have h : ∀ s : Fin 12, ∀ i j : Fin 6,
      (invPivot s * (intPivot s).map (Int.castRingHom F)) i j =
        (1 : Matrix (Fin 6) (Fin 6) F) i j := by
    intro s i j
    fin_cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel
  exact Matrix.ext (h r)
theorem int_pivot_cast_det_ne_zero (K : Type*) [Field K] [CharZero K] (r : Fin 12) :
    ((intPivot r).map (Int.castRingHom K)).det ≠ 0 := by
  apply castInt_det_ne_zero
  intro hz
  have h := congrArg Matrix.det (inv_pivot r)
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  exact zero_ne_one h

noncomputable def realPivot (r : Fin 12) : Matrix (Fin 6) (Fin 6) ℝ :=
  (projectiveFixture ℝ (affineSeedTape ℝ r)).submatrix anchor anchor

theorem real_pivot_det_ne_zero (r : Fin 12) : (realPivot r).det ≠ 0 := by
  have he : (intPivot r).map (Int.castRingHom ℝ) =
      realPivot r * diagonal (fun j => (den r (anchor j) : ℝ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hd : (den r (anchor j) : ℝ) ≠ 0 := by exact_mod_cast seedDen_ne_zero r (anchor j)
    by_cases h : i=j
    · subst j
      simp [intPivot, intSeedMatrix, realPivot, projectiveFixture, affineSeedTape, seedValue]
      field_simp
    · have h' : anchor i ≠ anchor j := fun hh => h (anchor.injective hh)
      simp [intPivot, intSeedMatrix, realPivot, projectiveFixture, affineSeedTape, h', Int.cast_mul]
  have hn := int_pivot_cast_det_ne_zero ℝ r
  rw [he,Matrix.det_mul] at hn
  exact fun h => hn (by rw [h,zero_mul])
#print axioms real_pivot_det_ne_zero
end AtlasCommonAnchor

open Matrix Set Filter
open scoped BigOperators Matrix Topology
namespace PSDCompletion.Sewing.Gauge
noncomputable section
set_option linter.unusedSectionVars false
variable {S I R K : Type*} [Fintype S] [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R]
theorem nearby_family_open (w : S→R→ℝ) (L : S→Factor I R) (U : S→Matrix I K ℝ)
    (sigma : I→ℝ) (o₀ : Edge I→ℝ)
    (hw : ∀s i,0<w s i) (hu : ∀s,(U s)ᵀ*toM (L s)=0) (hr : ∀s,RegularRows (U s))
    (h0 : ∀s,physicalData (w s) (L s)=o₀)
    (hi : Function.Injective (fun s => gram (w s) (L s)))
    (hk : ∀s,(gram (w s) (L s)).rank=Fintype.card R)
    (hs : ∀s i, gram (w s) (L s) i i<sigma i)
    (dim : Fintype.card I*Fintype.card R = Fintype.card (Edge I)+Fintype.card (Edge R))
    (O : Set (Matrix I I ℝ)) (hO : IsOpen O) (hOseed : ∀ s, gram (w s) (L s) ∈ O) :
    ∀ᶠ o in 𝓝 o₀, ∃ G : S→Matrix I I ℝ, Function.Injective G ∧
      ∀ s, (G s).PosSemidef ∧ (G s).rank = Fintype.card R ∧
        (∀ i, G s i i<sigma i) ∧ (∀ e : Edge I, G s e.1.1 e.1.2=o e) ∧ G s ∈ O := by
  classical
  let G := fun s => gram (w s) (L s)
  obtain ⟨V,hV,hdis⟩ := (Set.finite_range G).t2_separation
  have each (s : S) : ∀ᶠ o in 𝓝 o₀, ∃ A : Factor I R,
      gram (w s) A ∈ V (G s) ∧ (gram (w s) A).PosSemidef ∧
      (gram (w s) A).rank=Fintype.card R ∧ (∀i, gram (w s) A i i<sigma i) ∧
      gram (w s) A ∈ O ∧ physicalData (w s) A=o := by
    obtain ⟨C,hC⟩ := exists_mixer_of_rank _ _ (hk s)
    have cont : Continuous (fun A : Factor I R => gram (w s) A) := by
      apply continuous_pi; intro i; apply continuous_pi; intro j
      simp_rw [gram_apply]; fun_prop
    have hv : ∀ᶠ A in 𝓝 (L s), gram (w s) A ∈ V (G s) :=
      cont.continuousAt.preimage_mem_nhds ((hV (G s)).2.mem_nhds (hV (G s)).1)
    have hvO : ∀ᶠ A in 𝓝 (L s), gram (w s) A ∈ O :=
      cont.continuousAt.preimage_mem_nhds (hO.mem_nhds (hOseed s))
    have good := good_near (w s) C (L s) sigma (hw s) hC (hs s)
    let T : Set (Factor I R) := {A | gram (w s) A ∈ V (G s) ∧ (gram (w s) A).PosSemidef ∧
      (gram (w s) A).rank=Fintype.card R ∧ (∀i, gram (w s) A i i<sigma i) ∧ gram (w s) A ∈ O}
    have ht : T ∈ 𝓝 (L s) := by
      filter_upwards [hv, good, hvO] with A h1 h2 h3
      exact ⟨h1,h2.1,h2.2.1,h2.2.2,h3⟩
    have hc := locally_covers _ _ _ (hw s) hC (hu s) (hr s) dim ht
    rw [h0 s] at hc
    filter_upwards [hc] with o ho
    obtain ⟨A,hA,hAo⟩ := ho
    exact ⟨A,hA.1,hA.2.1,hA.2.2.1,hA.2.2.2.1,hA.2.2.2.2,hAo⟩
  filter_upwards [Filter.eventually_all.mpr each] with o ho
  choose A hA using ho
  refine ⟨fun s => gram (w s) (A s),?_,?_⟩
  · intro s t e
    by_contra hne
    have dis := hdis (Set.mem_range_self s) (Set.mem_range_self t) (fun he => hne (hi he))
    apply Set.disjoint_left.mp dis (hA s).1
    change gram (w s) (A s) = gram (w t) (A t) at e
    rw [e]; exact (hA t).1
  · intro s
    exact ⟨(hA s).2.1,(hA s).2.2.1,(hA s).2.2.2.1, fun e => congrFun (hA s).2.2.2.2.2 e,(hA s).2.2.2.2.1⟩
#print axioms nearby_family_open
end
end PSDCompletion.Sewing.Gauge
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4LiteralSeeds Matrix Filter Set
open scoped Matrix Topology
namespace AtlasK4RealChamber
open PSDCompletion.RatCert.Twelve PSDCompletion.RatCert.Twelve.OpenData PSDCompletion.Sewing.Gauge
theorem legacy_literal (s : Fin 12) :
    (Legacy.g s).real = projectiveFixture ℝ (affineSeedTape ℝ s) := by
  ext i j
  by_cases h : i = j
  · subst j
    simpa [projectiveFixture, affineSeedTape, AtlasK4SeedCalibration.fixture_diag] using legacy_seed_diag s i
  · rw [PSDCompletion.RatCert.Twelve.sameOff s 0 i j h]
    have hden : ((Legacy.g 0).den : ℝ) ≠ 0 := by exact_mod_cast (Legacy.g 0).pos.ne'
    simp only [projectiveFixture, affineSeedTape, Matrix.of_apply, mul_one, h, ite_false, add_zero,
      PSDCompletion.RatCert.Rep.real, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, legacy_off_entries _ _ h,
      Int.cast_mul, Int.cast_natCast]
    field_simp

theorem eventually_common_pivot (e : Fin 6 ↪ Idx)
    (hseed : ∀ s : Fin 12, ((Legacy.g s).real.submatrix e e).det ≠ 0) :
    ∀ᶠ y in 𝓝 center, (realPSD y 6).ncard = 12 ∧
      ∀ d ∈ realPSD y 6, (loadReal y + diagonal d).rank = 6 ∧
        (∀ i, d i < 13598512) ∧ ((loadReal y + diagonal d).submatrix e e).det ≠ 0 := by
  let O : Set (Matrix Idx Idx ℝ) := {M | (M.submatrix e e).det ≠ 0}
  have cont : Continuous (fun M : Matrix Idx Idx ℝ => M.submatrix e e) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (e j)).comp (continuous_apply (e i))
  have hO : IsOpen O := isOpen_ne_fun cont.matrix_det continuous_const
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
      ((loadReal y + diagonal (d s)).submatrix e e).det ≠ 0 := by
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
#print axioms eventually_common_pivot
#print axioms legacy_literal
end AtlasK4RealChamber

open Matrix
open scoped Matrix
namespace AtlasAnchored
theorem lower_pos_same_gram {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (L M : Matrix m (Fin n) ℝ)
    (hl : ∀ i j, i < j → L (e i) j = 0)
    (hm : ∀ i j, i < j → M (e i) j = 0)
    (hld : ∀ i, 0 < L (e i) i) (hmd : ∀ i, 0 < M (e i) i)
    (hG : L * Lᵀ = M * Mᵀ) : L = M := by
  have hcol : ∀ j : Fin n, ∀ i : m, L i j = M i j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hmul (i : m) : L i j * L (e j) j = M i j * M (e j) j := by
        have h := congrFun (congrFun hG i) (e j)
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
        have hz : (∑ k : Fin n, (L i k * L (e j) k - M i k * M (e j) k)) = 0 := by
          rw [Finset.sum_sub_distrib, h, sub_self]
        have hs : (∑ k : Fin n, (L i k * L (e j) k - M i k * M (e j) k)) =
            L i j * L (e j) j - M i j * M (e j) j := by
          apply Finset.sum_eq_single j
          · intro k hk hkj
            rcases lt_or_gt_of_ne hkj with hlt | hgt
            · rw [ih k hlt i, ih k hlt (e j), sub_self]
            · rw [hl j k hgt, hm j k hgt, mul_zero, mul_zero, sub_self]
          · simp
        linarith
      have hd : L (e j) j = M (e j) j := by
        have hh := hmul (e j)
        nlinarith [hld j, hmd j]
      intro i
      have h := hmul i
      rw [hd] at h
      exact mul_right_cancel₀ (ne_of_gt (hmd j)) h
  ext i j
  exact hcol j i
#print axioms lower_pos_same_gram

noncomputable def signNormalize {m : Type*} {n : ℕ} (e : Fin n ↪ m) (L : Matrix m (Fin n) ℝ) :
    Fin n → ℝ := fun j => if 0 < L (e j) j then 1 else -1

def flipColumns {m : Type*} {n : ℕ} (L : Matrix m (Fin n) ℝ)
    (s : Fin n → ℝ) : Matrix m (Fin n) ℝ := fun i j => s j * L i j

theorem signNormalize_sign {m : Type*} {n : ℕ} (e : Fin n ↪ m)
    (L : Matrix m (Fin n) ℝ) (j : Fin n) :
    signNormalize e L j = 1 ∨ signNormalize e L j = -1 := by
  unfold signNormalize
  split <;> simp_all

theorem flipColumns_gram {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (L : Matrix m (Fin n) ℝ) (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    flipColumns L s * (flipColumns L s)ᵀ = L * Lᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k hk
  change (s k * L i k) * (s k * L j k) = L i k * L j k
  rcases hs k with h | h <;> rw [h] <;> ring

theorem anchored_gram_iff_sign {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (L M : Matrix m (Fin n) ℝ)
    (hl : ∀ i j, i < j → L (e i) j = 0)
    (hm : ∀ i j, i < j → M (e i) j = 0)
    (hld : ∀ i, L (e i) i ≠ 0) (hmd : ∀ i, M (e i) i ≠ 0) :
    L * Lᵀ = M * Mᵀ ↔ ∃ s : Fin n → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧ M = flipColumns L s := by
  constructor
  · intro hG
    let s := signNormalize e L
    let t := signNormalize e M
    have hs (j : Fin n) : s j = 1 ∨ s j = -1 := signNormalize_sign e L j
    have ht (j : Fin n) : t j = 1 ∨ t j = -1 := signNormalize_sign e M j
    have hn : flipColumns L s = flipColumns M t := by
      apply lower_pos_same_gram e
      · intro i j hij
        simp [flipColumns, hl i j hij]
      · intro i j hij
        simp [flipColumns, hm i j hij]
      · intro i
        change (if 0 < L (e i) i then 1 else -1) * L (e i) i > 0
        split
        · rename_i hp
          simpa only [one_mul] using hp
        · rename_i hp
          simpa only [neg_one_mul] using neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) (hld i))
      · intro i
        change (if 0 < M (e i) i then 1 else -1) * M (e i) i > 0
        split
        · rename_i hp
          simpa only [one_mul] using hp
        · rename_i hp
          simpa only [neg_one_mul] using neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) (hmd i))
      · rw [flipColumns_gram L s hs, flipColumns_gram M t ht, hG]
    refine ⟨fun j => t j * s j, ?_, ?_⟩
    · intro j
      change t j * s j = 1 ∨ t j * s j = -1
      rcases hs j with h | h <;> rcases ht j with h' | h' <;> rw [h,h'] <;> norm_num
    · ext i j
      have h := congrFun (congrFun hn i) j
      change s j * L i j = t j * M i j at h
      change M i j = (t j * s j) * L i j
      rcases ht j with h' | h' <;> rw [h'] at h ⊢ <;> nlinarith
  · rintro ⟨s,hs,rfl⟩
    exact (flipColumns_gram L s hs).symm

theorem flipColumns_injective {m : Type*} {n : ℕ}
    (e : Fin n ↪ m) (L : Matrix m (Fin n) ℝ) (hd : ∀ i, L (e i) i ≠ 0) :
    Function.Injective (flipColumns L) := by
  intro s t h
  funext j
  have h' := congrFun (congrFun h (e j)) j
  change s j * L (e j) j = t j * L (e j) j at h'
  exact mul_right_cancel₀ (hd j) h'

#print axioms anchored_gram_iff_sign
#print axioms flipColumns_injective

theorem anchored_gram_card {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (L : Matrix m (Fin n) ℝ)
    (hl : ∀ i j, i < j → L (e i) j = 0)
    (hld : ∀ i, L (e i) i ≠ 0) :
    { M : Matrix m (Fin n) ℝ |
      (∀ i j, i < j → M (e i) j = 0) ∧
      (∀ i, M (e i) i ≠ 0) ∧ L * Lᵀ = M * Mᵀ }.ncard = 2^n := by
  classical
  let F : (Fin n → Bool) → Matrix m (Fin n) ℝ :=
    fun f => flipColumns L (fun j => if f j then 1 else -1)
  have hi : Function.Injective F := by
    intro b c hbc
    have hh := flipColumns_injective e L hld hbc
    funext j
    have h := congrFun hh j
    change (if b j then (1:ℝ) else -1) = (if c j then (1:ℝ) else -1) at h
    cases hb : b j <;> cases hc : c j <;> simp [hb,hc] at h ⊢ <;> norm_num at h
  have he : { M : Matrix m (Fin n) ℝ |
      (∀ i j, i < j → M (e i) j = 0) ∧
      (∀ i, M (e i) i ≠ 0) ∧ L * Lᵀ = M * Mᵀ } = Set.range F := by
    ext M
    constructor
    · rintro ⟨hm,hmd,hG⟩
      obtain ⟨s,hs,heq⟩ := (anchored_gram_iff_sign e L M hl hm hld hmd).mp hG
      refine ⟨fun j => decide (s j = 1),?_⟩
      rw [heq]
      change flipColumns L (fun j => if decide (s j = 1) then 1 else -1) = flipColumns L s
      apply congrArg (flipColumns L)
      funext j
      rcases hs j with h | h
      · simp [h]
      · norm_num [h]
    · rintro ⟨b,rfl⟩
      refine ⟨?_,?_,?_⟩
      · intro i j hij
        simp [F,flipColumns,hl i j hij]
      · intro i
        change (if b i then (1:ℝ) else -1) * L (e i) i ≠ 0
        cases b i <;> simp [hld i]
      · exact (flipColumns_gram L _ (fun j => by split <;> simp)).symm
  rw [he, Set.ncard_range_of_injective hi]
  simp

#print axioms anchored_gram_card
end AtlasAnchored
open Matrix InnerProductSpace
open scoped Matrix
namespace AtlasAnchoredExistence
theorem anchored_exists {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (L : Matrix m (Fin n) ℝ)
    (h : ((L * Lᵀ).submatrix e e).det ≠ 0) :
    ∃ M : Matrix m (Fin n) ℝ, M * Mᵀ = L * Lᵀ ∧
      (∀ i j, i < j → M (e i) j = 0) ∧ ∀ i, M (e i) i ≠ 0 := by
  let w : m → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (L i)
  let f : Fin n → EuclideanSpace ℝ (Fin n) := w ∘ e
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := gramSchmidtOrthonormalBasis hdim f
  let M : Matrix m (Fin n) ℝ := fun i j => inner ℝ (b j) (w i)
  have hgram : M * Mᵀ = L * Lᵀ := by
    ext i j
    change (∑ k : Fin n, inner ℝ (b k) (w i) * inner ℝ (b k) (w j)) = (L * Lᵀ) i j
    calc
      _ = ∑ k : Fin n, inner ℝ (w i) (b k) * inner ℝ (b k) (w j) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [real_inner_comm (b k) (w i)]
      _ = inner ℝ (w i) (w j) := b.sum_inner_mul_inner _ _
      _ = _ := by
        simp [w, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm, Matrix.mul_apply]
  have htri : ∀ i j, i < j → M (e i) j = 0 := by
    intro i j hij
    exact gramSchmidtOrthonormalBasis_inv_triangular hdim f hij
  refine ⟨M,hgram,htri,?_⟩
  have hp : ((M.submatrix e id) * (M.submatrix e id)ᵀ) = (L * Lᵀ).submatrix e e := by
    rw [← hgram]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,id_eq]
  have hd : (M.submatrix e id).det ≠ 0 := by
    intro hz
    apply h
    rw [← hp,Matrix.det_mul,hz,zero_mul]
  exact (Matrix.IsLowerTriangular.det_ne_zero_iff (show (M.submatrix e id).IsLowerTriangular from htri)).mp hd
#print axioms anchored_exists
end AtlasAnchoredExistence
namespace AtlasAnchored
open Set
open scoped Function
def anchoredFiber {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (A : Matrix m m ℝ) : Set (Matrix m (Fin n) ℝ) :=
  { M | (∀ i j, i < j → M (e i) j = 0) ∧ (∀ i, M (e i) i ≠ 0) ∧ A = M * Mᵀ }

theorem anchoredManyCard {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (e : Fin n ↪ m) (S : Set (Matrix m m ℝ)) (hf : S.Finite)
    (hex : ∀ A ∈ S, ∃ L : Matrix m (Fin n) ℝ, L * Lᵀ = A ∧ (A.submatrix e e).det ≠ 0) :
    (⋃ A ∈ S, anchoredFiber e A).ncard = S.ncard * 2^n := by
  classical
  let _ : Fintype S := hf.fintype
  have hX (A : S) : ∃ M : Matrix m (Fin n) ℝ,
      M * Mᵀ = A.val ∧ (∀ i j, i < j → M (e i) j = 0) ∧ ∀ i, M (e i) i ≠ 0 := by
    obtain ⟨L,hL,hp⟩ := hex A.val A.prop
    rw [← hL] at hp
    obtain ⟨M,hM,ht,hd⟩ := AtlasAnchoredExistence.anchored_exists e L hp
    exact ⟨M,hM.trans hL,ht,hd⟩
  choose M hM using hX
  let F : S × (Fin n → Bool) → Matrix m (Fin n) ℝ :=
    fun x => flipColumns (M x.1) (fun j => if x.2 j then 1 else -1)
  have hg (x : S × (Fin n → Bool)) : F x * (F x)ᵀ = x.1.val := by
    change flipColumns (M x.1) _ * (flipColumns (M x.1) _)ᵀ = _
    rw [flipColumns_gram, (hM x.1).1]
    intro j
    split <;> simp
  have hi : Function.Injective F := by
    rintro ⟨A,b⟩ ⟨B,c⟩ hh
    have hAB : A = B := Subtype.ext ((hg (A,b)).symm.trans ((congrArg (fun L => L * Lᵀ) hh).trans (hg (B,c))))
    subst B
    have hs := flipColumns_injective e (M A) (hM A).2.2 hh
    have hbc : b = c := by
      funext j
      have h := congrFun hs j
      change (if b j then (1:ℝ) else -1) = (if c j then (1:ℝ) else -1) at h
      cases hb : b j <;> cases hc : c j <;> simp [hb,hc] at h ⊢ <;> norm_num at h
    rw [hbc]
  have he : (⋃ A ∈ S, anchoredFiber e A) = Set.range F := by
    ext T
    constructor
    · intro HT
      obtain ⟨A,hA⟩ := Set.mem_iUnion.mp HT
      obtain ⟨hA',hT⟩ := Set.mem_iUnion.mp hA
      obtain ⟨ht,hd,hg'⟩ := hT
      let a : S := ⟨A,hA'⟩
      have hh : M a * (M a)ᵀ = T * Tᵀ := (hM a).1.trans hg'
      obtain ⟨s,hs,heq⟩ := (anchored_gram_iff_sign e (M a) T (hM a).2.1 ht (hM a).2.2 hd).mp hh
      refine ⟨(a,fun j => decide (s j = 1)),?_⟩
      rw [heq]
      change flipColumns (M a) (fun j => if decide (s j = 1) then 1 else -1) = flipColumns (M a) s
      apply congrArg (flipColumns (M a))
      funext j
      rcases hs j with h | h
      · simp [h]
      · norm_num [h]
    · rintro ⟨⟨A,b⟩,rfl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨A.val, Set.mem_iUnion.mpr ⟨A.prop,?_⟩⟩
      refine ⟨?_,?_,(hg (A,b)).symm⟩
      · intro i j hij
        simp [F,flipColumns,(hM A).2.1 i j hij]
      · intro i
        change (if b i then (1:ℝ) else -1) * M A (e i) i ≠ 0
        cases b i <;> simp [(hM A).2.2 i]
  rw [he,Set.ncard_range_of_injective hi,Nat.card_prod]
  simp
#print axioms anchoredManyCard
end AtlasAnchored
namespace AtlasAnchoredCovariance
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4RealChamber AtlasAnchored Matrix Filter Set
open scoped Matrix Topology
def anchoredCovariance (e : Fin 6 ↪ Idx) (y : OffDiag Idx → ℝ) (t : Idx → ℝ) :
    Set (Matrix Idx (Fin 6) ℝ) :=
  {L | (∀ i j, i < j → L (e i) j = 0) ∧ (∀ i, L (e i) i ≠ 0) ∧
      ∃ d : Idx → ℝ, L * Lᵀ = loadReal y + diagonal d ∧ ∀ i, 0 < t i - d i }

theorem covariance_anchored_count (e : Fin 6 ↪ Idx)
    (hevent : ∀ᶠ y in 𝓝 AtlasK4RealChamber.center, (realPSD y 6).ncard = 12 ∧
      ∀ d ∈ realPSD y 6, (loadReal y + diagonal d).rank = 6 ∧
        (∀ i, d i < 13598512) ∧ ((loadReal y + diagonal d).submatrix e e).det ≠ 0) :
    ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
      (AtlasK4RealChamber.center,fun _ => 13598513) ∈ V ∧
      ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
        (anchoredCovariance e w.1 w.2).ncard = 768 := by
  classical
  obtain ⟨U,hU0,hU,huc⟩ := mem_nhds_iff.mp hevent
  have hU1 : ∀ y ∈ U, (realPSD y 6).ncard=12 ∧
        ∀ d ∈ realPSD y 6, (loadReal y + diagonal d).rank=6 ∧ ∀ i, d i<13598512 :=
    fun y hy => ⟨(hU0 hy).1, fun d hd => ⟨((hU0 hy).2 d hd).1,((hU0 hy).2 d hd).2.1⟩⟩
  obtain ⟨V',_,_,hinc,hV⟩ := covariance_of_psd_chamber U hU huc hU1
  let W : Set (Idx → ℝ) := ⋂ i : Idx, { t | (13598512 : ℝ) < t i }
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hm (t : Idx → ℝ) : t ∈ W ↔ ∀ i, 13598512 < t i := by simp [W]
  refine ⟨U ×ˢ W,hU.prod hW,⟨huc,(hm _).2 (fun _ => by norm_num)⟩,?_⟩
  intro w hw
  have hy : w.1 ∈ U := hw.1
  have ht : ∀ i, 13598512 < w.2 i := (hm _).1 hw.2
  have hcov := hV w (hinc w.1 hy w.2 ht)
  refine ⟨hcov.1,?_⟩
  let f : (Idx → ℝ) → Matrix Idx Idx ℝ := fun d => loadReal w.1 + diagonal d
  let S := f '' covariancePSD w.1 w.2
  have hf : Function.Injective f := by
    intro d z h
    funext i
    have hh := congrFun (congrFun h i) i
    simpa [f] using hh
  have hcard : S.ncard = 12 := by
    rw [Set.ncard_image_of_injective _ hf]
    exact hcov.2.1
  have hfin : S.Finite := finite_of_ncard_ne_zero (by rw [hcard]; decide)
  have hex (A : Matrix Idx Idx ℝ) (hA : A ∈ S) :
      ∃ L : Matrix Idx (Fin 6) ℝ, L * Lᵀ = A ∧ (A.submatrix e e).det ≠ 0 := by
    rcases hA with ⟨d,hd,rfl⟩
    obtain ⟨L,hL,_⟩ := AtlasLoadingRotation.exists_rank_loading _ hd.1.1
    have hR : (f d).rank = 6 := (hcov.2.2 d hd).1
    let b : Fin 6 ≃ Fin (f d).rank := finCongr hR.symm
    let M : Matrix Idx (Fin 6) ℝ := L.submatrix id b
    have heq : M * Mᵀ = f d := calc
      M * Mᵀ = L * Lᵀ := by
        ext i j
        simp only [Matrix.mul_apply,Matrix.transpose_apply,M,Matrix.submatrix_apply,id_eq]
        exact Equiv.sum_comp b (fun k => L i k * L j k)
      _ = _ := hL
    exact ⟨M,heq,((hU0 hy).2 d hd.1).2.2⟩
  have hcount := anchoredManyCard e S hfin hex
  rw [hcard] at hcount
  have he : anchoredCovariance e w.1 w.2 = ⋃ A ∈ S, anchoredFiber e A := by
    ext L
    constructor
    · rintro ⟨htri,hdiag,d,hG,hres⟩
      have hd : d ∈ covariancePSD w.1 w.2 := by
        refine ⟨⟨?_,?_⟩,hres⟩
        · rw [← hG]
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_self_mul_conjTranspose L
        · rw [← hG,Matrix.rank_self_mul_transpose]
          simpa using Matrix.rank_le_card_width L
      refine mem_iUnion.mpr ⟨f d,mem_iUnion.mpr ⟨⟨d,hd,rfl⟩,?_⟩⟩
      exact ⟨htri,hdiag,hG.symm⟩
    · intro hL
      obtain ⟨A,hA⟩ := mem_iUnion.mp hL
      obtain ⟨hA',hF⟩ := mem_iUnion.mp hA
      obtain ⟨d,hd,rfl⟩ := hA'
      exact ⟨hF.1,hF.2.1,d,hF.2.2.symm,hd.2⟩
  rw [he,hcount]
  norm_num
#print axioms covariance_anchored_count
end AtlasAnchoredCovariance
namespace AtlasAnchoredCovariance
open Matrix Filter Set AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4RealChamber
open scoped Matrix Topology
/-- There is a full open covariance chamber with exactly 768 anchored real
six-factor loading/uniqueness decompositions (nonzero anchor diagonal, structural
upper-triangular zeros, no extra constraint on all other permitted entries). -/
theorem covariance_exact_768_anchored :
    ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
      (AtlasK4RealChamber.center,fun _ => 13598513) ∈ V ∧
      ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
        (anchoredCovariance AtlasCommonAnchor.anchor w.1 w.2).ncard = 768 :=
  covariance_anchored_count AtlasCommonAnchor.anchor
    (eventually_common_pivot AtlasCommonAnchor.anchor (fun s => by
      rw [legacy_literal s]
      exact AtlasCommonAnchor.real_pivot_det_ne_zero s))
#print axioms covariance_exact_768_anchored
end AtlasAnchoredCovariance
