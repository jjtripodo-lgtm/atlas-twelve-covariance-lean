module

public import AtlasComplexCriticalGenericFiber
public import AtlasComplexDiagonalDataBranch
public import AtlasProjectiveFiberCountTransport
public import AtlasGenericConnected
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

namespace AtlasGraphSym
open Matrix Set Filter
open scoped Matrix Topology
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def offDiagLoad (y : OffDiag ι → ℂ) : Matrix ι ι ℂ := fun i j =>
  if h : ¬(Sym2.mk i j).IsDiag then y ⟨Sym2.mk i j,h⟩ else 0

omit [Fintype ι] in
theorem offDiagLoad_symm (y : OffDiag ι → ℂ) : (offDiagLoad y).IsSymm := by
  apply Matrix.ext
  intro i j
  change (if h : ¬(Sym2.mk j i).IsDiag then y ⟨Sym2.mk j i,h⟩ else 0) =
    (if h : ¬(Sym2.mk i j).IsDiag then y ⟨Sym2.mk i j,h⟩ else 0)
  rw [Sym2.eq_swap]

omit [Fintype ι] in
theorem offDiagLoad_data (y : OffDiag ι → ℂ) : offDiagData (offDiagLoad y) (offDiagLoad_symm y) = y := by
  funext q
  obtain ⟨i,j,hij⟩ := Sym2.exists.mp (show ∃ s : Sym2 ι, s = q.val from ⟨_,rfl⟩)
  unfold offDiagData
  rw [← hij,Sym2.lift_mk]
  have hq : ¬(Sym2.mk i j).IsDiag := fun h => q.property (hij ▸ h)
  change (if h : ¬(Sym2.mk i j).IsDiag then y ⟨Sym2.mk i j,h⟩ else 0) = y q
  rw [dite_eq_left hq]
  exact congrArg y (Subtype.ext hij)

noncomputable def offDiagLoadCLM : (OffDiag ι → ℂ) →L[ℂ] (ι → ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := offDiagLoad
      map_add' := by
        intro x y; funext i j
        change offDiagLoad (x+y) i j = offDiagLoad x i j + offDiagLoad y i j
        by_cases h : i = j <;> simp [offDiagLoad,h]
      map_smul' := by
        intro c x; funext i j
        change offDiagLoad (c • x) i j = c * offDiagLoad x i j
        by_cases h : i = j <;> simp [offDiagLoad,h] }

/-- The generic critical complex diagonal-completion count is not only finite
pointwise; it is a single constant on one nonempty Zariski-open data locus. -/
theorem generic_critical_complex_count_constant (n k : ℕ)
    (hc : Fintype.card ι = n) (hn : n = (k+1).choose 2) (hk : k+1 ≤ n) :
    ∃ (p : MvPolynomial (OffDiag ι) ℂ) (N : ℕ), p ≠ 0 ∧
      ∀ y : OffDiag ι → ℂ, MvPolynomial.eval y p ≠ 0 →
        (affineDiagonalFiber (offDiagLoad y) (n-k)).ncard = N := by
  classical
  obtain ⟨er,p₁,hp₁,_,hgen⟩ := generic_critical_complex_diagonal_fiber (ι := ι) n k hc hn hk
  have hk' : k ≤ n := by omega
  obtain ⟨p₂,hp₂,hfree⟩ := critical_boundary_no_infinite_tape_polynomial (ι := ι) n k hc hn hk'
  let p := p₁*p₂
  have hp : p ≠ 0 := mul_ne_zero hp₁ hp₂
  let G := {y : OffDiag ι → ℂ | MvPolynomial.eval y p ≠ 0}
  have hG : IsOpen G :=
    isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval p)
  have hnon : G.Nonempty := by
    by_contra h
    apply hp
    apply MvPolynomial.funext
    intro y
    have hy : ¬ MvPolynomial.eval y p ≠ 0 := fun hy => h ⟨y,hy⟩
    simpa using hy
  have hcon : IsPreconnected G := (IsPathConnected.isConnected (AtlasFlagship.complex_nonvanishing_pathConnected p hnon)).isPreconnected
  have hg₁ {y : OffDiag ι → ℂ} (hy : y ∈ G) :
      MvPolynomial.eval (offDiagData (offDiagLoad y) (offDiagLoad_symm y)) p₁ ≠ 0 := by
    rw [offDiagLoad_data]
    intro hz
    apply hy
    simp [p,hz]
  have hg₂ {y : OffDiag ι → ℂ} (hy : y ∈ G) :
      MvPolynomial.eval (offDiagData (offDiagLoad y) (offDiagLoad_symm y)) p₂ ≠ 0 := by
    rw [offDiagLoad_data]
    intro hz
    apply hy
    simp [p,hz]
  have hbranch (y : OffDiag ι → ℂ) (hy : y ∈ G)
      (d : ι → ℂ) (hd : d ∈ affineDiagonalFiber (offDiagLoad y) (n-k)) :
      ∃ ψ : (OffDiag ι → ℂ) → (ι → ℂ), ψ y = d ∧ ContinuousAt ψ y ∧
        (∀ᶠ v in 𝓝 y, ψ v ∈ affineDiagonalFiber (offDiagLoad v) (n-k)) ∧
        (∀ᶠ z in 𝓝 (y,d), z.2 ∈ affineDiagonalFiber (offDiagLoad z.1) (n-k) → ψ z.1 = z.2) := by
    have hdata := hgen (offDiagLoad y) (offDiagLoad_symm y) (hg₁ hy)
    have hrank := (hdata.2.2 d hd).1
    have hreg := (hdata.2.2 d hd).2
    have hXs : (offDiagLoad y + diagonal d).IsSymm := by
      change (offDiagLoad y + diagonal d)ᵀ = _
      rw [transpose_add,(offDiagLoad_symm y).eq,diagonal_transpose]
    obtain ⟨E,hA⟩ := AtlasFlagship.exists_ordered_principal_pivot_of_rank
      (offDiagLoad y+diagonal d) hXs (n-k) k hrank (hc.trans (Nat.sub_add_cancel hk').symm)
    obtain ⟨ψ,hψ,hψc,hsol,huniq⟩ := complex_diagonal_data_branch (offDiagLoadCLM (ι := ι))
      offDiagLoad_symm (n-k) k er y d E hrank hA (hreg E hA)
    refine ⟨ψ,hψ,hψc,hsol.mono (fun _ h => h.le),?_⟩
    have hnear : ∀ᶠ z : (OffDiag ι → ℂ) × (ι → ℂ) in 𝓝 (y,d), z.1 ∈ G :=
      continuous_fst.continuousAt.tendsto.eventually (hG.mem_nhds hy)
    filter_upwards [huniq,hnear] with z hz hgood hzr
    have hRank := ((hgen (offDiagLoad z.1) (offDiagLoad_symm z.1) (hg₁ hgood)).2.2 z.2 hzr).1
    exact hz hRank
  have hconst := affine_diagonal_count_constant_of_no_boundary_and_sheets
    (M := offDiagLoad) (offDiagLoadCLM (ι := ι)).continuous (n-k) G hG hcon
    (fun y hy => hfree (offDiagLoad y) (offDiagLoad_symm y) (hg₂ hy)) hbranch
  obtain ⟨y₀,hy₀⟩ := hnon
  refine ⟨p,(affineDiagonalFiber (offDiagLoad y₀) (n-k)).ncard,hp,?_⟩
  intro y hy
  exact hconst y hy y₀ hy₀

end AtlasGraphSym
#print axioms AtlasGraphSym.generic_critical_complex_count_constant
