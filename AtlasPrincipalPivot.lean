module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

namespace AtlasFlagship
open Matrix LinearMap Set Submodule
open scoped Matrix BigOperators

/-- A symmetric matrix over any field admits an invertible principal block of
its full rank. Choose a basis from the columns; symmetry makes the same indices
span the row space. This avoids diagonal-pivot induction and covers alternating
or hyperbolic blocks, including vanishing diagonal and characteristic two. -/
theorem exists_principal_pivot_of_rank {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (M : Matrix ι ι K) (hs : M.IsSymm) :
    ∃ p : Fin M.rank ↪ ι, (M.submatrix p p).det ≠ 0 := by
  classical
  have hqall : ∃ q : Fin M.rank → (ι → K),
      (∀ i, q i ∈ Set.range M.col) ∧
        Submodule.span K (Set.range q) = Submodule.span K (Set.range M.col) ∧
        LinearIndependent K q := by
    rw [Matrix.rank_eq_finrank_span_cols M]
    exact Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  obtain ⟨q,hq,hspan,hli⟩ := hqall
  choose p hp using hq
  have hpInj : Function.Injective p := by
    intro i j hij
    apply hli.injective
    rw [← hp i, ← hp j, hij]
  let pe : Fin M.rank ↪ ι := ⟨p,hpInj⟩
  let B := M.submatrix p p
  let C := M.submatrix _root_.id p
  have hC : Function.Injective C.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    have he : C.col = q := by
      funext i j
      exact congrFun (hp i) j
    rwa [he]
  have hB : Function.Injective B.mulVec := by
    suffices hB' : Function.Injective B.mulVecLin from hB'
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    let g : (ι → K) →ₗ[K] K := ∑ i : Fin M.rank, z i • LinearMap.proj (p i)
    have hge (i : ι) : g (M.col i) = (C *ᵥ z) i := by
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Matrix.col_apply, Matrix.mulVec, dotProduct, C, Matrix.submatrix_apply, id_eq, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hs.apply i (p j),mul_comm]
    have hzB (i : Fin M.rank) : (C *ᵥ z) (p i) = 0 :=
      congrFun hz i
    have hmem : Submodule.span K (Set.range q) ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change g (q i) = 0
      rw [← hp i,hge,hzB]
    have hzC : C *ᵥ z = 0 := by
      funext i
      have hi : M.col i ∈ Submodule.span K (Set.range q) := by
        rw [hspan]
        exact Submodule.subset_span ⟨i,rfl⟩
      exact (hge i).symm.trans (hmem hi)
    exact hC (hzC.trans (Matrix.mulVec_zero C).symm)
  exact ⟨pe, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hB))⟩

/-- A full chart ordering suitable for bordered equations: pivot coordinates first,
complement second. The pivot determinant is nonzero at exact rank. -/
theorem exists_ordered_principal_pivot_of_rank
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (M : Matrix ι ι K) (hs : M.IsSymm) (r k : ℕ)
    (hr : M.rank = r) (hc : Fintype.card ι = r + k) :
    ∃ e : Fin r ⊕ Fin k ≃ ι, (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det ≠ 0 := by
  classical
  subst r
  obtain ⟨p,hp⟩ := exists_principal_pivot_of_rank M hs
  let s : Set ι := Set.range p
  let ep : Fin M.rank ≃ s := Equiv.ofInjective p p.injective
  have hsc : Fintype.card s = M.rank := by
    simpa using (Fintype.card_congr ep).symm
  have hcc : Fintype.card ↥sᶜ = k := by
    change Fintype.card {i // ¬ i ∈ s} = k
    rw [Fintype.card_subtype_compl, hsc, hc, Nat.add_sub_cancel_left]
  let ec : Fin k ≃ ↥(sᶜ) := (Fintype.equivFinOfCardEq hcc).symm
  let e : Fin M.rank ⊕ Fin k ≃ ι := (Equiv.sumCongr ep ec).trans (Equiv.Set.sumCompl s)
  refine ⟨e,?_⟩
  have he : (e ∘ Sum.inl) = p := by
    funext i
    rfl
  rwa [he]

end AtlasFlagship

#print axioms AtlasFlagship.exists_principal_pivot_of_rank

#print axioms AtlasFlagship.exists_ordered_principal_pivot_of_rank
