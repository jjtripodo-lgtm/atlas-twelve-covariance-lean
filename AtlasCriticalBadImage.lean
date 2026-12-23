module

public import AtlasCriticalRegularityPolynomial
public import AtlasCriticalImageElimination

@[expose] public section

namespace AtlasGraphSym
open Matrix Algebra Cardinal
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- A rank-exact chart with a singular diagonal normal map projects to a proper
algebraic hypersurface in the observed data at the critical size. A single
equation works for all principal pivot orderings; each summand genuinely uses a
nonzero determinant polynomial on that chart. -/
theorem critical_singular_normal_observed_hypersurface (r k m : ℕ)
    (er : UpperPair k ≃ Fin r) (hm : m = (r+k).choose 2) (u v : Fin m → ι) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ (M : Matrix ι ι K) (_hs : M.IsSymm) (_hr : M.rank = r)
        (E : Fin r ⊕ Fin k ≃ ι),
        let A := M.submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
        let B := M.submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
        A.det ≠ 0 →
        (normalCoordinateMatrix k (numeratorFrame r k er A B)).det = 0 →
        MvPolynomial.eval (fun j => M (u j) (v j)) p = 0 := by
  classical
  let I := Fin r ⊕ Fin k ≃ ι
  let S := PivotRing K r k
  let f (E : I) (j : Fin m) : S :=
    genericRankChart K r k (E.symm (u j)) (E.symm (v j))
  let b : S := algebraMap (PivotPoly K r k) S (genericNormalDet (K := K) r k er)
  have hb : b ≠ 0 := by
    intro hz
    exact genericNormalDet_ne_zero r k er
      ((pivotRing_algebraMap_injective K r k) (by simpa [b] using hz))
  have hk : (k+1).choose 2 = r+k := by
    have hh := criticalRows_card k
    have hq : Fintype.card (UpperPair k) = r := by simpa using Fintype.card_congr er
    simpa [KernelRows, hq] using hh.symm
  have hd : trdeg K S ≤ (m : Cardinal) := by
    change trdeg K (PivotRing K r k) ≤ _
    rw [pivotRing_trdeg]
    have h := pivotVars_plus_defect r k
    have hs : ((r+k)+1).choose 2 = r+k+m := by
      rw [Nat.choose_succ_succ' (r+k) 1, Nat.choose_one_right, hm]
    have hd' : Fintype.card (PivotVars r k) = m := by omega
    rw [hd']
  let : NoZeroDivisors S :=
    IsLocalization.noZeroDivisors (Submonoid.powers (pivotDet K r k))
  have charts (E : I) := AtlasGraph.equal_dim_bad_image_hypersurface (f E) hd b hb
  choose p hp he using charts
  refine ⟨∏ E : I, p E,Finset.prod_ne_zero_iff.mpr (fun E _ => hp E),?_⟩
  intro M hs hr E A B hA hb
  let D := M.submatrix (E ∘ Sum.inr) (E ∘ Sum.inr)
  have hAs : A.IsSymm := by
    apply Matrix.ext
    intro i j
    exact hs.apply _ _
  have hN : fromBlocks A B Bᵀ D = M.submatrix E E := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · exact hs.apply _ _
    · rfl
  have hrN : (fromBlocks A B Bᵀ D).rank = r := by
    rw [hN, Matrix.rank_submatrix, hr]
  let a := pivotSpecialize K r k A B hAs hA
  have hb' : a b = 0 := by
    change pivotSpecialize K r k A B hAs hA (algebraMap _ _
      (genericNormalDet (K := K) r k er)) = 0
    rw [pivotSpecialize_apply,genericNormalDet_specializes]
    exact hb
  have hpt : (genericRankChart K r k).map a = M.submatrix E E :=
    ((exactRankOnPivot_iff K r k A B hAs D hA).mp hrN).trans hN
  have hcoord : (fun j => M (u j) (v j)) = fun j => a (f E j) := by
    funext j
    have hh := (congrFun (congrFun hpt (E.symm (u j))) (E.symm (v j))).symm
    simpa [f] using hh
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ E) (by rw [hcoord]; exact he E a hb')

end AtlasGraphSym
#print axioms AtlasGraphSym.critical_singular_normal_observed_hypersurface
