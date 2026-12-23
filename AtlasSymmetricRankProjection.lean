module

public import AtlasSymmetricRankIncidenceChart
public import AtlasPrincipalPivot

@[expose] public section

namespace AtlasGraphSym
open Matrix Algebra Cardinal
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Every exact-rank symmetric point is an actual specialization of one of the
ordered principal-pivot charts, including in characteristic two. -/
theorem symmetric_point_in_pivot_chart (r k : ℕ) (hc : Fintype.card ι = r+k)
    (M : Matrix ι ι K) (hs : M.IsSymm) (hr : M.rank = r) :
    ∃ e : Fin r ⊕ Fin k ≃ ι, ∃ a : PivotRing K r k →ₐ[K] K,
      M = ((genericRankChart K r k).map a).submatrix e.symm e.symm := by
  obtain ⟨e,he⟩ := AtlasFlagship.exists_ordered_principal_pivot_of_rank M hs r k hr hc
  let N := M.submatrix e e
  let A := N.toBlocks₁₁
  let B := N.toBlocks₁₂
  let D := N.toBlocks₂₂
  have hA : A.IsSymm := by
    apply Matrix.ext
    intro i j
    exact hs.apply _ _
  have hdet : A.det ≠ 0 := he
  have hC : N.toBlocks₂₁ = Bᵀ := by
    apply Matrix.ext
    intro i j
    exact hs.apply _ _
  have hN : fromBlocks A B Bᵀ D = N := by
    rw [← hC]
    exact fromBlocks_toBlocks _
  have hrN : (fromBlocks A B Bᵀ D).rank = r := by
    rw [hN, show N = M.submatrix e e from rfl, Matrix.rank_submatrix, hr]
  refine ⟨e, pivotSpecialize K r k A B hA hdet, ?_⟩
  rw [(exactRankOnPivot_iff K r k A B hA D hdet).mp hrN, hN]
  apply Matrix.ext
  intro i j
  simp [N]

/-- Projection is to the named matrix entries, not to the symmetric ambient
space. In particular the coordinate pairs can be exactly the observed mask. -/
theorem observed_exact_rank_hypersurface (r k m : ℕ)
    (hc : Fintype.card ι = r+k)
    (hd : (r+1).choose 2 + r*k < m) (u v : Fin m → ι) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ M : Matrix ι ι K, M.IsSymm → M.rank = r →
        MvPolynomial.eval (fun j => M (u j) (v j)) p = 0 := by
  classical
  let S (_ : Fin r ⊕ Fin k ≃ ι) := PivotRing K r k
  let f (e : Fin r ⊕ Fin k ≃ ι) (j : Fin m) : S e :=
    genericRankChart K r k (e.symm (u j)) (e.symm (v j))
  have hd' (e : Fin r ⊕ Fin k ≃ ι) : trdeg K (S e) < (m : Cardinal) := by
    change trdeg K (PivotRing K r k) < _
    rw [pivotRing_trdeg]
    have hc' : Fintype.card (PivotVars r k) = (r+1).choose 2 + r*k := by
      simp [PivotVars, Sym2.card]
    rw [hc']
    exact_mod_cast hd
  obtain ⟨p,hp,he⟩ := AtlasGraph.finite_low_trdeg_images_in_hypersurface S f hd'
  refine ⟨p,hp,?_⟩
  intro M hs hr
  obtain ⟨e,a,ha⟩ := symmetric_point_in_pivot_chart r k hc M hs hr
  rw [ha]
  exact he e a

/-- The rank-at-most observable image lies in one proper algebraic hypersurface
when the observed data has strictly more coordinates than the top-rank stratum. -/
theorem observed_rank_at_most_hypersurface (n R m : ℕ)
    (hc : Fintype.card ι = n) (hR : R ≤ n)
    (hd : (R+1).choose 2 + R*(n-R) < m) (u v : Fin m → ι) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ M : Matrix ι ι K, M.IsSymm → M.rank ≤ R →
        MvPolynomial.eval (fun j => M (u j) (v j)) p = 0 := by
  classical
  have dimSum (r : ℕ) (hr : r ≤ n) :
      (r+1).choose 2 + r*(n-r) + (n-r+1).choose 2 = (n+1).choose 2 := by
    have h := pivotVars_plus_defect r (n-r)
    simpa [PivotVars, Sym2.card, Nat.add_sub_of_le hr] using h
  have hdim (r : Fin (R+1)) : (r.val+1).choose 2 + r.val*(n-r.val) < m := by
    have hr : r.val ≤ R := Nat.le_of_lt_succ r.isLt
    have hh := dimSum r.val (hr.trans hR)
    have htop := dimSum R hR
    have hmono : (n-R+1).choose 2 ≤ (n-r.val+1).choose 2 :=
      Nat.choose_le_choose 2 (Nat.add_le_add_right (Nat.sub_le_sub_left hr n) 1)
    omega
  have charts (r : Fin (R+1)) :=
    observed_exact_rank_hypersurface (K := K) r.val (n-r.val) m
      (hc.trans (Nat.add_sub_of_le ((Nat.le_of_lt_succ r.isLt).trans hR)).symm)
      (hdim r) u v
  choose p hp he using charts
  refine ⟨∏ r, p r, Finset.prod_ne_zero_iff.mpr (fun r _ => hp r), ?_⟩
  intro M hs hr
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨M.rank, Nat.lt_succ_of_le hr⟩ : Fin (R+1)))
    (he _ M hs rfl)

/-- The actual independent off-diagonal coordinates on the critical triangular
slice exclude every strictly lower rank, generically. -/
theorem critical_offdiag_lower_rank_hypersurface (n k : ℕ)
    (hc : Fintype.card ι = n) (hn : n = (k+1).choose 2) (hk : k+1 ≤ n) :
    ∃ (q : Fin (n.choose 2) ≃ {s : Sym2 ι // ¬s.IsDiag})
      (p : MvPolynomial (Fin (n.choose 2)) K), p ≠ 0 ∧
      ∀ M : Matrix ι ι K, ∀ hs : M.IsSymm, M.rank < n-k →
        MvPolynomial.eval (fun j => Sym2.lift
          ⟨fun i l => M i l, fun i l => (hs.apply i l).symm⟩ (q j).val) p = 0 := by
  classical
  let R := n-(k+1)
  have hR : R ≤ n := Nat.sub_le _ _
  have hcor : n-R = k+1 := by omega
  have hdim : (R+1).choose 2 + R*(n-R) < n.choose 2 := by
    have h := pivotVars_plus_defect R (n-R)
    have hs : (R+1).choose 2 + R*(n-R) + (n-R+1).choose 2 = (n+1).choose 2 := by
      simpa [PivotVars, Sym2.card, Nat.add_sub_of_le hR] using h
    have hbot : (n-R+1).choose 2 = (k+1) + n := by
      rw [hcor, Nat.choose_succ_succ' (k+1) 1, Nat.choose_one_right, ← hn]
    have hamb : (n+1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    have hsum := hs.trans hamb
    rw [hbot] at hsum
    omega
  have hcard : Fintype.card {s : Sym2 ι // ¬s.IsDiag} = n.choose 2 := by
    rw [Sym2.card_subtype_not_diag, hc]
  let q := (Fintype.equivFinOfCardEq hcard).symm
  choose u v huv using fun j => Sym2.exists.mp (show ∃ s : Sym2 ι, s = (q j).val from ⟨_, rfl⟩)
  obtain ⟨p,hp,he⟩ := observed_rank_at_most_hypersurface (K := K) n R (n.choose 2) hc hR hdim u v
  refine ⟨q,p,hp,?_⟩
  intro M hs hr
  have ht : (fun j => Sym2.lift
      ⟨fun i l => M i l, fun i l => (hs.apply i l).symm⟩ (q j).val) = fun j => M (u j) (v j) := by
    funext j
    rw [← huv j, Sym2.lift_mk]
  rw [ht]
  exact he M hs (by omega)

end AtlasGraphSym
#print axioms AtlasGraphSym.symmetric_point_in_pivot_chart
#print axioms AtlasGraphSym.observed_exact_rank_hypersurface
#print axioms AtlasGraphSym.observed_rank_at_most_hypersurface
#print axioms AtlasGraphSym.critical_offdiag_lower_rank_hypersurface
