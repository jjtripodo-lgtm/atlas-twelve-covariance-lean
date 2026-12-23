module

public import AtlasComplexGenericConstantCount
public import AtlasComplexPolynomialDensity

@[expose] public section

namespace AtlasGraphSym
open Matrix Set Filter
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem offDiagLoad_restore (M : Matrix ι ι ℂ) (hs : M.IsSymm) :
    offDiagLoad (offDiagData M hs) + diagonal (fun i => M i i) = M := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [offDiagLoad]
  · change (if h' : ¬(Sym2.mk i j).IsDiag then offDiagData M hs ⟨Sym2.mk i j,h'⟩ else 0)
      + diagonal (fun i => M i i) i j = M i j
    rw [dite_eq_left (fun h' => h (Sym2.mk_isDiag_iff.mp h')), Matrix.diagonal_apply_ne _ h,
      add_zero]
    simp [offDiagData,Sym2.lift_mk]

/-- The explicit identity-pivot regular completion yields an open set of observed
data admitting an affine completion. Thus a good completion exists for every
nonzero polynomial restriction after taking a point in that open intersection. -/
theorem exists_good_affine_completion_at_critical (n k : ℕ)
    (hc : Fintype.card ι = n) (hn : n = (k+1).choose 2) (hk : k ≤ n)
    (p : MvPolynomial (OffDiag ι) ℂ) (hp : p ≠ 0) :
    ∃ y : OffDiag ι → ℂ, MvPolynomial.eval y p ≠ 0 ∧
      (affineDiagonalFiber (offDiagLoad y) (n-k)).Nonempty := by
  classical
  have hn' : n = k + k.choose 2 := by rwa [Nat.choose_succ_succ' k 1, Nat.choose_one_right] at hn
  have hr' : Fintype.card (UpperPair k) = n-k := by rw [upperPair_card]; omega
  have hcard : Fintype.card (KernelRows k) = Fintype.card ι :=
    (criticalRows_card k).trans (hn.symm.trans hc.symm)
  let q : KernelRows k ≃ ι := Fintype.equivOfCardEq hcard
  let er : UpperPair k ≃ Fin (n-k) := Fintype.equivFinOfCardEq hr'
  let Q := criticalPivotRowEquiv er
  let E := Q.symm.trans q
  let X : Matrix ι ι ℂ := (criticalRankPoint k).submatrix q.symm q.symm
  have hX : X.IsSymm := (criticalRankPoint_isSymm k).submatrix _
  let y := offDiagData X hX
  let d := fun i => X i i
  have hRestore : offDiagLoad y + diagonal d = X := offDiagLoad_restore X hX
  have hr : (offDiagLoad y + diagonal d).rank = n-k := by
    rw [hRestore, show X = (criticalRankPoint k).submatrix q.symm q.symm from rfl,
      Matrix.rank_submatrix,criticalRankPoint_rank,hr']
  let A := X.submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
  let B := X.submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
  have heL (i : Fin (n-k)) : q.symm (E (.inl i)) = .inl (er.symm i) := by simp [E,Q,criticalPivotRowEquiv]
  have heR (i : Fin k) : q.symm (E (.inr i)) = .inr i := by simp [E,Q,criticalPivotRowEquiv]
  have hA : A = 1 := by
    apply Matrix.ext
    intro i j
    change criticalRankPoint k (q.symm (E (.inl i))) (q.symm (E (.inl j))) = _
    rw [heL,heL]
    change (1 : Matrix (UpperPair k) (UpperPair k) ℂ) (er.symm i) (er.symm j) = _
    simp [Matrix.one_apply,er.symm.injective.eq_iff]
  have hB (i : Fin (n-k)) (j : Fin k) : B i j = -pairRow k (er.symm i) j := by
    change criticalRankPoint k (q.symm (E (.inl i))) (q.symm (E (.inr j))) = _
    rw [heL,heR]
    rfl
  have hQ : numeratorFrame (n-k) k er A B = criticalFrame k := by
    rw [hA]
    apply Matrix.ext
    intro p i
    cases p with
    | inl p =>
      change (-( (1 : Matrix (Fin (n-k)) (Fin (n-k)) ℂ).adjugate * B)) (er p) i = pairRow k p i
      rw [Matrix.adjugate_one,Matrix.one_mul B]
      change -(B (er p) i) = _
      rw [hB,Equiv.symm_apply_apply,neg_neg]
    | inr p =>
      simp [numeratorFrame,criticalFrame]
  have hA' : A.det ≠ 0 := by rw [hA]; simp
  have hJ : (normalCoordinateMatrix k (numeratorFrame (n-k) k er A B)).det ≠ 0 := by
    rw [hQ]; exact criticalNormalCoordinate_det_ne_zero k
  have hA0 : (Matrix.submatrix (offDiagLoad y+diagonal d) (E ∘ Sum.inl) (E ∘ Sum.inl)).det ≠ 0 :=
    by rw [hRestore]; exact hA'
  have hJ0 : (normalCoordinateMatrix k (numeratorFrame (n-k) k er
      ((offDiagLoad y+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl))
      ((offDiagLoad y+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)))).det ≠ 0 :=
    by rw [hRestore]; exact hJ
  obtain ⟨ψ,_,_,hsol,_⟩ := complex_diagonal_data_branch (offDiagLoadCLM (ι := ι))
    offDiagLoad_symm (n-k) k er y d E hr hA0 hJ0
  have hdense := AtlasFlagship.complex_nonvanishing_dense p hp
  have hgood := mem_closure_iff_frequently.mp (hdense y)
  obtain ⟨v,hv,hrv⟩ := (hgood.and_eventually hsol).exists
  exact ⟨v,hv,⟨ψ v,hrv.le⟩⟩

/-- Generic critical complex diagonal completion has a finite, positive and
constant count. This theorem does not evaluate the integer. -/
theorem generic_critical_complex_positive_count (n k : ℕ)
    (hc : Fintype.card ι = n) (hn : n = (k+1).choose 2) (hk : k+1 ≤ n) :
    ∃ (p : MvPolynomial (OffDiag ι) ℂ) (N : ℕ), p ≠ 0 ∧ 0 < N ∧
      ∀ y : OffDiag ι → ℂ, MvPolynomial.eval y p ≠ 0 →
        (affineDiagonalFiber (offDiagLoad y) (n-k)).Finite ∧
        (affineDiagonalFiber (offDiagLoad y) (n-k)).ncard = N := by
  obtain ⟨p₁,N,hp₁,hcount⟩ := generic_critical_complex_count_constant (ι := ι) n k hc hn hk
  obtain ⟨_,p₂,hp₂,_,hfin⟩ := generic_critical_complex_diagonal_fiber (ι := ι) n k hc hn hk
  let p := p₁*p₂
  have hp : p ≠ 0 := mul_ne_zero hp₁ hp₂
  have hleft (y : OffDiag ι → ℂ) (hy : MvPolynomial.eval y p ≠ 0) :
      MvPolynomial.eval y p₁ ≠ 0 := fun hz => hy (by simp [p,hz])
  have hright (y : OffDiag ι → ℂ) (hy : MvPolynomial.eval y p ≠ 0) :
      MvPolynomial.eval (offDiagData (offDiagLoad y) (offDiagLoad_symm y)) p₂ ≠ 0 := by
    rw [offDiagLoad_data]
    exact fun hz => hy (by simp [p,hz])
  obtain ⟨y,hy,hyNe⟩ := exists_good_affine_completion_at_critical n k hc hn (by omega) p hp
  have hyFin := (hfin _ _ (hright y hy)).2.1
  have hN : 0 < N := (hcount y (hleft y hy)) ▸ hyNe.ncard_pos hyFin
  refine ⟨p,N,hp,hN,fun v hv => ?_⟩
  exact ⟨(hfin _ _ (hright v hv)).2.1,hcount v (hleft v hv)⟩

end AtlasGraphSym
#print axioms AtlasGraphSym.exists_good_affine_completion_at_critical
#print axioms AtlasGraphSym.generic_critical_complex_positive_count
