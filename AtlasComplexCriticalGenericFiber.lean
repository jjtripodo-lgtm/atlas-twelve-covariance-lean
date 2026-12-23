module

public import AtlasProjectiveFiberCompact
public import AtlasComplexCriticalLocalIsolation
public import AtlasCriticalBadImage

@[expose] public section

namespace AtlasGraphSym
open Matrix Set
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem add_diagonal_isSymm (M : Matrix ι ι ℂ) (hs : M.IsSymm) (d : ι → ℂ) :
    (M + diagonal d).IsSymm := by
  change (M+diagonal d)ᵀ = M+diagonal d
  rw [transpose_add,hs.eq,diagonal_transpose]

omit [Fintype ι] in
theorem offDiagData_add_diagonal (M : Matrix ι ι ℂ) (hs : M.IsSymm) (d : ι → ℂ) :
    offDiagData (M + diagonal d) (add_diagonal_isSymm M hs d) = offDiagData M hs := by
  funext q
  obtain ⟨i,j,hij⟩ := Sym2.exists.mp (show ∃ s : Sym2 ι, s = q.val from ⟨_,rfl⟩)
  have hn : i ≠ j := fun h => q.property (hij ▸ Sym2.mk_isDiag_iff.mpr h)
  unfold offDiagData
  rw [← hij,Sym2.lift_mk,Sym2.lift_mk]
  simp [hn]

omit [Fintype ι] in
/-- All observed coordinate vectors are realized by symmetric data matrices,
so a formally nonzero polynomial yields a nonempty good data locus over ℂ. -/
theorem offDiagData_surjective (y : OffDiag ι → ℂ) :
    ∃ M : Matrix ι ι ℂ, ∃ hs : M.IsSymm, offDiagData M hs = y := by
  classical
  let f (s : Sym2 ι) : ℂ := if h : ¬ s.IsDiag then y ⟨s,h⟩ else 0
  let M : Matrix ι ι ℂ := fun i j => f (Sym2.mk i j)
  have hs : M.IsSymm := by
    apply Matrix.ext
    intro i j
    change f (Sym2.mk j i) = f (Sym2.mk i j)
    rw [Sym2.eq_swap]
  refine ⟨M,hs,?_⟩
  funext q
  obtain ⟨i,j,hij⟩ := Sym2.exists.mp (show ∃ s : Sym2 ι, s = q.val from ⟨_,rfl⟩)
  unfold offDiagData
  rw [← hij, Sym2.lift_mk]
  change f (Sym2.mk i j) = y q
  have hq : ¬ (Sym2.mk i j).IsDiag := fun h => q.property (hij ▸ h) 
  change (if h : ¬(Sym2.mk i j).IsDiag then y ⟨Sym2.mk i j,h⟩ else 0) = y q
  rw [dite_eq_left hq]
  exact congrArg y (Subtype.ext hij)

/-- Transport the fixed-pivot IFT neighborhood to the original diagonal coordinates. -/
theorem complex_diagonal_completion_isolated (r k : ℕ)
    (er : UpperPair k ≃ Fin r) (M : Matrix ι ι ℂ) (hs : M.IsSymm)
    (d : ι → ℂ) (hr : (M+diagonal d).rank = r) (E : Fin r ⊕ Fin k ≃ ι)
    (hA : ((M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)).det ≠ 0)
    (hJ : (normalCoordinateMatrix k (numeratorFrame r k er
      ((M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl))
      ((M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)))).det ≠ 0) :
    ∃ V : Set (ι → ℂ), IsOpen V ∧ d ∈ V ∧
      ∀ x ∈ V, x ∈ affineDiagonalFiber M r → x = d := by
  let N := (M + diagonal d).submatrix E E
  let A := N.toBlocks₁₁
  let B := N.toBlocks₁₂
  let D := N.toBlocks₂₂
  have hsM := add_diagonal_isSymm M hs d
  have hAs : A.IsSymm := by
    apply Matrix.ext
    intro i j
    exact hsM.apply _ _
  have hN : fromBlocks A B Bᵀ D = N := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · exact hsM.apply _ _
    · rfl
  have hnR : (fromBlocks A B Bᵀ D).rank = r := by
    rw [hN, show N = (M+diagonal d).submatrix E E from rfl, Matrix.rank_submatrix, hr]
  obtain ⟨U,hU,h0,hiso⟩ := complex_fixed_pivot_diagonal_isolated er A B D hAs hA hnR hJ
  let Q := criticalPivotRowEquiv er
  let f (x : ι → ℂ) (j : KernelRows k) := x (E (Q j)) - d (E (Q j))
  have hf : Continuous f := continuous_pi fun j => (continuous_apply _).sub continuous_const
  have hfd : f d = 0 := by funext j; exact sub_self _
  refine ⟨f ⁻¹' U,hU.preimage hf,by change f d ∈ U; rwa [hfd],?_⟩
  intro x hx hxr
  have H : fromBlocks A B Bᵀ D + pivotDiagonalVariation er (f x) =
      (M+diagonal x).submatrix E E := by
    rw [hN,pivotDiagonalVariation_apply]
    apply Matrix.ext
    intro i j
    change M (E i) (E j) + diagonal d (E i) (E j) +
      diagonal (f x ∘ Q.symm) i j = M (E i) (E j) + diagonal x (E i) (E j)
    by_cases hij : i = j
    · subst j
      simp [f,Q]
    · have he : E i ≠ E j := E.injective.ne hij
      simp [hij, he]
  have hz := hiso (f x) hx (by
    rw [H,Matrix.rank_submatrix]
    exact hxr)
  funext i
  obtain ⟨j,rfl⟩ := (E.surjective.comp Q.surjective) i
  exact sub_eq_zero.mp (congrFun hz j)

/-- Critical generic complex fixed off-diagonal data: every completion has the
target rank, every available principal pivot has nonsingular compression,
and compactness plus the checked local isolation make the whole fiber finite. -/
theorem generic_critical_complex_diagonal_fiber (n k : ℕ)
    (hc : Fintype.card ι = n) (hn : n = (k+1).choose 2) (hk : k+1 ≤ n) :
    ∃ (er : UpperPair k ≃ Fin (n-k)) (p : MvPolynomial (OffDiag ι) ℂ), p ≠ 0 ∧
      (∃ M : Matrix ι ι ℂ, ∃ hM : M.IsSymm,
        MvPolynomial.eval (offDiagData M hM) p ≠ 0) ∧
      ∀ (M : Matrix ι ι ℂ) (hs : M.IsSymm),
        MvPolynomial.eval (offDiagData M hs) p ≠ 0 →
        IsCompact (affineDiagonalFiber M (n-k)) ∧ (affineDiagonalFiber M (n-k)).Finite ∧
        ∀ d ∈ affineDiagonalFiber M (n-k),
          (M + diagonal d).rank = n-k ∧
          ∀ E : Fin (n-k) ⊕ Fin k ≃ ι,
            let A := (M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
            let B := (M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
            A.det ≠ 0 → (normalCoordinateMatrix k (numeratorFrame (n-k) k er A B)).det ≠ 0 := by
  classical
  have hr : k ≤ n := by omega
  have hn' : n = k + k.choose 2 := by rwa [Nat.choose_succ_succ' k 1, Nat.choose_one_right] at hn
  have hr' : Fintype.card (UpperPair k) = n-k := by rw [upperPair_card]; omega
  let er := Fintype.equivFinOfCardEq hr'
  obtain ⟨pb,hpb,hboundary⟩ := critical_boundary_no_infinite_tape_polynomial (ι := ι) n k hc hn hr
  obtain ⟨q,pl,hpl,hlow⟩ := critical_offdiag_lower_rank_hypersurface (K := ℂ) (ι := ι) n k hc hn hk
  choose u v huv using fun j => Sym2.exists.mp
    (show ∃ s : Sym2 ι, s = (q j).val from ⟨_,rfl⟩)
  obtain ⟨ps,hps,hsing⟩ := critical_singular_normal_observed_hypersurface
    (K := ℂ) (n-k) k (n.choose 2) er (by rw [Nat.sub_add_cancel hr]) u v
  let f : Fin (n.choose 2) → OffDiag ι := q
  let pl' := MvPolynomial.rename f pl
  let ps' := MvPolynomial.rename f ps
  have hpl' : pl' ≠ 0 := fun h => hpl ((MvPolynomial.rename_injective f q.injective) (by simpa [pl'] using h))
  have hps' : ps' ≠ 0 := fun h => hps ((MvPolynomial.rename_injective f q.injective) (by simpa [ps'] using h))
  let p := pb * pl' * ps'
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero hpb hpl') hps'
  have hy : ∃ y : OffDiag ι → ℂ, MvPolynomial.eval y p ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (MvPolynomial.funext (fun y => by simpa using h y))
  obtain ⟨y,hy⟩ := hy
  obtain ⟨M₀,hM₀,hval⟩ := offDiagData_surjective y
  refine ⟨er,p,hp,⟨M₀,hM₀,by rwa [hval]⟩,?_⟩
  intro M hs hgood
  have hb : MvPolynomial.eval (offDiagData M hs) pb ≠ 0 := by
    intro he
    apply hgood
    change MvPolynomial.eval _ (pb * pl' * ps') = 0
    simp [he]
  have hl : MvPolynomial.eval (offDiagData M hs) pl' ≠ 0 := by
    intro he
    apply hgood
    change MvPolynomial.eval _ (pb * pl' * ps') = 0
    simp [he]
  have hss : MvPolynomial.eval (offDiagData M hs) ps' ≠ 0 := by
    intro he
    apply hgood
    change MvPolynomial.eval _ (pb * pl' * ps') = 0
    simp [he]
  have hcompact := affineDiagonalFiber_compact_of_no_boundary M (n-k) (hboundary M hs hb)
  have hrank (d : ι → ℂ) (hd : d ∈ affineDiagonalFiber M (n-k)) :
      (M+diagonal d).rank = n-k := by
    by_contra hne
    have hd' : (M+diagonal d).rank ≤ n-k := hd
    have hlt : (M+diagonal d).rank < n-k := lt_of_le_of_ne hd' hne
    apply hl
    rw [← offDiagData_add_diagonal M hs d]
    change MvPolynomial.eval _ (MvPolynomial.rename f pl) = 0
    rw [MvPolynomial.eval_rename]
    exact hlow _ (add_diagonal_isSymm M hs d) hlt
  have hreg (d : ι → ℂ) (hd : d ∈ affineDiagonalFiber M (n-k))
      (E : Fin (n-k) ⊕ Fin k ≃ ι)
      (hA : ((M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)).det ≠ 0) :
      (normalCoordinateMatrix k (numeratorFrame (n-k) k er
        ((M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl))
        ((M+diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)))).det ≠ 0 := by
    intro hz
    apply hss
    rw [← offDiagData_add_diagonal M hs d]
    change MvPolynomial.eval _ (MvPolynomial.rename f ps) = 0
    rw [MvPolynomial.eval_rename]
    have hf : offDiagData (M+diagonal d) (add_diagonal_isSymm M hs d) ∘ f =
        fun j => (M+diagonal d) (u j) (v j) := by
      funext j
      change Sym2.lift _ (q j).val = _
      rw [← huv j,Sym2.lift_mk]
    rw [hf]
    exact hsing _ (add_diagonal_isSymm M hs d) (hrank d hd) E hA hz
  have hfinite : (affineDiagonalFiber M (n-k)).Finite := by
    apply hcompact.finite
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
    intro d hd
    obtain ⟨E,hA⟩ := AtlasFlagship.exists_ordered_principal_pivot_of_rank
      (M+diagonal d) (add_diagonal_isSymm M hs d) (n-k) k (hrank d hd)
      (hc.trans (Nat.sub_add_cancel hr).symm)
    obtain ⟨U,hU,hdU,hiso⟩ := complex_diagonal_completion_isolated
      (n-k) k er M hs d (hrank d hd) E hA (hreg d hd E hA)
    refine ⟨U,hU,?_⟩
    ext x
    simp only [mem_inter_iff,mem_singleton_iff]
    exact ⟨fun h => hiso x h.1 h.2,fun h => h ▸ ⟨hdU,hd⟩⟩
  exact ⟨hcompact,hfinite,fun d hd => ⟨hrank d hd,hreg d hd⟩⟩

end AtlasGraphSym
#print axioms AtlasGraphSym.offDiagData_surjective
#print axioms AtlasGraphSym.complex_diagonal_completion_isolated
#print axioms AtlasGraphSym.generic_critical_complex_diagonal_fiber
