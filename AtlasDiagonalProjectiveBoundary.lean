module

public import AtlasGraphChart
public import AtlasSymmetricRankProjection

@[expose] public section

namespace AtlasGraphSym
open Matrix Algebra Cardinal
open scoped Matrix

variable {K : Type} [Field K]

section Chart
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- On the slice with active coordinates α and projective infinities β,
normalized local homogeneous columns are (1,dᵢ) and (0,1) respectively.
After the data shear, the vertical equations have this exact block matrix. -/
def boundaryResidual (A : Matrix α α K) (C : Matrix β α K) (d : α → K) :
    Matrix (α ⊕ β) (α ⊕ β) K :=
  fromBlocks (A + diagonal d) 0 C 1

theorem boundaryResidual_mulVec_zero_iff (A : Matrix α α K) (C : Matrix β α K)
    (d : α → K) (x : α → K) (z : β → K) :
    boundaryResidual A C d *ᵥ (Sum.elim x z) = 0 ↔
      (A + diagonal d) *ᵥ x = 0 ∧ z = -(C *ᵥ x) := by
  rw [boundaryResidual, fromBlocks_mulVec]
  change Sum.elim ((A + diagonal d) *ᵥ x + (0 : Matrix α β K) *ᵥ z)
    (C *ᵥ x + (1 : Matrix β β K) *ᵥ z) = 0 ↔ _
  simp only [zero_mulVec, add_zero, one_mulVec]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      exact congrFun h (Sum.inl i)
    · apply eq_neg_of_add_eq_zero_right
      funext i
      exact congrFun h (Sum.inr i)
  · rintro ⟨hx,hz⟩
    rw [hx,hz,add_neg_cancel]
    funext i
    cases i <;> rfl

/-- Intersection on the infinity chart has exactly the active residual kernel,
not just a necessary rank condition. The vertical coordinates are recovered
uniquely by z = −C x. -/
def boundaryKernelEquiv (A : Matrix α α K) (C : Matrix β α K) (d : α → K) :
    LinearMap.ker (boundaryResidual A C d).mulVecLin ≃ₗ[K]
      LinearMap.ker (A + diagonal d).mulVecLin where
  toFun w := ⟨fun i => w.val (Sum.inl i), by
    have hw := LinearMap.mem_ker.mp w.property
    exact (boundaryResidual_mulVec_zero_iff A C d
      (fun i => w.val (Sum.inl i)) (fun i => w.val (Sum.inr i))).mp
      (by convert hw using 1; congr 1; funext i; cases i <;> rfl) |>.1⟩
  invFun x := ⟨Sum.elim x.val (-(C *ᵥ x.val)), by
    exact (boundaryResidual_mulVec_zero_iff A C d _ _).mpr
      ⟨LinearMap.mem_ker.mp x.property, rfl⟩⟩
  left_inv w := by
    apply Subtype.ext
    have hw := LinearMap.mem_ker.mp w.property
    have he : Sum.elim (fun i => w.val (Sum.inl i)) (fun i => w.val (Sum.inr i)) = w.val := by
      funext i; cases i <;> rfl
    have hz := ((boundaryResidual_mulVec_zero_iff A C d _ _).mp
      (by rw [he]; exact hw)).2
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (congrFun hz i).symm
  right_inv x := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

theorem boundary_rank_incidence (A : Matrix α α K) (C : Matrix β α K)
    (d : α → K) (k : ℕ) :
    k + (A + diagonal d).rank ≤ Fintype.card α ↔
      k ≤ Module.finrank K (LinearMap.ker (boundaryResidual A C d).mulVecLin) := by
  rw [(boundaryKernelEquiv A C d).finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (A + diagonal d).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi_fintype] at h
  simp at h
  omega
/-- First and second coordinates of the normalized projective columns before
data shear, in matrix form. -/
def boundaryFirst : Matrix (α ⊕ β) (α ⊕ β) K :=
  fromBlocks 1 0 0 0

def boundarySecond (d : α → K) : Matrix (α ⊕ β) (α ⊕ β) K :=
  fromBlocks (diagonal d) 0 0 1

omit [Fintype α] [Fintype β] in
theorem boundary_projective_columns (d : α → K) :
    boundaryFirst (K := K) (α := α) (β := β) = diagonal (Sum.elim (fun _ => 1) (fun _ => 0)) ∧
    boundarySecond (K := K) (β := β) d = diagonal (Sum.elim d (fun _ => 1)) := by
  constructor
  · rw [← fromBlocks_diagonal]
    simp [boundaryFirst]
  · rw [← fromBlocks_diagonal]
    simp [boundarySecond]

/-- Applying the off-diagonal data shear to normalized projective columns really
gives the boundary residual; inactive columns have no data contribution. -/
theorem boundary_data_shear (A : Matrix α α K) (B : Matrix α β K)
    (C : Matrix β α K) (D : Matrix β β K) (d : α → K) :
    fromBlocks A B C D * boundaryFirst + boundarySecond d = boundaryResidual A C d := by
  rw [boundaryFirst, fromBlocks_multiply, boundarySecond, boundaryResidual]
  rw [fromBlocks_add]
  simp

/-- All homogeneous representatives on this chart are obtained from its
normalized representative by invertible independent column scalings. -/
theorem boundary_homogeneous_normalization
    (s t : α ⊕ β → K) (hs : ∀ i, s (.inl i) ≠ 0)
    (hz : ∀ i, s (.inr i) = 0) (ht : ∀ i, t (.inr i) ≠ 0) :
    ∃ c : α ⊕ β → K, IsUnit (diagonal c) ∧
      diagonal s = boundaryFirst * diagonal c ∧
      diagonal t = boundarySecond (fun i => t (.inl i) / s (.inl i)) * diagonal c := by
  let c : α ⊕ β → K := Sum.elim (fun i => s (.inl i)) (fun i => t (.inr i))
  refine ⟨c, ?_, ?_, ?_⟩
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by
      cases i with
      | inl i => exact hs i
      | inr i => exact ht i)
  · rw [(boundary_projective_columns (K := K) (β := β) (fun i => t (.inl i) / s (.inl i))).1,
      diagonal_mul_diagonal]
    congr 1
    funext i
    cases i with
    | inl i => simp [c]
    | inr i => simp [c, hz]
  · rw [(boundary_projective_columns (K := K) (β := β) (fun i => t (.inl i) / s (.inl i))).2,
      diagonal_mul_diagonal]
    congr 1
    funext i
    cases i with
    | inl i => simp [c, hs i]
    | inr i => simp [c]

/-- The normalized plane has full column rank: its first coordinates recover
the finite variables and its second coordinates then recover the vertical ones. -/
def boundaryPlaneMap (A : Matrix α α K) (C : Matrix β α K) (d : α → K) :
    ((α ⊕ β) → K) →ₗ[K] (((α ⊕ β) → K) × ((α ⊕ β) → K)) :=
  (boundaryFirst (K := K) (α := α) (β := β)).mulVecLin.prod (boundaryResidual A C d).mulVecLin

theorem boundaryPlaneMap_injective (A : Matrix α α K) (C : Matrix β α K) (d : α → K) :
    Function.Injective (boundaryPlaneMap A C d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have wx : ∀ i, w (Sum.inl i) = 0 := by
    intro i
    have h := congrFun (congrArg Prod.fst hw) (Sum.inl i)
    simpa [boundaryPlaneMap, boundaryFirst, Matrix.fromBlocks_mulVec] using h
  have he : Sum.elim (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) = w := by
    funext i; cases i <;> rfl
  have hz := ((boundaryResidual_mulVec_zero_iff A C d _ _).mp
    (by rw [he]; exact congrArg Prod.snd hw)).2
  have hx : (fun i => w (Sum.inl i)) = 0 := funext wx
  rw [hx, mulVec_zero, neg_zero] at hz
  funext i
  cases i with
  | inl i => exact wx i
  | inr i => exact congrFun hz i

/-- Kernel nullity equals the plane's actual intersection with the zero graph
(the horizontal plane), via an injective normalized column parameterization. -/
noncomputable def boundaryHorizontalEquiv (A : Matrix α α K) (C : Matrix β α K) (d : α → K) :
    LinearMap.ker (boundaryResidual A C d).mulVecLin ≃ₗ[K]
      (LinearMap.range (boundaryPlaneMap A C d) ⊓ AtlasGraph.graph 0 :
        Submodule K (((α ⊕ β) → K) × ((α ⊕ β) → K))) := by
  let L := boundaryPlaneMap A C d
  let f : LinearMap.ker (boundaryResidual A C d).mulVecLin →ₗ[K]
      (LinearMap.range L ⊓ AtlasGraph.graph 0 :
        Submodule K (((α ⊕ β) → K) × ((α ⊕ β) → K))) :=
    (L.comp (LinearMap.ker (boundaryResidual A C d).mulVecLin).subtype).codRestrict _ (by
      intro x
      exact ⟨⟨x.val,rfl⟩, LinearMap.mem_ker.mp x.property⟩)
  apply LinearEquiv.ofBijective f
  refine ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    exact boundaryPlaneMap_injective A C d (congrArg Subtype.val h)
  · rintro ⟨p,hp⟩
    obtain ⟨x,hx⟩ := hp.1
    have hz : (boundaryResidual A C d).mulVecLin x = 0 :=
      (congrArg Prod.snd hx).trans hp.2
    exact ⟨⟨x,LinearMap.mem_ker.mpr hz⟩, Subtype.ext hx⟩

/-- Isotropy in standard symplectic coordinates: the matrix of pairings
on column coordinates is SᵀY−YᵀS, and vanishes for symmetric A. -/
theorem boundary_isotropy (A : Matrix α α K) (hs : A.IsSymm)
    (C : Matrix β α K) (d : α → K) :
    (boundaryFirstᵀ * boundaryResidual A C d).IsSymm := by
  have hA : (A + diagonal d).IsSymm := by
    change (A + diagonal d)ᵀ = A + diagonal d
    rw [transpose_add, hs.eq, diagonal_transpose]
  unfold boundaryFirst boundaryResidual
  rw [fromBlocks_transpose]
  simp only [transpose_one, transpose_zero]
  rw [fromBlocks_multiply]
  have hg : fromBlocks
      ((1 : Matrix α α K) * (A + diagonal d) + (0 : Matrix α β K) * C)
      ((1 : Matrix α α K) * (0 : Matrix α β K) + (0 : Matrix α β K) * (1 : Matrix β β K))
      ((0 : Matrix β α K) * (A + diagonal d) + (0 : Matrix β β K) * C)
      ((0 : Matrix β α K) * (0 : Matrix α β K) + (0 : Matrix β β K) * (1 : Matrix β β K)) =
      fromBlocks (A + diagonal d) (0 : Matrix α β K) (0 : Matrix β α K) (0 : Matrix β β K) := by simp
  rw [hg]
  change (fromBlocks (A + diagonal d) (0 : Matrix α β K) (0 : Matrix β α K)
    (0 : Matrix β β K))ᵀ = _
  rw [fromBlocks_transpose, hA.eq]
  simp

/-- On a proper active subset at the critical triangular ambient size, the
excess corank forces a nonzero equation in just the independent active data. -/
theorem active_boundary_observation_hypersurface (a k : ℕ)
    (ha : Fintype.card α = a) (hk : k ≤ a) (hproper : a < (k+1).choose 2) :
    ∃ (q : Fin (a.choose 2) ≃ {s : Sym2 α // ¬s.IsDiag})
      (p : MvPolynomial (Fin (a.choose 2)) K), p ≠ 0 ∧
      ∀ (A : Matrix α α K) (hs : A.IsSymm) (d : α → K) (C : Matrix β α K),
        k ≤ Module.finrank K (LinearMap.ker (boundaryResidual A C d).mulVecLin) →
        MvPolynomial.eval (fun j => Sym2.lift
          ⟨fun i l => A i l, fun i l => (hs.apply i l).symm⟩ (q j).val) p = 0 := by
  classical
  let R := a-k
  have hR : R ≤ a := Nat.sub_le _ _
  have hcor : a-R = k := by omega
  have hdim : (R+1).choose 2 + R*(a-R) < a.choose 2 := by
    have h := pivotVars_plus_defect R (a-R)
    have hs : (R+1).choose 2 + R*(a-R) + (a-R+1).choose 2 = (a+1).choose 2 := by
      simpa [PivotVars, Sym2.card, Nat.add_sub_of_le hR] using h
    have hamb : (a+1).choose 2 = a + a.choose 2 := by
      rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right]
    have hsum := hs.trans hamb
    rw [hcor] at hsum ⊢
    omega
  have hcard : Fintype.card {s : Sym2 α // ¬s.IsDiag} = a.choose 2 := by
    rw [Sym2.card_subtype_not_diag, ha]
  let q := (Fintype.equivFinOfCardEq hcard).symm
  choose u v huv using fun j => Sym2.exists.mp (show ∃ s : Sym2 α, s = (q j).val from ⟨_, rfl⟩)
  obtain ⟨p,hp,he⟩ := observed_rank_at_most_hypersurface (K := K)
    a R (a.choose 2) ha hR hdim u v
  refine ⟨q,p,hp,?_⟩
  intro A hs d C h
  have hsym : (A + diagonal d).IsSymm := by
    change (A + diagonal d)ᵀ = A + diagonal d
    rw [transpose_add, hs.eq, diagonal_transpose]
  have hr : (A + diagonal d).rank ≤ R := by
    have hh := (boundary_rank_incidence A C d k).mpr h
    omega
  have ht : (fun j => Sym2.lift
      ⟨fun i l => A i l, fun i l => (hs.apply i l).symm⟩ (q j).val) =
      fun j => (A + diagonal d) (u j) (v j) := by
    funext j
    rw [← huv j, Sym2.lift_mk]
    have hn := (q j).property
    rw [← huv j] at hn
    have hne : u j ≠ v j := by
      intro hh
      rw [hh] at hn
      exact hn (by simp)
    simp [hne]
  rw [ht]
  exact he _ hsym hr

end Chart
section Global
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev OffDiag (ι : Type) := {s : Sym2 ι // ¬s.IsDiag}

def offDiagData (M : Matrix ι ι K) (hs : M.IsSymm) (q : OffDiag ι) : K :=
  Sym2.lift ⟨fun i j => M i j, fun i j => (hs.apply i j).symm⟩ q.val

def offDiagInclusion {α : Type} (e : α ↪ ι) (q : OffDiag α) : OffDiag ι :=
  ⟨q.val.map e, fun h => q.property ((Sym2.isDiag_map e.injective).mp h)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem offDiagInclusion_injective {α : Type} (e : α ↪ ι) :
    Function.Injective (offDiagInclusion e) := by
  intro x y h
  exact Subtype.ext (Sym2.map.injective e.injective (congrArg Subtype.val h))

/-- A single nonzero full observed-coordinate polynomial excludes all normalized
proper boundary charts at the critical size. The outer chart ordering is arbitrary. -/
theorem all_projective_boundary_observation_hypersurface
    (n k : ℕ) (hn : n = (k+1).choose 2) :
    ∃ p : MvPolynomial (OffDiag ι) K, p ≠ 0 ∧
      ∀ (a : Fin n) (e : Fin a.val ⊕ Fin (n-a.val) ≃ ι)
        (M : Matrix ι ι K) (hs : M.IsSymm) (d : Fin a.val → K),
        k ≤ Module.finrank K (LinearMap.ker
          (boundaryResidual (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
            (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) d).mulVecLin) →
        MvPolynomial.eval (offDiagData M hs) p = 0 := by
  classical
  let I := Σ (a : Fin n), Fin a.val ⊕ Fin (n-a.val) ≃ ι
  have each (w : I) : ∃ p : MvPolynomial (OffDiag ι) K, p ≠ 0 ∧
      ∀ (M : Matrix ι ι K) (hs : M.IsSymm) (d : Fin w.1.val → K),
        k ≤ Module.finrank K (LinearMap.ker
          (boundaryResidual (M.submatrix (w.2 ∘ Sum.inl) (w.2 ∘ Sum.inl))
            (M.submatrix (w.2 ∘ Sum.inr) (w.2 ∘ Sum.inl)) d).mulVecLin) →
        MvPolynomial.eval (offDiagData M hs) p = 0 := by
    let a := w.1.val
    let e := w.2
    by_cases hk : k ≤ a
    · obtain ⟨q,p,hp,he⟩ := active_boundary_observation_hypersurface
        (K := K) (α := Fin a) (β := Fin (n-a)) a k (Fintype.card_fin a) hk
        (by rw [← hn]; exact w.1.isLt)
      let inc : Fin a ↪ ι := ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
      let f := offDiagInclusion inc ∘ q
      have hf : Function.Injective f := (offDiagInclusion_injective inc).comp q.injective
      refine ⟨MvPolynomial.rename f p, ?_, ?_⟩
      · intro hz
        exact hp ((MvPolynomial.rename_injective f hf) (by simpa using hz))
      · intro M hs d h
        let A := M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
        let C := M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
        have ha : A.IsSymm := by
          apply Matrix.ext
          intro i j
          exact hs.apply _ _
        have hdata : ∀ z : OffDiag (Fin a), offDiagData M hs (offDiagInclusion inc z) =
            offDiagData A ha z := by
          rintro ⟨z,hz⟩
          obtain ⟨i,j,rfl⟩ := Sym2.exists.mp (show ∃ zw : Sym2 (Fin a), zw = z from ⟨_,rfl⟩)
          rfl
        rw [MvPolynomial.eval_rename]
        have hfun : offDiagData M hs ∘ f = fun j => offDiagData A ha (q j) := by
          funext j; exact hdata (q j)
        rw [hfun]
        exact he A ha d C h
    · refine ⟨1, one_ne_zero, ?_⟩
      intro M hs d h
      have hh := (boundary_rank_incidence
        (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
        (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) d k).mpr h
      simp only [Fintype.card_fin] at hh
      omega
  choose p hp he using each
  refine ⟨∏ w : I, p w, Finset.prod_ne_zero_iff.mpr (fun w _ => hp w), ?_⟩
  intro a e M hs d h
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a,e⟩ : I)) (he ⟨a,e⟩ M hs d h)

/-- Actual geometric version of the global boundary exclusion, not just a
rank proxy: every proper boundary plane with k-dimensional horizontal
intersection projects into one observed-data hypersurface. -/
theorem all_projective_boundary_plane_hypersurface
    (n k : ℕ) (hn : n = (k+1).choose 2) :
    ∃ p : MvPolynomial (OffDiag ι) K, p ≠ 0 ∧
      ∀ (a : Fin n) (e : Fin a.val ⊕ Fin (n-a.val) ≃ ι)
        (M : Matrix ι ι K) (hs : M.IsSymm) (d : Fin a.val → K),
        k ≤ Module.finrank K (LinearMap.range
          (boundaryPlaneMap (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
            (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) d) ⊓ AtlasGraph.graph 0 :
                Submodule K (((Fin a.val ⊕ Fin (n-a.val)) → K) ×
                   ((Fin a.val ⊕ Fin (n-a.val)) → K))) →
        MvPolynomial.eval (offDiagData M hs) p = 0 := by
  obtain ⟨p,hp,he⟩ := all_projective_boundary_observation_hypersurface
    (K := K) (ι := ι) n k hn
  refine ⟨p,hp,?_⟩
  intro a e M hs d h
  apply he a e M hs d
  rw [(boundaryHorizontalEquiv _ _ _).finrank_eq]
  exact h

end Global

end AtlasGraphSym

#print axioms AtlasGraphSym.boundaryResidual_mulVec_zero_iff
#print axioms AtlasGraphSym.boundaryKernelEquiv
#print axioms AtlasGraphSym.boundary_rank_incidence
#print axioms AtlasGraphSym.boundary_projective_columns
#print axioms AtlasGraphSym.boundary_data_shear
#print axioms AtlasGraphSym.active_boundary_observation_hypersurface
#print axioms AtlasGraphSym.all_projective_boundary_observation_hypersurface
#print axioms AtlasGraphSym.boundary_homogeneous_normalization
#print axioms AtlasGraphSym.boundaryPlaneMap_injective
#print axioms AtlasGraphSym.boundaryHorizontalEquiv
#print axioms AtlasGraphSym.boundary_isotropy
#print axioms AtlasGraphSym.all_projective_boundary_plane_hypersurface
