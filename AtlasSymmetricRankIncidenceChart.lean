module

public import AtlasBorderedRank
public import AtlasGraphIncidenceDimension
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

public import Mathlib.Data.Sym.Card

@[expose] public section

namespace AtlasGraphSym
open Matrix Algebra Cardinal
open scoped Sym2

abbrev PivotVars (r k : ℕ) := (Sym2 (Fin r)) ⊕ (Fin r × Fin k)
abbrev PivotPoly (K : Type) [CommSemiring K] (r k : ℕ) := MvPolynomial (PivotVars r k) K

variable (K : Type) [Field K] (r k : ℕ)
noncomputable def genericPivot : Matrix (Fin r) (Fin r) (PivotPoly K r k) :=
  Matrix.of fun i j => MvPolynomial.X (.inl (s(i,j)))
noncomputable def genericUpper : Matrix (Fin r) (Fin k) (PivotPoly K r k) :=
  Matrix.of fun i j => MvPolynomial.X (.inr (i,j))
noncomputable def genericLower : Matrix (Fin k) (Fin r) (PivotPoly K r k) :=
  (genericUpper K r k)ᵀ
noncomputable def pivotDet : PivotPoly K r k := (genericPivot K r k).det
abbrev PivotRing := Localization.Away (pivotDet K r k)

def pivotValues (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin k) K)
    (hA : A.IsSymm) : PivotVars r k → K :=
  Sum.elim (Sym2.lift ⟨fun i j => A i j, fun i j => by
    exact (congrFun (congrFun hA i) j).symm⟩) (fun ij => B ij.1 ij.2)

theorem eval_pivotDet (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin k) K)
    (hA : A.IsSymm) :
    MvPolynomial.aeval (pivotValues K r k A B hA) (pivotDet K r k) = A.det := by
  let e : PivotPoly K r k →ₐ[K] K := MvPolynomial.aeval (pivotValues K r k A B hA)
  change e (genericPivot K r k).det = A.det
  rw [e.map_det]
  congr 1
  ext i j
  simp [e, genericPivot, pivotValues, Sym2.lift_mk]

theorem pivotDet_ne_zero : pivotDet K r k ≠ 0 := by
  intro h
  have v := eval_pivotDet K r k 1 0 (by simp [Matrix.IsSymm])
  rw [h,map_zero,Matrix.det_one] at v
  exact zero_ne_one v

theorem pivotRing_algebraMap_injective :
    Function.Injective (algebraMap (PivotPoly K r k) (PivotRing K r k)) := by
  apply IsLocalization.injective (M := Submonoid.powers (pivotDet K r k)) (PivotRing K r k)
  rintro x ⟨n,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (pivotDet_ne_zero K r k))

theorem pivotRing_trdeg :
    trdeg K (PivotRing K r k) = (Fintype.card (PivotVars r k) : Cardinal) := by
  have : NoZeroDivisors (PivotRing K r k) :=
    IsLocalization.noZeroDivisors (Submonoid.powers (pivotDet K r k))
  have : FaithfulSMul (PivotPoly K r k) (PivotRing K r k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (pivotRing_algebraMap_injective K r k)
  have : Algebra.IsAlgebraic (PivotPoly K r k) (PivotRing K r k) :=
    IsLocalization.isAlgebraic (PivotRing K r k) (Submonoid.powers (pivotDet K r k))
  have h := trdeg_add_eq K (PivotPoly K r k) (A := PivotRing K r k)
  have hz : trdeg (PivotPoly K r k) (PivotRing K r k) = 0 := trdeg_eq_zero
  rw [hz, add_zero] at h
  rw [← h, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.lift_id]

theorem pivotVars_plus_defect :
    Fintype.card (PivotVars r k) + (k+1).choose 2 = (r+k+1).choose 2 := by
  simp [PivotVars, Sym2.card]
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : (k + 1 + 1).choose 2 = (k+1).choose 1 + (k+1).choose 2 :=
        Nat.choose_succ_succ' (k+1) 1
      have hr : (r + k + 1 + 1).choose 2 =
          (r+k+1).choose 1 + (r+k+1).choose 2 :=
        Nat.choose_succ_succ' (r+k+1) 1
      rw [show r + (k + 1) + 1 = r+k+1+1 by omega, hk, hr,
        Nat.choose_one_right, Nat.choose_one_right, Nat.mul_add, Nat.mul_one]
      omega

noncomputable def genericRankChart :
    Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) (PivotRing K r k) :=
  let a := algebraMap (PivotPoly K r k) (PivotRing K r k)
  fromBlocks ((genericPivot K r k).map a) ((genericUpper K r k).map a)
    ((genericLower K r k).map a)
    ((IsLocalization.Away.invSelf (pivotDet K r k) : PivotRing K r k) •
        ((genericLower K r k) * (genericPivot K r k).adjugate *
          (genericUpper K r k)).map a)

noncomputable def pivotSpecialize (A : Matrix (Fin r) (Fin r) K)
    (B : Matrix (Fin r) (Fin k) K) (hs : A.IsSymm) (hA : A.det ≠ 0) :
    PivotRing K r k →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom (pivotDet K r k)
    (f := MvPolynomial.aeval (pivotValues K r k A B hs))
    (by rw [eval_pivotDet]; exact isUnit_iff_ne_zero.mpr hA)

theorem pivotSpecialize_apply (A : Matrix (Fin r) (Fin r) K)
    (B : Matrix (Fin r) (Fin k) K) (hs : A.IsSymm) (hA : A.det ≠ 0)
    (p : PivotPoly K r k) :
    pivotSpecialize K r k A B hs hA (algebraMap _ _ p) =
      MvPolynomial.aeval (pivotValues K r k A B hs) p := by
  unfold pivotSpecialize
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem genericRankChart_specializes (A : Matrix (Fin r) (Fin r) K)
    (B : Matrix (Fin r) (Fin k) K) (hs : A.IsSymm) (hA : A.det ≠ 0) :
    (genericRankChart K r k).map (pivotSpecialize K r k A B hs hA) =
      fromBlocks A B Bᵀ (Bᵀ * A⁻¹ * B) := by
  let e := pivotSpecialize K r k A B hs hA
  let v : PivotPoly K r k →ₐ[K] K := MvPolynomial.aeval (pivotValues K r k A B hs)
  let b := algebraMap (PivotPoly K r k) (PivotRing K r k)
  have hev : ∀ x, e (b x) = v x := pivotSpecialize_apply K r k A B hs hA
  have ha : (genericPivot K r k).map v = A := by ext i j; simp [v,genericPivot,pivotValues, Sym2.lift_mk]
  have hb : (genericUpper K r k).map v = B := by ext i j; simp [v,genericUpper,pivotValues]
  have hc : (genericLower K r k).map v = Bᵀ := by ext i j; simp [v,genericLower,genericUpper,pivotValues]
  have ht : v (pivotDet K r k) = A.det := eval_pivotDet K r k A B hs
  have hi : e (IsLocalization.Away.invSelf (pivotDet K r k)) = A.det⁻¹ := by
    have h := congrArg e (IsLocalization.Away.mul_invSelf
      (S := PivotRing K r k) (pivotDet K r k))
    rw [map_mul, map_one, hev, ht] at h
    exact eq_inv_of_mul_eq_one_right h
  have hd : ((genericLower K r k) * (genericPivot K r k).adjugate *
      (genericUpper K r k)).map v = Bᵀ * A.adjugate * B := by
    rw [Matrix.map_mul, Matrix.map_mul, hc, hb]
    rw [show ((genericPivot K r k).adjugate).map v =
      ((genericPivot K r k).map v).adjugate from v.toRingHom.map_adjugate _, ha]
  have hd' : A.det⁻¹ • (Bᵀ * A.adjugate * B) = Bᵀ * A⁻¹ * B := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change e (b (genericPivot K r k i j)) = A i j
    rw [hev]
    exact congrFun (congrFun ha i) j
  · change e (b (genericUpper K r k i j)) = B i j
    rw [hev]
    exact congrFun (congrFun hb i) j
  · change e (b (genericLower K r k i j)) = Bᵀ i j
    rw [hev]
    exact congrFun (congrFun hc i) j
  · change e ((IsLocalization.Away.invSelf (pivotDet K r k) : PivotRing K r k) *
      b (((genericLower K r k) * (genericPivot K r k).adjugate *
        (genericUpper K r k)) i j)) = (Bᵀ * A⁻¹ * B) i j
    rw [map_mul, hi, hev]
    have hh := congrFun (congrFun hd i) j
    change v (((genericLower K r k) * (genericPivot K r k).adjugate *
      (genericUpper K r k)) i j) = _ at hh
    rw [hh]
    exact congrFun (congrFun hd' i) j

theorem exactRankOnPivot_iff (A : Matrix (Fin r) (Fin r) K)
    (B : Matrix (Fin r) (Fin k) K) (hs : A.IsSymm)
    (D : Matrix (Fin k) (Fin k) K) (hA : A.det ≠ 0) :
    (fromBlocks A B Bᵀ D).rank = r ↔
      (genericRankChart K r k).map (pivotSpecialize K r k A B hs hA) = fromBlocks A B Bᵀ D := by
  rw [genericRankChart_specializes]
  have h := AtlasFlagship.block_rank_eq_iff_schur_zero A B Bᵀ D hA
  rw [Fintype.card_fin] at h
  constructor
  · intro hr
    rw [sub_eq_zero.mp (h.mp hr)]
  · intro heq
    apply h.mpr
    apply sub_eq_zero.mpr
    ext i j
    exact (congrFun (congrFun heq (Sum.inr i)) (Sum.inr j)).symm

theorem genericPivot_isSymm : (genericPivot K r k).IsSymm := by
  apply Matrix.ext
  intro i j
  change (MvPolynomial.X (Sum.inl s(j,i)) : PivotPoly K r k) = MvPolynomial.X (Sum.inl s(i,j))
  rw [Sym2.eq_swap]

theorem genericRankChart_isSymm : (genericRankChart K r k).IsSymm := by
  let a := algebraMap (PivotPoly K r k) (PivotRing K r k)
  let A := genericPivot K r k
  let B := genericUpper K r k
  have ha : Aᵀ = A := genericPivot_isSymm K r k
  have hd : (Bᵀ * A.adjugate * B)ᵀ = Bᵀ * A.adjugate * B := by
    rw [transpose_mul, transpose_mul, transpose_transpose, adjugate_transpose, ha]
    exact (Matrix.mul_assoc _ _ _).symm
  change (fromBlocks (A.map a) (B.map a) (Bᵀ.map a)
      ((IsLocalization.Away.invSelf (pivotDet K r k) : PivotRing K r k) •
        (Bᵀ * A.adjugate * B).map a))ᵀ = _
  rw [fromBlocks_transpose, transpose_smul]
  have hAmap : (A.map a)ᵀ = A.map a := congrArg (fun M : Matrix (Fin r) (Fin r) (PivotPoly K r k) => M.map a) ha
  have hDmap : ((Bᵀ * A.adjugate * B).map a)ᵀ = (Bᵀ * A.adjugate * B).map a :=
    congrArg (fun M : Matrix (Fin k) (Fin k) (PivotPoly K r k) => M.map a) hd
  rw [hAmap,hDmap]
  rfl

abbrev PivotAmbient (r k : ℕ) := Sym2 (Fin r ⊕ Fin k)

theorem pivotAmbient_card : Fintype.card (PivotAmbient r k) = (r+k+1).choose 2 := by
  simp [PivotAmbient, Sym2.card]

theorem pivotRing_strict_deficit (hk : 0 < k) :
    trdeg K (PivotRing K r k) < (Fintype.card (PivotAmbient r k) : Cardinal) := by
  rw [pivotRing_trdeg]
  have hdim : Fintype.card (PivotVars r k) < Fintype.card (PivotAmbient r k) := by
    rw [pivotAmbient_card, ← pivotVars_plus_defect r k]
    exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
  exact_mod_cast hdim

def symEntries {R : Type} (M : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) R)
    (hs : M.IsSymm) : PivotAmbient r k → R :=
  Sym2.lift ⟨fun i j => M i j, fun i j => (congrFun (congrFun hs i) j).symm⟩

/-- The image lies on a nonzero equation in independent symmetric ambient coordinates. -/
theorem rankPivotImage_hypersurface (hk : 0 < k) :
    ∃ p : MvPolynomial (Fin (Fintype.card (PivotAmbient r k))) K, p ≠ 0 ∧
      ∀ A : Matrix (Fin r) (Fin r) K, ∀ B : Matrix (Fin r) (Fin k) K,
      ∀ D : Matrix (Fin k) (Fin k) K, ∀ _hs : A.IsSymm,
      ∀ ht : (fromBlocks A B Bᵀ D).IsSymm,
      A.det ≠ 0 → (fromBlocks A B Bᵀ D).rank = r →
      MvPolynomial.eval (fun i => symEntries r k _ ht
        ((Fintype.equivFin (PivotAmbient r k)).symm i)) p = 0 := by
  let idx := (Fintype.equivFin (PivotAmbient r k)).symm
  let f : Fin (Fintype.card (PivotAmbient r k)) → PivotRing K r k :=
    fun i => symEntries r k _ (genericRankChart_isSymm K r k) (idx i)
  obtain ⟨p,hp,he⟩ := AtlasGraph.trdeg_relation_survives_specialization f
    (pivotRing_strict_deficit K r k hk)
  refine ⟨p,hp,?_⟩
  intro A B D hs ht hA hr
  have heq := (exactRankOnPivot_iff K r k A B hs D hA).mp hr
  have hd : (fun i => symEntries r k _ ht (idx i)) =
      fun i => pivotSpecialize K r k A B hs hA (f i) := by
    have eqEntries : ∀ v : PivotAmbient r k, symEntries r k _ ht v =
        pivotSpecialize K r k A B hs hA
          (symEntries r k _ (genericRankChart_isSymm K r k) v) := by
      rw [Sym2.forall]
      intro i j
      simp only [symEntries, Sym2.lift_mk]
      exact (congrFun (congrFun heq i) j).symm
    funext i
    exact eqEntries (idx i)
  change MvPolynomial.eval (fun i => symEntries r k _ ht (idx i)) p = 0
  rw [hd]
  exact he (pivotSpecialize K r k A B hs hA)

end AtlasGraphSym
#print axioms AtlasGraphSym.pivotRing_trdeg
#print axioms AtlasGraphSym.pivotVars_plus_defect
#print axioms AtlasGraphSym.genericRankChart_specializes
#print axioms AtlasGraphSym.exactRankOnPivot_iff
#print axioms AtlasGraphSym.genericRankChart_isSymm
#print axioms AtlasGraphSym.pivotRing_strict_deficit
#print axioms AtlasGraphSym.rankPivotImage_hypersurface
