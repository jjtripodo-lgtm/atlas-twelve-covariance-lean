module

public import AtlasSymmetricRankIncidenceChart
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace AtlasGraphSym
open Matrix Cardinal Algebra
open scoped Matrix

variable {K : Type} [Field K]
variable (k : ℕ)

abbrev UpperPair := {p : Fin k × Fin k // p.1 < p.2}
abbrev KernelRows := UpperPair k ⊕ Fin k

def pairRow : Matrix (UpperPair k) (Fin k) K :=
  fun p i => if i = p.val.1 ∨ i = p.val.2 then 1 else 0

def criticalFrame : Matrix (KernelRows k) (Fin k) K :=
  fun a i => Sum.elim (fun p => pairRow k p i) (fun j => (1 : Matrix (Fin k) (Fin k) K) j i) a

def criticalRankPoint : Matrix (KernelRows k) (KernelRows k) K :=
  fromBlocks 1 (-(pairRow k : Matrix (UpperPair k) (Fin k) K))
    (-(pairRow k : Matrix (UpperPair k) (Fin k) K)ᵀ)
    ((pairRow k : Matrix (UpperPair k) (Fin k) K)ᵀ * pairRow k)

theorem criticalRankPoint_isSymm : (criticalRankPoint (K := K) k).IsSymm := by
  change (criticalRankPoint (K := K) k)ᵀ = _
  simp [criticalRankPoint,fromBlocks_transpose, transpose_mul]

theorem criticalRankPoint_rank : (criticalRankPoint (K := K) k).rank = Fintype.card (UpperPair k) := by
  let Z : Matrix (UpperPair k) (Fin k) K := pairRow k
  change (fromBlocks 1 (-Z) (-Zᵀ) (Zᵀ * Z)).rank = _
  apply (AtlasFlagship.block_rank_eq_iff_schur_zero _ _ _ _ (by simp)).mpr
  simp

theorem criticalFrame_spans_kernel (w : KernelRows k → K) :
    criticalRankPoint k *ᵥ w = 0 ↔
      ∃ z : Fin k → K, criticalFrame k *ᵥ z = w := by
  let Z : Matrix (UpperPair k) (Fin k) K := pairRow k
  let y := fun i : UpperPair k => w (.inl i)
  let z := fun i : Fin k => w (.inr i)
  have hw : Sum.elim y z = w := by funext i; cases i <;> rfl
  have hz (u : Fin k → K) : criticalFrame k *ᵥ u = Sum.elim (Z *ᵥ u) u := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
        change ((1 : Matrix (Fin k) (Fin k) K) *ᵥ u) i = u i
        rw [one_mulVec]
  have ht : criticalRankPoint k *ᵥ w =
      Sum.elim (y - Z *ᵥ z) (-Zᵀ *ᵥ y + (Zᵀ * Z) *ᵥ z) := by
    rw [← hw,criticalRankPoint,fromBlocks_mulVec]
    simp [Z, sub_eq_add_neg, Matrix.neg_mulVec]
  constructor
  · intro h
    refine ⟨z,?_⟩
    have htop : y - Z *ᵥ z = 0 := by
      funext i
      exact congrFun (ht.symm.trans h) (.inl i)
    rw [hz, ← sub_eq_zero.mp htop,hw]
  · rintro ⟨u,hu⟩
    rw [hz] at hu
    have hzu : z = u := by
      funext i
      exact (congrFun hu (.inr i)).symm
    have hyu : y = Z *ᵥ u := by
      funext i
      exact (congrFun hu (.inl i)).symm
    rw [ht,hzu,hyu,sub_self,← Matrix.mulVec_mulVec,Matrix.neg_mulVec,neg_add_cancel]
    funext i
    cases i <;> rfl

def criticalCompression (d : KernelRows k → K) : Matrix (Fin k) (Fin k) K :=
  (criticalFrame k)ᵀ * diagonal d * criticalFrame k

theorem criticalCompression_apply (d : KernelRows k → K) (i j : Fin k) :
    criticalCompression k d i j =
      ∑ p : KernelRows k, (criticalFrame k p i * d p) * criticalFrame k p j := by
  unfold criticalCompression
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

theorem criticalCompression_offdiag (d : KernelRows k → K) (i j : Fin k) (hij : i < j) :
    criticalCompression k d i j = d (.inl ⟨(i,j),hij⟩) := by
  rw [criticalCompression_apply, Fintype.sum_sum_type]
  have hz (p : UpperPair k) (hp : p ≠ ⟨(i,j),hij⟩) :
      (pairRow k p i * d (.inl p)) * pairRow k p j = 0 := by
    by_cases hi : i = p.val.1 ∨ i = p.val.2
    · by_cases hj : j = p.val.1 ∨ j = p.val.2
      · exfalso
        apply hp
        apply Subtype.ext
        rcases p with ⟨⟨a,b⟩,hab⟩
        simp only at hi hj hab ⊢
        rcases hi with hi|hi <;> rcases hj with hj|hj
        · omega
        · simp [hi,hj]
        · omega
        · omega
      · simp [pairRow, hj]
    · simp [pairRow,hi]
  change (∑ p : UpperPair k, (pairRow k p i * d (.inl p)) * pairRow k p j) +
      (∑ p : Fin k, (((1 : Matrix (Fin k) (Fin k) K) p i) * d (.inr p)) *
        ((1 : Matrix (Fin k) (Fin k) K) p j)) = _
  rw [Finset.sum_eq_single ⟨(i,j),hij⟩ (fun p _ => hz p) (by simp)]
  have hsing : (∑ p : Fin k, (((1 : Matrix (Fin k) (Fin k) K) p i) * d (.inr p)) *
      ((1 : Matrix (Fin k) (Fin k) K) p j)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = i
    · subst p
      simp [ne_of_lt hij]
    · simp [Matrix.one_apply,hp]
  simp [pairRow,hsing]

theorem criticalCompression_injective : Function.Injective (criticalCompression (K := K) k) := by
  intro d e h
  have hpair (p : UpperPair k) : d (.inl p) = e (.inl p) := by
    rcases p with ⟨⟨i,j⟩,hij⟩
    rw [← criticalCompression_offdiag k d i j hij, ← criticalCompression_offdiag k e i j hij, h]
  funext i
  cases i with
  | inl p => exact hpair p
  | inr i =>
      have he := congrFun (congrFun h i) i
      rw [criticalCompression_apply,criticalCompression_apply,
        Fintype.sum_sum_type,Fintype.sum_sum_type] at he
      simp only [criticalFrame, Sum.elim_inl, Sum.elim_inr, hpair] at he
      have he' := add_left_cancel he
      simpa [Matrix.one_apply] using he'

theorem upperPair_card : Fintype.card (UpperPair k) = k.choose 2 := by
  classical
  let f (p : UpperPair k) : {s : Sym2 (Fin k) // ¬s.IsDiag} :=
    ⟨Sym2.mk p.val.1 p.val.2, fun h => (ne_of_lt p.property) (Sym2.mk_isDiag_iff.mp h)⟩
  have hi : Function.Injective f := by
    intro p q h
    have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases he with he|he
    · exact Subtype.ext (Prod.ext he.1 he.2)
    · exfalso
      have h1 := p.property
      have h2 := q.property
      omega
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨i,j,rfl⟩ := Sym2.exists.mp (show ∃ w : Sym2 (Fin k), w = z from ⟨_,rfl⟩)
    have hij : i ≠ j := fun h => hz (Sym2.mk_isDiag_iff.mpr h)
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨⟨(i,j),h⟩,rfl⟩
    · exact ⟨⟨(j,i),h⟩,Subtype.ext Sym2.eq_swap⟩
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Sym2.card_subtype_not_diag,
    Fintype.card_fin]

theorem criticalRows_card : Fintype.card (KernelRows k) = (k+1).choose 2 := by
  rw [Fintype.card_sum,upperPair_card,Fintype.card_fin, Nat.choose_succ_succ' k 1,
    Nat.choose_one_right,add_comm]

theorem criticalCompression_isSymm (d : KernelRows k → K) :
    (criticalCompression k d).IsSymm := by
  change (criticalCompression k d)ᵀ = _
  rw [criticalCompression, transpose_mul, transpose_mul, diagonal_transpose,
    transpose_transpose, ← Matrix.mul_assoc]

theorem criticalCompression_diagonal (d : KernelRows k → K) (i : Fin k) :
    criticalCompression k d i i =
      (∑ p : UpperPair k, (pairRow k p i * d (.inl p)) * pairRow k p i) + d (.inr i) := by
  rw [criticalCompression_apply, Fintype.sum_sum_type]
  change _ + (∑ p : Fin k, (((1 : Matrix (Fin k) (Fin k) K) p i) * d (.inr p)) *
      ((1 : Matrix (Fin k) (Fin k) K) p i)) = _
  simp [Matrix.one_apply, criticalFrame]

theorem criticalCompression_surjective_on_symmetric (T : Matrix (Fin k) (Fin k) K)
    (hT : T.IsSymm) : ∃ d : KernelRows k → K, criticalCompression k d = T := by
  let dp (p : UpperPair k) := T p.val.1 p.val.2
  let di (i : Fin k) :=
    T i i - ∑ p : UpperPair k, (pairRow k p i * dp p) * pairRow k p i
  let d : KernelRows k → K := Sum.elim dp di
  refine ⟨d,?_⟩
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with h|h|h
  · exact criticalCompression_offdiag k d i j h
  · subst j
    rw [criticalCompression_diagonal]
    change (∑ p : UpperPair k, (pairRow k p i * dp p) * pairRow k p i) +
      (T i i - ∑ p : UpperPair k, (pairRow k p i * dp p) * pairRow k p i) = T i i
    ring
  · rw [(criticalCompression_isSymm k d).apply j i, hT.apply j i]
    exact criticalCompression_offdiag k d j i h

/-- This exhibits one regular critical point with literal identity principal
pivot and an exactly invertible diagonal normal map, even in characteristic two. -/
theorem regularCriticalDiagonalPoint :
    (criticalRankPoint (K := K) k).rank = k.choose 2 ∧
    (criticalRankPoint (K := K) k).IsSymm ∧
    (criticalRankPoint (K := K) k).toBlocks₁₁ = 1 ∧
    Function.Bijective (fun d : KernelRows k → K =>
      (⟨criticalCompression k d, criticalCompression_isSymm k d⟩ :
        {T : Matrix (Fin k) (Fin k) K // T.IsSymm})) := by
  refine ⟨(criticalRankPoint_rank k).trans (upperPair_card k),
    criticalRankPoint_isSymm k,rfl, ?_,?_⟩
  · intro d e h
    exact criticalCompression_injective k (congrArg Subtype.val h)
  · rintro ⟨T,hT⟩
    obtain ⟨d,hd⟩ := criticalCompression_surjective_on_symmetric k T hT
    exact ⟨d,Subtype.ext hd⟩

def normalRowIndex (q : KernelRows k) : Fin k × Fin k :=
  Sum.elim Subtype.val (fun i => (i,i)) q

def normalCoordinateMatrix {R : Type} [Mul R]
    (Q : Matrix (KernelRows k) (Fin k) R) : Matrix (KernelRows k) (KernelRows k) R :=
  fun q p => Q p (normalRowIndex k q).1 * Q p (normalRowIndex k q).2

theorem normalCoordinateMatrix_apply (Q : Matrix (KernelRows k) (Fin k) K)
    (d : KernelRows k → K) (q : KernelRows k) :
    (normalCoordinateMatrix k Q *ᵥ d) q =
      (Qᵀ * diagonal d * Q) (normalRowIndex k q).1 (normalRowIndex k q).2 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.transpose_apply,normalCoordinateMatrix]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem criticalNormalCoordinate_det_ne_zero :
    (normalCoordinateMatrix k (criticalFrame (K := K) k)).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro d e h
  apply criticalCompression_injective k
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (normalCoordinateMatrix_apply k _ d (.inl ⟨(i,j),hij⟩)).symm.trans
      ((congrFun h _).trans (normalCoordinateMatrix_apply k _ e (.inl ⟨(i,j),hij⟩)))
  · subst j
    exact (normalCoordinateMatrix_apply k _ d (.inr i)).symm.trans
      ((congrFun h _).trans (normalCoordinateMatrix_apply k _ e (.inr i)))
  · rw [(criticalCompression_isSymm k d).apply j i,(criticalCompression_isSymm k e).apply j i]
    exact (normalCoordinateMatrix_apply k _ d (.inl ⟨(j,i),hij⟩)).symm.trans
      ((congrFun h _).trans (normalCoordinateMatrix_apply k _ e (.inl ⟨(j,i),hij⟩)))

end AtlasGraphSym
#print axioms AtlasGraphSym.criticalRankPoint_rank
#print axioms AtlasGraphSym.criticalRankPoint_isSymm
#print axioms AtlasGraphSym.criticalFrame_spans_kernel
#print axioms AtlasGraphSym.criticalCompression_offdiag
#print axioms AtlasGraphSym.criticalCompression_injective
#print axioms AtlasGraphSym.upperPair_card
#print axioms AtlasGraphSym.criticalRows_card
#print axioms AtlasGraphSym.criticalCompression_surjective_on_symmetric
#print axioms AtlasGraphSym.regularCriticalDiagonalPoint
#print axioms AtlasGraphSym.criticalNormalCoordinate_det_ne_zero
