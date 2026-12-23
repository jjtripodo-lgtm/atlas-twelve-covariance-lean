module

public import AtlasCriticalDiagonalFrame

@[expose] public section

namespace AtlasGraphSym
open Matrix Algebra Cardinal
open scoped Matrix Sym2
variable {K : Type} [Field K]
variable (r k : ℕ) (e : UpperPair k ≃ Fin r)

/-- Numerator of a diagonal chart's kernel frame: [−adj(A)B; det(A)I].
Its columns are the actual kernel columns after division by det(A). -/
def numeratorFrame {R : Type} [CommRing R] (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin r) (Fin k) R) : Matrix (KernelRows k) (Fin k) R :=
  fun p i => Sum.elim (fun q => (-(A.adjugate * B)) (e q) i)
    (fun q => A.det * (1 : Matrix (Fin k) (Fin k) R) q i) p

noncomputable def genericNormalDet : PivotPoly K r k :=
  (normalCoordinateMatrix k (numeratorFrame r k e (genericPivot K r k) (genericUpper K r k))).det

theorem numeratorFrame_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (numeratorFrame r k e A B).map f = numeratorFrame r k e (A.map f) (B.map f) := by
  apply Matrix.ext
  intro p i
  cases p with
  | inl p =>
    change f (-(A.adjugate * B) (e p) i) =
      -((A.map f).adjugate * B.map f) (e p) i
    rw [map_neg]
    exact congrArg Neg.neg (congrFun (congrFun
      (by
        rw [Matrix.map_mul]
        have he : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
        rw [he] :
        (A.adjugate * B).map f = (A.map f).adjugate * B.map f) (e p)) i)
  | inr p =>
    change f (A.det * (1 : Matrix (Fin k) (Fin k) R) p i) =
      (A.map f).det * (1 : Matrix (Fin k) (Fin k) S) p i
    rw [map_mul, f.map_det]
    simp [Matrix.one_apply]

theorem normalCoordinateMatrix_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (Q : Matrix (KernelRows k) (Fin k) R) :
    (normalCoordinateMatrix k Q).map f = normalCoordinateMatrix k (Q.map f) := by
  apply Matrix.ext
  intro q p
  exact map_mul f _ _

theorem genericNormalDet_specializes (A : Matrix (Fin r) (Fin r) K)
    (B : Matrix (Fin r) (Fin k) K) (hs : A.IsSymm) :
    MvPolynomial.aeval (pivotValues K r k A B hs) (genericNormalDet (K := K) r k e) =
      (normalCoordinateMatrix k (numeratorFrame r k e A B)).det := by
  let f : PivotPoly K r k →ₐ[K] K := MvPolynomial.aeval (pivotValues K r k A B hs)
  have ha : (genericPivot K r k).map f = A := by
    apply Matrix.ext
    intro i j
    simp [f,genericPivot,pivotValues,Sym2.lift_mk]
  have hb : (genericUpper K r k).map f = B := by
    apply Matrix.ext
    intro i j
    simp [f,genericUpper,pivotValues]
  change f (genericNormalDet (K := K) r k e) = _
  unfold genericNormalDet
  rw [f.map_det]
  change ((normalCoordinateMatrix k
    (numeratorFrame r k e (genericPivot K r k) (genericUpper K r k))).map f.toRingHom).det = _
  rw [normalCoordinateMatrix_map k f.toRingHom,
    numeratorFrame_map r k e f.toRingHom]
  exact congrArg (fun Q => (normalCoordinateMatrix k Q).det) (congrArg₂ (numeratorFrame r k e) ha hb)

theorem genericNormalDet_ne_zero : genericNormalDet (K := K) r k e ≠ 0 := by
  let B : Matrix (Fin r) (Fin k) K := fun i j => -pairRow k (e.symm i) j
  have hn : numeratorFrame r k e (1 : Matrix (Fin r) (Fin r) K) B = criticalFrame k := by
    apply Matrix.ext
    intro p i
    cases p with
    | inl p =>
      change (-((1 : Matrix (Fin r) (Fin r) K).adjugate * B)) (e p) i = pairRow k p i
      rw [Matrix.adjugate_one, Matrix.one_mul B]
      change -(-pairRow k (e.symm (e p)) i) = _
      rw [Equiv.symm_apply_apply, neg_neg]
    | inr p =>
      simp [numeratorFrame,criticalFrame]
  intro h
  have hs : (1 : Matrix (Fin r) (Fin r) K).IsSymm := by simp [Matrix.IsSymm]
  have hq := genericNormalDet_specializes r k e 1 B hs
  rw [h,map_zero,hn] at hq
  exact criticalNormalCoordinate_det_ne_zero k hq.symm

/-- On the invertible principal pivot, the tested polynomial frame scales the
ordinary kernel chart by the nonzero pivot determinant. -/
theorem numeratorFrame_normalized (A : Matrix (Fin r) (Fin r) K)
    (B : Matrix (Fin r) (Fin k) K) (hA : A.det ≠ 0) :
    numeratorFrame r k e A B = A.det •
      (fun p i => Sum.elim (fun q => (-(A⁻¹ * B)) (e q) i)
        (fun q => (1 : Matrix (Fin k) (Fin k) K) q i) p :
          Matrix (KernelRows k) (Fin k) K) := by
  have hAdj : A.det • A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hA,one_smul]
  apply Matrix.ext
  intro p i
  cases p with
  | inl p =>
    change (-(A.adjugate * B)) (e p) i = A.det * (-(A⁻¹ * B)) (e p) i
    rw [← hAdj, Matrix.smul_mul, ← smul_neg]
    rfl
  | inr p => rfl

end AtlasGraphSym
#print axioms AtlasGraphSym.numeratorFrame_map
#print axioms AtlasGraphSym.genericNormalDet_specializes
#print axioms AtlasGraphSym.genericNormalDet_ne_zero
#print axioms AtlasGraphSym.numeratorFrame_normalized
