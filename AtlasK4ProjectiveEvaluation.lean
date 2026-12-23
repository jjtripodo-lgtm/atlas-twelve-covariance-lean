module

public import AtlasK4MultilinearAmbient
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace AtlasK4PolynomialOrbit
open MvPolynomial Matrix
open scoped BigOperators

variable (K : Type*) [Field K]

def tapeCoordinate (w : Idx → K × K) (v : Vars) : K :=
  if v.2 then (w v.1).2 else (w v.1).1

/-- The original projective pencil, with two independent homogeneous
coordinates in each column. No chart is selected. -/
def projectiveFixture (w : Idx → K × K) : Matrix Idx Idx K :=
  Matrix.of fun i j =>
    (fixture i j : K) * (w j).1 + if i=j then (w j).2 else 0

theorem rowPoly_at_tape (w : Idx → K × K) (q : Row) :
    eval (tapeCoordinate K w) (rowPoly K q) =
      (∏ j : Fin 3, tapeCoordinate K w (q.u j,q.o j)) *
        ((projectiveFixture K w).submatrix q.r q.c).det := by
  rw [rowPoly, map_mul, map_prod, RingHom.map_det]
  have h : (eval (tapeCoordinate K w)).mapMatrix (mat K q) =
      (projectiveFixture K w).submatrix q.r q.c := by
    apply Matrix.ext
    intro i j
    change eval (tapeCoordinate K w) (mat K q i j) = _
    by_cases e : q.r i = q.c j
    · simp [mat, e, projectiveFixture, tapeCoordinate]
    · simp [mat, e, projectiveFixture, tapeCoordinate]
  rw [h]
  simp only [eval_X]

theorem eval_spanRows_zero (w : Idx → K × K) (hw : (projectiveFixture K w).rank ≤ 6)
    (p : MvPolynomial Vars K) (hp : p ∈ spanRows K) :
    eval (tapeCoordinate K w) p = 0 := by
  classical
  apply Submodule.span_induction (p := fun f _ => eval (tapeCoordinate K w) f = 0)
    (s := Set.range (rowPoly K)) _ _ _ _ hp
  · rintro _ ⟨q, rfl⟩
    rw [rowPoly_at_tape]
    have hminor : ((projectiveFixture K w).submatrix q.r q.c).det = 0 := by
      by_contra hn
      have hr := Matrix.rank_submatrix_le (projectiveFixture K w) q.r q.c
      rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hr
      omega
    rw [hminor, mul_zero]
  · exact map_zero _
  · intro x y _ _ hx hy
    simp [hx,hy]
  · intro a x _ hx
    rw [Algebra.smul_def, map_mul, hx, mul_zero]

noncomputable def placedRows : Submodule K (multilinearAmbient K) :=
  (spanRows K).comap (multilinearAmbient K).subtype

noncomputable def tapeFunctional (w : Idx → K × K) : Module.Dual K (multilinearAmbient K) :=
  (aeval (tapeCoordinate K w)).toLinearMap.comp (multilinearAmbient K).subtype

theorem tapeFunctional_boolMonomial (w : Idx → K × K) (b : Idx → Bool) :
    tapeFunctional K w ⟨boolMonomial K b, Submodule.subset_span ⟨b,rfl⟩⟩ =
      ∏ i : Idx, tapeCoordinate K w (i,b i) := by
  change eval (tapeCoordinate K w) (boolMonomial K b) = _
  have h : boolMonomial K b = ∏ i : Idx, X (i,b i) := by
    simpa only [boolMonomial,boolExp, X] using
      (monomial_sum_one (R:=K) Finset.univ (fun i : Idx => Finsupp.single (i,b i) 1))
  rw [h, map_prod]
  simp only [eval_X]

theorem tape_mem_annihilator (w : Idx → K × K) (hw : (projectiveFixture K w).rank ≤ 6) :
    tapeFunctional K w ∈ (placedRows K).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator (tapeFunctional K w)).2
  intro p hp
  change eval (tapeCoordinate K w) (p : MvPolynomial Vars K) = 0
  exact eval_spanRows_zero K w hw p hp

theorem placedRows_rank :
    Module.finrank K (placedRows K) = Module.finrank K (spanRows K) :=
  (Submodule.comapSubtypeEquivOfLe (spanRows_le_multilinear K)).finrank_eq

theorem annihilator_finrank_le_12 (hr : 1012 ≤ Module.finrank K (spanRows K)) :
    Module.finrank K (placedRows K).dualAnnihilator ≤ 12 := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (placedRows K)
  rw [placedRows_rank, multilinear_finrank_eq_1024] at h
  omega

/-- When the twelve actual affine seed evaluations are independent, they
exhaust the whole linear annihilator. This is a span equality, not itself a
claim that the linear span contains no other Segre points. -/
theorem seeded_annihilator_span (d : Fin 12 → Idx → K)
    (hr : 1012 ≤ Module.finrank K (spanRows K))
    (hs : ∀ j, (projectiveFixture K (fun i => (1,d j i))).rank ≤ 6)
    (hi : LinearIndependent K (fun j => tapeFunctional K (fun i => (1,d j i)))) :
    Submodule.span K (Set.range (fun j => tapeFunctional K (fun i => (1,d j i)))) =
      (placedRows K).dualAnnihilator := by
  let f (j : Fin 12) := tapeFunctional K (fun i => (1,d j i))
  let S := Submodule.span K (Set.range f)
  let v (j : Fin 12) : S := ⟨f j, Submodule.subset_span ⟨j,rfl⟩⟩
  let : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range f)
  have hli : LinearIndependent K v :=
    (show LinearIndependent K (S.subtype ∘ v) from hi).of_comp _
  have hrS : 12 ≤ Module.finrank K S := by
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact tape_mem_annihilator K _ (hs j)
  · exact le_trans (annihilator_finrank_le_12 K hr) hrS

theorem projective_tape_in_seed_span (d : Fin 12 → Idx → K)
    (hr : 1012 ≤ Module.finrank K (spanRows K))
    (hs : ∀ j, (projectiveFixture K (fun i => (1,d j i))).rank ≤ 6)
    (hi : LinearIndependent K (fun j => tapeFunctional K (fun i => (1,d j i))))
    (w : Idx → K × K) (hw : (projectiveFixture K w).rank ≤ 6) :
    tapeFunctional K w ∈
      Submodule.span K (Set.range (fun j => tapeFunctional K (fun i => (1,d j i)))) := by
  rw [seeded_annihilator_span K d hr hs hi]
  exact tape_mem_annihilator K w hw

#print axioms tapeFunctional_boolMonomial
#print axioms seeded_annihilator_span
#print axioms projective_tape_in_seed_span
#print axioms rowPoly_at_tape
#print axioms eval_spanRows_zero
#print axioms tape_mem_annihilator
#print axioms annihilator_finrank_le_12
end AtlasK4PolynomialOrbit
