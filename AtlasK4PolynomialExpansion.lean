module

public import AtlasK4PolynomialOrbit
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

namespace AtlasK4PolynomialOrbit
open Matrix MvPolynomial
open scoped BigOperators

variable (R : Type*) [CommRing R]

def chosenConst (q : Row) (s : Finset (Fin 7)) : Matrix (Fin 7) (Fin 7) R :=
  fun i j => if j ∈ s then if q.r i = q.c j then 1 else 0
    else ((fixture (q.r i) (q.c j) : ℤ) : R)

def chosenVar (q : Row) (s : Finset (Fin 7)) (j : Fin 7) : Vars :=
  (q.c j, decide (j ∈ s))

noncomputable def onlyY (q : Row) : Matrix (Fin 7) (Fin 7) (MvPolynomial Vars R) :=
  fun i j => C ((fixture (q.r i) (q.c j) : ℤ) : R) * X (q.c j,false)

noncomputable def onlyX (q : Row) : Matrix (Fin 7) (Fin 7) (MvPolynomial Vars R) :=
  fun i j => if q.r i = q.c j then X (q.c j,true) else 0

private theorem det_piecewise_add {ι S : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing S] (A B : Matrix ι ι S) :
    (A+B).det = ∑ u : Finset ι, Matrix.det (Matrix.of (u.piecewise A B)) :=
  detRowAlternating.toMultilinearMap.map_add_univ A B

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem chosen_det_expansion (q : Row) :
    (mat R q).det =
      ∑ s : Finset (Fin 7), (∏ j : Fin 7, X (chosenVar q s j)) *
        C ((chosenConst R q s).det) := by
  classical
  have hsplit : (mat R q)ᵀ = (onlyX R q)ᵀ + (onlyY R q)ᵀ := by
    apply Matrix.ext
    intro i j
    simp [mat,onlyX,onlyY,add_comm]
  rw [← Matrix.det_transpose (mat R q), hsplit]
  rw [det_piecewise_add]
  apply Finset.sum_congr rfl
  intro s _
  change Matrix.det (Matrix.of (s.piecewise (onlyX R q)ᵀ (onlyY R q)ᵀ)) = _
  let a := (C : R →+* MvPolynomial Vars R).mapMatrix ((chosenConst R q s)ᵀ)
  have has : Matrix.of (s.piecewise (onlyX R q)ᵀ (onlyY R q)ᵀ) =
      Matrix.of (fun i j => X (chosenVar q s i) * a i j) := by
    apply Matrix.ext
    intro i j
    by_cases si : i ∈ s <;> by_cases d : q.r j = q.c i <;>
      simp [a,Finset.piecewise,si,d,chosenConst,chosenVar,onlyX,onlyY,mul_comm]
  rw [has, Matrix.det_mul_column, ← RingHom.map_det, Matrix.det_transpose]

noncomputable def rowExp (q : Row) (s : Finset (Fin 7)) : Vars →₀ ℕ :=
  (∑ j : Fin 3, Finsupp.single (q.u j,q.o j) 1) +
    (∑ j : Fin 7, Finsupp.single (chosenVar q s j) 1)

theorem rowPoly_expansion (q : Row) :
    rowPoly R q = ∑ s : Finset (Fin 7),
      monomial (rowExp q s) ((chosenConst R q s).det) := by
  rw [rowPoly, chosen_det_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have un {n : ℕ} (v : Fin n → Vars) :
      (∏ j : Fin n, (X (v j) : MvPolynomial Vars R)) =
        monomial (∑ j : Fin n, Finsupp.single (v j) 1) 1 := by
    have h := monomial_sum_prod (R := R) (Finset.univ : Finset (Fin n))
      (fun j => Finsupp.single (v j) 1) (fun _ => (1 : R))
    simpa [X] using h.symm
  rw [un, un, ← mul_assoc, monomial_mul_monomial, mul_comm _ (C _), C_mul_monomial]
  simp [rowExp]

theorem coefficient_sum (q : Row) (b : Vars →₀ ℕ) :
    (rowPoly R q).coeff b =
      ∑ s : Finset (Fin 7), if rowExp q s = b then (chosenConst R q s).det else 0 := by
  classical
  rw [rowPoly_expansion]
  simp [coeff_monomial]

#print axioms coefficient_sum
end AtlasK4PolynomialOrbit
