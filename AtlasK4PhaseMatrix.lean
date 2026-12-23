module

public import AtlasK4PolynomialTransfer
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace AtlasK4PolynomialOrbit
open Matrix MvPolynomial
open scoped BigOperators

noncomputable def phaseMatrix (R : Type*) [CommRing R] {n : ℕ}
    (rs : Fin n → Row) (cs : Fin n → Fin 5 → Vars →₀ ℕ) : Matrix (Fin n) (Fin n) (Polynomial R) :=
  fun i j => ∑ k : Fin 5,
    Polynomial.C ((rowPoly R (rs i)).coeff (cs j k)) * Polynomial.X^k.val

noncomputable def phaseTest (R : Type*) [CommRing R] {n : ℕ} (x : R)
    (rs : Fin n → Row) (cs : Fin n → Fin 5 → Vars →₀ ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => ∑ k : Fin 5, ((rowPoly R (rs i)).coeff (cs j k)) * x^k.val

theorem phaseMatrix_eval (R : Type*) [CommRing R] {n : ℕ} (x : R)
    (rs : Fin n → Row) (cs : Fin n → Fin 5 → Vars →₀ ℕ) :
    (Polynomial.eval₂RingHom (Int.castRingHom R) x).mapMatrix (phaseMatrix ℤ rs cs) =
      phaseTest R x rs cs := by
  apply Matrix.ext
  intro i j
  change Polynomial.eval₂RingHom (Int.castRingHom R) x ((phaseMatrix ℤ rs cs) i j) = _
  unfold phaseMatrix phaseTest
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  congr 1
  rw [← MvPolynomial.coeff_map, map_rowPoly]

theorem phaseDet_eval (R : Type*) [CommRing R] {n : ℕ} (x : R)
    (rs : Fin n → Row) (cs : Fin n → Fin 5 → Vars →₀ ℕ) :
    Polynomial.eval₂RingHom (Int.castRingHom R) x (phaseMatrix ℤ rs cs).det =
      (phaseTest R x rs cs).det := by
  rw [RingHom.map_det, phaseMatrix_eval]

#print axioms phaseDet_eval
end AtlasK4PolynomialOrbit
