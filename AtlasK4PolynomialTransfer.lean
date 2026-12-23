module

public import AtlasK4PolynomialOrbit
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace AtlasK4PolynomialOrbit
open Matrix MvPolynomial
open scoped BigOperators

theorem map_rowPoly (R : Type*) [CommRing R] (q : Row) :
    map (Int.castRingHom R) (rowPoly ℤ q) = rowPoly R q := by
  let f : MvPolynomial Vars ℤ →+* MvPolynomial Vars R := map (Int.castRingHom R)
  have hm : f.mapMatrix (mat ℤ q) = mat R q := by
    apply Matrix.ext
    intro i j
    change f (mat ℤ q i j) = mat R q i j
    by_cases e : q.r i = q.c j <;> simp [f,mat,e]
  change f (rowPoly ℤ q) = rowPoly R q
  unfold rowPoly
  rw [map_mul, map_prod, RingHom.map_det, hm]
  simp [f]

noncomputable def coeffMat (R : Type*) [CommRing R] {n : ℕ}
    (rs : Fin n → Row) (cs : Fin n → Vars →₀ ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => (rowPoly R (rs i)).coeff (cs j)

theorem coeffMat_map_int (R : Type*) [CommRing R] {n : ℕ}
    (rs : Fin n → Row) (cs : Fin n → Vars →₀ ℕ) :
    (Int.castRingHom R).mapMatrix (coeffMat ℤ rs cs) = coeffMat R rs cs := by
  apply Matrix.ext
  intro i j
  change Int.castRingHom R ((rowPoly ℤ (rs i)).coeff (cs j)) =
    (rowPoly R (rs i)).coeff (cs j)
  rw [← MvPolynomial.coeff_map, map_rowPoly]

theorem rational_minor_nonsingular_of_mod101 {n : ℕ}
    (rs : Fin n → Row) (cs : Fin n → Vars →₀ ℕ)
    (hn : (coeffMat (ZMod 101) rs cs).det ≠ 0) :
    (coeffMat ℚ rs cs).det ≠ 0 := by
  rw [← coeffMat_map_int (ZMod 101), ← (Int.castRingHom (ZMod 101)).map_det] at hn
  rw [← coeffMat_map_int ℚ, ← (Int.castRingHom ℚ).map_det]
  intro hz
  change ((coeffMat ℤ rs cs).det : ℚ) = 0 at hz
  have hi : (coeffMat ℤ rs cs).det = 0 := by exact_mod_cast hz
  exact hn (by simp [hi])

#print axioms rational_minor_nonsingular_of_mod101
end AtlasK4PolynomialOrbit
