module

public import AtlasK4OddMinorSparse
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

open Matrix MvPolynomial
open scoped BigOperators

namespace AtlasK4PolynomialOrbit

abbrev Idx := Fin 10
abbrev Vars := Idx × Bool

def fixture (i j : Idx) : ℤ :=
  (AtlasK4OddMinorSparse.exactOffdiag[i.val]!)[j.val]!

def g (i : Idx) : Idx := Fin.ofNat 10 (i.val / 5 * 5 + (i.val + 1) % 5)
def h (i : Idx) : Idx := Fin.ofNat 10 (i.val / 5 * 5 + (5 - i.val % 5) % 5)

def gInv (i : Idx) : Idx := Fin.ofNat 10 (i.val / 5 * 5 + (i.val + 4) % 5)
theorem gLeft : ∀ i, gInv (g i) = i := by decide +kernel
theorem gRight : ∀ i, g (gInv i) = i := by decide +kernel
theorem hInv : ∀ i, h (h i) = i := by decide +kernel

def gp : Equiv.Perm Idx := ⟨g,gInv,gLeft,gRight⟩
def hp : Equiv.Perm Idx := ⟨h,h,hInv,hInv⟩

theorem fixture_g : ∀ i j, fixture (g i) (g j) = fixture i j := by decide +kernel
theorem fixture_h : ∀ i j, fixture (h i) (h j) = fixture i j := by decide +kernel

structure Row where
  r : Fin 7 ↪ Idx
  c : Fin 7 ↪ Idx
  u : Fin 3 ↪ Idx
  o : Fin 3 → Bool
  disj : ∀ i j, c i ≠ u j

def Row.move (q : Row) (p : Equiv.Perm Idx) : Row where
  r := q.r.trans p.toEmbedding
  c := q.c.trans p.toEmbedding
  u := q.u.trans p.toEmbedding
  o := q.o
  disj := fun i j eq => q.disj i j (p.injective eq)

variable (R : Type*) [CommRing R]

noncomputable def mat (q : Row) : Matrix (Fin 7) (Fin 7) (MvPolynomial Vars R) :=
  fun i j => C ((fixture (q.r i) (q.c j) : ℤ) : R) * X (q.c j,false)
    + if q.r i = q.c j then X (q.c j,true) else 0

noncomputable def rowPoly (q : Row) : MvPolynomial Vars R :=
  (∏ j : Fin 3, X (q.u j,q.o j)) * (mat R q).det

def vmove (p : Equiv.Perm Idx) (v : Vars) : Vars := (p v.1,v.2)

theorem rename_row (p : Equiv.Perm Idx)
    (hf : ∀ i j, fixture (p i) (p j) = fixture i j) (q : Row) :
    rename (vmove p) (rowPoly R q) = rowPoly R (q.move p) := by
  let t := rename (R := R) (vmove p)
  have hd : t.mapMatrix (mat R q) = mat R (q.move p) := by
    apply Matrix.ext
    intro i j
    change t (mat R q i j) = mat R (q.move p) i j
    by_cases e : q.r i = q.c j <;>
      simp [t,mat,Row.move,vmove,hf,p.injective.eq_iff,e]
  have hx : (∏ j : Fin 3, t (X (q.u j,q.o j))) =
      ∏ j : Fin 3, X ((q.move p).u j,(q.move p).o j) := by
    apply Finset.prod_congr rfl
    intro a _
    simp [t,vmove,Row.move]
  change t (rowPoly R q) = rowPoly R (q.move p)
  unfold rowPoly
  rw [map_mul, map_prod, hx, AlgHom.map_det, hd]

noncomputable def spanRows : Submodule R (MvPolynomial Vars R) :=
  Submodule.span R (Set.range (rowPoly R))

theorem rename_span (p : Equiv.Perm Idx)
    (hf : ∀ i j, fixture (p i) (p j) = fixture i j) :
    Submodule.map (rename (R := R) (vmove p)).toLinearMap (spanRows R) ≤ spanRows R := by
  apply (Submodule.map_le_iff_le_comap).2
  apply Submodule.span_le.2
  rintro x ⟨q,rfl⟩
  change rename (vmove p) (rowPoly R q) ∈ spanRows R
  rw [rename_row R p hf]
  exact Submodule.subset_span ⟨q.move p,rfl⟩

theorem rotation_span :
    Submodule.map (rename (R := R) (vmove gp)).toLinearMap (spanRows R) ≤ spanRows R :=
  rename_span R gp fixture_g

theorem reflection_span :
    Submodule.map (rename (R := R) (vmove hp)).toLinearMap (spanRows R) ≤ spanRows R :=
  rename_span R hp fixture_h

#print axioms rotation_span
#print axioms reflection_span
end AtlasK4PolynomialOrbit
