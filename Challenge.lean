module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

open Matrix
open scoped Matrix Topology

namespace AtlasK4OddMinorSparse
def exactOffdiag : Array (Array ℤ) := #[#[0,1853229,2334573,2334573,1853229,1151269,-232595,88301,88301,-232595],
#[1853229,0,1853229,2334573,2334573,-232595,1151269,-232595,88301,88301],
#[2334573,1853229,0,1853229,2334573,88301,-232595,1151269,-232595,88301],
#[2334573,2334573,1853229,0,1853229,88301,88301,-232595,1151269,-232595],
#[1853229,2334573,2334573,1853229,0,-232595,88301,88301,-232595,1151269],
#[1151269,-232595,88301,88301,-232595,0,2334573,2495021,2495021,2334573],
#[-232595,1151269,-232595,88301,88301,2334573,0,2334573,2495021,2495021],
#[88301,-232595,1151269,-232595,88301,2495021,2334573,0,2334573,2495021],
#[88301,88301,-232595,1151269,-232595,2495021,2495021,2334573,0,2334573],
#[-232595,88301,88301,-232595,1151269,2334573,2495021,2495021,2334573,0]]
end AtlasK4OddMinorSparse

namespace AtlasK4PolynomialOrbit
abbrev Idx := Fin 10
def fixture (i j : Idx) : ℤ :=
  (AtlasK4OddMinorSparse.exactOffdiag[i.val]!)[j.val]!
end AtlasK4PolynomialOrbit

namespace AtlasGraphSym
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev OffDiag (ι : Type) := {s : Sym2 ι // ¬s.IsDiag}
def offDiagData (M : Matrix ι ι K) (hs : M.IsSymm) (q : OffDiag ι) : K :=
  Sym2.lift ⟨fun i j => M i j, fun i j => (hs.apply i j).symm⟩ q.val
end AtlasGraphSym


namespace AtlasGraphSym
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def offDiagLoad (y : OffDiag ι → ℂ) : Matrix ι ι ℂ := fun i j =>
  if h : ¬(Sym2.mk i j).IsDiag then y ⟨Sym2.mk i j,h⟩ else 0
def affineDiagonalFiber (M : Matrix ι ι ℂ) (r : ℕ) : Set (ι → ℂ) :=
  {d | (M + diagonal d).rank ≤ r}

variable (k : ℕ)
abbrev UpperPair := {p : Fin k × Fin k // p.1 < p.2}
abbrev KernelRows := UpperPair k ⊕ Fin k
def normalRowIndex (q : KernelRows k) : Fin k × Fin k :=
  Sum.elim Subtype.val (fun i => (i,i)) q
def normalCoordinateMatrix {R : Type} [Mul R]
    (Q : Matrix (KernelRows k) (Fin k) R) : Matrix (KernelRows k) (KernelRows k) R :=
  fun q p => Q p (normalRowIndex k q).1 * Q p (normalRowIndex k q).2
end AtlasGraphSym

namespace AtlasGraphSym
variable (r k : ℕ) (e : UpperPair k ≃ Fin r)
def numeratorFrame {R : Type} [CommRing R] (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin r) (Fin k) R) : Matrix (KernelRows k) (Fin k) R :=
  fun p i => Sum.elim (fun q => (-(A.adjugate * B)) (e q) i)
    (fun q => A.det * (1 : Matrix (Fin k) (Fin k) R) q i) p
end AtlasGraphSym

namespace AtlasK4SeedRegular
open AtlasGraphSym
def pair : Fin 6 → UpperPair 4 := ![
  ⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
  ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩]
def pairIdx (p : UpperPair 4) : Fin 6 :=
  if p.val.1 = 0 then
    if p.val.2 = 1 then 0 else if p.val.2 = 2 then 1 else 2
  else if p.val.1 = 1 then if p.val.2 = 2 then 3 else 4
  else 5
theorem pairLeft : ∀ p, pair (pairIdx p) = p := by decide
theorem pairRight : ∀ i, pairIdx (pair i) = i := by decide
def pairE : UpperPair 4 ≃ Fin 6 := ⟨pairIdx,pair,pairLeft,pairRight⟩
end AtlasK4SeedRegular

namespace AtlasK4SeedCalibration
open AtlasK4SeedRegular AtlasK4PolynomialOrbit AtlasGraphSym
def observed : Matrix Idx Idx ℂ := fun i j => (fixture i j : ℂ)
theorem fixture_symm : ∀ i j, fixture i j = fixture j i := by decide
theorem observed_symm : observed.IsSymm := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun x : ℤ => (x : ℂ)) (fixture_symm j i)
noncomputable def datum : OffDiag Idx → ℂ := offDiagData observed observed_symm

set_option warningAsError false in
theorem count12 : (affineDiagonalFiber (offDiagLoad datum) 6).ncard = 12 := by
  sorry

set_option warningAsError false in
theorem physical_regular (d : Idx → ℂ) (hd : d ∈ affineDiagonalFiber (offDiagLoad datum) 6) :
    (offDiagLoad datum + diagonal d).rank = 6 ∧
    ∃ E : Fin 6 ⊕ Fin 4 ≃ Idx,
      let A := (offDiagLoad datum + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
      let B := (offDiagLoad datum + diagonal d).submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
      A.det ≠ 0 ∧ (normalCoordinateMatrix 4 (numeratorFrame 6 4 pairE A B)).det ≠ 0 := by
  sorry

set_option warningAsError false in
theorem generic_complex_twelve_rank_six :
    ∃ p : MvPolynomial (OffDiag Idx) ℂ, p ≠ 0 ∧
      (∃ y : OffDiag Idx → ℂ, MvPolynomial.eval y p ≠ 0) ∧
      ∀ y : OffDiag Idx → ℂ, MvPolynomial.eval y p ≠ 0 →
        (affineDiagonalFiber (offDiagLoad y) 6).ncard = 12 ∧
          ∀ d ∈ affineDiagonalFiber (offDiagLoad y) 6, (offDiagLoad y + diagonal d).rank = 6 := by
  sorry
end AtlasK4SeedCalibration

namespace AtlasK4RealChamber
open AtlasGraphSym AtlasK4PolynomialOrbit
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def loadReal (y : OffDiag ι → ℝ) : Matrix ι ι ℝ := fun i j =>
  if h : ¬(Sym2.mk i j).IsDiag then y ⟨Sym2.mk i j,h⟩ else 0
def observedR : Matrix Idx Idx ℝ := fun i j => (fixture i j : ℝ)
theorem observedR_symm : observedR.IsSymm := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun x : ℤ => (x : ℝ)) (AtlasK4SeedCalibration.fixture_symm j i)
noncomputable def center : OffDiag Idx → ℝ := offDiagData observedR observedR_symm
end AtlasK4RealChamber

namespace AtlasCommonAnchor
open AtlasK4PolynomialOrbit
def anchor : Fin 6 ↪ Idx := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
end AtlasCommonAnchor

namespace AtlasAnchoredCovariance
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4RealChamber
def anchoredCovariance (e : Fin 6 ↪ Idx) (y : OffDiag Idx → ℝ) (t : Idx → ℝ) :
    Set (Matrix Idx (Fin 6) ℝ) :=
  {L | (∀ i j, i < j → L (e i) j = 0) ∧ (∀ i, L (e i) i ≠ 0) ∧
      ∃ d : Idx → ℝ, L * Lᵀ = loadReal y + diagonal d ∧ ∀ i, 0 < t i - d i }
end AtlasAnchoredCovariance

namespace AtlasAnchoredCovarianceFullSupport
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4RealChamber AtlasAnchoredCovariance
def permitted (j : Fin 6) (r : Idx) : Prop := j.val ≤ r.val
noncomputable def fullSupportCovariance (y : OffDiag Idx → ℝ) (t : Idx → ℝ) :
    Set (Matrix Idx (Fin 6) ℝ) :=
  anchoredCovariance AtlasCommonAnchor.anchor y t ∩ {L | ∀ j r, permitted j r → L r j ≠ 0}

set_option warningAsError false in
theorem covariance_exact_768_full_support :
    ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
      (AtlasK4RealChamber.center,fun _ => 13598513) ∈ V ∧
      ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
        (fullSupportCovariance w.1 w.2).ncard = 768 := by
  sorry
end AtlasAnchoredCovarianceFullSupport

namespace AtlasCovarianceLoadings
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4RealChamber
def loadingDiagonals (y : OffDiag Idx → ℝ) (t : Idx → ℝ) : Set (Idx → ℝ) :=
  {d | (∃ L : Matrix Idx (Fin 6) ℝ, L * Lᵀ = loadReal y + diagonal d) ∧
    ∀ i, 0 < t i - d i}
set_option warningAsError false in
theorem covariance_twelve_loading_classes :
    ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
      (AtlasK4RealChamber.center,fun _ => 13598513) ∈ V ∧
      ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
        (loadingDiagonals w.1 w.2).ncard = 12 ∧
        ∀ d ∈ loadingDiagonals w.1 w.2,
          (∀ i, 0 < w.2 i - d i) ∧
          ∀ L M : Matrix Idx (Fin 6) ℝ,
            L * Lᵀ = loadReal w.1 + diagonal d →
            M * Mᵀ = loadReal w.1 + diagonal d →
            L.rank = 6 ∧ M.rank = 6 ∧
              loadReal w.1 + diagonal w.2 = L * Lᵀ + diagonal (fun i => w.2 i - d i) ∧
              ∃ U : Matrix (Fin 6) (Fin 6) ℝ, M = L * U ∧ U * Uᵀ = 1 := by
  sorry
end AtlasCovarianceLoadings
