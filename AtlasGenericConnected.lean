module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import AtlasGraphFiniteSpecialization
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

open Set
namespace AtlasFlagship

/-- The complement of a single complex multivariate algebraic locus is path
connected when it is nonempty. The complex affine line joining two good points
has only finitely many bad parameters, so it supplies the connection. -/
theorem complex_nonvanishing_pathConnected {ι : Type*} (p : MvPolynomial ι ℂ)
    (hne : {x : ι → ℂ | MvPolynomial.eval x p ≠ 0}.Nonempty) :
    IsPathConnected {x : ι → ℂ | MvPolynomial.eval x p ≠ 0} := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨x,hx,?_⟩
  intro y hy
  let F (t : ℂ) (i : ι) := x i + t * (y i - x i)
  let g (i : ι) : Polynomial ℂ := Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i-x i)
  let Q := MvPolynomial.eval₂ Polynomial.C g p
  have hQ (t : ℂ) : Q.eval t = MvPolynomial.eval (F t) p := by
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C g p) = _
    rw [MvPolynomial.eval₂_comp_left]
    simp only [MvPolynomial.eval]
    congr 1
    · ext a
      simp
    · funext i
      simp [g,F]
  have h0 : F 0 = x := by funext i; simp [F]
  have h1 : F 1 = y := by funext i; simp [F]
  have hQne : Q ≠ 0 := by
    intro h
    have hp := hQ 0
    rw [h,h0,Polynomial.eval_zero] at hp
    exact hx hp.symm
  let S : Set ℂ := (Q.roots.toFinset : Set ℂ)ᶜ
  have hS : IsPathConnected S := Q.roots.toFinset.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have good (t : ℂ) : t ∈ S ↔ MvPolynomial.eval (F t) p ≠ 0 := by
    change t ∉ (Q.roots.toFinset : Set ℂ) ↔ _
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot, hQ]
  have hF : Continuous F := continuous_pi fun i =>
    continuous_const.add (continuous_id.mul continuous_const)
  have hj := (hS.image hF).joinedIn (F 0)
    (mem_image_of_mem F ((good 0).mpr (h0.symm ▸ hx)))
    (F 1) (mem_image_of_mem F ((good 1).mpr (h1.symm ▸ hy)))
  rw [h0,h1] at hj
  exact hj.mono (by rintro _ ⟨t,ht,rfl⟩; exact (good t).mp ht)

#print axioms complex_nonvanishing_pathConnected
end AtlasFlagship
