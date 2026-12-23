module

public import AtlasGenericConnected
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

namespace AtlasFlagship
open Set

/-- A nonzero multivariate complex polynomial has a dense nonvanishing locus.
The proof works in the full product topology and uses one complex affine line. -/
theorem complex_nonvanishing_dense {ι : Type*} (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    Dense {x : ι → ℂ | MvPolynomial.eval x p ≠ 0} := by
  obtain ⟨y,hy⟩ : ∃ y, MvPolynomial.eval y p ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (MvPolynomial.funext fun y => by simpa using h y)
  intro x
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
    have hq := hQ 1
    rw [h,h1,Polynomial.eval_zero] at hq
    exact hy hq.symm
  let S : Set ℂ := (Q.roots.toFinset : Set ℂ)ᶜ
  have hS : Dense S := Q.roots.toFinset.finite_toSet.countable.dense_compl ℂ
  have hF : Continuous F := continuous_pi fun i =>
    continuous_const.add (continuous_id.mul continuous_const)
  have hh := mem_closure_image hF.continuousAt (hS 0)
  rw [h0] at hh
  apply closure_mono _ hh
  rintro _ ⟨t,ht,rfl⟩
  change MvPolynomial.eval (F t) p ≠ 0
  change t ∉ (Q.roots.toFinset : Set ℂ) at ht
  simpa only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot,hQ] using ht

end AtlasFlagship
#print axioms AtlasFlagship.complex_nonvanishing_dense
