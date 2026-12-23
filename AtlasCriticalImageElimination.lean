module

public import AtlasGraphIncidenceDimension
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

namespace AtlasGraph
open scoped Polynomial
open Algebra Cardinal

private theorem relation_with_nonzero_constant
    {R S : Type} [CommRing R] [CommRing S] [NoZeroDivisors S] [Algebra R S]
    {b : S} (hb : b ≠ 0) (q : R[X]) (hq : q ≠ 0) (he : Polynomial.aeval b q = 0) :
    ∃ p : R[X], p.coeff 0 ≠ 0 ∧ Polynomial.aeval b p = 0 := by
  by_cases h : q.coeff 0 = 0
  · have hfac : Polynomial.X * q.divX = q := by
      simpa [h] using Polynomial.X_mul_divX_add q
    have hne : q.divX ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hfac
      exact hq hfac.symm
    have hz : Polynomial.aeval b q.divX = 0 := by
      have hh := congrArg (Polynomial.aeval b) hfac
      rw [map_mul, Polynomial.aeval_X, he] at hh
      exact (mul_eq_zero.mp hh).resolve_left hb
    exact relation_with_nonzero_constant hb q.divX hne hz
  · exact ⟨q,h,he⟩
termination_by q.natDegree
decreasing_by
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  have hp : q.natDegree ≠ 0 := by
    intro hh
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hh
    exact hq (by simpa [h] using hc)
  omega

/-- A nonzero regularity obstruction on a domain chart of at most equal
transcendence degree cannot have a Zariski-dense image under any specified
list of observed coordinates. Proof avoids prime decomposition of the source. -/
theorem equal_dim_bad_image_hypersurface
    {K S : Type} [Field K] [CommRing S] [NoZeroDivisors S] [Algebra K S]
    {m : ℕ} (f : Fin m → S) (htr : trdeg K S ≤ (m : Cardinal))
    (b : S) (hb : b ≠ 0) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ e : S →ₐ[K] K, e b = 0 →
        MvPolynomial.eval (fun i => e (f i)) p = 0 := by
  classical
  by_cases hi : AlgebraicIndependent K f
  · have htr' : trdeg K S ≤ Cardinal.mk (Fin m) := by simpa using htr
    have ht := hi.isTranscendenceBasis_of_trdeg_le_of_finite htr'
    let R := Algebra.adjoin K (Set.range f)
    have ha : Algebra.IsAlgebraic R S := ht.isAlgebraic
    obtain ⟨q,hq,hqeval⟩ := ha.isAlgebraic b
    obtain ⟨q,hqc,hqe⟩ := relation_with_nonzero_constant (R := R) hb q hq hqeval
    have hmem : (q.coeff 0).val ∈ (MvPolynomial.aeval f : MvPolynomial (Fin m) K →ₐ[K] S).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (q.coeff 0).property
    obtain ⟨p,hp⟩ := hmem
    refine ⟨p,?_,?_⟩
    · intro hz
      apply hqc
      apply Subtype.ext
      have hh : MvPolynomial.aeval f p = (q.coeff 0).val := hp
      rw [hz,map_zero] at hh
      exact hh.symm
    · intro e he
      have h0 := congrArg e hqe
      change e.toRingHom (Polynomial.eval₂ (algebraMap R S) b q) = e.toRingHom 0 at h0
      have h' : (e.toRingHom.comp (algebraMap R S)) (q.coeff 0) = 0 := by
        have he0 : e.toRingHom b = 0 := he
        rw [map_zero, Polynomial.hom_eval₂, he0, Polynomial.eval₂_at_zero] at h0
        exact h0
      have hh : e (MvPolynomial.aeval f p) = 0 :=
        (congrArg e hp).trans h'
      have heval : e.comp (MvPolynomial.aeval f) = MvPolynomial.aeval (fun i => e (f i)) := by
        ext i
        simp
      exact (congrArg (fun g : MvPolynomial (Fin m) K →ₐ[K] K => g p) heval).symm.trans hh
  · rw [algebraicIndependent_iff] at hi
    push Not at hi
    obtain ⟨p,hp,hp0⟩ := hi
    refine ⟨p,hp0,fun e _ => ?_⟩
    have heval : e.comp (MvPolynomial.aeval f) = MvPolynomial.aeval (fun i => e (f i)) := by
      ext i
      simp
    change (MvPolynomial.aeval (fun i => e (f i))) p = 0
    rw [← heval,AlgHom.comp_apply,hp,map_zero]

end AtlasGraph
#print axioms AtlasGraph.equal_dim_bad_image_hypersurface
