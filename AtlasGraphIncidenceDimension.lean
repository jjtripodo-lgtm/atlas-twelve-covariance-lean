module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace AtlasGraph
open Cardinal Algebra
variable {K : Type} [Field K]

theorem trdeg_relation {S : Type} [CommRing S] [Algebra K S] {m : ℕ}
    (f : Fin m → S) (h : trdeg K S < (m : Cardinal)) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧ MvPolynomial.aeval f p = 0 := by
  classical
  by_contra hn
  have hai : AlgebraicIndependent K f := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra hp'
    exact hn ⟨p,hp',hp⟩
  have hb := hai.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hb
  exact (not_lt_of_ge hb) h

theorem trdeg_relation_survives_specialization {S : Type} [CommRing S] [Algebra K S] {m : ℕ}
    (f : Fin m → S) (h : trdeg K S < (m : Cardinal)) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ e : S →ₐ[K] K, MvPolynomial.eval (fun i => e (f i)) p = 0 := by
  obtain ⟨p,hp,hfp⟩ := trdeg_relation f h
  refine ⟨p,hp,fun e => ?_⟩
  have he : (e.comp (MvPolynomial.aeval f)) = MvPolynomial.aeval (fun i => e (f i)) := by
    ext i
    simp
  change (MvPolynomial.aeval (fun i => e (f i))) p = 0
  rw [← he, AlgHom.comp_apply, hfp, map_zero]

theorem lower_parameter_image_hypersurface {d m : ℕ} (h : d < m)
    (f : Fin m → MvPolynomial (Fin d) K) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ x : Fin d → K, MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p = 0 := by
  have htr : trdeg K (MvPolynomial (Fin d) K) < (m : Cardinal) := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simpa using h
  obtain ⟨p,hp,he⟩ := trdeg_relation_survives_specialization f htr
  exact ⟨p,hp,fun x => he (MvPolynomial.aeval x)⟩

/-- A finite collection of polynomial maps from a lower-dimensional affine space
cannot cover the target affine space over an infinite field. -/
theorem exists_not_mem_finite_lower_parameter_images [Infinite K] {d m : ℕ} {I : Type}
    [Fintype I] (h : d < m) (f : I → Fin m → MvPolynomial (Fin d) K) :
    ∃ y : Fin m → K, ∀ i (x : Fin d → K), y ≠ fun j => MvPolynomial.eval x (f i j) := by
  classical
  choose q hq he using fun i => lower_parameter_image_hypersurface h (f i)
  let P := ∏ i : I, q i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)
  have hy : ∃ y : Fin m → K, MvPolynomial.eval y P ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hP
    exact MvPolynomial.funext (fun y => by simpa using hn y)
  obtain ⟨y,hy⟩ := hy
  refine ⟨y, fun i x hxy => ?_⟩
  apply hy
  have hp : (∏ j : I, MvPolynomial.eval y (q j)) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxy]; exact he i x)
  simpa only [P, map_prod] using hp


/-- A common nonzero polynomial cuts out a finite union of images of algebra-valued
parameter charts whose coordinate algebras all have smaller transcendence degree. -/
theorem finite_low_trdeg_images_in_hypersurface {I : Type} [Fintype I] {m : ℕ}
    (S : I → Type) [∀ i, CommRing (S i)] [∀ i, Algebra K (S i)]
    (f : (i : I) → Fin m → S i) (h : ∀ i, trdeg K (S i) < (m : Cardinal)) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ i (e : S i →ₐ[K] K), MvPolynomial.eval (fun j => e (f i j)) p = 0 := by
  classical
  choose q hq he using fun i => trdeg_relation_survives_specialization (f i) (h i)
  refine ⟨∏ i : I, q i, Finset.prod_ne_zero_iff.mpr (fun i _ => hq i), ?_⟩
  intro i e
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (he i e)

theorem exists_avoiding_finite_low_trdeg_charts [Infinite K] {I : Type} [Fintype I] {m : ℕ}
    (S : I → Type) [∀ i, CommRing (S i)] [∀ i, Algebra K (S i)]
    (f : (i : I) → Fin m → S i) (h : ∀ i, trdeg K (S i) < (m : Cardinal)) :
    ∃ y : Fin m → K, ∀ i (e : S i →ₐ[K] K), y ≠ fun j => e (f i j) := by
  obtain ⟨p,hp,he⟩ := finite_low_trdeg_images_in_hypersurface S f h
  obtain ⟨y,hy⟩ : ∃ y : Fin m → K, MvPolynomial.eval y p ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hp
    exact MvPolynomial.funext (fun y => by simpa using hn y)
  exact ⟨y, fun i e hye => hy (by rw [hye]; exact he i e)⟩


/-- Dimension bookkeeping for a finite incidence atlas: combine a base chart's and
its relative incidence generic fiber's transcendence degrees in an algebra tower. -/
theorem finite_incidence_towers_in_hypersurface {I : Type} [Fintype I] {m : ℕ}
    (S T : I → Type) [∀ i, CommRing (S i)] [∀ i, CommRing (T i)]
    [∀ i, NoZeroDivisors (T i)]
    [∀ i, Algebra K (S i)] [∀ i, Algebra K (T i)] [∀ i, Algebra (S i) (T i)]
    [∀ i, IsScalarTower K (S i) (T i)]
    [∀ i, FaithfulSMul K (S i)] [∀ i, FaithfulSMul (S i) (T i)]
    (f : (i : I) → Fin m → T i) (h : ∀ i, trdeg K (S i) + trdeg (S i) (T i) < (m : Cardinal)) :
    ∃ p : MvPolynomial (Fin m) K, p ≠ 0 ∧
      ∀ i (e : T i →ₐ[K] K), MvPolynomial.eval (fun j => e (f i j)) p = 0 := by
  apply finite_low_trdeg_images_in_hypersurface T f
  intro i
  rw [← trdeg_add_eq K (S i) (A := T i)]
  exact h i

end AtlasGraph
#print axioms AtlasGraph.trdeg_relation
#print axioms AtlasGraph.trdeg_relation_survives_specialization
#print axioms AtlasGraph.lower_parameter_image_hypersurface
#print axioms AtlasGraph.exists_not_mem_finite_lower_parameter_images

#print axioms AtlasGraph.finite_low_trdeg_images_in_hypersurface
#print axioms AtlasGraph.exists_avoiding_finite_low_trdeg_charts
#print axioms AtlasGraph.finite_incidence_towers_in_hypersurface
