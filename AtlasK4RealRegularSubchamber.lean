module

public import AtlasK4RealChamber
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
namespace AtlasK4RealChamber
open Set Filter
open scoped Topology
theorem real_nonvanishing_meets_open {ι : Type}
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0)
    (U : Set (ι → ℝ)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, MvPolynomial.eval (liftReal y) p ≠ 0 := by
  obtain ⟨c,hc⟩ := hne
  have hv := ho.mem_nhds hc
  rw [nhds_pi] at hv
  obtain ⟨I,t,ht,hsub⟩ := Filter.mem_pi'.mp hv
  by_contra! hz
  apply hp
  let X (i : ι) := (fun x : ℝ => (x : ℂ)) '' (t i)
  apply MvPolynomial.funext_set X
  · intro i
    obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (ht i)
    rw [Real.ball_eq_Ioo] at hε
    exact ((Ioo_infinite (show c i - ε < c i + ε by linarith)).mono hε).image
      Complex.ofReal_injective.injOn
  · intro x hx
    choose y hy using fun i => Set.mem_pi.mp hx i (Set.mem_univ i)
    have he : liftReal y = x := funext fun i => (hy i).2
    rw [← he,hz _ (hsub fun i _ => (hy i).1),map_zero]

open AtlasGraphSym AtlasK4PolynomialOrbit Matrix
open scoped Matrix

theorem regular_chamber_of_open
    (U : Set (OffDiag Idx → ℝ)) (hU : IsOpen U) (hn : U.Nonempty)
    (h12 : ∀ y ∈ U, (realPSD y 6).ncard = 12) :
    ∃ (V : Set (OffDiag Idx → ℝ)) (er : UpperPair 4 ≃ Fin 6),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ y ∈ V,
        (realPSD y 6).ncard = 12 ∧
        ∀ d ∈ affineDiagonalFiber (offDiagLoad (liftReal y)) 6,
          let M := offDiagLoad (liftReal y) + diagonal d
          M.rank = 6 ∧ ∀ E : Fin 6 ⊕ Fin 4 ≃ Idx,
            let A := M.submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
            let B := M.submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
            A.det ≠ 0 → (normalCoordinateMatrix 4 (numeratorFrame 6 4 er A B)).det ≠ 0 := by
  obtain ⟨er,p,hp,_,h⟩ := generic_critical_complex_diagonal_fiber (ι := Idx) 10 4
    (by decide) (by decide) (by decide)
  let S : Set (OffDiag Idx → ℝ) := {y | MvPolynomial.eval (liftReal y) p ≠ 0}
  have hS : IsOpen S := isClosed_singleton.isOpen_compl.preimage
    ((MvPolynomial.continuous_eval p).comp lift_continuous)
  obtain ⟨y,hy,hyS⟩ := real_nonvanishing_meets_open p hp U hU hn
  refine ⟨U ∩ S,er,hU.inter hS,⟨y,hy,hyS⟩,inter_subset_left,?_⟩
  intro y hy
  refine ⟨h12 y hy.1,?_⟩
  have hp' : MvPolynomial.eval
      (offDiagData (offDiagLoad (liftReal y)) (offDiagLoad_symm (liftReal y))) p ≠ 0 := by
    rw [offDiagLoad_data]
    exact hy.2
  exact (h _ _ hp').2.2

#print axioms real_nonvanishing_meets_open
#print axioms regular_chamber_of_open

/-- A nonempty real subchamber with twelve PSD completions where the
literal complex normal Jacobian is nonsingular at every valid pivot. -/
theorem open_twelve_regular_psd :
    ∃ (V : Set (OffDiag Idx → ℝ)) (er : UpperPair 4 ≃ Fin 6),
      IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, (realPSD y 6).ncard = 12 ∧
      ∀ d ∈ affineDiagonalFiber (offDiagLoad (liftReal y)) 6,
        let M := offDiagLoad (liftReal y) + diagonal d
        M.rank = 6 ∧ ∀ E : Fin 6 ⊕ Fin 4 ≃ Idx,
          let A := M.submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
          let B := M.submatrix (E ∘ Sum.inl) (E ∘ Sum.inr)
          A.det ≠ 0 → (normalCoordinateMatrix 4 (numeratorFrame 6 4 er A B)).det ≠ 0 := by
  obtain ⟨U,hU,hc,h⟩ := open_exactly_twelve_psd
  obtain ⟨V,er,ho,hn,_,hr⟩ :=
    regular_chamber_of_open U hU ⟨center,hc⟩ (fun y hy => (h y hy).1)
  exact ⟨V,er,ho,hn,hr⟩

#print axioms open_twelve_regular_psd
end AtlasK4RealChamber
