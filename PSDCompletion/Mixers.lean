module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! A single nonnegative-integer sewing mixer works simultaneously for any
finite collection of full-column-rank real matrices, even with irrational entries. -/
namespace PSDCompletion.Sewing
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

/-- Determinant of the product of a *generic* mixing matrix and the given columns. -/
def mixerPoly (U : Matrix I K ℝ) : MvPolynomial (K × I) ℝ :=
  ((Matrix.of (fun k i => X (k,i)) : Matrix K I (MvPolynomial (K × I) ℝ)) *
    U.map (C : ℝ →+* MvPolynomial (K × I) ℝ)).det

theorem eval_mixerPoly (U : Matrix I K ℝ) (w : K × I → ℝ) :
    eval w (mixerPoly U) = ((Matrix.of (fun k i => w (k,i)) : Matrix K I ℝ) * U).det := by
  rw [mixerPoly, RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.mul_apply]

/-- Full column rank is enough; no given rational coefficients or preselected
rational minors are needed to find a natural-valued matrix W common to all sheets. -/
theorem exists_common_nat_mixer {S : Type*} [Fintype S] (U : S → Matrix I K ℝ)
    (hinj : ∀ s, Function.Injective (U s).mulVecLin) :
    ∃ W : Matrix K I ℕ, ∀ s, IsUnit ((W.map (Nat.cast : ℕ → ℝ)) * U s) := by
  classical
  have hpoly (s : S) : mixerPoly (U s) ≠ 0 := by
    obtain ⟨g,hg⟩ := (U s).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hinj s))
    let W : Matrix K I ℝ := LinearMap.toMatrix' g
    have hWU : W * U s = 1 := by
      have h := congrArg (fun f : (K → ℝ) →ₗ[ℝ] (K → ℝ) => LinearMap.toMatrix' f) hg
      change LinearMap.toMatrix' (g.comp (Matrix.toLin' (U s))) = _ at h
      simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id,W] using h
    intro hz
    have h := eval_mixerPoly (U s) (fun z => W z.1 z.2)
    rw [hz,map_zero] at h
    change 0 = (W * U s).det at h
    simp [hWU] at h
  let P := ∏ s, mixerPoly (U s)
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hpoly s
  let grid := Set.range (Nat.cast : ℕ → ℝ)
  have hgrid : grid.Infinite := Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))
  have hw : ∃ w : K × I → ℝ, w ∈ Set.pi Set.univ (fun _ => grid) ∧ eval w P ≠ 0 := by
    by_contra! hn
    apply hp
    apply MvPolynomial.funext_set (fun _ => grid) (fun _ => hgrid)
    intro w hw'
    simpa using hn w hw'
  obtain ⟨w, hwgrid, hwP⟩ := hw
  have hnat (x : K × I) : ∃ n : ℕ, (n:ℝ) = w x := hwgrid x (Set.mem_univ x)
  choose n hn using hnat
  refine ⟨Matrix.of (fun k i => n (k,i)), ?_⟩
  intro s
  have hns : ∀ t, eval w (mixerPoly (U t)) ≠ 0 := by
    change eval w (∏ t, mixerPoly (U t)) ≠ 0 at hwP
    rw [map_prod] at hwP
    exact fun t => Finset.prod_ne_zero_iff.mp hwP t (Finset.mem_univ t)
  have h := hns s
  rw [eval_mixerPoly] at h
  have hm : (Matrix.of (fun k i => n (k,i)) : Matrix K I ℕ).map (Nat.cast : ℕ → ℝ) = Matrix.of (fun k i => w (k,i)) := by
    ext k i
    exact hn (k,i)
  rw [hm, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact h
end
end PSDCompletion.Sewing
