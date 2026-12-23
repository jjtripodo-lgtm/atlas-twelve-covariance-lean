module

public import AtlasK4SeedLocalCount
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace AtlasK4RealChamber
open AtlasGraphSym AtlasK4PolynomialOrbit Matrix Filter Set
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rank_ofReal (M : Matrix ι ι ℝ) :
    (M.map Complex.ofRealHom).rank = M.rank := by
  classical
  obtain ⟨V,U,e,hV,hU,h⟩ := Matrix.exists_rank_normal_form M
  let R : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have eq := congrArg R h
  simp only [map_mul] at eq
  have hB : R ((fromBlocks 1 0 0 0).submatrix e e) =
      (fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) ℂ)
        (0 : Matrix (Fin M.rank) (Fin (Fintype.card ι - M.rank)) ℂ) 0 0).submatrix e e := by
    apply Matrix.ext
    intro i j
    change Complex.ofReal ((fromBlocks 1 0 0 0) (e i) (e j)) = _
    simp only [submatrix_apply]
    rcases e i with a|a <;> rcases e j with b|b
    · by_cases h : a=b <;> simp [h]
    all_goals simp
  rw [hB] at eq
  have er := congrArg Matrix.rank eq
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (hU.map R)),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (hV.map R)),
      Matrix.rank_submatrix] at er
  change (M.map Complex.ofRealHom).rank = _ at er
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.rank_diagonal] at er

  let S := { i : Fin M.rank ⊕ Fin (Fintype.card ι - M.rank) //
    Sum.elim (fun _ => (1 : ℂ)) (fun _ => 0) i ≠ 0 }
  let f : Fin M.rank → S := fun i => ⟨.inl i, one_ne_zero⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      cases i with
      | inl i => exact ⟨i,rfl⟩
      | inr i => exact (hi rfl).elim
  have he := (Fintype.card_congr (Equiv.ofBijective f hb)).symm
  rw [Fintype.card_fin] at he
  exact er.trans he

noncomputable def loadReal (y : OffDiag ι → ℝ) : Matrix ι ι ℝ := fun i j =>
  if h : ¬(Sym2.mk i j).IsDiag then y ⟨Sym2.mk i j,h⟩ else 0

def liftReal {α : Type} (y : α → ℝ) : α → ℂ := fun i => y i

theorem lift_injective {α : Type} : Function.Injective (@liftReal α) := by
  intro a b h
  funext i
  exact Complex.ofReal_injective (congrFun h i)

theorem lift_continuous {α : Type} : Continuous (@liftReal α) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

omit [Fintype ι] in
theorem lift_completion (y : OffDiag ι → ℝ) (d : ι → ℝ) :
    (loadReal y + diagonal d).map Complex.ofRealHom =
      offDiagLoad (liftReal y) + diagonal (liftReal d) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j; simp [offDiagLoad,loadReal,liftReal]
  · simp [offDiagLoad,loadReal,liftReal,h]

def realPSD (y : OffDiag ι → ℝ) (r : ℕ) : Set (ι → ℝ) :=
  {d | (loadReal y + diagonal d).PosSemidef ∧ (loadReal y + diagonal d).rank ≤ r}

theorem lift_maps_fiber (y : OffDiag ι → ℝ) (r : ℕ) :
    Set.MapsTo liftReal (realPSD y r) (affineDiagonalFiber (offDiagLoad (liftReal y)) r) := by
  intro d hd
  change (offDiagLoad (liftReal y) + diagonal (liftReal d)).rank ≤ r
  rw [← lift_completion,rank_ofReal]
  exact hd.2

theorem psd_count_le_complex (y : OffDiag ι → ℝ) (r : ℕ)
    (hf : (affineDiagonalFiber (offDiagLoad (liftReal y)) r).Finite) :
    (realPSD y r).Finite ∧
    (realPSD y r).ncard ≤ (affineDiagonalFiber (offDiagLoad (liftReal y)) r).ncard :=
  ⟨hf.of_injOn (lift_maps_fiber y r) lift_injective.injOn,
    Set.ncard_le_ncard_of_injOn liftReal (lift_maps_fiber y r) lift_injective.injOn hf⟩

theorem psd_count_le_of_complex_twelve (y : OffDiag Idx → ℝ)
    (h : (affineDiagonalFiber (offDiagLoad (liftReal y)) 6).ncard = 12) :
    (realPSD y 6).Finite ∧ (realPSD y 6).ncard ≤ 12 := by
  rw [← h]
  apply psd_count_le_complex
  by_contra! hi
  have hz := hi.ncard
  omega

theorem generic_real_psd_upper :
    ∃ p : MvPolynomial (OffDiag Idx) ℂ, p ≠ 0 ∧
      (∃ y : OffDiag Idx → ℝ, MvPolynomial.eval (liftReal y) p ≠ 0) ∧
      ∀ y : OffDiag Idx → ℝ, MvPolynomial.eval (liftReal y) p ≠ 0 →
        (realPSD y 6).Finite ∧ (realPSD y 6).ncard ≤ 12 := by
  obtain ⟨p,hp,hgen⟩ := AtlasK4SeedCalibration.generic_complex_count_twelve
  refine ⟨p,hp,?_,fun y hy => psd_count_le_of_complex_twelve y (hgen _ hy)⟩
  by_contra! hz
  apply hp
  let R : Set ℂ := Set.range (fun x : ℝ => (x : ℂ))
  apply MvPolynomial.funext_set (fun _ : OffDiag Idx => R)
  · intro i
    exact Set.infinite_range_of_injective Complex.ofReal_injective
  · intro x hx
    choose y hy using fun i => Set.mem_pi.mp hx i (Set.mem_univ i)
    have he : liftReal y = x := funext hy
    rw [← he,hz,map_zero]

#print axioms rank_ofReal
#print axioms psd_count_le_of_complex_twelve
#print axioms generic_real_psd_upper
end AtlasK4RealChamber
