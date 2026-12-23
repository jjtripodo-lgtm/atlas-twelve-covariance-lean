module

public import AtlasDataRegularity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace AtlasFlagship
open Matrix

abbrev Symm3 := {M : Matrix (Fin 3) (Fin 3) ℝ // M.IsSymm}

/-- Coordinates (00,01,02,11,12,22) uniquely determine a symmetric matrix. -/
theorem symm3_upper_ext {A B : Symm3}
    (h : ∀ j : Fin 6, A.val (upper3i j) (upper3j j) = B.val (upper3i j) (upper3j j)) :
    A = B := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact (A.property.apply 0 1).trans ((h 1).trans (B.property.apply 0 1).symm)
  · exact h 3
  · exact h 4
  · exact (A.property.apply 0 2).trans ((h 2).trans (B.property.apply 0 2).symm)
  · exact (A.property.apply 1 2).trans ((h 4).trans (B.property.apply 1 2).symm)
  · exact h 5

/-- Diagonal perturbations map into symmetric normal matrices under kernel compression. -/
noncomputable def symmNormal (Q : Matrix (Fin 6) (Fin 3) ℝ) (d : Fin 6 → ℝ) : Symm3 :=
  ⟨Qᵀ * diagonal d * Q, by
    have hdiag : (diagonal d)ᵀ = diagonal d := by
      ext i j
      by_cases h : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
    change (Qᵀ * diagonal d * Q)ᵀ = Qᵀ * diagonal d * Q
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hdiag, ← Matrix.mul_assoc]⟩

/-- The certified real normal compression is a bijection onto symmetric three-by-three
matrices. This is the finite linear-algebra statement; it does not identify a differential
of a nonlinear rank stratum. -/
theorem certificate_normal_bijective (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat) (h : cert D Obs X U V I J = true) :
    Function.Bijective (symmNormal (evalMatrix D U 6 3)) := by
  constructor
  · intro d e heq
    exact certificate_compression_injective _ _ _ _ _ _ _ h (congrArg Subtype.val heq)
  · intro T
    have hD : 0 ≤ D := by
      unfold cert at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hd : 0 < D := by tauto
      exact hd.le
    have hm : mmCheck D (U.map (outer D)) V 6 6 6 true = true := by
      unfold cert at h
      simp only [Bool.and_eq_true] at h
      exact h.2
    have hl : U.length = 6 := by
      unfold cert at h
      dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      tauto
    have hV : evalMatrix D (U.map (outer D)) 6 6 * evalMatrix D V 6 6 = 1 := by
      rw [mmCheck_sound _ hD _ _ _ _ _ _ hm]
      ext i j
      simp [Matrix.one_apply, Fin.ext_iff]
    have hVt : (evalMatrix D V 6 6)ᵀ * (evalMatrix D (U.map (outer D)) 6 6)ᵀ = 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hV
    let B := (evalMatrix D (U.map (outer D)) 6 6)ᵀ
    have hi : Function.Injective B.mulVecLin := by
      intro d e he
      change B *ᵥ d = B *ᵥ e at he
      simpa [B, Matrix.mulVec_mulVec, hVt] using congrArg (Matrix.mulVec (evalMatrix D V 6 6)ᵀ) he
    obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.mp hi)
      (fun j => T.val (upper3i j) (upper3j j))
    refine ⟨d,symm3_upper_ext fun j => ?_⟩
    exact (compression_entry D hD U hl d j).trans (congrFun hd j)

/-- The induced equivalence between the six diagonal perturbations and symmetric
normal matrices. The forward map is the displayed normal compression. -/
noncomputable def certificateNormalEquiv (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat) (h : cert D Obs X U V I J = true) :
    (Fin 6 → ℝ) ≃ Symm3 :=
  Equiv.ofBijective _ (certificate_normal_bijective _ _ _ _ _ _ _ h)

/-- The same target with its inherited real linear structure. -/
def symm3Submodule : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := by change (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 0; simp
  add_mem' := by
    intro A B hA hB
    change (A+B)ᵀ = A+B
    rw [Matrix.transpose_add,hA.eq,hB.eq]
  smul_mem' := by
    intro r A hA
    change (r • A)ᵀ = r • A
    rw [Matrix.transpose_smul,hA.eq]

/-- The forward map and its inverse are real-linear. -/
noncomputable def certificateNormalLinearEquiv (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat) (h : cert D Obs X U V I J = true) :
    (Fin 6 → ℝ) ≃ₗ[ℝ] symm3Submodule := by
  let Q := evalMatrix D U 6 3
  let f : (Fin 6 → ℝ) →ₗ[ℝ] symm3Submodule :=
    { toFun := fun d => ⟨(symmNormal Q d).val, (symmNormal Q d).property⟩
      map_add' := fun d e => by
        apply Subtype.ext
        change Qᵀ * diagonal (fun i => d i + e i) * Q = Qᵀ * diagonal d * Q + Qᵀ * diagonal e * Q
        rw [← Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]
      map_smul' := fun r d => by
        apply Subtype.ext
        change Qᵀ * diagonal (r • d) * Q = r • (Qᵀ * diagonal d * Q)
        rw [Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul] }
  have hb := certificate_normal_bijective _ _ _ _ _ _ _ h
  exact LinearEquiv.ofBijective f hb

end AtlasFlagship

#print axioms AtlasFlagship.symm3_upper_ext
#print axioms AtlasFlagship.certificate_normal_bijective
#print axioms AtlasFlagship.certificateNormalEquiv

#print axioms AtlasFlagship.certificateNormalLinearEquiv
