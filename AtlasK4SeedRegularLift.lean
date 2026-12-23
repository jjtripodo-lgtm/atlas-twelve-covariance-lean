module

public import AtlasK4SeedRegular

@[expose] public section

namespace AtlasK4SeedRegular
open AtlasK4LiteralSeeds AtlasK4PolynomialOrbit AtlasGraphSym Matrix
open scoped Matrix BigOperators

theorem detLift {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (M : Matrix ι ι ℤ) (h : (M.map (Int.castRingHom F)).det ≠ 0) :
    (M.map (Int.castRingHom K)).det ≠ 0 := by
  change ((Int.castRingHom F).mapMatrix M).det ≠ 0 at h
  change ((Int.castRingHom K).mapMatrix M).det ≠ 0
  rw [← (Int.castRingHom F).map_det] at h
  rw [← (Int.castRingHom K).map_det]
  intro hz
  change (M.det : K) = 0 at hz
  have h0 : M.det = 0 := Int.cast_injective (α := K) (by simpa only [Int.cast_zero] using hz)
  exact h (by rw [h0,map_zero])

theorem Amod_det (s : Fin 12) : (Amod s).det ≠ 0 := by
  intro hz
  have e := congrArg Matrix.det (pivot_inverse s)
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at e
  exact (show (0 : F) ≠ 1 by decide) e

theorem normalMod_det (s : Fin 12) : (normalMod s).det ≠ 0 := by
  intro hz
  have e := congrArg Matrix.det (normal_inverse s)
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at e
  exact (show (0 : F) ≠ 1 by decide) e

theorem normal_smul {K : Type} [CommRing K] (c : K)
    (Q : Matrix (KernelRows 4) (Fin 4) K) :
    normalCoordinateMatrix 4 (c • Q) = c^2 • normalCoordinateMatrix 4 Q := by
  apply Matrix.ext
  intro i j
  simp only [normalCoordinateMatrix, Matrix.smul_apply,smul_eq_mul]
  ring

def intNormal (s : Fin 12) : Matrix (KernelRows 4) (KernelRows 4) ℤ :=
  normalCoordinateMatrix 4 (numeratorFrame 6 4 pairE (Aint s) (Bint s))

theorem intNormal_mod (s : Fin 12) :
    (intNormal s).map (Int.castRingHom F) = (Amod s).det^2 • normalMod s := by
  unfold intNormal
  rw [normalCoordinateMatrix_map, numeratorFrame_map]
  change normalCoordinateMatrix 4 (numeratorFrame 6 4 pairE (Amod s) (Bmod s)) = _
  rw [numeratorFrame_normalized 6 4 pairE _ _ (Amod_det s)]
  rw [Matrix.inv_eq_right_inv (pivot_inverse s), upper_exact s]
  exact normal_smul _ _

theorem intNormal_nonsing {K : Type} [Field K] [CharZero K] (s : Fin 12) :
    ((intNormal s).map (Int.castRingHom K)).det ≠ 0 := by
  apply detLift
  rw [intNormal_mod,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Amod_det s))) (normalMod_det s)

def affineSeed (K : Type) [Field K] (s : Fin 12) : Matrix Idx Idx K :=
  projectiveFixture K (fun i => (1,seedValue K s i))

theorem scaledInt_eq {K : Type} [Field K] [CharZero K] (s : Fin 12) :
    (scaledInt s).map (Int.castRingHom K) = denProd K s • affineSeed K s := by
  have hd (j : Idx) : (den s j : K) ≠ 0 := by exact_mod_cast seedDen_ne_zero s j
  have hdR (j : Idx) : ((denRest s j : ℤ) : K) * (den s j : K) = denProd K s := by
    unfold denRest denProd
    push_cast
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  apply Matrix.ext
  intro i j
  change ((intSeedMatrix s i j * denRest s j : ℤ) : K) =
    denProd K s * affineSeed K s i j
  rw [Int.cast_mul]
  have hEntry : ((intSeedMatrix s i j : ℤ) : K) =
      affineSeed K s i j * (den s j : K) := by
    by_cases e : i=j <;>
      simp [intSeedMatrix,affineSeed,projectiveFixture,
        seedValue,e,add_mul,div_mul_cancel₀ _ (hd j)]
  rw [hEntry,mul_right_comm _ _ (denRest s j : K),mul_assoc,hdR,mul_comm]

def Ap (K : Type) [Field K] (s : Fin 12) : Matrix (Fin 6) (Fin 6) K :=
  (affineSeed K s).submatrix (pivot s ∘ Sum.inl) (pivot s ∘ Sum.inl)

def Bp (K : Type) [Field K] (s : Fin 12) : Matrix (Fin 6) (Fin 4) K :=
  (affineSeed K s).submatrix (pivot s ∘ Sum.inl) (pivot s ∘ Sum.inr)

theorem Aint_cast {K : Type} [Field K] [CharZero K] (s : Fin 12) :
    (Aint s).map (Int.castRingHom K) = denProd K s • Ap K s := by
  exact congrArg (fun M => M.submatrix (pivot s ∘ Sum.inl) (pivot s ∘ Sum.inl)) (scaledInt_eq (K := K) s)

theorem Bint_cast {K : Type} [Field K] [CharZero K] (s : Fin 12) :
    (Bint s).map (Int.castRingHom K) = denProd K s • Bp K s := by
  exact congrArg (fun M => M.submatrix (pivot s ∘ Sum.inl) (pivot s ∘ Sum.inr)) (scaledInt_eq (K := K) s)

theorem physical_pivot_det {K : Type} [Field K] [CharZero K] (s : Fin 12) :
    (Ap K s).det ≠ 0 := by
  have h := detLift (K:=K) (Aint s) (Amod_det s)
  rw [Aint_cast,Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

theorem physical_normal_det {K : Type} [Field K] [CharZero K] (s : Fin 12) :
    (normalCoordinateMatrix 4 (numeratorFrame 6 4 pairE (Ap K s) (Bp K s))).det ≠ 0 := by
  let α := denProd K s
  have hα : α ≠ 0 := denProd_ne_zero K s (by intro i; exact_mod_cast seedDen_ne_zero s i)
  have hP := physical_pivot_det (K:=K) s
  have hi := intNormal_nonsing (K:=K) s
  unfold intNormal at hi
  rw [normalCoordinateMatrix_map,numeratorFrame_map,Aint_cast,Bint_cast] at hi
  have hA : (α • Ap K s).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hα) hP
  have hsame : (α • Ap K s)⁻¹ * (α • Bp K s) = (Ap K s)⁻¹ * Bp K s := by
    have hv := Matrix.inv_smul' (Ap K s) (Units.mk0 α hα) (isUnit_iff_ne_zero.mpr hP)
    change (α • Ap K s)⁻¹ = α⁻¹ • (Ap K s)⁻¹ at hv
    rw [hv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hα,one_smul]
  rw [numeratorFrame_normalized 6 4 pairE _ _ hA] at hi
  rw [hsame] at hi
  change (normalCoordinateMatrix 4 ((α • Ap K s).det • ordinaryFrame ((Ap K s)⁻¹ * Bp K s))).det ≠ 0 at hi
  rw [normal_smul,Matrix.det_smul] at hi
  have hn := right_ne_zero_of_mul hi
  rw [numeratorFrame_normalized 6 4 pairE _ _ hP]
  change (normalCoordinateMatrix 4 ((Ap K s).det • ordinaryFrame ((Ap K s)⁻¹ * Bp K s))).det ≠ 0
  rw [normal_smul,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hP)) hn

#print axioms physical_pivot_det
#print axioms physical_normal_det
end AtlasK4SeedRegular
