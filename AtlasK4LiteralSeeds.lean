module

public import AtlasK4ProjectiveEvaluation
public import AtlasK4SmallSegre
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace AtlasK4LiteralSeeds
open AtlasK4PolynomialOrbit AtlasK4SmallSegre Matrix
open scoped BigOperators

def num (r : Fin 12) (i : Idx) : ℤ := (seedN[r.val]!)[i.val]!
def den (r : Fin 12) (i : Idx) : ℕ := (seedD[r.val]!)[i.val]!

def seedValue (K : Type*) [Field K] (r : Fin 12) (i : Idx) : K :=
  (num r i : K) / (den r i : K)

def intSeedMatrix (r : Fin 12) : Matrix Idx Idx ℤ := fun i j =>
  fixture i j * (den r j : ℤ) + if i=j then num r j else 0

def factorDen : Array ℤ := #[31367342864, 10467576, 39144, 39144, 10467576, 179, 19, 6667520817529, 760333896063, 371925643131, 371925643131, 760333896063]

def factorTail : Array (Array (Array ℤ)) := #[
  #[#[-209059751, -10281768, -10281768, -209059751], #[12720742010298, -25884801344, -276823544256, -865238367672], #[118887747952, 64414582176, 1679896448, 56153062224], #[56153062224, 1679896448, 64414582176, 118887747952], #[-865238367672, -276823544256, -25884801344, 12720742010298], #[1308447, 39144, 39144, 1308447]],
  #[#[-135633960, -219374568, -4533768855, -101765936082384], #[20308848, -626304, -20935152, -951101983616], #[0, 20935152, 20935152, -449224497792], #[-83740608, 0, 4533768855, 6921906941376], #[-1344, -1344, 0, 1672478008], #[313152, 313152, 10467576, 250938742912]],
  #[#[-78288, -2616894, -64414582176, -2538606], #[78288, 78288, -1679896448, 0], #[313152, 27421821, 276823544256, 10467576], #[0, 168, 10281768, 168], #[-313152, 0, 25884801344, 16954245], #[39144, 1308447, 31367342864, 1308447]],
  #[#[-2538606, -64414582176, -2616894, -78288], #[16954245, 25884801344, 0, -313152], #[168, 10281768, 168, 0], #[10467576, 276823544256, 27421821, 313152], #[0, -1679896448, 78288, 78288], #[1308447, 31367342864, 1308447, 39144]],
  #[#[-101765936082384, -4533768855, -219374568, -135633960], #[1672478008, 0, -1344, -1344], #[6921906941376, 4533768855, 0, -83740608], #[-449224497792, 20935152, 20935152, 0], #[-951101983616, -20935152, -626304, 20308848], #[250938742912, 10467576, 313152, 313152]],
  #[#[-63, -55, -55, -63], #[63, 0, 8, 8], #[-8, 55, -8, 0], #[0, -8, 55, -8], #[8, 8, 0, 63], #[179, 179, 179, 179]],
  #[#[-55, -63, -63, -55], #[55, 0, -8, -8], #[8, 63, 8, 0], #[0, 8, 63, 8], #[-8, -8, 0, 55], #[19, 19, 19, 19]],
  #[#[-60443, -20727, -20727, -60443], #[126816208659, 1617800084, 17301471516, 3307296132], #[-29721936988, 100958269923, -6866971172, -14038265556], #[-14038265556, -6866971172, 100958269923, -29721936988], #[3307296132, 17301471516, 1617800084, 126816208659], #[760333896063, 371925643131, 371925643131, 760333896063]],
  #[#[-6889537053, -5101042149, -14084397369, -126816208659], #[13170764313, 874861848, 1788494904, 29721936988], #[0, 12295902465, -1788494904, 14038265556], #[1788494904, 0, 14084397369, -3307296132], #[1008, 1008, 0, 60443], #[371925643131, 371925643131, 760333896063, 6667520817529]],
  #[#[-6014675205, -12295902465, -100958269923, -13170764313], #[6014675205, -874861848, 6866971172, 0], #[-874861848, 5101042149, -17301471516, -1788494904], #[0, -1008, 20727, -1008], #[874861848, 0, -1617800084, 6889537053], #[371925643131, 760333896063, 6667520817529, 760333896063]],
  #[#[-13170764313, -100958269923, -12295902465, -6014675205], #[6889537053, -1617800084, 0, 874861848], #[-1008, 20727, -1008, 0], #[-1788494904, -17301471516, 5101042149, -874861848], #[0, 6866971172, -874861848, 6014675205], #[760333896063, 6667520817529, 760333896063, 371925643131]],
  #[#[-126816208659, -14084397369, -5101042149, -6889537053], #[60443, 0, 1008, 1008], #[-3307296132, 14084397369, 0, 1788494904], #[14038265556, -1788494904, 12295902465, 0], #[29721936988, 1788494904, 874861848, 13170764313], #[6667520817529, 760333896063, 371925643131, 371925643131]]]

def factorLeft (r : Fin 12) : Matrix Idx (Fin 6) ℤ :=
  fun i j => intSeedMatrix r i (Fin.castLE (by decide) j)

def factorRight (r : Fin 12) : Matrix (Fin 6) Idx ℤ :=
  fun i j => if j.val < 6 then
    if i.val=j.val then factorDen[r.val]! else 0
  else ((factorTail[r.val]!)[i.val]!)[j.val-6]!

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem factors_exact (r : Fin 12) :
    factorLeft r * factorRight r = factorDen[r.val]! • intSeedMatrix r := by
  have h : ∀ s : Fin 12, ∀ i j : Idx,
      (factorLeft s * factorRight s) i j = (factorDen[s.val]! • intSeedMatrix s) i j := by
    decide +kernel
  exact Matrix.ext (h r)

theorem seedDen_ne_zero : ∀ r i, den r i ≠ 0 := by decide +kernel
theorem factorDen_ne_zero : ∀ r : Fin 12, factorDen[r.val]! ≠ 0 := by decide +kernel
theorem den_mod_ne_zero : ∀ r i, (den r i : F) ≠ 0 := by decide +kernel

def homogeneousTape (K : Type*) [Field K] (r : Fin 12) (i : Idx) : K × K :=
  (den r i, num r i)

theorem cast_integer_seed (K : Type*) [Field K] (r : Fin 12) :
    (intSeedMatrix r).map (Int.castRingHom K) = projectiveFixture K (homogeneousTape K r) := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j <;> simp [Matrix.map_apply, intSeedMatrix, projectiveFixture, homogeneousTape, h]

theorem homogeneous_rank_le_six (K : Type*) [Field K] [CharZero K] (r : Fin 12) :
    (projectiveFixture K (homogeneousTape K r)).rank ≤ 6 := by
  let L := (factorLeft r).map (Int.castRingHom K)
  let R := (factorRight r).map (Int.castRingHom K)
  let d : K := (factorDen[r.val]! : ℤ)
  let X := projectiveFixture K (homogeneousTape K r)
  have hd : d ≠ 0 := by
    intro hh
    apply factorDen_ne_zero r
    apply Int.cast_injective (α := K)
    simpa only [Int.cast_zero] using hh
  have hf : L * R = d • X := by
    have h := congrArg (fun M : Matrix Idx Idx ℤ => M.map (Int.castRingHom K)) (factors_exact r)
    rw [Matrix.map_mul] at h
    have hscale : ((factorDen[r.val]! • intSeedMatrix r).map (Int.castRingHom K)) = d • X := by
      apply Matrix.ext
      intro i j
      change (Int.castRingHom K) (factorDen[r.val]! * intSeedMatrix r i j) = d * X i j
      rw [map_mul]
      have he := congrArg (fun M : Matrix Idx Idx K => M i j) (cast_integer_seed K r)
      change (Int.castRingHom K) (intSeedMatrix r i j) = X i j at he
      rw [he]; rfl
    rw [hscale] at h
    exact h
  have he : X = L * (d⁻¹ • R) := by rw [Matrix.mul_smul, hf, smul_smul, inv_mul_cancel₀ hd, one_smul]
  change X.rank ≤ 6
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width L)

theorem affine_rank_le_six (K : Type*) [Field K] [CharZero K] (r : Fin 12) :
    (projectiveFixture K (fun i => (1,seedValue K r i))).rank ≤ 6 := by
  have he : projectiveFixture K (fun i => (1,seedValue K r i)) =
      projectiveFixture K (homogeneousTape K r) * diagonal (fun i => (den r i : K)⁻¹) := by
    apply Matrix.ext
    intro i j
    have hd : (den r j : K) ≠ 0 := by exact_mod_cast seedDen_ne_zero r j
    rw [Matrix.mul_diagonal]
    by_cases h : i=j
    · simp only [projectiveFixture, Matrix.of_apply, homogeneousTape, seedValue, mul_one, h, ite_true]
      field_simp
    · simp [projectiveFixture, homogeneousTape, h, mul_assoc, mul_inv_cancel₀ hd]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (homogeneous_rank_le_six K r)

def intBoolEval (b : Idx → Bool) (r : Fin 12) : ℤ :=
  ∏ i : Idx, if b i then num r i else (den r i : ℤ)

def affineBoolEval (K : Type*) [Field K] (b : Idx → Bool) (r : Fin 12) : K :=
  ∏ i : Idx, if b i then seedValue K r i else 1

def denProd (K : Type*) [Field K] (r : Fin 12) : K :=
  ∏ i : Idx, (den r i : K)

theorem denProd_ne_zero (K : Type*) [Field K] (r : Fin 12)
    (hd : ∀ i, (den r i : K) ≠ 0) : denProd K r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)

theorem intBoolEval_cast (K : Type*) [Field K] (b : Idx → Bool) (r : Fin 12)
    (hd : ∀ i, (den r i : K) ≠ 0) :
    (intBoolEval b r : K) = affineBoolEval K b r * denProd K r := by
  change (Int.castRingHom K) (intBoolEval b r) = _
  rw [intBoolEval,map_prod,affineBoolEval,denProd,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases b i <;> simp [seedValue, div_mul_cancel₀ _ (hd i)]

def maskB (m : ℕ) (i : Idx) := m.testBit i.val

def smallInt : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i r => intBoolEval (maskB rows[i.val]!) r

def smallAffine (K : Type*) [Field K] : Matrix (Fin 12) (Fin 12) K :=
  fun i r => affineBoolEval K (maskB rows[i.val]!) r

theorem small_cast_times_den (K : Type*) [Field K]
    (hd : ∀ r i, (den r i : K) ≠ 0) :
    (smallInt.map (Int.castRingHom K)) = smallAffine K * diagonal (denProd K) := by
  apply Matrix.ext
  intro i r
  rw [Matrix.mul_diagonal]
  exact intBoolEval_cast K _ r (hd r)

theorem small_mod_is_A : smallAffine F = A := rfl

private theorem det_ne_zero_of_left {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (H : B*A=1) : A.det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det H
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  exact zero_ne_one h

theorem castInt_det_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ)
    (h : (M.map (Int.castRingHom F)).det ≠ 0) :
    (M.map (Int.castRingHom K)).det ≠ 0 := by
  change ((Int.castRingHom F).mapMatrix M).det ≠ 0 at h
  change ((Int.castRingHom K).mapMatrix M).det ≠ 0
  rw [← (Int.castRingHom F).map_det] at h
  rw [← (Int.castRingHom K).map_det]
  intro hz
  change (M.det : K) = 0 at hz
  have he : M.det = 0 := Int.cast_injective (α := K) (by simpa only [Int.cast_zero] using hz)
  exact h (by rw [he,map_zero])

theorem small_affine_nonsingular (K : Type*) [Field K] [CharZero K] :
    (smallAffine K).det ≠ 0 := by
  have hA : (smallAffine F).det ≠ 0 := by
    rw [small_mod_is_A]
    exact det_ne_zero_of_left A B roots_left_inverse
  have hm : (smallInt.map (Int.castRingHom F)).det ≠ 0 := by
    rw [small_cast_times_den F den_mod_ne_zero, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr fun r _ => denProd_ne_zero F r (den_mod_ne_zero r))
  have h := castInt_det_ne_zero (K:=K) smallInt hm
  rw [small_cast_times_den K (fun r i => Nat.cast_ne_zero.mpr (seedDen_ne_zero r i)), Matrix.det_mul] at h
  exact fun hz => h (by rw [hz,zero_mul])

def affineSeedTape (K : Type*) [Field K] (r : Fin 12) (i : Idx) : K×K :=
  (1, seedValue K r i)

noncomputable def seedEval (K : Type*) [Field K] (r : Fin 12) :
    Module.Dual K (multilinearAmbient K) :=
  tapeFunctional K (affineSeedTape K r)

noncomputable def monoPoint (K : Type*) [Field K] (b : Idx → Bool) : multilinearAmbient K :=
  ⟨boolMonomial K b, Submodule.subset_span ⟨b,rfl⟩⟩

theorem seedEval_at_monoPoint (K : Type*) [Field K] (b : Idx → Bool) (r : Fin 12) :
    seedEval K r (monoPoint K b) = affineBoolEval K b r := by
  rw [seedEval, monoPoint, tapeFunctional_boolMonomial]
  rfl

theorem actual_seed_independent (K : Type*) [Field K] [CharZero K] :
    LinearIndependent K (seedEval K) := by
  let L : Module.Dual K (multilinearAmbient K) →ₗ[K] (Fin 12 → K) := {
    toFun := fun f i => f (monoPoint K (maskB rows[i.val]!))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply LinearIndependent.of_comp L
  have he : L ∘ seedEval K = (smallAffine K).transpose.row := by
    funext r i
    exact seedEval_at_monoPoint K _ r
  rw [he]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [Matrix.det_transpose]
  exact small_affine_nonsingular K

theorem actual_projective_tape_in_seed_span (K : Type*) [Field K] [CharZero K]
    (hr : 1012 ≤ Module.finrank K (spanRows K))
    (w : Idx → K×K) (hw : (projectiveFixture K w).rank ≤ 6) :
    tapeFunctional K w ∈ Submodule.span K (Set.range (seedEval K)) :=
  projective_tape_in_seed_span K (seedValue K) hr (affine_rank_le_six K) (actual_seed_independent K) w hw

#print axioms actual_seed_independent
#print axioms actual_projective_tape_in_seed_span
#print axioms factors_exact
#print axioms affine_rank_le_six
end AtlasK4LiteralSeeds
