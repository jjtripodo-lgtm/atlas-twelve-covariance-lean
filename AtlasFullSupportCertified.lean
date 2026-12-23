module

public import AtlasK4LiteralSeeds
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open Matrix
open scoped Matrix
namespace AtlasAllowedMinor
def rowSelect {m : Type*} {n k : ℕ} (h : k+1 ≤ n) (e : Fin n ↪ m)
    (r : m) (u : Fin (k+1)) : m :=
  if u = Fin.last k then r else e (Fin.castLE h u)
theorem allowed_entry_product_iff {m : Type*} [Fintype m] [DecidableEq m] {n k : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (h : k+1 ≤ n) (e : Fin n ↪ m) (r : m) (L M : Matrix m (Fin n) K)
    (ht : ∀ i j, i < j → L (e i) j = 0)
    (hd : ∀ i, L (e i) i ≠ 0)
    (hm : ∀ i j, i < j → M (e i) j = 0)
    (hmd : ∀ i, M (e i) i ≠ 0) :
    ((L*Mᵀ).submatrix (rowSelect h e r) (fun j => e (Fin.castLE h j))).det ≠ 0 ↔
      L r (Fin.castLE h (Fin.last k)) ≠ 0 := by
  let c : Fin (k+1) ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective _⟩
  let q := rowSelect h e r
  let B := L.submatrix q c
  let C := M.submatrix (e ∘ c) c
  have hB : B.IsLowerTriangular := by
    intro i j hij
    have hin : i ≠ Fin.last k := by intro he; subst i; exact (not_lt_of_ge (Fin.le_last _)) hij
    change L (rowSelect h e r i) (c j) = _
    simp only [rowSelect, ite_eq_right hin]
    exact ht _ _ hij
  have hC : C.IsLowerTriangular := by
    intro i j hij
    exact hm _ _ hij
  have hCd : C.det ≠ 0 := hC.det_ne_zero_iff.mpr (fun i => hmd (c i))
  have hmul : (L*Mᵀ).submatrix q (e ∘ c) = B*Cᵀ := by
    ext i j
    change (∑ l : Fin n, L (q i) l * M (e (c j)) l) =
      ∑ u : Fin (k+1), L (q i) (c u) * M (e (c j)) (c u)
    have hs := Finset.sum_map (Finset.univ : Finset (Fin (k+1))) c (fun l => L (q i) l * M (e (c j)) l)
    rw [← hs]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l hl hn
    have hlt : (c j) < l := by
      by_contra! hle
      apply hn
      apply Finset.mem_map.mpr
      refine ⟨⟨l.val, ?_⟩, Finset.mem_univ _, ?_⟩
      · exact lt_of_le_of_lt hle j.isLt
      · exact Fin.ext rfl
    rw [hm _ _ hlt, mul_zero]
  change ((L*Mᵀ).submatrix q (e ∘ c)).det ≠ 0 ↔ _
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_ne_zero_iff]
  constructor
  · intro hh
    have hp := hB.det_ne_zero_iff.mp hh.1
    simpa [B,q,rowSelect,c] using hp (Fin.last k)
  · intro hn
    refine ⟨hB.det_ne_zero_iff.mpr ?_, hCd⟩
    intro i
    change L (rowSelect h e r i) (c i) ≠ _
    by_cases hi : i = Fin.last k
    · subst i
      simpa [rowSelect,c] using hn
    · simp [rowSelect,hi,c,hd]
#print axioms allowed_entry_product_iff
end AtlasAllowedMinor
open AtlasK4LiteralSeeds AtlasK4PolynomialOrbit AtlasK4SmallSegre Matrix
open scoped Matrix
namespace AtlasFullSupport
def anchor : Fin 6 ↪ Idx := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
def lu : Array (Array (Array (Array ℤ))) := #[#[#[#[1, 0, 0, 0, 0, 0], #[27, 1, 0, 0, 0, 0], #[87, 47, 1, 0, 0, 0], #[87, 39, 63, 1, 0, 0], #[27, 25, 26, 89, 1, 0], #[91, 22, 41, 61, 9, 1], #[70, 85, 18, 74, 16, 85], #[9, 50, 14, 20, 55, 32], #[9, 11, 27, 63, 69, 32], #[70, 69, 36, 30, 66, 85]], #[#[1, 0, 0, 0, 0, 0], #[81, 28, 0, 0, 0, 0], #[94, 51, 24, 0, 0, 0], #[94, 81, 98, 57, 0, 0], #[81, 94, 7, 37, 61, 0], #[86, 5, 23, 28, 22, 26], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[75, 1, 0, 0, 0, 0], #[6, 2, 1, 0, 0, 0], #[6, 46, 30, 1, 0, 0], #[75, 13, 12, 12, 1, 0], #[62, 29, 40, 17, 59, 1], #[71, 48, 51, 99, 71, 99], #[25, 95, 76, 12, 71, 99], #[25, 57, 76, 67, 59, 1], #[71, 35, 64, 38, 95, 82]], #[#[94, 0, 0, 0, 0, 0], #[64, 42, 0, 0, 0, 0], #[94, 84, 70, 0, 0, 0], #[59, 78, 76, 33, 0, 0], #[27, 82, 64, 31, 12, 0], #[81, 24, 90, 71, 2, 54], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[23, 1, 0, 0, 0, 0], #[18, 17, 1, 0, 0, 0], #[18, 26, 20, 1, 0, 0], #[23, 31, 68, 54, 1, 0], #[85, 45, 6, 60, 69, 1], #[11, 60, 78, 11, 55, 1], #[75, 35, 11, 14, 16, 50], #[75, 41, 97, 76, 9, 60], #[11, 78, 28, 88, 66, 50]], #[#[95, 0, 0, 0, 0, 0], #[64, 37, 0, 0, 0, 0], #[59, 37, 19, 0, 0, 0], #[87, 5, 93, 81, 0, 0], #[81, 14, 80, 93, 61, 0], #[55, 67, 94, 35, 10, 12], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[23, 1, 0, 0, 0, 0], #[18, 9, 1, 0, 0, 0], #[18, 91, 87, 1, 0, 0], #[23, 58, 73, 21, 1, 0], #[85, 6, 57, 94, 74, 1], #[11, 8, 63, 47, 64, 50], #[75, 72, 85, 23, 68, 60], #[75, 93, 56, 57, 14, 50], #[11, 71, 13, 95, 83, 1]], #[#[95, 0, 0, 0, 0, 0], #[81, 49, 0, 0, 0, 0], #[87, 46, 41, 0, 0, 0], #[59, 15, 96, 21, 0, 0], #[64, 36, 32, 23, 79, 0], #[55, 67, 24, 17, 31, 12], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[75, 1, 0, 0, 0, 0], #[6, 59, 1, 0, 0, 0], #[6, 44, 74, 1, 0, 0], #[75, 30, 7, 22, 1, 0], #[62, 98, 2, 69, 14, 1], #[71, 2, 63, 49, 68, 82], #[25, 25, 35, 8, 64, 1], #[25, 15, 63, 95, 74, 99], #[71, 73, 52, 82, 83, 99]], #[#[94, 0, 0, 0, 0, 0], #[27, 97, 0, 0, 0, 0], #[59, 100, 1, 0, 0, 0], #[94, 13, 46, 100, 0, 0], #[64, 41, 18, 79, 79, 0], #[81, 24, 35, 27, 81, 54], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[6, 1, 0, 0, 0, 0], #[53, 32, 1, 0, 0, 0], #[53, 22, 85, 1, 0, 0], #[6, 63, 20, 81, 1, 0], #[9, 12, 68, 43, 31, 1], #[38, 38, 57, 28, 57, 1], #[2, 31, 97, 2, 57, 1], #[2, 58, 10, 45, 31, 1], #[38, 18, 34, 63, 59, 1]], #[#[64, 0, 0, 0, 0, 0], #[81, 83, 0, 0, 0, 0], #[59, 30, 17, 0, 0, 0], #[59, 8, 31, 85, 0, 0], #[81, 78, 37, 17, 21, 0], #[71, 87, 45, 19, 45, 8], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[87, 1, 0, 0, 0, 0], #[11, 20, 1, 0, 0, 0], #[11, 38, 56, 1, 0, 0], #[87, 89, 3, 14, 1, 0], #[80, 80, 75, 37, 30, 1], #[46, 89, 57, 12, 21, 1], #[29, 79, 80, 21, 21, 1], #[29, 91, 13, 70, 30, 1], #[46, 24, 45, 79, 54, 1]], #[#[88, 0, 0, 0, 0, 0], #[81, 10, 0, 0, 0, 0], #[59, 99, 85, 0, 0, 0], #[59, 77, 13, 27, 0, 0], #[81, 82, 53, 75, 88, 0], #[11, 77, 36, 68, 42, 77], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[92, 1, 0, 0, 0, 0], #[72, 67, 1, 0, 0, 0], #[72, 57, 97, 1, 0, 0], #[92, 46, 10, 34, 1, 0], #[37, 37, 51, 76, 7, 1], #[44, 65, 84, 95, 42, 74], #[98, 59, 23, 49, 91, 5], #[98, 86, 48, 23, 82, 5], #[44, 45, 91, 81, 77, 74]], #[#[73, 0, 0, 0, 0, 0], #[9, 99, 0, 0, 0, 0], #[69, 19, 22, 0, 0, 0], #[69, 84, 13, 94, 0, 0], #[9, 9, 91, 20, 14, 0], #[42, 84, 77, 13, 58, 41], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[51, 1, 0, 0, 0, 0], #[97, 81, 1, 0, 0, 0], #[97, 16, 35, 1, 0, 0], #[51, 34, 3, 47, 1, 0], #[26, 45, 92, 44, 86, 1], #[20, 74, 90, 82, 17, 26], #[17, 9, 55, 73, 17, 26], #[17, 33, 12, 79, 86, 1], #[20, 45, 58, 53, 59, 86]], #[#[18, 0, 0, 0, 0, 0], #[4, 100, 0, 0, 0, 0], #[69, 20, 71, 0, 0, 0], #[29, 65, 11, 22, 0, 0], #[50, 80, 87, 66, 25, 0], #[92, 17, 100, 28, 45, 52], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[4, 1, 0, 0, 0, 0], #[69, 72, 1, 0, 0, 0], #[69, 34, 16, 1, 0, 0], #[4, 84, 81, 34, 1, 0], #[6, 65, 36, 78, 82, 1], #[59, 49, 49, 81, 91, 1], #[35, 66, 7, 100, 42, 35], #[35, 7, 3, 95, 7, 81], #[59, 74, 80, 78, 77, 35]], #[#[1, 0, 0, 0, 0, 0], #[4, 86, 0, 0, 0, 0], #[29, 95, 65, 0, 0, 0], #[4, 89, 32, 97, 0, 0], #[9, 94, 13, 24, 14, 0], #[18, 4, 90, 14, 83, 93], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[4, 1, 0, 0, 0, 0], #[69, 34, 1, 0, 0, 0], #[69, 89, 18, 1, 0, 0], #[4, 6, 53, 14, 1, 0], #[6, 84, 52, 83, 86, 1], #[59, 54, 85, 65, 81, 35], #[35, 48, 83, 62, 40, 81], #[35, 51, 28, 10, 89, 35], #[59, 63, 85, 55, 63, 1]], #[#[1, 0, 0, 0, 0, 0], #[9, 83, 0, 0, 0, 0], #[4, 34, 55, 0, 0, 0], #[29, 14, 57, 88, 0, 0], #[4, 53, 11, 65, 93, 0], #[18, 4, 40, 9, 57, 93], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]], #[#[#[1, 0, 0, 0, 0, 0], #[51, 1, 0, 0, 0, 0], #[97, 1, 1, 0, 0, 0], #[97, 80, 96, 1, 0, 0], #[51, 69, 85, 58, 1, 0], #[26, 23, 31, 92, 89, 1], #[20, 67, 76, 37, 40, 86], #[17, 45, 53, 40, 81, 1], #[17, 64, 7, 1, 86, 26], #[20, 23, 67, 3, 63, 26]], #[#[18, 0, 0, 0, 0, 0], #[50, 48, 0, 0, 0, 0], #[29, 45, 89, 0, 0, 0], #[69, 85, 94, 7, 0, 0], #[4, 67, 18, 2, 93, 0], #[92, 17, 46, 44, 58, 52], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]]]]
def left (s : Fin 12) : Matrix Idx (Fin 6) F := fun i j =>
  ((((lu[s.val]!)[0]!)[i.val]!)[j.val]! : ℤ)
def right (s : Fin 12) : Matrix Idx (Fin 6) F := fun i j =>
  ((((lu[s.val]!)[1]!)[i.val]!)[j.val]! : ℤ)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem product_cells : ∀ s : Fin 12, ∀ i : Idx, ∀ j : Fin 6,
    (left s * (right s)ᵀ) i (anchor j) = ((intSeedMatrix s).map (Int.castRingHom F)) i (anchor j) := by
  intro s i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem left_good : ∀ s : Fin 12, ∀ i : Idx, ∀ j : Fin 6,
    if j.val ≤ i.val then left s i j ≠ 0 else left s i j = 0 := by
  intro s i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem right_good : ∀ s : Fin 12, ∀ i j : Fin 6,
    if j ≤ i then right s (anchor i) j ≠ 0 else right s (anchor i) j = 0 := by
  intro s i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms product_cells
#print axioms left_good
#print axioms right_good

def intMinor (s : Fin 12) {k : ℕ} (h : k+1 ≤ 6) (r : Idx) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  (intSeedMatrix s).submatrix (AtlasAllowedMinor.rowSelect h anchor r)
    (fun j => anchor (Fin.castLE h j))

theorem int_minor_nonzero (s : Fin 12) {k : ℕ} (h : k+1 ≤ 6) (r : Idx) (hr : k ≤ r.val) :
    ((intMinor s h r).map (Int.castRingHom ℝ)).det ≠ 0 := by
  apply castInt_det_ne_zero
  have he : (intMinor s h r).map (Int.castRingHom F) =
      (left s * (right s)ᵀ).submatrix (AtlasAllowedMinor.rowSelect h anchor r)
        (fun j => anchor (Fin.castLE h j)) := by
    ext i j
    exact (product_cells s _ _).symm
  rw [he]
  have hlt (i j : Fin 6) (hij : i < j) : left s (anchor i) j = 0 := by
    have hn : ¬ j.val ≤ (anchor i).val := Nat.not_le_of_lt hij
    simpa only [ite_eq_right hn] using left_good s (anchor i) j
  have hld (i : Fin 6) : left s (anchor i) i ≠ 0 := by
    have hn : i.val ≤ (anchor i).val := le_rfl
    simpa only [ite_eq_left hn] using left_good s (anchor i) i
  have hrt (i j : Fin 6) (hij : i < j) : right s (anchor i) j = 0 := by
    simpa only [ite_eq_right (not_le_of_gt hij)] using right_good s i j
  have hrd (i : Fin 6) : right s (anchor i) i ≠ 0 := by
    simpa only [ite_eq_left (le_refl i)] using right_good s i i
  apply (AtlasAllowedMinor.allowed_entry_product_iff h anchor r _ _ hlt hld hrt hrd).mpr
  change left s r (Fin.castLE h (Fin.last k)) ≠ 0
  have hh : (Fin.castLE h (Fin.last k)).val ≤ r.val := hr
  simpa only [ite_eq_left hh] using left_good s r (Fin.castLE h (Fin.last k))

noncomputable def realMinor (s : Fin 12) {k : ℕ} (h : k+1 ≤ 6) (r : Idx) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  (projectiveFixture ℝ (affineSeedTape ℝ s)).submatrix (AtlasAllowedMinor.rowSelect h anchor r)
    (fun j => anchor (Fin.castLE h j))

theorem real_minor_nonzero (s : Fin 12) {k : ℕ} (h : k+1 ≤ 6) (r : Idx) (hr : k ≤ r.val) :
    (realMinor s h r).det ≠ 0 := by
  have he : (intMinor s h r).map (Int.castRingHom ℝ) =
      realMinor s h r * diagonal (fun j => (den s (anchor (Fin.castLE h j)) : ℝ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hd : (den s (anchor (Fin.castLE h j)) : ℝ) ≠ 0 := by
      exact_mod_cast seedDen_ne_zero s (anchor (Fin.castLE h j))
    let a := AtlasAllowedMinor.rowSelect h anchor r i
    let b := anchor (Fin.castLE h j)
    change ((intSeedMatrix s) a b : ℝ) = (projectiveFixture ℝ (affineSeedTape ℝ s)) a b * (den s b : ℝ)
    by_cases hij : a=b
    · subst a
      simp [intSeedMatrix, projectiveFixture, affineSeedTape,seedValue,hij]
      have hd' : (den s b : ℝ) ≠ 0 := hd
      field_simp [hd']
    · simp [intSeedMatrix, projectiveFixture, affineSeedTape,hij,Int.cast_mul]
  have hn := int_minor_nonzero s h r hr
  rw [he,Matrix.det_mul] at hn
  exact fun hz => hn (by rw [hz,zero_mul])
#print axioms real_minor_nonzero
end AtlasFullSupport
