module

public import AtlasK4OddMinorSparse
public import AtlasK4PolynomialOrbit

@[expose] public section

namespace AtlasK4OddMinorSparse
open Matrix
open scoped BigOperators

private theorem zmod_reduced_int (z : ℤ) : ((Int.toNat (z % 101) : ℕ) : F) = (z : F) := by
  have h : 0 ≤ z % 101 := Int.emod_nonneg z (by decide)
  have hc : ((Int.toNat (z % 101) : ℕ) : ℤ) = z % 101 := Int.toNat_of_nonneg h
  rw [← Int.cast_natCast, hc]
  exact ZMod.intCast_mod z 101

private theorem sign_power (t : ℕ) :
    (-1 : F)^t = if t % 2 = 0 then 1 else -1 := by
  calc
    _ = (-1 : F)^(t % 2 + 2 * (t / 2)) := congrArg (fun j : ℕ => (-1 : F)^j) (Nat.mod_add_div t 2).symm
    _ = (-1 : F)^(t % 2) := by rw [pow_add, pow_mul]; norm_num
    _ = _ := by
      have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases h with h|h <;> simp [h]

private theorem foldl_add (l : List α) (f : α → F) (s : F) :
    l.foldl (fun s x => s + f x) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

private theorem get_erase_succAbove (l : List α) (h : l.length = k+1)
    (i : Fin k) (j : Fin (k+1)) :
    let he : (l.eraseIdx j.val).length = k := by
      have hj : j.val < l.length := h.symm ▸ j.isLt
      rw [List.length_eraseIdx, ite_eq_left hj, h]; omega
    (l.eraseIdx j.val)[i.val]'(he.symm ▸ i.isLt) =
      l[(j.succAbove i).val]'(h.symm ▸ (j.succAbove i).isLt) := by
  dsimp only
  rw [List.getElem_eraseIdx]
  by_cases hlt : i.val < j.val
  · rw [dite_eq_left hlt, Fin.succAbove_of_castSucc_lt j i hlt]
    rfl
  · have hle : j ≤ i.castSucc := by exact Nat.le_of_not_gt hlt
    rw [dite_eq_right hlt, Fin.succAbove_of_le_castSucc j i hle]
    rfl

/-- The increasing-list evaluator denotes this matrix, without sorting either list. -/
def listMatrix (k : ℕ) (rs cs : List ℕ) (hr : rs.length = k) (hc : cs.length = k) :
    Matrix (Fin k) (Fin k) F :=
  fun i j => (((exactOffdiag[rs[i.val]'(hr.symm ▸ i.isLt)]!)[cs[j.val]'(hc.symm ▸ j.isLt)]! : ℤ) : F)

theorem listMatrix_delete (k : ℕ) (i : ℕ) (rs cs : List ℕ) (hr : (i::rs).length = k+1)
    (hc : cs.length = k+1) (j : Fin (k+1)) :
    let hr' : rs.length = k := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hr
    let hc' : (cs.eraseIdx j.val).length = k := by
      have hj : j.val < cs.length := hc.symm ▸ j.isLt
      rw [List.length_eraseIdx, ite_eq_left hj, hc]; omega
    (listMatrix (k+1) (i::rs) cs hr hc).submatrix Fin.succ j.succAbove =
      listMatrix k rs (cs.eraseIdx j.val) hr' hc' := by
  dsimp only
  ext u v
  simp only [Matrix.submatrix_apply, listMatrix, Fin.val_succ, List.getElem_cons_succ]
  rw [get_erase_succAbove cs hc v j]

private theorem cast_step (s a d t : ℕ) :
    ((if a = 0 then s else
      (s + if t % 2 = 0 then a*d % 101 else 101 - a*d % 101) % 101 : ℕ) : F) =
      (s : F) + (-1 : F)^t * (a : F) * (d : F) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [ite_eq_right ha, ZMod.natCast_mod, Nat.cast_add, sign_power]
  by_cases hs : t % 2 = 0
  · simp [hs, ZMod.natCast_mod]
  · have hb : a * d % 101 ≤ 101 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    have h101 : (101 : F) = 0 := by decide
    simp [hs, Nat.cast_sub hb, ZMod.natCast_mod, h101]

private theorem cast_foldl (l : List α) (a d t : α → ℕ) :
    ((l.foldl (fun s x => if a x = 0 then s else
      (s + if t x % 2 = 0 then a x*d x % 101 else 101 - a x*d x % 101) % 101)
      0 : ℕ) : F) =
      (l.map (fun x => (-1 : F)^(t x) * (a x : F) * (d x : F))).sum := by
  have h := List.foldl_hom (fun x : ℕ => (x : F))
    (g₁ := fun s x => if a x = 0 then s else
      (s + if t x % 2 = 0 then a x*d x % 101 else 101 - a x*d x % 101) % 101)
    (g₂ := fun s x => s + (-1 : F)^(t x) * (a x : F) * (d x : F))
    (l := l) (init := 0) (fun s x => (cast_step s (a x) (d x) (t x)).symm)
  simpa only [Nat.cast_zero, foldl_add, zero_add] using h.symm

private theorem row_sum_zipIdx {cs : List ℕ} {k : ℕ} (hc : cs.length = k)
    (f : ℕ × ℕ → F) :
    (cs.zipIdx.map f).sum = ∑ j : Fin k, f (cs[j.val]'(hc.symm ▸ j.isLt), j.val) := by
  subst k
  let l := cs.zipIdx
  have hl : l.length = cs.length := List.length_zipIdx
  have he : l = List.ofFn (fun j : Fin cs.length => (cs[j.val], j.val)) := by
    apply List.ext_get
    · rw [List.length_ofFn]
      exact hl
    · intro n hn₁ hn₂
      simp only [l, List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn]
  change (l.map f).sum = _
  rw [he, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The literal sparse natural-residue evaluator computes the determinant over `ZMod 101`.
Length matching is the only condition, since the exact input order is preserved. -/
theorem detMod_cast_eq_det (k : ℕ) (rs cs : List ℕ) (hr : rs.length = k)
    (hc : cs.length = k) : (detMod k rs cs : F) = (listMatrix k rs cs hr hc).det := by
  induction k generalizing rs cs with
  | zero => simp [detMod]
  | succ k ih =>
    cases rs with
    | nil => simp at hr
    | cons i rs =>
      rw [detMod, Matrix.det_succ_row_zero]
      rw [cast_foldl, row_sum_zipIdx hc]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [zmod_reduced_int]
      have hr' : rs.length = k := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hr
      have hc' : (cs.eraseIdx j.val).length = k := by
        have hj : j.val < cs.length := hc.symm ▸ j.isLt
        rw [List.length_eraseIdx, ite_eq_left hj, hc]; omega
      rw [ih rs (cs.eraseIdx j.val) hr' hc', listMatrix_delete]
      rfl

/-- If indices lie in the literal fixture domain, `detMod` gives exactly the determinant
of its ordered fixture submatrix. -/
theorem detMod_cast_eq_fixture (k : ℕ) (rs cs : List ℕ) (hr : rs.length = k)
    (hc : cs.length = k) (ri ci : Fin k → Fin 10)
    (hri : ∀ i, (ri i).val = rs[i.val]'(hr.symm ▸ i.isLt))
    (hci : ∀ j, (ci j).val = cs[j.val]'(hc.symm ▸ j.isLt)) :
    (detMod k rs cs : F) =
      Matrix.det (Matrix.of (fun i j => (AtlasK4PolynomialOrbit.fixture (ri i) (ci j) : F))) := by
  rw [detMod_cast_eq_det k rs cs hr hc]
  apply congrArg Matrix.det
  ext i j
  simp only [listMatrix, Matrix.of_apply, AtlasK4PolynomialOrbit.fixture, hri, hci]

/-- Every column position of a mask's increasing list is a legal fixture index. -/
def maskIndex (m : ℕ) (i : Fin (indices m).length) : Fin 10 :=
  ⟨(indices m)[i.val], by
    have hi : (indices m)[i.val] ∈ indices m := List.getElem_mem i.isLt
    exact List.mem_range.mp (List.mem_filter.mp hi).1⟩

/-- The matrix whose determinant is the literal unsigned mask-complement residue. -/
def maskMatrix (r c : ℕ) (h : (indices c).length = (indices r).length) :
    Matrix (Fin (indices r).length) (Fin (indices r).length) F :=
  Matrix.of (fun i j => (AtlasK4PolynomialOrbit.fixture
    (maskIndex r i) (maskIndex c (Fin.cast h.symm j)) : F))

theorem detMod_masks_cast_eq_det (r c : ℕ) (h : (indices c).length = (indices r).length) :
    (detMod (indices r).length (indices r) (indices c) : F) = (maskMatrix r c h).det := by
  exact detMod_cast_eq_fixture _ _ _ rfl h (maskIndex r)
    (fun i => maskIndex c (Fin.cast h.symm i)) (fun _ => rfl) (fun _ => rfl)

private theorem foldl_lt_residue (l : List α) (a d t : α → ℕ) (s : ℕ) (hs : s < 101) :
    l.foldl (fun s x => if a x = 0 then s else
      (s + if t x % 2 = 0 then a x*d x % 101 else 101 - a x*d x % 101) % 101) s < 101 := by
  induction l generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact hs
    · exact Nat.mod_lt _ (by decide)

theorem detMod_lt_residue (k : ℕ) (rs cs : List ℕ) : detMod k rs cs < 101 := by
  cases k with
  | zero => simp [detMod]
  | succ k =>
    cases rs with
    | nil => simp [detMod]
    | cons i rs => rw [detMod]; exact foldl_lt_residue _ _ _ _ 0 (by decide)

/-- The exact stored signed residue is its actual fixture determinant with the stored
delete-parity sign. Identifying that parity with the cofactor mask sign is separate. -/
theorem signedCoeff_cast_eq_signed_det (r c d : ℕ)
    (h : (indices (c ^^^ d)).length = (indices (r ^^^ d)).length) :
    (signedCoeff r c d : F) =
      (if deleteParity r c d = 0 then 1 else -1) *
        (maskMatrix (r ^^^ d) (c ^^^ d) h).det := by
  rw [← detMod_masks_cast_eq_det _ _ h]
  simp only [signedCoeff, ZMod.natCast_mod]
  split
  · simp
  · have h101 : (101 : F) = 0 := by decide
    have hb := Nat.le_of_lt
      (detMod_lt_residue (indices (r ^^^ d)).length (indices (r ^^^ d)) (indices (c ^^^ d)))
    simp [Nat.cast_sub hb, h101]

#print axioms listMatrix_delete
#print axioms detMod_cast_eq_det
#print axioms detMod_cast_eq_fixture
#print axioms detMod_masks_cast_eq_det
#print axioms signedCoeff_cast_eq_signed_det
end AtlasK4OddMinorSparse
