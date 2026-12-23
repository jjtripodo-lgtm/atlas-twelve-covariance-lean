module

public import AtlasK4OldCoeffAgreement
public import AtlasK4ActualRankTests

@[expose] public section

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

namespace AtlasK4PhysicalParity
open AtlasK4PolynomialOrbit AtlasK4DenseSources
open scoped BigOperators
abbrev O := AtlasK4OddMinorSparse.n
abbrev E := AtlasK4EvenMinor.n

def oddI (i : Fin O) : Fin k := Fin.ofNat k (AtlasK4OddMinorSparse.source i).val
def evenI (i : Fin E) : Fin k := Fin.ofNat k (AtlasK4EvenMinor.source i).val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem odd_input : ∀ i : Fin O,
    let r := AtlasK4OddMinorSparse.row i
    src (oddI i) = (r.1,r.2.1) ∧ r.2.2 < 1024 ∧
    core (oddI i) = AtlasK4OddMinorSparse.literalCoeffs[(AtlasK4OddMinorSparse.source i).val]! ∧
    r.2.1 &&& r.2.2 = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem even_input : ∀ i : Fin E,
    let r := AtlasK4EvenMinor.row i
    src (evenI i) = (r.1,r.2.1) ∧ r.2.2 < 1024 ∧
    core (evenI i) = AtlasK4EvenMinor.literalCoeffs[(AtlasK4EvenMinor.source i).val]! ∧
    r.2.1 &&& r.2.2 = 0 := by decide +kernel

theorem row_congr (r c o r' c' o' : ℕ)
    (hr : (maskList r true).length = 7) (hc : (maskList c true).length = 7)
    (hu : (maskList c false).length = 3)
    (hr' : (maskList r' true).length = 7) (hc' : (maskList c' true).length = 7)
    (hu' : (maskList c' false).length = 3)
    (u : r=r') (v : c=c') (w : o=o') :
    rowOfMasks r c o hr hc hu = rowOfMasks r' c' o' hr' hc' hu' := by
  subst r' c' o'
  rfl

theorem odd_phys_eq (i : Fin O) :
    oddPhysicalRow i = physical (oddI i) (AtlasK4OddMinorSparse.row i).2.2 := by
  unfold oddPhysicalRow physical
  exact row_congr _ _ _ _ _ _ _ _ _ _ _ _
    (congrArg Prod.fst (odd_input i).1).symm (congrArg Prod.snd (odd_input i).1).symm rfl

theorem even_phys_eq (i : Fin E) :
    evenPhysicalRow i = physical (evenI i) (AtlasK4EvenMinor.row i).2.2 := by
  unfold evenPhysicalRow physical
  exact row_congr _ _ _ _ _ _ _ _ _ _ _ _
    (congrArg Prod.fst (even_input i).1).symm (congrArg Prod.snd (even_input i).1).symm rfl

theorem odd_coeff (i : Fin O) (m : ℕ) (hm : m < 1024) :
    (rowPoly F (oddPhysicalRow i)).coeff (maskExp m) =
      (AtlasK4OddMinorSparse.maskCoeff
        AtlasK4OddMinorSparse.literalCoeffs[(AtlasK4OddMinorSparse.source i).val]!
        (AtlasK4OddMinorSparse.row i).2.2 m : F) := by
  rw [odd_phys_eq, physical_coeff_eq_old _ _ _ (odd_input i).2.1 hm]
  · rw [oldRaw,(odd_input i).2.2.1]
  · rw [congrArg Prod.snd (odd_input i).1]
    exact (odd_input i).2.2.2

theorem even_coeff (i : Fin E) (m : ℕ) (hm : m < 1024) :
    (rowPoly F (evenPhysicalRow i)).coeff (maskExp m) =
      (AtlasK4OddMinorSparse.maskCoeff
        AtlasK4EvenMinor.literalCoeffs[(AtlasK4EvenMinor.source i).val]!
        (AtlasK4EvenMinor.row i).2.2 m : F) := by
  rw [even_phys_eq, physical_coeff_eq_old _ _ _ (even_input i).2.1 hm]
  · rw [oldRaw,(even_input i).2.2.1]
  · rw [congrArg Prod.snd (even_input i).1]
    exact (even_input i).2.2.2

private theorem fold_sum (l : List ℕ) (f : ℕ → ℕ) (s : ℕ) :
    ((l.foldl (fun z x => z + f x) s : ℕ) : F) =
      (s : F) + (l.map (fun x => (f x : F))).sum := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih,Nat.cast_add,add_assoc]

private theorem sum_after_coeff (l : List ℕ) (p : MvPolynomial Vars F) (f : ℕ → ℕ)
    (h : ∀ m ∈ l, p.coeff (maskExp m) = (f m : F)) :
    orbitSumLin F l p = ((l.foldl (fun z m => z + f m) 0 : ℕ) : F) := by
  rw [orbitSumLin_apply,fold_sum,Nat.cast_zero,zero_add]
  congr 1
  exact List.map_congr_left h

set_option maxRecDepth 30000 in
theorem odd_bounds : ∀ j : Fin O,
    let l := AtlasK4OddMinorSparse.basisTable[j.val]!
    l.1.all (· < 1024) = true ∧ l.2.all (· < 1024) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem even_bounds : ∀ j : Fin E,
    let l := AtlasK4EvenMinor.orbitTable[j.val]!
    l.1.all (· < 1024) = true ∧ l.2.all (· < 1024) = true := by decide +kernel

theorem actual_odd_test_eq : actualOddTestMat F = AtlasK4OddMinorSparse.actualOdd := by
  apply Matrix.ext
  intro i j
  let p := rowPoly F (oddPhysicalRow i)
  let cs := AtlasK4OddMinorSparse.literalCoeffs[(AtlasK4OddMinorSparse.source i).val]!
  let o := (AtlasK4OddMinorSparse.row i).2.2
  let l := AtlasK4OddMinorSparse.basisTable[j.val]!
  let f := AtlasK4OddMinorSparse.maskCoeff cs o
  change (orbitSumLin F l.1 - orbitSumLin F l.2) p = AtlasK4OddMinorSparse.actualOdd i j
  rw [LinearMap.sub_apply]
  rw [sum_after_coeff l.1 p f (fun m hm => odd_coeff i m (of_decide_eq_true (List.all_eq_true.mp (odd_bounds j).1 m hm))),
    sum_after_coeff l.2 p f (fun m hm => odd_coeff i m (of_decide_eq_true (List.all_eq_true.mp (odd_bounds j).2 m hm)))]
  let a := l.1.foldl (fun z m => z + f m) 0
  let b := l.2.foldl (fun z m => z + f m) 0
  have hr : AtlasK4OddMinorSparse.actualOdd i j =
      (((a+(101-b%101))%101 : ℕ) : F) := by
    change (AtlasK4OddMinorSparse.entry
      (AtlasK4OddMinorSparse.coeffs
        (AtlasK4OddMinorSparse.rawSource (AtlasK4OddMinorSparse.source i)).1
        (AtlasK4OddMinorSparse.rawSource (AtlasK4OddMinorSparse.source i)).2)
      o (AtlasK4OddMinorSparse.oc j) : F) = _
    rw [← AtlasK4OddMinorSparse.basis_exact j,← AtlasK4OddMinorSparse.coeff_certificate]
    rfl
  rw [hr]
  change (a : F) - (b : F) = _
  have hh : b % 101 ≤ 101 := (Nat.mod_lt b (by decide)).le
  have h101 : ((101 : ℕ) : F) = 0 := by decide
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub hh,h101,zero_add,sub_eq_add_neg]

theorem actual_even_test_eq : actualEvenTestMat F = AtlasK4EvenMinor.actualEven := by
  apply Matrix.ext
  intro i j
  let p := rowPoly F (evenPhysicalRow i)
  let cs := AtlasK4EvenMinor.literalCoeffs[(AtlasK4EvenMinor.source i).val]!
  let o := (AtlasK4EvenMinor.row i).2.2
  let l := AtlasK4EvenMinor.orbitTable[j.val]!
  let f := AtlasK4OddMinorSparse.maskCoeff cs o
  change (orbitSumLin F l.1 + orbitSumLin F l.2) p = AtlasK4EvenMinor.actualEven i j
  rw [LinearMap.add_apply]
  rw [sum_after_coeff l.1 p f (fun m hm => even_coeff i m (of_decide_eq_true (List.all_eq_true.mp (even_bounds j).1 m hm))),
    sum_after_coeff l.2 p f (fun m hm => even_coeff i m (of_decide_eq_true (List.all_eq_true.mp (even_bounds j).2 m hm)))]
  let a := l.1.foldl (fun z m => z + f m) 0
  let b := l.2.foldl (fun z m => z + f m) 0
  have hr : AtlasK4EvenMinor.actualEven i j =
      (((a+b)%101 : ℕ) : F) := by
    change (AtlasK4EvenMinor.entry
      (AtlasK4OddMinorSparse.coeffs
        (AtlasK4EvenMinor.rawSource (AtlasK4EvenMinor.source i)).1
        (AtlasK4EvenMinor.rawSource (AtlasK4EvenMinor.source i)).2)
      o (AtlasK4EvenMinor.evenOrbit j) : F) = _
    rw [← AtlasK4EvenMinor.orbit_exact j,← AtlasK4EvenMinor.coeff_exact]
    rfl
  rw [hr]
  change (a : F) + (b : F) = _
  simp only [ZMod.natCast_mod,Nat.cast_add]

#print axioms actual_odd_test_eq
#print axioms actual_even_test_eq
end AtlasK4PhysicalParity
