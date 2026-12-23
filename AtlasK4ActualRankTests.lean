module

public import AtlasK4PhaseCharacterWeighted
public import AtlasK4EvenProjectionData

@[expose] public section

namespace AtlasK4PolynomialOrbit
open MvPolynomial
open scoped BigOperators

noncomputable def renameOp {R : Type*} [CommRing R] (p : Equiv.Perm Idx) :
    Module.End R (MvPolynomial Vars R) :=
  (rename (R:=R) (vmove p)).toLinearMap

noncomputable def orbitSumLin (R : Type*) [CommRing R] (l : List ℕ) :
    MvPolynomial Vars R →ₗ[R] R := (l.map (fun m => lcoeff R (maskExp m))).sum

theorem orbitSumLin_apply (R : Type*) [CommRing R] (l : List ℕ) (p : MvPolynomial Vars R) :
    orbitSumLin R l p = (l.map (fun m => p.coeff (maskExp m))).sum := by
  induction l with
  | nil => simp [orbitSumLin]
  | cons m l ih =>
    change (lcoeff R (maskExp m) + orbitSumLin R l) p = _ 
    rw [LinearMap.add_apply, ih, lcoeff_apply]
    rfl

/-- The sparse certificate's literal even and odd orbit-pair tests. -/
noncomputable def oddTest (R : Type*) [CommRing R] :
    MvPolynomial Vars R →ₗ[R] (Fin AtlasK4OddMinorSparse.n → R) :=
  LinearMap.pi fun j =>
    let l := AtlasK4OddMinorSparse.basisTable[j.val]!
    orbitSumLin R l.1 - orbitSumLin R l.2

noncomputable def evenTest (R : Type*) [CommRing R] :
    MvPolynomial Vars R →ₗ[R] (Fin AtlasK4EvenMinor.n → R) :=
  LinearMap.pi fun j =>
    let l := AtlasK4EvenMinor.orbitTable[j.val]!
    orbitSumLin R l.1 + orbitSumLin R l.2

noncomputable def phaseTestLin (R : Type*) [CommRing R] (x : R) :
    MvPolynomial Vars R →ₗ[R] (Fin AtlasK4Phase202.n → R) :=
  LinearMap.pi fun j => ∑ k : Fin 5, x^k.val • lcoeff R (AtlasK4Phase202.exponent j k)

theorem phaseTestLin_apply (R : Type*) [CommRing R] (x : R) (p : MvPolynomial Vars R)
    (j : Fin AtlasK4Phase202.n) : phaseTestLin R x p j = AtlasK4Phase202.test x j p := by
  change (∑ k : Fin 5, x ^ k.val • lcoeff R (AtlasK4Phase202.exponent j k)) p = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lcoeff_apply, smul_eq_mul, AtlasK4Phase202.test]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem actual_phase_test_covariance (R : Type*) [CommRing R] (x : R) (hx : x^5=1)
    (p : MvPolynomial Vars R) :
    phaseTestLin R x (renameOp gp p) = x • phaseTestLin R x p := by
  funext j
  change phaseTestLin R x (rename (vmove gp) p) j = x * phaseTestLin R x p j
  rw [phaseTestLin_apply, phaseTestLin_apply, AtlasK4Phase202.phase_test_character x hx]

private theorem vmove_injective (p : Equiv.Perm Idx) : Function.Injective (vmove p) := by
  intro a b e
  have h₁ := congrArg (fun t : Vars => t.1) e
  have h₂ := congrArg (fun t : Vars => t.2) e
  exact Prod.ext (p.injective h₁) h₂

theorem mask_mapDomain_of_bits (m t : ℕ) (p : Equiv.Perm Idx)
    (h : ∀ i : Idx, t.testBit (p i).val = m.testBit i.val) :
    (maskExp m).mapDomain (vmove p) = maskExp t := by
  classical
  unfold maskExp
  change (Finsupp.mapDomain.addMonoidHom (vmove p)) (∑ i : Idx,
    Finsupp.single (i,m.testBit i.val) 1) = _
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  simp only [vmove,h]

private theorem orbitSum_after_permutation (R : Type*) [CommRing R] (l t : List ℕ)
    (π : Equiv.Perm Idx) (f : ℕ → ℕ)
    (hbits : ∀ m ∈ l, ∀ i : Idx, (f m).testBit (π i).val = m.testBit i.val)
    (hperm : (l.map f).Perm t) (p : MvPolynomial Vars R) :
    orbitSumLin R t (renameOp π p) = orbitSumLin R l p := by
  simp only [orbitSumLin_apply]
  rw [← (hperm.map (fun m => (renameOp π p).coeff (maskExp m))).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  change (rename (vmove π) p).coeff (maskExp (f m)) = _
  rw [← mask_mapDomain_of_bits m (f m) π (hbits m hm)]
  exact coeff_rename_mapDomain _ (vmove_injective π) _ _

open AtlasK4OddMinorSparse in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem rot_bits_all : ∀ (m : Fin 1024) (i : Idx),
    (rot m.val).testBit (g i).val = m.val.testBit i.val := by
  decide +kernel

open AtlasK4OddMinorSparse in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem refl_bits_all : ∀ (m : Fin 1024) (i : Idx),
    (reflect m.val).testBit (h i).val = m.val.testBit i.val := by
  decide +kernel

private def oddLists (j : Fin AtlasK4OddMinorSparse.n) :=
  AtlasK4OddMinorSparse.basisTable[j.val]!

private def evenList (j : Fin AtlasK4EvenMinor.n) :=
  let l := AtlasK4EvenMinor.orbitTable[j.val]!
  l.1 ++ l.2

open AtlasK4OddMinorSparse in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem odd_list_checks : ∀ j : Fin n,
    let l := oddLists j
    l.1.all (· < 1024) = true ∧ l.2.all (· < 1024) = true ∧
    (l.1.map rot).Perm l.1 ∧ (l.2.map rot).Perm l.2 ∧
    (l.1.map reflect).Perm l.2 ∧ (l.2.map reflect).Perm l.1 := by
  decide +kernel

open AtlasK4OddMinorSparse in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem even_list_checks : ∀ j : Fin AtlasK4EvenMinor.n,
    let l := evenList j
    l.all (· < 1024) = true ∧ (l.map rot).Perm l ∧ (l.map reflect).Perm l := by
  decide +kernel

open AtlasK4OddMinorSparse in
private theorem rot_on_list (R : Type*) [CommRing R] (l t : List ℕ)
    (hsmall : l.all (· < 1024) = true) (hp : (l.map rot).Perm t)
    (p : MvPolynomial Vars R) :
    orbitSumLin R t (renameOp gp p) = orbitSumLin R l p := by
  apply orbitSum_after_permutation R l t gp rot _ hp p
  intro m hm i
  have hk : m < 1024 := of_decide_eq_true (List.all_eq_true.mp hsmall m hm)
  exact rot_bits_all ⟨m,hk⟩ i

open AtlasK4OddMinorSparse in
private theorem refl_on_list (R : Type*) [CommRing R] (l t : List ℕ)
    (hsmall : l.all (· < 1024) = true) (he : (l.map reflect).Perm t)
    (p : MvPolynomial Vars R) :
    orbitSumLin R t (renameOp hp p) = orbitSumLin R l p := by
  apply orbitSum_after_permutation R l t hp reflect _ he p
  intro m hm i
  have hk : m < 1024 := of_decide_eq_true (List.all_eq_true.mp hsmall m hm)
  exact refl_bits_all ⟨m,hk⟩ i

private theorem orbitSum_append (R : Type*) [CommRing R] (l t : List ℕ)
    (p : MvPolynomial Vars R) :
    orbitSumLin R (l ++ t) p = orbitSumLin R l p + orbitSumLin R t p := by
  simp [orbitSumLin_apply, List.map_append, List.sum_append]

theorem actual_odd_test_rotation (R : Type*) [CommRing R] (p : MvPolynomial Vars R) :
    oddTest R (renameOp gp p) = oddTest R p := by
  funext j
  change (orbitSumLin R (oddLists j).1 - orbitSumLin R (oddLists j).2) (renameOp gp p) =
    (orbitSumLin R (oddLists j).1 - orbitSumLin R (oddLists j).2) p
  simp only [LinearMap.sub_apply]
  obtain ⟨h₁, h₂, hr₁, hr₂, _, _⟩ := odd_list_checks j
  rw [rot_on_list R _ _ h₁ hr₁ p, rot_on_list R _ _ h₂ hr₂ p]

theorem actual_odd_test_reflection (R : Type*) [CommRing R] (p : MvPolynomial Vars R) :
    oddTest R (renameOp hp p) = - oddTest R p := by
  funext j
  change (orbitSumLin R (oddLists j).1 - orbitSumLin R (oddLists j).2) (renameOp hp p) =
    - (orbitSumLin R (oddLists j).1 - orbitSumLin R (oddLists j).2) p
  simp only [LinearMap.sub_apply]
  obtain ⟨h₁, h₂, _, _, hr₁, hr₂⟩ := odd_list_checks j
  rw [refl_on_list R _ _ h₂ hr₂ p, refl_on_list R _ _ h₁ hr₁ p, neg_sub]

set_option maxRecDepth 30000 in
theorem actual_even_test_rotation (R : Type*) [CommRing R] (p : MvPolynomial Vars R) :
    evenTest R (renameOp gp p) = evenTest R p := by
  funext j
  let l := AtlasK4EvenMinor.orbitTable[j.val]!
  change (orbitSumLin R l.1 + orbitSumLin R l.2) (renameOp gp p) =
    (orbitSumLin R l.1 + orbitSumLin R l.2) p
  simp only [LinearMap.add_apply]
  rw [← orbitSum_append R l.1 l.2, ← orbitSum_append R l.1 l.2]
  exact rot_on_list R _ _ (even_list_checks j).1 (even_list_checks j).2.1 p

set_option maxRecDepth 30000 in
theorem actual_even_test_reflection (R : Type*) [CommRing R] (p : MvPolynomial Vars R) :
    evenTest R (renameOp hp p) = evenTest R p := by
  funext j
  let l := AtlasK4EvenMinor.orbitTable[j.val]!
  change (orbitSumLin R l.1 + orbitSumLin R l.2) (renameOp hp p) =
    (orbitSumLin R l.1 + orbitSumLin R l.2) p
  simp only [LinearMap.add_apply]
  rw [← orbitSum_append R l.1 l.2, ← orbitSum_append R l.1 l.2]
  exact refl_on_list R _ _ (even_list_checks j).1 (even_list_checks j).2.2 p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem odd_shape :
    ∀ i : Fin AtlasK4OddMinorSparse.n,
      let r := AtlasK4OddMinorSparse.row i
      (maskList r.1 true).length = 7 ∧ (maskList r.2.1 true).length = 7 ∧
        (maskList r.2.1 false).length = 3 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem even_shape :
    ∀ i : Fin AtlasK4EvenMinor.n,
      let r := AtlasK4EvenMinor.row i
      (maskList r.1 true).length = 7 ∧ (maskList r.2.1 true).length = 7 ∧
        (maskList r.2.1 false).length = 3 := by
  decide +kernel

def oddPhysicalRow (i : Fin AtlasK4OddMinorSparse.n) : Row :=
  let r := AtlasK4OddMinorSparse.row i
  rowOfMasks r.1 r.2.1 r.2.2 (odd_shape i).1 (odd_shape i).2.1 (odd_shape i).2.2

def evenPhysicalRow (i : Fin AtlasK4EvenMinor.n) : Row :=
  let r := AtlasK4EvenMinor.row i
  rowOfMasks r.1 r.2.1 r.2.2 (even_shape i).1 (even_shape i).2.1 (even_shape i).2.2

noncomputable def actualOddTestMat (R : Type*) [CommRing R] :
    Matrix (Fin AtlasK4OddMinorSparse.n) (Fin AtlasK4OddMinorSparse.n) R :=
  Matrix.of fun i => oddTest R (rowPoly R (oddPhysicalRow i))

noncomputable def actualEvenTestMat (R : Type*) [CommRing R] :
    Matrix (Fin AtlasK4EvenMinor.n) (Fin AtlasK4EvenMinor.n) R :=
  Matrix.of fun i => evenTest R (rowPoly R (evenPhysicalRow i))

private theorem map_orbitSum (R : Type*) [CommRing R] (l : List ℕ) (p : MvPolynomial Vars ℤ) :
    (Int.castRingHom R) (orbitSumLin ℤ l p) =
      orbitSumLin R l (map (Int.castRingHom R) p) := by
  rw [orbitSumLin_apply, orbitSumLin_apply]
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, coeff_map]

theorem actualOddTestMat_map (R : Type*) [CommRing R] :
    (actualOddTestMat ℤ).map (Int.castRingHom R) = actualOddTestMat R := by
  apply Matrix.ext
  intro i j
  let l := oddLists j
  let q := oddPhysicalRow i
  change (Int.castRingHom R) ((orbitSumLin ℤ l.1 - orbitSumLin ℤ l.2) (rowPoly ℤ q)) =
    (orbitSumLin R l.1 - orbitSumLin R l.2) (rowPoly R q)
  simp only [LinearMap.sub_apply, map_sub, map_orbitSum, map_rowPoly]

set_option maxRecDepth 30000 in
theorem actualEvenTestMat_map (R : Type*) [CommRing R] :
    (actualEvenTestMat ℤ).map (Int.castRingHom R) = actualEvenTestMat R := by
  apply Matrix.ext
  intro i j
  let l := AtlasK4EvenMinor.orbitTable[j.val]!
  let q := evenPhysicalRow i
  change (Int.castRingHom R) ((orbitSumLin ℤ l.1 + orbitSumLin ℤ l.2) (rowPoly ℤ q)) =
    (orbitSumLin R l.1 + orbitSumLin R l.2) (rowPoly R q)
  simp only [LinearMap.add_apply, map_add, map_orbitSum, map_rowPoly]

theorem phaseTestLin_literal (R : Type*) [CommRing R] (x : R)
    (i j : Fin AtlasK4Phase202.n) :
    phaseTestLin R x (rowPoly R (AtlasK4Phase202.physicalRow i)) j =
      AtlasK4Phase202.actualPhaseSpecialization R x i j := by
  rw [phaseTestLin_apply]
  rfl

#print axioms actualOddTestMat_map
#print axioms actualEvenTestMat_map
#print axioms phaseTestLin_literal
#print axioms actual_odd_test_rotation
#print axioms actual_odd_test_reflection
#print axioms actual_even_test_rotation
#print axioms actual_even_test_reflection
#print axioms actual_phase_test_covariance
end AtlasK4PolynomialOrbit
