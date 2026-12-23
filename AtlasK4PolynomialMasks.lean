module

public import AtlasK4PolynomialExpansion
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace AtlasK4PolynomialOrbit
open scoped BigOperators

def maskList (m : ℕ) (b : Bool) : List Idx :=
  (List.finRange 10).filter (fun i => m.testBit i.val == b)

theorem maskList_nodup (m : ℕ) (b : Bool) : (maskList m b).Nodup :=
  (List.nodup_finRange 10).filter _

theorem maskList_mem (m : ℕ) (b : Bool) (i : Idx) :
    i ∈ maskList m b ↔ m.testBit i.val = b := by
  simp [maskList]

def maskEmbedding (m : ℕ) (b : Bool) (n : ℕ) (len : (maskList m b).length = n) :
    Fin n ↪ Idx where
  toFun i := (maskList m b).get (i.cast (by omega))
  inj' := by
    intro a z he
    have h := (maskList_nodup m b).injective_get he
    exact Fin.ext (congrArg (fun j : Fin (maskList m b).length => j.val) h)

theorem maskEmbedding_bit (m : ℕ) (b : Bool) (n : ℕ) (len : (maskList m b).length = n)
    (i : Fin n) : m.testBit (maskEmbedding m b n len i).val = b :=
  (maskList_mem _ _ _).mp (List.get_mem _ _)

def rowOfMasks (r c o : ℕ)
    (hr : (maskList r true).length = 7)
    (hc : (maskList c true).length = 7)
    (hu : (maskList c false).length = 3) : Row where
  r := maskEmbedding r true 7 hr
  c := maskEmbedding c true 7 hc
  u := maskEmbedding c false 3 hu
  o j := o.testBit (maskEmbedding c false 3 hu j).val
  disj := by
    intro i j e
    have a := maskEmbedding_bit c true 7 hc i
    rw [e,maskEmbedding_bit c false 3 hu j] at a
    cases a

noncomputable def maskExp (m : ℕ) : Vars →₀ ℕ :=
  ∑ i : Idx, Finsupp.single (i,m.testBit i.val) 1

#print axioms rowOfMasks

theorem rowExp_at_column (q : Row) (s : Finset (Fin 7)) (j : Fin 7) :
    rowExp q s (q.c j,true) = if j ∈ s then 1 else 0 := by
  classical
  simp only [rowExp,Finsupp.add_apply,Finset.sum_apply']
  have h0 : (∑ i : Fin 3, Finsupp.single (q.u i,q.o i) 1 (q.c j,true)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hh : (q.u i,q.o i) ≠ (q.c j,true) := by
      intro h
      exact q.disj j i (congrArg Prod.fst h).symm
    simp [hh]
  rw [h0,zero_add,Finset.sum_eq_single j]
  · by_cases hj : j ∈ s <;> simp [chosenVar,hj]
  · intro i _ hi
    have hh : chosenVar q s i ≠ (q.c j,true) := by
      intro h
      exact hi (q.c.injective (congrArg Prod.fst h))
    simp [hh]
  · simp

theorem rowExp_injective (q : Row) : Function.Injective (rowExp q) := by
  intro s t eq
  ext j
  have h := congrArg (fun d : Vars →₀ ℕ => d (q.c j,true)) eq
  simp only [rowExp_at_column] at h
  by_cases as : j ∈ s <;> by_cases at' : j ∈ t <;> simp_all

theorem coefficient_one_choice (R : Type*) [CommRing R] (q : Row) (s : Finset (Fin 7)) :
    (rowPoly R q).coeff (rowExp q s) = (chosenConst R q s).det := by
  classical
  rw [coefficient_sum]
  simp only [(rowExp_injective q).eq_iff]
  simp

#print axioms coefficient_one_choice


def maskChoice (q : Row) (m : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => m.testBit (q.c j).val)

def colComp (q : Row) (j : Fin 3 ⊕ Fin 7) : Idx :=
  j.elim q.u q.c

noncomputable def colCompEquiv (q : Row) : (Fin 3 ⊕ Fin 7) ≃ Idx :=
  Equiv.ofBijective (colComp q) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨by
       intro i j e
       cases i with
       | inl i => cases j with
         | inl j => exact congrArg Sum.inl (q.u.injective e)
         | inr j => exact False.elim (q.disj j i e.symm)
       | inr i => cases j with
         | inl j => exact False.elim (q.disj i j e)
         | inr j => exact congrArg Sum.inr (q.c.injective e),
     by simp⟩)

theorem rowExp_mask (q : Row) (m : ℕ)
    (compat : ∀ j, q.o j = m.testBit (q.u j).val) :
    rowExp q (maskChoice q m) = maskExp m := by
  classical
  unfold rowExp maskExp
  rw [← Equiv.sum_comp (colCompEquiv q), Fintype.sum_sum_type]
  simp [colCompEquiv,colComp,compat,chosenVar,maskChoice]

theorem coefficient_mask_choice (R : Type*) [CommRing R] (q : Row) (m : ℕ)
    (compat : ∀ j, q.o j = m.testBit (q.u j).val) :
    (rowPoly R q).coeff (maskExp m) = (chosenConst R q (maskChoice q m)).det := by
  rw [← rowExp_mask q m compat, coefficient_one_choice]

#print axioms coefficient_mask_choice


theorem maskExp_apply (m : ℕ) (a : Idx) (b : Bool) :
    maskExp m (a,b) = if m.testBit a.val = b then 1 else 0 := by
  classical
  rw [maskExp,Finset.sum_apply',Finset.sum_eq_single a]
  · simp [Finsupp.single_apply]
  · intro j _ h
    have hh : (j,m.testBit j.val) ≠ (a,b) := by
      intro he
      exact h (congrArg Prod.fst he)
    simp [hh]
  · simp

theorem rowExp_at_complement (q : Row) (s : Finset (Fin 7)) (j : Fin 3) (b : Bool) :
    rowExp q s (q.u j,b) = if q.o j = b then 1 else 0 := by
  classical
  simp only [rowExp,Finsupp.add_apply,Finset.sum_apply']
  have h0 : (∑ i : Fin 7, Finsupp.single (chosenVar q s i) 1 (q.u j,b)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hh : chosenVar q s i ≠ (q.u j,b) := by
      intro he
      exact q.disj i j (congrArg Prod.fst he)
    simp [hh]
  rw [h0,add_zero,Finset.sum_eq_single j]
  · simp [Finsupp.single_apply]
  · intro i _ hi
    have hh : (q.u i,q.o i) ≠ (q.u j,b) := by
      intro he
      exact hi (q.u.injective (congrArg Prod.fst he))
    simp [hh]
  · simp

theorem coefficient_mask_noncompat (R : Type*) [CommRing R] (q : Row) (m : ℕ)
    (bad : ∃ j, q.o j ≠ m.testBit (q.u j).val) :
    (rowPoly R q).coeff (maskExp m) = 0 := by
  classical
  obtain ⟨j,hj⟩ := bad
  rw [coefficient_sum]
  apply Finset.sum_eq_zero
  intro s _
  have ne : rowExp q s ≠ maskExp m := by
    intro he
    have hk := congrArg (fun d : Vars →₀ ℕ => d (q.u j,m.testBit (q.u j).val)) he
    simp [rowExp_at_complement,maskExp_apply,hj] at hk
  simp [ne]

#print axioms coefficient_mask_noncompat


theorem coefficient_missing_chosen_row (R : Type*) [CommRing R] (q : Row) (m : ℕ)
    (compat : ∀ j, q.o j = m.testBit (q.u j).val)
    (j : Fin 7) (hselected : m.testBit (q.c j).val = true)
    (hmissing : ∀ i, q.r i ≠ q.c j) :
    (rowPoly R q).coeff (maskExp m) = 0 := by
  classical
  rw [coefficient_mask_choice R q m compat]
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  have hmem : j ∈ maskChoice q m := by simp [maskChoice,hselected]
  simp [chosenConst,hmem,hmissing i]

#print axioms coefficient_missing_chosen_row

end AtlasK4PolynomialOrbit
