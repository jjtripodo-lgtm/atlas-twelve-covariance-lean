module

public import AtlasK4PolynomialMasks

@[expose] public section

namespace AtlasK4CofactorPeel
open AtlasK4PolynomialOrbit Matrix
open scoped BigOperators

structure Leaf where
  n : ℕ
  r : Fin n → Idx
  c : Fin n → Idx
  parity : ℕ

def Leaf.add (d : ℕ) (x : Leaf) : Leaf := {x with parity := d+x.parity}

def peel (m : ℕ) : (n : ℕ) → (Fin n → Idx) → (Fin n → Idx) → Option Leaf
  | 0,r,c => some ⟨0,r,c,0⟩
  | n+1,r,c =>
    match (List.finRange (n+1)).find? (fun j => m.testBit (c j).val) with
    | none => some ⟨n+1,r,c,0⟩
    | some j =>
      match (List.finRange (n+1)).find? (fun i => r i == c j) with
      | none => none
      | some i => (peel m n (r ∘ i.succAbove) (c ∘ j.succAbove)).map (Leaf.add (i.val+j.val))

def colChoice (R : Type*) [CommRing R] {n : ℕ} (r c : Fin n → Idx) (m : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if m.testBit (c j).val then if r i = c j then 1 else 0
    else (fixture (r i) (c j) : R)

noncomputable def value (R : Type*) [CommRing R] : Option Leaf → R
  | none => 0
  | some x => (-1)^x.parity *
      (Matrix.of fun i j : Fin x.n => (fixture (x.r i) (x.c j) : R)).det

theorem value_add (R : Type*) [CommRing R] (p : ℕ) (x : Option Leaf) :
    value R (x.map (Leaf.add p)) = (-1)^p * value R x := by
  cases x <;> simp [value,Leaf.add,pow_add,mul_assoc]

theorem colChoice_eq_peel (R : Type*) [CommRing R] (m n : ℕ)
    (r c : Fin n → Idx) (hr : Function.Injective r) :
    (colChoice R r c m).det = value R (peel m n r c) := by
  induction n with
  | zero => simp [peel,value]
  | succ n ih =>
    unfold peel
    split
    · rename_i hj
      have hn : ∀ j : Fin (n+1), m.testBit (c j).val = false := by
        intro j
        have ht := (List.find?_eq_none.mp hj) j (by simp)
        exact Bool.eq_false_iff.mpr ht
      simp only [value,pow_zero,one_mul]
      apply congrArg Matrix.det
      apply Matrix.ext
      intro i j
      change (if m.testBit (c j).val then _ else _) = _
      rw [hn j]
      rfl
    · rename_i j hj
      have ha : m.testBit (c j).val = true := List.find?_some (p := fun j : Fin (n+1) => m.testBit (c j).val) hj
      split
      · rename_i hi
        apply Matrix.det_eq_zero_of_column_eq_zero j
        intro i
        have hn := (List.find?_eq_none.mp hi) i (by simp)
        have hne : r i ≠ c j := fun e => hn (by simp [e])
        simp [colChoice,ha,hne]
      · rename_i i hi
        have hb : r i = c j := beq_iff_eq.mp (List.find?_some (p := fun t : Fin (n+1) => r t == c j) hi)
        have delta : ∀ t : Fin (n+1), colChoice R r c m t j = if t=i then 1 else 0 := by
          intro t
          have he : r t = c j ↔ t=i := by rw [← hb, hr.eq_iff]
          simp [colChoice,ha,he]
        rw [Matrix.det_succ_column _ j, Finset.sum_eq_single i]
        · rw [delta,ite_eq_left rfl,mul_one,value_add,← ih _ _ (hr.comp Fin.succAbove_right_injective)]
          rfl
        · intro b _ hb'
          rw [delta,ite_eq_right hb',mul_zero,zero_mul]
        · simp

theorem chosenConst_eq_peel (R : Type*) [CommRing R] (q : Row) (m : ℕ) :
    (chosenConst R q (maskChoice q m)).det = value R (peel m 7 q.r q.c) := by
  have e : chosenConst R q (maskChoice q m) = colChoice R q.r q.c m := by
    apply Matrix.ext
    intro i j
    simp [chosenConst,colChoice,maskChoice]
  rw [e,colChoice_eq_peel R m 7 q.r q.c q.r.injective]

#print axioms chosenConst_eq_peel
end AtlasK4CofactorPeel
