module

public import AtlasK4CofactorPeel
public import AtlasK4OddDeterminant

@[expose] public section

namespace AtlasK4CofactorPeel
open AtlasK4PolynomialOrbit AtlasK4OddMinorSparse Matrix
open scoped BigOperators

abbrev Signature := ℕ × List ℕ × List ℕ

def signature : Option Leaf → Option Signature :=
  Option.map (fun x => (x.parity % 2,List.ofFn (fun i => (x.r i).val),
    List.ofFn (fun j => (x.c j).val)))

def expected (r c d : ℕ) : Option Signature :=
  some (deleteParity r c d, indices (r ^^^ d), indices (c ^^^ d))

noncomputable def signatureValue (R : Type*) [CommRing R] : Option Signature → R
  | none => 0
  | some (p,rs,cs) =>
    if h : cs.length = rs.length then
      (if p = 0 then 1 else -1) *
        (Matrix.of (fun i j : Fin rs.length =>
          (fixture (Fin.ofNat 10 (rs.get i))
            (Fin.ofNat 10 (cs.get (Fin.cast h.symm j))) : R))).det
    else 0

theorem signature_preserves_value (R : Type*) [CommRing R] (x : Option Leaf) :
    signatureValue R (signature x) = value R x := by
  cases x with
  | none => rfl
  | some y =>
    rcases y with ⟨n,r,c,p⟩
    have hpar : (-1 : R)^p = (if p%2 = 0 then 1 else -1) := by
      rw [neg_one_pow_eq_pow_mod_two]
      have hb := Nat.mod_lt p (by decide : 0 < 2)
      by_cases t : p%2 = 0
      · simp [t]
      · have t1 : p%2=1 := by omega
        simp [t1]
    simp [signature, signatureValue, value, hpar]
    let e : Fin ((List.ofFn fun i => (r i).val).length) ≃ Fin n := finCongr (by simp)
    let A : Matrix (Fin n) (Fin n) R := Matrix.of (fun i j => (fixture (r i) (c j) : R))
    have he := Matrix.det_submatrix_equiv_self e A
    change (if p%2 = 0 then (A.submatrix e e).det else -(A.submatrix e e).det) =
      (if p%2 = 0 then A.det else -A.det)
    rw [he]

theorem signed_matches_expected (r c d : ℕ)
    (hlen : (indices (c ^^^ d)).length = (indices (r ^^^ d)).length) :
    signatureValue (ZMod 101) (expected r c d) = (signedCoeff r c d : ZMod 101) := by
  rw [signedCoeff_cast_eq_signed_det _ _ _ hlen]
  simp only [expected, signatureValue, dite_eq_left hlen]
  congr 1
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change (fixture (Fin.ofNat 10 ((indices (r ^^^ d)).get i))
      (Fin.ofNat 10 ((indices (c ^^^ d)).get (Fin.cast hlen.symm j))) : ZMod 101) = _
  have hs (m : ℕ) (i : Fin (indices m).length) :
      Fin.ofNat 10 ((indices m).get i) = maskIndex m i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (maskIndex m i).isLt
  rw [hs,hs]
  rfl

theorem chosen_signed_of_signature (q : Row) (r c d : ℕ)
    (hlen : (indices (c ^^^ d)).length = (indices (r ^^^ d)).length)
    (he : signature (peel d 7 q.r q.c) = expected r c d) :
    (chosenConst (ZMod 101) q (maskChoice q d)).det = (signedCoeff r c d : ZMod 101) := by
  rw [chosenConst_eq_peel, ← signature_preserves_value, he, signed_matches_expected _ _ _ hlen]

#print axioms chosen_signed_of_signature
end AtlasK4CofactorPeel
