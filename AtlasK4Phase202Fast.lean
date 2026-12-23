module

public import AtlasK4DenseSources
public import AtlasK4Phase202Definition
public import AtlasK4MaskCompat

@[expose] public section

namespace AtlasK4Phase202
open AtlasK4PolynomialOrbit AtlasK4DenseSources Matrix
open scoped BigOperators

def sourceIds : Array ℕ := #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,11,11,11,11,11,11,11,11,12,12,12,12,12,12,12,12,13,13,13,13,13,13,13,13,14,14,14,14,14,14,14,14,15,15,15,15,15,15,15,15,16,16,16,16,16,16,16,16,17,17,17,17,17,17,17,17,18,18,18,18,18,18,18,18,19,19,19,19,19,19,20,20,20,20,20,20,20,20,21,21,21,21,21,21,21,21,22,22,22,22,22,22,22,22,23,23,23,23,23,23,23,23,24,24,24,24,24,24,24,24,25,25,25,25]

def sourceId (i : Fin n) : Fin k := Fin.ofNat k sourceIds[i.val]!

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem source_embeddings : ∀ i : Fin n, ∀ t : Fin 7,
    (physicalRow i).r t = (sourceRow (sourceId i)).r t ∧
    (physicalRow i).c t = (sourceRow (sourceId i)).c t := by decide +kernel

theorem maskBounds : ∀ i : Fin n, (sel i).2.1 < 1024 ∧ (sel i).2.2 < 1024 := by decide +kernel

def fastCoeff (i : Fin n) (m : ℕ) : ℕ :=
  if m &&& ((sel i).2.1 ^^^ 1023) = (sel i).2.2 then
    residue (sourceId i) (code (fun j => m.testBit ((sourceRow (sourceId i)).c j).val))
  else 0

theorem actual_fast_coeff (i : Fin n) (m : ℕ) :
    (rowPoly F (physicalRow i)).coeff (maskExp m) = (fastCoeff i m : F) := by
  classical
  have hc := mask_compat_iff (sel i).1 (sel i).2.1 (sel i).2.2 m
    (shape i).1 (shape i).2.1 (shape i).2.2.1
    (maskBounds i).1 (maskBounds i).2 (shape i).2.2.2
  change (∀ j : Fin 3, (physicalRow i).o j = m.testBit ((physicalRow i).u j).val) ↔ _ at hc
  unfold fastCoeff
  split
  · rename_i h
    rw [coefficient_mask_choice F _ _ (hc.mpr h)]
    have he : chosenConst F (physicalRow i) (maskChoice (physicalRow i) m) =
        chosenConst F (sourceRow (sourceId i)) (maskChoice (sourceRow (sourceId i)) m) := by
      apply Matrix.ext
      intro a b
      simp [chosenConst,maskChoice,(source_embeddings i a).1,(source_embeddings i b).2]
    rw [he,chosen_mask_lookup]
  · rename_i h
    rw [coefficient_mask_noncompat F _ _ (not_forall.mp (fun bad => h (hc.mp bad)))]
    simp

def fastPhase (i j : Fin n) : ℕ :=
  ((List.finRange 5).foldl (fun s t => s + fastCoeff i (phaseMask j t) * 36^t.val) 0) % 101

def fastPhaseSum (i j : Fin n) : ℕ :=
  (∑ t : Fin 5, fastCoeff i (phaseMask j t) * 36^t.val) % 101

theorem actual_fast_phase (i j : Fin n) :
    actualPhaseSpecialization F 36 i j = (fastPhaseSum i j : F) := by
  unfold actualPhaseSpecialization phaseTest exponent fastPhaseSum
  rw [ZMod.natCast_mod, Nat.cast_sum]
  simp only [actual_fast_coeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

#print axioms actual_fast_phase
end AtlasK4Phase202
