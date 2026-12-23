module

public import AtlasK4CofactorSignature
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace AtlasK4SelectedSources
open AtlasK4PolynomialOrbit AtlasK4OddMinorSparse AtlasK4CofactorPeel
abbrev sourceCount := 26
def pairs : Array (ℕ × ℕ) := #[(494, 830),(478, 935),(671, 702),(743, 749),(982, 997),(830, 935),(445, 463),(815, 950),(375, 764),(954, 954),(847, 855),(375, 635),(499, 502),(191, 382),(731, 947),(251, 702),(477, 998),(491, 971),(883, 926),(750, 847),(431, 747),(254, 439),(635, 750),(878, 942),(878, 911),(762, 855)]

def raw (i : Fin sourceCount) : ℕ × ℕ := pairs[i.val]!

theorem shape : ∀ i : Fin sourceCount,
    (maskList (raw i).1 true).length = 7 ∧
    (maskList (raw i).2 true).length = 7 ∧
    (maskList (raw i).2 false).length = 3 := by decide +kernel

def row (i : Fin sourceCount) : Row :=
  rowOfMasks (raw i).1 (raw i).2 0 (shape i).1 (shape i).2.1 (shape i).2.2

def choices (i : Fin sourceCount) : List ℕ :=
  subsets (indices ((raw i).1 &&& (raw i).2))

def d (i : Fin sourceCount) (j : Fin (choices i).length) : ℕ := (choices i).get j

def checked (i : Fin sourceCount) (j : Fin (choices i).length) : Prop :=
  (indices ((raw i).2 ^^^ d i j)).length = (indices ((raw i).1 ^^^ d i j)).length ∧
  signature (peel (d i j) 7 (row i).r (row i).c) = expected (raw i).1 (raw i).2 (d i j)

instance (i : Fin sourceCount) (j : Fin (choices i).length) : Decidable (checked i j) :=
  inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check0 : let i : Fin sourceCount := 0; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check1 : let i : Fin sourceCount := 1; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check2 : let i : Fin sourceCount := 2; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check3 : let i : Fin sourceCount := 3; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check4 : let i : Fin sourceCount := 4; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check5 : let i : Fin sourceCount := 5; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check6 : let i : Fin sourceCount := 6; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check7 : let i : Fin sourceCount := 7; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check8 : let i : Fin sourceCount := 8; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check9 : let i : Fin sourceCount := 9; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check10 : let i : Fin sourceCount := 10; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check11 : let i : Fin sourceCount := 11; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check12 : let i : Fin sourceCount := 12; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check13 : let i : Fin sourceCount := 13; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check14 : let i : Fin sourceCount := 14; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check15 : let i : Fin sourceCount := 15; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check16 : let i : Fin sourceCount := 16; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check17 : let i : Fin sourceCount := 17; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check18 : let i : Fin sourceCount := 18; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check19 : let i : Fin sourceCount := 19; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check20 : let i : Fin sourceCount := 20; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check21 : let i : Fin sourceCount := 21; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check22 : let i : Fin sourceCount := 22; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check23 : let i : Fin sourceCount := 23; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check24 : let i : Fin sourceCount := 24; ∀ j, checked i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem check25 : let i : Fin sourceCount := 25; ∀ j, checked i j := by decide +kernel

theorem peel_checked (i : Fin sourceCount) : ∀ j, checked i j := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25

theorem actual_chosen_coeff (i : Fin sourceCount) (j : Fin (choices i).length) :
    (chosenConst (ZMod 101) (row i) (maskChoice (row i) (d i j))).det =
      (signedCoeff (raw i).1 (raw i).2 (d i j) : ZMod 101) :=
  chosen_signed_of_signature _ _ _ _ (peel_checked i j).1 (peel_checked i j).2

#print axioms actual_chosen_coeff
end AtlasK4SelectedSources
