module

public import AtlasK4Phase202Fast
public import AtlasK4PhasePackData
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace AtlasK4Phase202
open AtlasPackedDot AtlasK4PhasePacking
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj0 : let i : Fin n := 0; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj1 : let i : Fin n := 1; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj2 : let i : Fin n := 2; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj3 : let i : Fin n := 3; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj4 : let i : Fin n := 4; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj5 : let i : Fin n := 5; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj6 : let i : Fin n := 6; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj7 : let i : Fin n := 7; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj8 : let i : Fin n := 8; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj9 : let i : Fin n := 9; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj10 : let i : Fin n := 10; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj11 : let i : Fin n := 11; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj12 : let i : Fin n := 12; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj13 : let i : Fin n := 13; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj14 : let i : Fin n := 14; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj15 : let i : Fin n := 15; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj16 : let i : Fin n := 16; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj17 : let i : Fin n := 17; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj18 : let i : Fin n := 18; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj19 : let i : Fin n := 19; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj20 : let i : Fin n := 20; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj21 : let i : Fin n := 21; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj22 : let i : Fin n := 22; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj23 : let i : Fin n := 23; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj24 : let i : Fin n := 24; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj25 : let i : Fin n := 25; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj26 : let i : Fin n := 26; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj27 : let i : Fin n := 27; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem proj28 : let i : Fin n := 28; ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by decide +kernel

end AtlasK4Phase202
