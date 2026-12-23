module

public import AtlasK4DenseSupport
public import AtlasK4MaskCompat

@[expose] public section

namespace AtlasK4DenseSources
open AtlasK4PolynomialOrbit

theorem source_bound : ∀ i : Fin k, (src i).2 < 1024 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem dm_subset : ∀ i : Fin k, ∀ j : Fin 128, dm i j &&& (src i).2 = dm i j := by
  decide +kernel

theorem bit_subset_false {a b u : ℕ} (h : a &&& b = a) (hb : b.testBit u = false) :
    a.testBit u = false := by
  have e := congrArg (fun m : ℕ => m.testBit u) h
  rw [Nat.testBit_and,hb,Bool.and_false] at e
  exact e.symm

def key (i : Fin k) (m : ℕ) : Fin 128 :=
  code (fun j => m.testBit ((sourceRow i).c j).val)

theorem dm_eq_inter (i : Fin k) (m : ℕ) : dm i (key i m) = m &&& (src i).2 := by
  let q := sourceRow i
  have hbound : dm i (key i m) < 1024 := by
    rw [← dm_subset i (key i m)]
    exact Nat.and_lt_two_pow (n := 10) _ (source_bound i)
  apply Nat.eq_of_testBit_eq
  intro a
  rw [Nat.testBit_and]
  by_cases ha : a < 10
  · let b : Idx := ⟨a,ha⟩
    obtain ⟨j,hj⟩ := (colCompEquiv q).surjective b
    cases j with
    | inl j =>
      change q.u j = b at hj
      have hbit : (src i).2.testBit (q.u j).val = false :=
        maskEmbedding_bit (src i).2 false 3 (shape i).2.2 j
      have hh : (src i).2.testBit a = false := by simpa [hj] using hbit
      rw [hh,Bool.and_false]
      exact bit_subset_false (dm_subset i (key i m)) hh
    | inr j =>
      change q.c j = b at hj
      have hbit : (src i).2.testBit (q.c j).val = true :=
        maskEmbedding_bit (src i).2 true 7 (shape i).2.1 j
      have hh := (checked i (key i m)).1 j
      change _ = (code (fun t => m.testBit (q.c t).val)).val.testBit j.val at hh
      rw [code_exact, hj] at hh
      rw [show (src i).2.testBit a = true from by simpa [hj] using hbit, Bool.and_true]
      exact hh
  · have hp : 1024 ≤ 2^a := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 10 ≤ a by omega)
    rw [Nat.testBit_lt_two_pow (hbound.trans_le hp),
      Nat.testBit_lt_two_pow ((source_bound i).trans_le hp), Bool.and_false]

theorem xor_split {m c o : ℕ} (hm : m < 1024)
    (hc : m &&& (c ^^^ 1023) = o) : m ^^^ o = m &&& c := by
  apply Nat.eq_of_testBit_eq
  intro a
  rw [← hc, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
  by_cases ha : a < 10
  · change (m.testBit a ^^ (m.testBit a && (c.testBit a ^^ (1023 : ℕ).testBit (⟨a,ha⟩ : Idx).val))) = _
    rw [fullMaskBit]
    cases m.testBit a <;> cases c.testBit a <;> rfl
  · have hp : 1024 ≤ 2^a := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 10 ≤ a by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le hp)]
    rfl

#print axioms dm_eq_inter
#print axioms xor_split
end AtlasK4DenseSources
