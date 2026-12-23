module

public import AtlasK4PolynomialMasks

@[expose] public section

namespace AtlasK4PolynomialOrbit

theorem fullMaskBit : ∀ i : Idx, (1023 : ℕ).testBit i.val = true := by decide

theorem mask_compat_iff (r c o m : ℕ)
    (hr : (maskList r true).length = 7)
    (hc : (maskList c true).length = 7)
    (hu : (maskList c false).length = 3)
    (hc10 : c < 1024) (ho10 : o < 1024) (hdis : c &&& o = 0) :
    (∀ j : Fin 3, (rowOfMasks r c o hr hc hu).o j =
      m.testBit ((rowOfMasks r c o hr hc hu).u j).val) ↔
    m &&& (c ^^^ 1023) = o := by
  let q := rowOfMasks r c o hr hc hu
  have hu' (j : Fin 3) : c.testBit (q.u j).val = false :=
    maskEmbedding_bit c false 3 hu j
  have hc' (j : Fin 7) : c.testBit (q.c j).val = true :=
    maskEmbedding_bit c true 7 hc j
  have cb (i : Idx) : (c ^^^ 1023).testBit i.val = !(c.testBit i.val) := by
    rw [Nat.testBit_xor, fullMaskBit i]
    cases c.testBit i.val <;> rfl
  constructor
  · intro compat
    change ∀ j, o.testBit (q.u j).val = m.testBit (q.u j).val at compat
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases ha : a < 10
    · let i : Idx := ⟨a,ha⟩
      obtain ⟨j,hj⟩ := (colCompEquiv q).surjective i
      cases j with
      | inl j =>
        change q.u j = i at hj
        rw [← show (q.u j).val = a from congrArg Fin.val hj]
        rw [Nat.testBit_and, cb, hu' j]
        simp [compat j]
      | inr j =>
        change q.c j = i at hj
        rw [← show (q.c j).val = a from congrArg Fin.val hj]
        have hb := congrArg (fun x : ℕ => x.testBit (q.c j).val) hdis
        simp only [Nat.testBit_and, hc' j, Bool.true_and, Nat.zero_testBit] at hb
        rw [Nat.testBit_and, cb, hc' j, hb]
        cases m.testBit (q.c j).val <;> rfl
    · have hp : 1024 ≤ 2^a := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show 10 ≤ a by omega)
      have hc0 := Nat.testBit_lt_two_pow (hc10.trans_le hp)
      have ho0 := Nat.testBit_lt_two_pow (ho10.trans_le hp)
      have h1023 := Nat.testBit_lt_two_pow (show 1023 < 2^a by omega)
      rw [Nat.testBit_and, Nat.testBit_xor, hc0, h1023, ho0]
      cases m.testBit a <;> rfl
  · intro h j
    change o.testBit (q.u j).val = m.testBit (q.u j).val
    have h' := congrArg (fun x : ℕ => x.testBit (q.u j).val) h
    rw [Nat.testBit_and, cb, hu' j] at h'
    simpa using h'.symm

#print axioms mask_compat_iff
end AtlasK4PolynomialOrbit
