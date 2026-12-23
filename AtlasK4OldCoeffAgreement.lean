module

public import AtlasK4DenseKey

@[expose] public section

namespace AtlasK4DenseSources
open AtlasK4PolynomialOrbit AtlasK4OddMinorSparse

theorem subset_left_of_inter {a b c : ℕ} (h : a &&& (b &&& c) = a) :
    a &&& b = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hh := congrArg (fun x : ℕ => x.testBit j) h
  simp only [Nat.testBit_and] at hh ⊢
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> cases hc : c.testBit j <;> simp_all

theorem subset_right_of_inter {a b c : ℕ} (h : a &&& (b &&& c) = a) :
    a &&& c = a := by
  rw [Nat.and_comm b c] at h
  exact subset_left_of_inter h

def oldRaw (i : Fin k) (o m : ℕ) : ℕ := maskCoeff (core i) o m

theorem oldRaw_eq_dense (i : Fin k) (o m : ℕ)
    (ho : o < 1024) (hm : m < 1024) (hdis : (src i).2 &&& o = 0) :
    oldRaw i o m =
      if m &&& ((src i).2 ^^^ 1023) = o then residue i (key i m) else 0 := by
  let j := key i m
  unfold oldRaw maskCoeff
  by_cases hOK : m &&& ((src i).2 ^^^ 1023) = o
  · have hSub : m &&& o = o := by
      calc
        m &&& o = m &&& (m &&& ((src i).2 ^^^ 1023)) := congrArg (fun x => m &&& x) hOK.symm
        _ = m &&& ((src i).2 ^^^ 1023) := by rw [← Nat.and_assoc,Nat.and_self]
        _ = o := hOK
    have hbits : m ^^^ o = dm i j := (xor_split hm hOK).trans (dm_eq_inter i m).symm
    rw [ite_eq_left hOK, ite_eq_left hSub,hbits]
    by_cases hi : dm i j &&& (src i).1 = dm i j
    · rw [find_core_exact i j hi]
      rfl
    · have hc := (checked i j).2
      rw [ite_eq_right hi] at hc
      have hn : (core i).find? (fun q => q.1 == dm i j) = none := by
        apply List.find?_eq_none.mpr
        intro p hp he
        have eq := beq_iff_eq.mp he
        have hs := subset_left_of_inter (key_common i p hp)
        exact hi (by simpa [eq] using hs)
      rw [hn,hc.2]
      rfl
  · rw [ite_eq_right hOK]
    split
    · have hn : (core i).find? (fun q => q.1 == (m ^^^ o)) = none := by
        apply List.find?_eq_none.mpr
        intro p hp he
        have eq := beq_iff_eq.mp he
        have hs := subset_right_of_inter (key_common i p hp)
        have he' : ∀ j : Fin 3, o.testBit ((sourceRow i).u j).val =
            m.testBit ((sourceRow i).u j).val := by
          intro j
          have hc : (src i).2.testBit ((sourceRow i).u j).val = false :=
            maskEmbedding_bit (src i).2 false 3 (shape i).2.2 j
          have hb := bit_subset_false hs hc
          rw [eq,Nat.testBit_xor] at hb
          cases h1 : m.testBit ((sourceRow i).u j).val <;>
            cases h2 : o.testBit ((sourceRow i).u j).val <;> simp_all
        have eq' := (mask_compat_iff (src i).1 (src i).2 o m
          (shape i).1 (shape i).2.1 (shape i).2.2 (source_bound i) ho hdis).mp he'
        exact hOK eq'
      rw [hn]
      rfl
    · rfl

#print axioms oldRaw_eq_dense

def physical (i : Fin k) (o : ℕ) : Row :=
  rowOfMasks (src i).1 (src i).2 o (shape i).1 (shape i).2.1 (shape i).2.2

theorem physical_coeff_eq_old (i : Fin k) (o m : ℕ)
    (ho : o < 1024) (hm : m < 1024) (hdis : (src i).2 &&& o = 0) :
    (rowPoly F (physical i o)).coeff (maskExp m) = (oldRaw i o m : F) := by
  classical
  rw [oldRaw_eq_dense i o m ho hm hdis]
  have compat := mask_compat_iff (src i).1 (src i).2 o m
    (shape i).1 (shape i).2.1 (shape i).2.2 (source_bound i) ho hdis
  change (∀ j, (physical i o).o j = m.testBit ((physical i o).u j).val) ↔ _ at compat
  split
  · rename_i h
    rw [coefficient_mask_choice F _ _ (compat.mpr h)]
    exact chosen_mask_lookup i m
  · rename_i h
    rw [coefficient_mask_noncompat F _ _ (not_forall.mp (fun b => h (compat.mp b)))]
    simp

#print axioms physical_coeff_eq_old

end AtlasK4DenseSources
