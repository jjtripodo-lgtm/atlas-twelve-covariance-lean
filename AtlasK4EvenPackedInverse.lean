module

public import AtlasK4EvenDigitsRows
public import AtlasK4EvenDigitsCols
public import AtlasK4EvenPackedCode

@[expose] public section

namespace AtlasK4EvenMinor
open Matrix Finset AtlasPackedDot
open scoped Matrix

theorem digit_bounds :
    (∀ i k : Fin n, digit radix (rn i) k.val ≤ 100) ∧
    (∀ j k : Fin n, digit radix (cn j) (n-1-k.val) ≤ 100) := ⟨digitrows, digitcols⟩

theorem pack_bounds :
    (∀ i : Fin n, rn i < radix^n) ∧ (∀ j : Fin n, cn j < radix^n) := by decide +kernel

theorem packed_inverse : T*Q=1 := by
  ext i j
  have Z := dotDigit (n:=n) (B:=radix) (M:=100) (by decide) (by decide)
    (fun k => digit radix (rn i) k.val) (fun k => digit radix (cn j) (n-1-k.val))
    (digit_bounds.1 i) (digit_bounds.2 j)
  rw [pack_decode (by decide),packRev_decode (by decide),
    Nat.mod_eq_of_lt (pack_bounds.1 i),Nat.mod_eq_of_lt (pack_bounds.2 j)] at Z
  rw [Matrix.mul_apply]
  have h : ((code i j : ℕ) : F) =
      ∑ k : Fin n, (digit radix (rn i) k.val : F) * (digit radix (cn j) (n-1-k.val) : F) := by
    unfold code
    rw [ZMod.natCast_mod,Z,Nat.cast_sum]
    simp only [Nat.cast_mul]
  change (∑ k : Fin n, (digit radix (rn i) k.val : F) * (digit radix (cn j) (n-1-k.val) : F)) = _
  rw [← h,code_exact]
  rw [Matrix.one_apply]
  by_cases e : i=j <;> simp [e]


end AtlasK4EvenMinor
