module

public import PSDCompletion.RatCert.SeedTools
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
/-! Exact reflection of common-denominator integer matrix identities into real
matrix statements. No numerical linear-algebra primitive or oracle is trusted. -/
namespace PSDCompletion.RatCert
open Matrix
open scoped BigOperators Matrix
noncomputable section
structure Rep (I J : Type*) where
  num : Matrix I J ℤ
  den : ℕ
  pos : 0 < den

namespace Rep
variable {I J K : Type*}

def real (A : Rep I J) : Matrix I J ℝ := (A.den:ℝ)⁻¹ • A.num.map (Int.cast : ℤ → ℝ)

def close (A B : Rep I J) : Prop := ∀ i j, (B.den:ℤ)*A.num i j = (A.den:ℤ)*B.num i j
instance [Fintype I] [Fintype J] (A B : Rep I J) : Decidable (close A B) := by unfold close; infer_instance

theorem entry_eq_iff (A B : Rep I J) (i : I) (j : J) :
    A.real i j = B.real i j ↔ (B.den:ℤ)*A.num i j = (A.den:ℤ)*B.num i j := by
  have ha : (A.den:ℝ) ≠ 0 := by exact_mod_cast A.pos.ne'
  have hb : (B.den:ℝ) ≠ 0 := by exact_mod_cast B.pos.ne'
  change (A.den:ℝ)⁻¹*(A.num i j:ℝ) = (B.den:ℝ)⁻¹*(B.num i j:ℝ) ↔ _
  rw [inv_mul_eq_div,inv_mul_eq_div,div_eq_div_iff ha hb]
  norm_cast
  constructor <;> intro h <;> simpa only [mul_comm] using h

theorem eq_real_of_close {A B : Rep I J} (h : close A B) : A.real = B.real := by
  ext i j; exact (entry_eq_iff _ _ i j).mpr (h i j)

def mm [Fintype J] (A : Rep I J) (B : Rep J K) : Rep I K :=
  ⟨A.num*B.num,A.den*B.den,Nat.mul_pos A.pos B.pos⟩
@[simp] theorem real_mm [Fintype J] (A : Rep I J) (B : Rep J K) :
    (mm A B).real = A.real * B.real := by
  ext i k
  simp only [real,mm,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.mul_apply,
    Int.cast_sum,Int.cast_mul, Nat.cast_mul,mul_inv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def plus (A B : Rep I J) : Rep I J :=
  ⟨fun i j => (B.den:ℤ)*A.num i j + (A.den:ℤ)*B.num i j,
    A.den*B.den,Nat.mul_pos A.pos B.pos⟩
@[simp] theorem real_plus (A B : Rep I J) : (plus A B).real = A.real + B.real := by
  ext i j
  have ha : (A.den:ℝ) ≠ 0 := by exact_mod_cast A.pos.ne'
  have hb : (B.den:ℝ) ≠ 0 := by exact_mod_cast B.pos.ne'
  change ((A.den * B.den : ℕ) : ℝ)⁻¹ *
      (((B.den : ℤ) * A.num i j + (A.den : ℤ) * B.num i j : ℤ) : ℝ) =
      (A.den : ℝ)⁻¹ * (A.num i j : ℝ) + (B.den : ℝ)⁻¹ * (B.num i j : ℝ)
  push_cast
  field_simp

def ident [DecidableEq I] : Rep I I := ⟨1, 1, by decide⟩
@[simp] theorem real_ident [DecidableEq I] : (ident : Rep I I).real = 1 := by
  ext i j; by_cases h : i = j <;> simp [real,ident,Matrix.one_apply,h]

def zero : Rep I J := ⟨0,1,by decide⟩
@[simp] theorem real_zero : (zero : Rep I J).real = 0 := by ext i j; simp [real,zero]

def trans (A : Rep I J) : Rep J I := ⟨A.num.transpose,A.den,A.pos⟩
@[simp] theorem real_trans (A : Rep I J) : (trans A).real = A.realᴴ := by ext i j; simp [real,trans]

def row (U : Rep I K) (p q : I → K) : Rep I I :=
  ⟨fun i j => U.num j (p i)*U.num j (q i), U.den*U.den,Nat.mul_pos U.pos U.pos⟩
@[simp] theorem real_row (U : Rep I K) (p q : I → K) (i j : I) :
    (row U p q).real i j = U.real j (p i)*U.real j (q i) := by
  change ((U.den * U.den : ℕ) : ℝ)⁻¹ * ((U.num j (p i) * U.num j (q i) : ℤ) : ℝ) =
    ((U.den : ℝ)⁻¹ * (U.num j (p i) : ℝ)) * ((U.den : ℝ)⁻¹ * (U.num j (q i) : ℝ))
  push_cast
  ring

def diag [DecidableEq I] (z : I → ℤ) (d : ℕ) (h : 0<d) : Rep I I :=
  ⟨Matrix.diagonal z,d,h⟩
theorem real_diag_psd [DecidableEq I] (z : I → ℤ) (d : ℕ) (h : 0<d)
    (hz : ∀ i, 0 ≤ z i) : (diag z d h).real.PosSemidef := by
  have he : (diag z d h).real = Matrix.diagonal (fun i => (d:ℝ)⁻¹*(z i:ℝ)) := by
    ext i j
    by_cases hij : i=j <;> simp [real,diag,hij]
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℝ) ≤ (d:ℝ)⁻¹*(z i:ℝ)
  have hzR : (0:ℝ) ≤ (z i:ℝ) := by exact_mod_cast (hz i)
  exact mul_nonneg (by positivity) hzR

end Rep
end
end PSDCompletion.RatCert
