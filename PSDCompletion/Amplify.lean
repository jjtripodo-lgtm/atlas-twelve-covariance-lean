module

public import PSDCompletion.SewingProduct

@[expose] public section
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Number of rows at the critical triangular threshold. -/
def triangleRows : ℕ → ℕ | 0 => 0 | n+1 => triangleRows n + n + 1

theorem triangleRows_double (k : ℕ) : 2 * triangleRows k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [triangleRows, Nat.mul_add, ih]; ring

theorem triangleRows_add (k l : ℕ) :
    triangleRows (k+l) = triangleRows k + triangleRows l + k*l := by
  induction l with
  | zero => simp [triangleRows]
  | succ l ih =>
    change triangleRows (k+l) + (k+l) + 1 = triangleRows k + (triangleRows l + l + 1) + (k*l+k)
    rw [ih]; omega

/-- A common off-diagonal observation at the triangular boundary has **at least**
c distinguished, physically distinct regular PSD completions of exact corank k.
There is no assertion that the displayed completions exhaust the fiber. -/
def HasRegularAt (k c : ℕ) : Prop :=
  ∃ (S I K : Type) (sF : Fintype S) (iF : Fintype I) (kF : Fintype K),
    @Fintype.card S sF = c ∧ @Fintype.card I iF = triangleRows k ∧
    @Fintype.card K kF = k ∧ Nonempty (@RegularFamily S I K iF kF)

theorem hasRegularAt_mul {k l c d : ℕ} (h₁ : HasRegularAt k c) (h₂ : HasRegularAt l d) :
    HasRegularAt (k+l) (c*d) := by
  obtain ⟨S,I,K,sF,iF,kF,hS,hI,hK,⟨A⟩⟩ := h₁
  obtain ⟨T,J,L,tF,jF,lF,hT,hJ,hL,⟨B⟩⟩ := h₂
  let := sF; let := iF; let := kF; let := tF; let := jF; let := lF
  refine ⟨S×T,(I⊕J)⊕(K×L),K⊕L,inferInstance,inferInstance,inferInstance,?_,?_,?_,product_family A B⟩
  · simp only [Fintype.card_prod,hS,hT]
  · simp only [Fintype.card_sum,Fintype.card_prod,hI,hJ,hK,hL,triangleRows_add]
  · simp only [Fintype.card_sum,hK,hL]

theorem hasRegularAt_zero : HasRegularAt 0 1 := by
  refine ⟨Unit,Fin 0,Fin 0,inferInstance,inferInstance,inferInstance,by simp,by simp [triangleRows],by simp,⟨?_⟩⟩
  exact {
    G := fun _ => 0, U := fun _ => 0, psd := fun _ => Matrix.PosSemidef.zero
    frame := fun _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => by
      exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,fun _ => Subsingleton.elim _ _⟩⟩
    regular := fun _ _ _ => Subsingleton.elim _ _
    distinct := fun _ _ _ => Subsingleton.elim _ _
    sameOff := fun _ _ _ _ _ => rfl }

theorem hasRegularAt_one : HasRegularAt 1 1 := by
  refine ⟨Unit,Fin 1,Fin 1,inferInstance,inferInstance,inferInstance,by simp,by decide,by simp,⟨?_⟩⟩
  exact {
    G := fun _ => 0, U := fun _ => 1, psd := fun _ => Matrix.PosSemidef.zero
    frame := fun _ => ⟨by intro a b h; simpa using h, fun x => by
      exact ⟨fun _ => ⟨x,Matrix.one_mulVec _⟩,fun _ => Matrix.zero_mulVec _⟩⟩
    regular := fun _ d h => by
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have t := congrArg (fun m : Matrix (Fin 1) (Fin 1) ℝ => m 0 0) h
      simpa [rowSquareMap, Fintype.sum_unique] using t
    distinct := fun _ _ _ => Subsingleton.elim _ _
    sameOff := fun _ _ _ _ _ => rfl }

theorem hasRegularAt_any_single (k : ℕ) : HasRegularAt k 1 := by
  induction k with
  | zero => exact hasRegularAt_zero
  | succ k ih => simpa using hasRegularAt_mul ih hasRegularAt_one

/-- A single critical seed amplifies to all multiples without changing or
re-verifying its base certificate. -/
theorem hasRegularAt_pow {b c : ℕ} (h : HasRegularAt b c) (n : ℕ) :
    HasRegularAt (b*n) (c^n) := by
  induction n with
  | zero => simpa using hasRegularAt_zero
  | succ n ih => simpa only [Nat.mul_succ, pow_succ] using hasRegularAt_mul ih h

/-- Exact general-dimensional lower bound from a base seed; filler codimensions
use the proved one-sheet case, so there is no residue-class restriction. -/
theorem hasRegularAt_floorpow {b c : ℕ} (h : HasRegularAt b c) (k : ℕ) :
    HasRegularAt k (c^(k/b)) := by
  have H := hasRegularAt_mul (hasRegularAt_pow h (k/b)) (hasRegularAt_any_single (k%b))
  simpa only [Nat.div_add_mod, Nat.mul_one] using H

/-- Conditional concrete specialization to the twelve-sheet 10×10 seed.
This theorem does not assume its exact count and does not formalize the external certificate. -/
theorem twelve_floor (seed : HasRegularAt 4 12) (k : ℕ) : HasRegularAt k (12^(k/4)) :=
  hasRegularAt_floorpow seed k
end
end PSDCompletion.Sewing
