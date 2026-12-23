module

public import AtlasK4PolynomialMasks
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace AtlasK4PolynomialOrbit
open MvPolynomial
open scoped BigOperators

noncomputable def boolExp (b : Idx → Bool) : Vars →₀ ℕ :=
  ∑ i : Idx, Finsupp.single (i,b i) 1

noncomputable def choiceBits (q : Row) (s : Finset (Fin 7)) (i : Idx) : Bool :=
  ((colCompEquiv q).symm i).elim q.o (fun j => decide (j ∈ s))

theorem rowExp_is_boolExp (q : Row) (s : Finset (Fin 7)) :
    rowExp q s = boolExp (choiceBits q s) := by
  classical
  unfold rowExp boolExp
  rw [← Equiv.sum_comp (colCompEquiv q), Fintype.sum_sum_type]
  have hq (i : Fin 3 ⊕ Fin 7) : (colCompEquiv q) i = colComp q i := rfl
  have hb (i : Fin 3 ⊕ Fin 7) :
      choiceBits q s (colCompEquiv q i) = i.elim q.o (fun j => decide (j ∈ s)) := by
    unfold choiceBits
    rw [Equiv.symm_apply_apply]
  have hu (i : Fin 3) : choiceBits q s (q.u i) = q.o i := hb (.inl i)
  have hc (j : Fin 7) : choiceBits q s (q.c j) = decide (j ∈ s) := hb (.inr j)
  simp only [hq, colComp, Sum.elim_inl, Sum.elim_inr, chosenVar, hu, hc]

variable (K : Type*) [Field K]

noncomputable def boolMonomial (b : Idx → Bool) : MvPolynomial Vars K :=
  monomial (boolExp b) 1

noncomputable def multilinearAmbient : Submodule K (MvPolynomial Vars K) :=
  Submodule.span K (Set.range (boolMonomial K))

theorem row_in_multilinear_ambient (q : Row) : rowPoly K q ∈ multilinearAmbient K := by
  rw [rowPoly_expansion]
  apply (multilinearAmbient K).sum_mem
  intro s _
  rw [rowExp_is_boolExp]
  change monomial (boolExp (choiceBits q s)) ((chosenConst K q s).det) ∈ multilinearAmbient K
  have h : boolMonomial K (choiceBits q s) ∈ multilinearAmbient K :=
    Submodule.subset_span ⟨choiceBits q s,rfl⟩
  simpa only [boolMonomial, smul_monomial, smul_eq_mul, mul_one] using
    (multilinearAmbient K).smul_mem (chosenConst K q s).det h

theorem spanRows_le_multilinear : spanRows K ≤ multilinearAmbient K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  exact row_in_multilinear_ambient K q

instance multilinear_finite : Module.Finite K (multilinearAmbient K) :=
  Module.Finite.span_of_finite K (Set.finite_range (boolMonomial K))

instance spanRows_finite : Module.Finite K (spanRows K) :=
  Module.Finite.of_injective (Submodule.inclusion (spanRows_le_multilinear K))
    (Submodule.inclusion_injective _)

theorem multilinear_finrank_le_1024 : Module.finrank K (multilinearAmbient K) ≤ 1024 := by
  classical
  have := Fintype.ofFinite (Set.range (boolMonomial K))
  calc
    _ ≤ (Set.range (boolMonomial K)).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Idx → Bool) := by
      simpa only [Set.toFinset_card] using Fintype.card_range_le (boolMonomial K)
    _ = 1024 := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide

theorem boolExp_apply (b : Idx → Bool) (i : Idx) (v : Bool) :
    boolExp b (i,v) = if b i = v then 1 else 0 := by
  classical
  rw [boolExp, Finset.sum_apply', Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro j _ h
    have hne : (j,b j) ≠ (i,v) := fun e => h (congrArg Prod.fst e)
    simp [hne]
  · simp

theorem boolExp_injective : Function.Injective boolExp := by
  intro a b hab
  funext i
  have hh := congrArg (fun m : Vars →₀ ℕ => m (i,b i)) hab
  rw [boolExp_apply, boolExp_apply, ite_eq_left rfl] at hh
  by_contra h
  simp [h] at hh

theorem boolMonomial_independent : LinearIndependent K (boolMonomial K) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (lcoeff K (boolExp i)) hg
  simpa only [map_sum, map_smul, map_zero, lcoeff_apply, boolMonomial, coeff_monomial,
    boolExp_injective.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

theorem multilinear_finrank_eq_1024 : Module.finrank K (multilinearAmbient K) = 1024 := by
  apply Nat.le_antisymm (multilinear_finrank_le_1024 K)
  let f (b : Idx → Bool) : multilinearAmbient K :=
    ⟨boolMonomial K b,Submodule.subset_span ⟨b,rfl⟩⟩
  have hi : LinearIndependent K f :=
    (show LinearIndependent K ((multilinearAmbient K).subtype ∘ f) from
      boolMonomial_independent K).of_comp _
  have h := hi.fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact h

#print axioms multilinear_finrank_eq_1024
#print axioms rowExp_is_boolExp
#print axioms spanRows_le_multilinear
#print axioms multilinear_finrank_le_1024
end AtlasK4PolynomialOrbit
