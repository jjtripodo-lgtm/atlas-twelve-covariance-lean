module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section
namespace AtlasRankBlocks
open BigOperators

theorem independent_sigma_of_separators {K M ι : Type*}
    [Field K] [AddCommGroup M] [Module K M] [Fintype ι]
    (J : ι → Type*) [∀ i, Fintype (J i)] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (v : (i : ι) → J i → M) (T : (i : ι) → M →ₗ[K] V i)
    (cross : ∀ i j, i ≠ j → ∀ b, T i (v j b) = 0)
    (diag : ∀ i, LinearIndependent K (fun b => T i (v i b))) :
    LinearIndependent K (fun p : Sigma J => v p.1 p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have h := congrArg (T p.1) hg
  rw [map_sum, map_zero] at h
  rw [Fintype.sum_sigma' (fun i b => T p.1 (g ⟨i,b⟩ • v i b))] at h
  simp only [map_smul] at h
  have hm : (∑ i, ∑ b : J i, g ⟨i, b⟩ • T p.1 (v i b)) =
      ∑ b : J p.1, g ⟨p.1, b⟩ • T p.1 (v p.1 b) := by
    apply Finset.sum_eq_single p.1
    · intro i _ hi
      exact Finset.sum_eq_zero (fun b _ => by rw [cross p.1 i (Ne.symm hi) b, smul_zero])
    · simp
  rw [hm] at h
  exact (Fintype.linearIndependent_iff.mp (diag p.1) _ h) p.2

#print axioms independent_sigma_of_separators
end AtlasRankBlocks
