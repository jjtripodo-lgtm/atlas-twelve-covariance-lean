module

public import PSDCompletion.OpenData.LocalWeights

@[expose] public section
namespace PSDCompletion.Sewing.Gauge
open Matrix Set Filter
open scoped BigOperators Matrix Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {S I R K : Type*} [Fintype S] [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R]

/-- The (finite) family-level conclusion at a nearby off-diagonal observation:
the original variances can be held fixed; every matrix is physically distinct
and retains the prescribed exact rank. -/
def AdmissibleSheets (S I : Type*) [LT I] [Fintype I] (r : ℕ)
    (sigma : I→ℝ) (o : Edge I→ℝ) : Prop :=
  ∃ G : S→Matrix I I ℝ, Function.Injective G ∧
    ∀ s, (G s).PosSemidef ∧ (G s).rank = r ∧ (∀ i, G s i i<sigma i) ∧
      ∀ e : Edge I, G s e.1.1 e.1.2=o e

theorem exists_mixer_of_rank (w : R→ℝ) (L : Factor I R)
    (hk : (gram w L).rank=Fintype.card R) : ∃ C : Matrix R I ℝ, C*toM L=1 := by
  classical
  have hle := (Matrix.rank_mul_le_left (toM L*diagonal w) (toM L)ᵀ).trans (Matrix.rank_mul_le_left (toM L) (diagonal w))
  change (gram w L).rank ≤ (toM L).rank at hle
  have htot := (toM L).mulVecLin.finrank_range_add_finrank_ker
  change (toM L).rank + Module.finrank ℝ (LinearMap.ker (toM L).mulVecLin) = _ at htot
  rw [Module.finrank_pi] at htot
  have hzero : Module.finrank ℝ (LinearMap.ker (toM L).mulVecLin) = 0 := by omega
  have hb : LinearMap.ker (toM L).mulVecLin = ⊥ := by
    exact Submodule.finrank_eq_zero.mp hzero
  obtain ⟨c,hc⟩ := (toM L).mulVecLin.exists_leftInverse_of_injective hb
  refine ⟨LinearMap.toMatrix' c,?_⟩
  have h := congrArg (fun f : (R→ℝ) →ₗ[ℝ] (R→ℝ) => LinearMap.toMatrix' f) hc
  change LinearMap.toMatrix' (c.comp (Matrix.toLin' (toM L))) = _ at h
  simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h

theorem nearby_family (w : S→R→ℝ) (L : S→Factor I R) (U : S→Matrix I K ℝ)
    (sigma : I→ℝ) (o₀ : Edge I→ℝ)
    (hw : ∀s i,0<w s i) (hu : ∀s,(U s)ᵀ*toM (L s)=0) (hr : ∀s,RegularRows (U s))
    (h0 : ∀s,physicalData (w s) (L s)=o₀)
    (hi : Function.Injective (fun s => gram (w s) (L s)))
    (hk : ∀s,(gram (w s) (L s)).rank=Fintype.card R)
    (hs : ∀s i, gram (w s) (L s) i i<sigma i)
    (dim : Fintype.card I*Fintype.card R = Fintype.card (Edge I)+Fintype.card (Edge R)) :
    ∀ᶠ o in 𝓝 o₀, AdmissibleSheets S I (Fintype.card R) sigma o := by
  classical
  let G := fun s => gram (w s) (L s)
  obtain ⟨V,hV,hdis⟩ := (Set.finite_range G).t2_separation
  have each (s : S) : ∀ᶠ o in 𝓝 o₀, ∃ A : Factor I R,
      gram (w s) A ∈ V (G s) ∧ (gram (w s) A).PosSemidef ∧
      (gram (w s) A).rank=Fintype.card R ∧ (∀i, gram (w s) A i i<sigma i) ∧
      physicalData (w s) A=o := by
    obtain ⟨C,hC⟩ := exists_mixer_of_rank _ _ (hk s)
    have cont : Continuous (fun A : Factor I R => gram (w s) A) := by
      apply continuous_pi; intro i; apply continuous_pi; intro j
      simp_rw [gram_apply]; fun_prop
    have hv : ∀ᶠ A in 𝓝 (L s), gram (w s) A ∈ V (G s) :=
      cont.continuousAt.preimage_mem_nhds ((hV (G s)).2.mem_nhds (hV (G s)).1)
    have good := good_near (w s) C (L s) sigma (hw s) hC (hs s)
    let T : Set (Factor I R) := {A | gram (w s) A ∈ V (G s) ∧ (gram (w s) A).PosSemidef ∧
      (gram (w s) A).rank=Fintype.card R ∧ ∀i, gram (w s) A i i<sigma i}
    have ht : T ∈ 𝓝 (L s) := hv.and good
    have hc := locally_covers _ _ _ (hw s) hC (hu s) (hr s) dim ht
    rw [h0 s] at hc
    filter_upwards [hc] with o ho
    obtain ⟨A,hA,hAo⟩ := ho
    exact ⟨A,hA.1,hA.2.1,hA.2.2.1,hA.2.2.2,hAo⟩
  filter_upwards [Filter.eventually_all.mpr each] with o ho
  choose A hA using ho
  refine ⟨fun s => gram (w s) (A s),?_,?_⟩
  · intro s t e
    by_contra hne
    have dis := hdis (Set.mem_range_self s) (Set.mem_range_self t) (fun he => hne (hi he))
    apply Set.disjoint_left.mp dis (hA s).1
    change gram (w s) (A s) = gram (w t) (A t) at e
    rw [e]; exact (hA t).1
  · intro s
    exact ⟨(hA s).2.1,(hA s).2.2.1,(hA s).2.2.2.1, fun e => congrFun (hA s).2.2.2.2 e⟩

end
end PSDCompletion.Sewing.Gauge
