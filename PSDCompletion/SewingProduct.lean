module

public import PSDCompletion.SewingChart
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
/-! Multiplicative sewing of actual PSD diagonal completion families. -/
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- A finite family of physically different PSD completions of a common
off-diagonal observation with a genuine full kernel frame and independent row squares. -/
structure RegularFamily (S I K : Type*) [Fintype I] [Fintype K] where
  G : S → Matrix I I ℝ
  U : S → Matrix I K ℝ
  psd : ∀ s, (G s).PosSemidef
  frame : ∀ s, KernelFrame (G s) (U s)
  regular : ∀ s, RegularRows (U s)
  distinct : Function.Injective G
  sameOff : ∀ s t i j, i ≠ j → G s i j = G t i j

variable {S T I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The frame certifies actual corank, not a lower bound from vectors exhibited. -/
theorem kernelFrame_finrank {G : Matrix I I ℝ} {U : Matrix I K ℝ} (h : KernelFrame G U) :
    Module.finrank ℝ (LinearMap.ker G.mulVecLin) = Fintype.card K := by
  let f : (K → ℝ) →ₗ[ℝ] LinearMap.ker G.mulVecLin := U.mulVecLin.codRestrict _ (fun a =>
    (h.2 _).mpr ⟨a, rfl⟩)
  have hi : Function.Injective f := fun _ _ hxy => h.1 (congrArg Subtype.val hxy)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := (h.2 _).mp x.property
    exact ⟨a,Subtype.ext ha⟩
  simpa using (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq.symm

/-- Taking disjoint coordinate sets and one coordinate per new mixed square
multiplies every finite family of regular PSD completions. The same two integer
mixers are used on all pairs, and the old sheets are recovered by cancellation. -/
theorem product_family [Fintype S] [Fintype T]
    (A : RegularFamily S I K) (B : RegularFamily T J L) :
    Nonempty (RegularFamily (S × T) ((I ⊕ J) ⊕ (K × L)) (K ⊕ L)) := by
  classical
  obtain ⟨W,hW⟩ := exists_common_nat_mixer A.U (fun s => (A.frame s).1)
  obtain ⟨Z,hZ⟩ := exists_common_nat_mixer B.U (fun t => (B.frame t).1)
  let W' := W.map (Nat.cast : ℕ → ℝ)
  let Z' := Z.map (Nat.cast : ℕ → ℝ)
  let P := mixer W' Z'
  refine ⟨{
    G := fun p => physical (diagPair (A.G p.1) (B.G p.2)) P
    U := fun p => liftedFrame P (diagFrame (A.U p.1) (B.U p.2))
    psd := fun p => (physical_psd_iff _ _).mpr (diagPair_psd (A.psd _) (B.psd _))
    frame := fun p => liftedKernelFrame P (pairKernelFrame (A.frame _) (B.frame _))
    regular := ?_
    distinct := ?_
    sameOff := ?_ }⟩
  · intro p
    change RegularRows (liftedFrame (mixer W' Z') (diagFrame (A.U p.1) (B.U p.2)))
    rw [concrete_row_formula]
    apply regularRows_reindex
    exact regular_sewn (A.regular _) (B.regular _) (hW p.1).neg (hZ p.2).neg
  · intro pq rt h
    have hd := physical_injective P h
    apply Prod.ext
    · apply A.distinct
      ext i j
      exact congrArg (fun m : Matrix (I⊕J) (I⊕J) ℝ => m (.inl i) (.inl j)) hd
    · apply B.distinct
      ext i j
      exact congrArg (fun m : Matrix (I⊕J) (I⊕J) ℝ => m (.inr i) (.inr j)) hd
  · intro pq rt
    apply physical_same_off
    intro i j hij
    rcases i with i|i <;> rcases j with j|j
    · exact A.sameOff _ _ _ _ (fun e => hij (congrArg Sum.inl e))
    · rfl
    · rfl
    · exact B.sameOff _ _ _ _ (fun e => hij (congrArg Sum.inr e))
end
end PSDCompletion.Sewing
