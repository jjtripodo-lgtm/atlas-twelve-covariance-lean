module

public import AtlasDataRegularity
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace AtlasFlagship
open Matrix Module

/-- Once the Gram rank has been proved to be three, the verified independent columns
span its full kernel, so compression truly is the rank-stratum normal compression. -/
theorem certificate_frame_exact_of_rank (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat) (h : cert D Obs X U V I J = true)
    (hr : (evalMatrix D X 6 6).rank = 3) :
    LinearMap.range (evalMatrix D U 6 3).mulVecLin =
      LinearMap.ker (evalMatrix D X 6 6).mulVecLin := by
  have hsub : LinearMap.range (evalMatrix D U 6 3).mulVecLin ≤
      LinearMap.ker (evalMatrix D X 6 6).mulVecLin := by
    rw [LinearMap.range_le_ker_iff]
    ext z i
    change ((evalMatrix D X 6 6) *ᵥ ((evalMatrix D U 6 3) *ᵥ _)) i = _
    rw [Matrix.mulVec_mulVec, certificate_kernel _ _ _ _ _ _ _ h, Matrix.zero_mulVec]
    rfl
  apply Submodule.eq_of_le_of_finrank_le hsub
  have hin : Function.Injective (evalMatrix D U 6 3).mulVecLin := certificate_frame_injective _ _ _ _ _ _ _ h
  have hU := LinearMap.finrank_range_of_inj hin
  change finrank ℝ (LinearMap.range (evalMatrix D U 6 3).mulVecLin) = _ at hU
  rw [hU, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hf := (evalMatrix D X 6 6).mulVecLin.finrank_range_add_finrank_ker
  change (evalMatrix D X 6 6).rank + _ = _ at hf
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hf
  omega

end AtlasFlagship

#print axioms AtlasFlagship.certificate_frame_exact_of_rank
