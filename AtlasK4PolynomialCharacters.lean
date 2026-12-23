module

public import AtlasK4PolynomialOrbit
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace AtlasK4PolynomialOrbit

open MvPolynomial
open Module

abbrev K := ZMod 101
abbrev V := MvPolynomial Vars K
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

noncomputable def op (p : Equiv.Perm Idx) : Module.End K V :=
  (rename (R := K) (vmove p)).toLinearMap

noncomputable def gOp : Module.End K V := op gp
noncomputable def hOp : Module.End K V := op hp
noncomputable def giOp : Module.End K V := op gp.symm

theorem g_reflect_inv : ∀ i, g (h i) = h (gInv i) := by decide +kernel

theorem g_h_comm (p : V) : gOp (hOp p) = hOp (giOp p) := by
  change rename (vmove gp) (rename (vmove hp) p) =
    rename (vmove hp) (rename (vmove gp.symm) p)
  rw [rename_rename, rename_rename]
  have eq : vmove gp ∘ vmove hp = vmove hp ∘ vmove gp.symm := by
    funext x
    exact Prod.ext (g_reflect_inv x.1) rfl
  rw [eq]

theorem gi_g (p : V) : giOp (gOp p) = p := by
  change rename (vmove gp.symm) (rename (vmove gp) p) = p
  rw [rename_rename]
  have eq : vmove gp.symm ∘ vmove gp = id := by
    funext x
    exact Prod.ext (gp.symm_apply_apply x.1) rfl
  rw [eq, rename_id_apply]

theorem reflection_moves_character {ζ : K} (hz : ζ ≠ 0) {p : V}
    (hf : p ∈ gOp.eigenspace ζ) :
    hOp p ∈ gOp.eigenspace (ζ⁻¹) := by
  rw [Module.End.mem_eigenspace_iff] at hf ⊢
  have eq : p = ζ • giOp p := by
    simpa only [gi_g,map_smul] using congrArg giOp hf
  have inv : giOp p = ζ⁻¹ • p := by
    calc
      giOp p = ζ⁻¹ • (ζ • giOp p) := by rw [smul_smul,inv_mul_cancel₀ hz,one_smul]
      _ = ζ⁻¹ • p := congrArg (fun x : V => ζ⁻¹ • x) eq.symm
  rw [g_h_comm, inv, map_smul]

theorem rotation_characters_independent : iSupIndep gOp.eigenspace :=
  gOp.eigenspaces_iSupIndep

theorem reflection_parities_independent : iSupIndep hOp.eigenspace :=
  hOp.eigenspaces_iSupIndep

theorem fiveMode_order : (36 : K)^5 = 1 := by decide +kernel

theorem fiveMode_distinct : ∀ i j : Fin 5, i ≠ j → (36 : K)^i.val ≠ 36^j.val := by
  decide +kernel

theorem opposite_parities_disjoint :
    Disjoint (gOp.eigenspace 1 ⊓ hOp.eigenspace 1)
      (gOp.eigenspace 1 ⊓ hOp.eigenspace (-1)) := by
  have h01 : (1 : K) ≠ -1 := by decide
  exact (reflection_parities_independent.pairwiseDisjoint h01).mono inf_le_right inf_le_right

#print axioms reflection_moves_character
#print axioms rotation_characters_independent
end AtlasK4PolynomialOrbit
