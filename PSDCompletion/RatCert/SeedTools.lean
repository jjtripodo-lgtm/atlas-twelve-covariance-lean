module

public import PSDCompletion.Admissible

@[expose] public section
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
/-- An exact linear rational certificate of a full kernel basis. -/
theorem kernelFrame_of_certificates {G : Matrix I I ℝ} {U : Matrix I K ℝ}
    (C : Matrix K I ℝ) (R : Matrix I I ℝ)
    (hCU : C*U = 1) (hGU : G*U = 0) (hUC : U*C+R*G = 1) :
    KernelFrame G U := by
  constructor
  · intro a b h
    change U *ᵥ a = U *ᵥ b at h
    have z := congrArg (fun x => C *ᵥ x) h
    simpa [mulVec_mulVec, hCU] using z
  · intro x
    constructor
    · intro hx
      refine ⟨C *ᵥ x,?_⟩
      have z := congrArg (fun M : Matrix I I ℝ => M *ᵥ x) hUC
      simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero,
        add_zero,one_mulVec] at z
      exact z
    · rintro ⟨a,rfl⟩
      rw [mulVec_mulVec,hGU,zero_mulVec]
end
end PSDCompletion.Sewing
