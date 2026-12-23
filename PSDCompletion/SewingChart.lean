module

public import PSDCompletion.PhysicalSewing
public import PSDCompletion.Mixers

@[expose] public section
namespace PSDCompletion.Sewing
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I J K L : Type*}

/-- U gives precisely the null space of G, without dependent or redundant columns. -/
def KernelFrame [Fintype I] [Fintype K] (G : Matrix I I ℝ) (U : Matrix I K ℝ) : Prop :=
  Function.Injective U.mulVecLin ∧ ∀ x : I → ℝ, G *ᵥ x = 0 ↔ ∃ a, U *ᵥ a = x

def diagPair (G : Matrix I I ℝ) (H : Matrix J J ℝ) : Matrix (I⊕J) (I⊕J) ℝ :=
  fromBlocks G 0 0 H

def diagFrame (U : Matrix I K ℝ) (V : Matrix J L ℝ) : Matrix (I⊕J) (K⊕L) ℝ :=
  fromBlocks U 0 0 V

def mixer (W : Matrix K I ℝ) (Z : Matrix L J ℝ) : Matrix (I⊕J) (K×L) ℝ
  | .inl i, (a,_) => W a i
  | .inr j, (_,b) => Z b j

section
variable [Fintype I] [Fintype J]
theorem diagPair_psd {G : Matrix I I ℝ} {H : Matrix J J ℝ} (hG : G.PosSemidef)
    (hH : H.PosSemidef) : (diagPair G H).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hG.1.fromBlocks (by simp) hH.1)
  intro x
  have h₁ := hG.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h₂ := hH.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  conv_rhs => rw [hx]
  simpa [diagPair, fromBlocks_mulVec, Function.comp_def] using add_nonneg h₁ h₂
end

theorem diagFrame_act [Fintype K] [Fintype L] (U : Matrix I K ℝ) (V : Matrix J L ℝ)
    (x : K⊕L → ℝ) : diagFrame U V *ᵥ x =
    Sum.elim (U *ᵥ (x ∘ Sum.inl)) (V *ᵥ (x ∘ Sum.inr)) := by
  simp [diagFrame, fromBlocks_mulVec]

section
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
theorem pairKernelFrame {G : Matrix I I ℝ} {H : Matrix J J ℝ} {U : Matrix I K ℝ} {V : Matrix J L ℝ}
    (hU : KernelFrame G U) (hV : KernelFrame H V) :
    KernelFrame (diagPair G H) (diagFrame U V) := by
  have hpair (x : I⊕J → ℝ) : diagPair G H *ᵥ x =
      Sum.elim (G *ᵥ (x ∘ Sum.inl)) (H *ᵥ (x ∘ Sum.inr)) := diagFrame_act _ _ _
  constructor
  · intro a c he
    change diagFrame U V *ᵥ a = diagFrame U V *ᵥ c at he
    rw [diagFrame_act, diagFrame_act] at he
    have h₁ := hU.1 (show U.mulVecLin (a ∘ Sum.inl) = U.mulVecLin (c ∘ Sum.inl) from
      funext fun i => congrFun he (Sum.inl i))
    have h₂ := hV.1 (show V.mulVecLin (a ∘ Sum.inr) = V.mulVecLin (c ∘ Sum.inr) from
      funext fun j => congrFun he (Sum.inr j))
    funext i
    cases i with
    | inl i => exact congrFun h₁ i
    | inr j => exact congrFun h₂ j
  · intro x
    rw [hpair]
    constructor
    · intro hz
      obtain ⟨a,ha⟩ := (hU.2 _).mp (funext fun i => congrFun hz (Sum.inl i))
      obtain ⟨c,hc⟩ := (hV.2 _).mp (funext fun j => congrFun hz (Sum.inr j))
      refine ⟨Sum.elim a c, ?_⟩
      rw [diagFrame_act]
      funext i
      cases i with
      | inl i => exact congrFun ha i
      | inr j => exact congrFun hc j
    · rintro ⟨a, rfl⟩
      have hz₁ := (hU.2 _).mpr ⟨a ∘ Sum.inl, rfl⟩
      have hz₂ := (hV.2 _).mpr ⟨a ∘ Sum.inr, rfl⟩
      rw [diagFrame_act]
      funext i
      cases i with
      | inl i => exact congrFun hz₁ i
      | inr j => exact congrFun hz₂ j
end

section
variable {M N Q : Type*} [Fintype M] [Fintype N] [DecidableEq N] [Fintype Q]
def liftedFrame (P : Matrix M N ℝ) (U : Matrix M Q ℝ) : Matrix (M⊕N) Q ℝ :=
  fromRows U (-(Pᴴ*U))

omit [Fintype N] [DecidableEq N] in
theorem liftedFrame_act (P : Matrix M N ℝ) (U : Matrix M Q ℝ) (a : Q → ℝ) :
    liftedFrame P U *ᵥ a = Sum.elim (U *ᵥ a) (-(Pᴴ *ᵥ (U *ᵥ a))) := by
  simp [liftedFrame,fromRows_mulVec,mulVec_mulVec, neg_mulVec]

theorem liftedKernelFrame {G : Matrix M M ℝ} (P : Matrix M N ℝ) {U : Matrix M Q ℝ}
    (hU : KernelFrame G U) : KernelFrame (physical G P) (liftedFrame P U) := by
  refine ⟨?_, ?_⟩
  · intro a c he
    apply hU.1
    change liftedFrame P U *ᵥ a = liftedFrame P U *ᵥ c at he
    rw [liftedFrame_act, liftedFrame_act] at he
    exact funext fun i => congrFun he (Sum.inl i)
  · intro x
    rw [physical_kernel_iff]
    constructor
    · rintro ⟨hz,hw⟩
      obtain ⟨a,ha⟩ := (hU.2 _).mp hz
      refine ⟨a, ?_⟩
      rw [liftedFrame_act, ha]
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact congrFun hw.symm j
    · rintro ⟨a,rfl⟩
      rw [liftedFrame_act]
      exact ⟨(hU.2 _).mpr ⟨a,rfl⟩,rfl⟩
end

section
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
omit [Fintype K] [Fintype L] in
/-- The actual lifted kernel frame equals the algebraic sewing row frame (up to
the canonical parenthesization of index sums). -/
theorem concrete_row_formula (U : Matrix I K ℝ) (V : Matrix J L ℝ)
    (W : Matrix K I ℝ) (Z : Matrix L J ℝ) :
    liftedFrame (mixer W Z) (diagFrame U V) =
      (sewnRows U V (-(W*U)) (-(Z*V))).submatrix (Equiv.sumAssoc _ _ _) id := by
  ext i j
  rcases i with (i | i) | ⟨a,b⟩ <;> rcases j with p | q <;>
    simp [liftedFrame, diagFrame, mixer, sewnRows, Matrix.mul_apply, Fintype.sum_sum_type]

theorem regularRows_reindex {A B Q : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (U : Matrix B Q ℝ) (hU : RegularRows U) :
    RegularRows (U.submatrix e id) := by
  intro d h
  have h' : rowSquareMap U (fun b => d (e.symm b)) = 0 := by
    ext p q
    have t := congrArg (fun M : Matrix Q Q ℝ => M p q) h
    change (∑ b, d (e.symm b) * U b p * U b q) = 0
    rw [← e.sum_comp (fun b => d (e.symm b) * U b p * U b q)]
    simpa [rowSquareMap] using t
  have hz := hU _ h'
  exact funext fun a => by simpa using congrFun hz (e a)

end
end
end PSDCompletion.Sewing
