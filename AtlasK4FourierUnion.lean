module

public import AtlasRankBlocks
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace AtlasK4FourierUnion
open scoped BigOperators

section General
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]

/-- The unnormalized order-five Fourier projector. Only its action under
the test functionals is needed; use no additional projector axioms. -/
def select (G : Module.End K M) (z : K) (w : M) : M :=
  ∑ k : Fin 5, (z⁻¹ ^ k.val) • (G ^ k.val) w

private theorem test_pow (G : Module.End K M) (L : M →ₗ[K] N) (x : K)
    (h : ∀ w, L (G w) = x • L w) (k : ℕ) (w : M) :
    L ((G ^ k) w) = x ^ k • L w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ' G, mul_apply_eq_comp, h, ih, pow_succ' x, mul_smul]

private theorem test_select (G : Module.End K M) (L : M →ₗ[K] N) (x z : K)
    (h : ∀ w, L (G w) = x • L w) (w : M) :
    L (select G z w) = (∑ k : Fin 5, (z⁻¹ * x)^k.val) • L w := by
  rw [select, map_sum, Finset.sum_smul]
  congr 1
  ext k
  rw [map_smul, test_pow G L x h, smul_smul, mul_pow]

private theorem select_diag (G : Module.End K M) (L : M →ₗ[K] N) (z : K)
    (hz : z ≠ 0) (h : ∀ w, L (G w) = z • L w) (w : M) :
    L (select G z w) = (5 : K) • L w := by
  rw [test_select G L z z h, inv_mul_cancel₀ hz]
  simp

private theorem phase_geo (x : K) (h : x^5 = 1) (hn : x ≠ 1) :
    (∑ k : Fin 5, x^k.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => x^k)]
  apply (mul_eq_zero.mp (show (∑ k ∈ Finset.range 5, x^k) * (x-1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr hn)
  rw [geom_sum_mul, h, sub_self]

private theorem select_cross (G : Module.End K M) (L : M →ₗ[K] N) (x z : K)
    (hx : x^5 = 1) (hz : z^5 = 1) (hn : x ≠ z)
    (h : ∀ w, L (G w) = x • L w) (w : M) :
    L (select G z w) = 0 := by
  rw [test_select G L x z h, phase_geo, zero_smul]
  · rw [mul_pow, inv_pow, hz, hx, inv_one, one_mul]
  · have hzn : z ≠ 0 := fun he => by simp [he] at hz
    intro he
    apply hn
    calc
      x = z * (z⁻¹ * x) := by rw [← mul_assoc, mul_inv_cancel₀ hzn, one_mul]
      _ = z := by rw [he, mul_one]

theorem select_mem (G : Module.End K M) (W : Submodule K M)
    (hG : ∀ w ∈ W, G w ∈ W) (z : K) (w : M) (hw : w ∈ W) :
    select G z w ∈ W := by
  have h : ∀ k : ℕ, (G^k) w ∈ W := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [pow_succ' G, mul_apply_eq_comp]; exact hG _ ih
  exact W.sum_mem (fun k _ => W.smul_mem _ (h k.val))

end General

/- Sector 0 has both reflection parities; sectors 1..4 are the four
nontrivial characters of the order-five rotation. -/
abbrev Sector := Bool ⊕ Fin 4

def blockSize : Sector → ℕ
  | .inl false => 72
  | .inl true => 132
  | .inr _ => 202

abbrev Block (s : Sector) := Fin (blockSize s)

def parity {K : Type*} [Field K] (b : Bool) : K := if b then 1 else -1

def character {K : Type*} [Field K] (ζ : Fin 4 → K) : Sector → K :=
  Sum.elim (fun _ => 1) ζ

private def sectorRow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (G H : Module.End K M) (ζ : Fin 4 → K) (s : Sector) (w : M) : M :=
  select G (character ζ s) (match s with
    | .inl b => w + parity (K:=K) b • H w
    | .inr _ => w)

theorem block_count : Fintype.card (Sigma Block) = 1012 := by
  rw [Fintype.card_sigma]
  change ∑ s : Sector, Fintype.card (Fin (blockSize s)) = 1012
  simp only [Fintype.card_fin, Fintype.sum_sum_type]
  decide

/-- Four nontrivial phase blocks and the two real parity blocks supply
1012 independent rows of one invariant module. The original test rows
can overlap freely; independence is of the certified spectral combinations. -/
theorem independent_six_blocks {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M]
    (G H : Module.End K M) (W : Submodule K M)
    (hG : ∀ w ∈ W, G w ∈ W) (hH : ∀ w ∈ W, H w ∈ W)
    (ζ : Fin 4 → K) (hz : ∀ k, ζ k ^ 5 = 1) (h1 : ∀ k, ζ k ≠ 1)
    (hi : Function.Injective ζ)
    (p : (s : Sector) → Block s → M) (hp : ∀ s i, p s i ∈ W)
    (L : (s : Sector) → M →ₗ[K] (Block s → K))
    (hL : ∀ s w, L s (G w) = character ζ s • L s w)
    (hP : ∀ (b : Bool) w, L (.inl b) (H w) = parity (K:=K) b • L (.inl b) w)
    (hD : ∀ s, LinearIndependent K (fun i => L s (p s i))) :
    ∃ v : Sigma Block → W, LinearIndependent K v := by
  classical
  have hz5 (s : Sector) : character ζ s ^ 5 = 1 := by
    cases s with
    | inl b => simp [character]
    | inr k => exact hz k
  have hzn (s : Sector) : character ζ s ≠ 0 := by
    intro he
    have h := hz5 s
    simp [he] at h
  let row (s : Sector) (i : Block s) := sectorRow G H ζ s (p s i)
  have hmem (s : Sector) (i : Block s) : row s i ∈ W := by
    unfold row sectorRow
    apply select_mem G W hG
    cases s with
    | inl b => exact W.add_mem (hp _ _) (W.smul_mem _ (hH _ (hp _ _)))
    | inr k => exact hp _ _
  let v (s : Sector) (i : Block s) : W := ⟨row s i,hmem s i⟩
  refine ⟨fun a => v a.1 a.2, ?_⟩
  apply AtlasRankBlocks.independent_sigma_of_separators Block (fun s => Block s → K) v
    (fun s => (L s).comp W.subtype)
  · intro s t hst i
    change L s (row t i) = 0
    unfold row sectorRow
    by_cases hne : character ζ s ≠ character ζ t
    · exact select_cross G (L s) _ _ (hz5 s) (hz5 t) hne (hL s) _
    · have he := not_ne_iff.mp hne
      cases s with
      | inl b =>
        cases t with
        | inl c =>
          have hbc : b ≠ c := fun h => hst (congrArg Sum.inl h)
          change L (.inl b) (select G 1 (p (.inl c) i + parity (K:=K) c • H (p (.inl c) i))) = 0
          rw [select_diag G (L (.inl b)) 1 one_ne_zero (hL (.inl b))]
          have hop : parity (K:=K) c * parity (K:=K) b = -1 := by cases b <;> cases c <;> simp_all [parity]
          rw [map_add, map_smul, hP, smul_smul, hop, neg_one_smul, add_neg_cancel, smul_zero]
        | inr k => exact False.elim (h1 k he.symm)
      | inr k =>
        cases t with
        | inl b => exact False.elim (h1 k he)
        | inr j => exact False.elim (hst (congrArg Sum.inr (hi he)))
  · intro s
    have hscaled (i : Block s) : L s (row s i) =
        (match s with | .inl _ => (10 : K) | .inr _ => (5 : K)) • L s (p s i) := by
      unfold row sectorRow
      cases s with
      | inl b =>
        change L (.inl b) (select G 1 (p (.inl b) i + parity (K:=K) b • H (p (.inl b) i))) =
          (10 : K) • L (.inl b) (p (.inl b) i)
        rw [select_diag G (L (.inl b)) 1 one_ne_zero (hL (.inl b))]
        have hb : parity (K:=K) b * parity (K:=K) b = 1 := by cases b <;> simp [parity]
        rw [map_add,map_smul,hP,smul_smul,hb,one_smul,← two_smul K,smul_smul]
        norm_num
      | inr k => exact select_diag G (L (.inr k)) _ (hzn (.inr k)) (hL (.inr k)) _
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    change ∑ b : Block s, g b • L s (row s b) = 0 at hg
    simp only [hscaled, smul_comm (g _) (match s with | .inl _ => (10 : K) | .inr _ => (5 : K)),
      ← Finset.smul_sum] at hg
    have hs : (match s with | .inl _ => (10 : K) | .inr _ => (5 : K)) ≠ 0 := by
      cases s <;> norm_num
    exact Fintype.linearIndependent_iff.mp (hD s) g ((smul_eq_zero.mp hg).resolve_left hs) i

#print axioms block_count
#print axioms independent_six_blocks
end AtlasK4FourierUnion
