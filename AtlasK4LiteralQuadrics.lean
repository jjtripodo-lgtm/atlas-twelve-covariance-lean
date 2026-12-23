module

public import AtlasK4LiteralSeeds
public import AtlasK4PackedInverse

@[expose] public section

namespace AtlasK4LiteralQuadrics
open AtlasK4LiteralSeeds AtlasK4SmallSegre AtlasK4PackedInverse AtlasK4PolynomialOrbit Matrix
open scoped BigOperators

def kb := rowK
def ba (i : Fin 66) : Idx → Bool := maskB zsMask[(rowA i).val]!
def bb (i : Fin 66) : Idx → Bool := maskB zsMask[(rowB i).val]!

def insertB (k : Idx) (b : Idx → Bool) (i : Idx) : Bool := if i=k then true else b i

theorem selected_not_in : ∀ i : Fin 66, ba i (kb i) = false ∧ bb i (kb i) = false := by
  decide +kernel

theorem affine_eval_insert (K : Type*) [Field K] (k : Idx) (b : Idx → Bool)
    (hb : b k = false) (r : Fin 12) :
    affineBoolEval K (insertB k b) r = seedValue K r k * affineBoolEval K b r := by
  classical
  unfold affineBoolEval
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [insertB, ite_true]
  congr 1
  rw [← Finset.mul_prod_erase (Finset.univ : Finset Idx) _ (Finset.mem_univ k)]
  simp only [hb, Bool.false_eq_true, ite_false, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]

def intQuad : Matrix (Fin 66) (Fin 66) ℤ := fun i j =>
  let r := colR j
  let s := colS j
  let a := ba i
  let b := bb i
  let ai := insertB (kb i) a
  let bi := insertB (kb i) b
  intBoolEval a r * intBoolEval bi s + intBoolEval a s * intBoolEval bi r -
    intBoolEval ai r * intBoolEval b s - intBoolEval ai s * intBoolEval b r

def affineQuad (K : Type*) [Field K] : Matrix (Fin 66) (Fin 66) K := fun i j =>
  let r := colR j
  let s := colS j
  (seedValue K s (kb i)-seedValue K r (kb i)) *
    (affineBoolEval K (ba i) r * affineBoolEval K (bb i) s -
      affineBoolEval K (ba i) s * affineBoolEval K (bb i) r)

private theorem int_quad_cast_entry (K : Type*) [Field K]
    (hd : ∀ r i, (AtlasK4LiteralSeeds.den r i : K) ≠ 0) (i j : Fin 66) :
    (intQuad i j : K) = affineQuad K i j * (denProd K (colR j) * denProd K (colS j)) := by
  simp only [intQuad, affineQuad, Int.cast_add, Int.cast_sub, Int.cast_mul]
  simp only [intBoolEval_cast K _ _ (hd _)]
  rw [affine_eval_insert K _ _ (selected_not_in i).1,
    affine_eval_insert K _ _ (selected_not_in i).1,
    affine_eval_insert K _ _ (selected_not_in i).2,
    affine_eval_insert K _ _ (selected_not_in i).2]
  ring

theorem quad_cast_times_den (K : Type*) [Field K]
    (hd : ∀ r i, (AtlasK4LiteralSeeds.den r i : K) ≠ 0) :
    intQuad.map (Int.castRingHom K) =
      affineQuad K * diagonal (fun j => denProd K (colR j) * denProd K (colS j)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal]
  exact int_quad_cast_entry K hd i j

theorem affine_quad_is_actual : affineQuad F = actualQuadratic := rfl

theorem actual_quad_nonsingular (K : Type*) [Field K] [CharZero K] :
    (affineQuad K).det ≠ 0 := by
  have ha : (affineQuad F).det ≠ 0 := by
    rw [affine_quad_is_actual]
    intro h
    have hh := congrArg Matrix.det actual_quadratic_inverse
    rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hh
    exact zero_ne_one hh
  have hm : (intQuad.map (Int.castRingHom F)).det ≠ 0 := by
    rw [quad_cast_times_den F den_mod_ne_zero, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    exact mul_ne_zero (denProd_ne_zero F _ (den_mod_ne_zero _)) (denProd_ne_zero F _ (den_mod_ne_zero _))
  have h := castInt_det_ne_zero (K:=K) intQuad hm
  rw [quad_cast_times_den K (fun r i => Nat.cast_ne_zero.mpr (seedDen_ne_zero r i)), Matrix.det_mul] at h
  exact fun hz => h (by rw [hz,zero_mul])

private theorem pair_ne : ∀ j : Fin 66, colR j ≠ colS j := by decide +kernel

private abbrev PairOff := {ab : Fin 12 × Fin 12 // ab.1 ≠ ab.2}

private def encodeOrdered (j : Fin 66 × Bool) : PairOff :=
  if j.2 then ⟨(colR j.1,colS j.1),pair_ne j.1⟩
  else ⟨(colS j.1,colR j.1),(pair_ne j.1).symm⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem encodeOrdered_bijective : Function.Bijective encodeOrdered := by
  constructor
  · change ∀ x y : Fin 66 × Bool, encodeOrdered x = encodeOrdered y → x=y
    decide +kernel
  · change ∀ z : PairOff, ∃ x : Fin 66 × Bool, encodeOrdered x = z
    decide +kernel

theorem pair_coverage (r s : Fin 12) (h : r ≠ s) :
    ∃ j : Fin 66, (colR j=r ∧ colS j=s) ∨ (colR j=s ∧ colS j=r) := by
  obtain ⟨⟨j,b⟩,he⟩ := encodeOrdered_bijective.2 ⟨(r,s),h⟩
  have hv := congrArg Subtype.val he
  refine ⟨j,?_⟩
  cases b with
  | false =>
    right
    exact ⟨(congrArg Prod.snd hv), (congrArg Prod.fst hv)⟩
  | true =>
    left
    exact ⟨(congrArg Prod.fst hv), (congrArg Prod.snd hv)⟩

private theorem sum_offdiag {K : Type*} [Field K] (g : Fin 12 × Fin 12 → K)
    (hdiag : ∀ r, g (r,r) = 0) :
    (∑ r : Fin 12, ∑ s : Fin 12, g (r,s)) =
      ∑ j : Fin 66, (g (colR j,colS j) + g (colS j,colR j)) := by
  let E := Equiv.ofBijective encodeOrdered encodeOrdered_bijective
  rw [← Fintype.sum_prod_type g]
  calc
    _ = ∑ z ∈ Finset.univ.filter (fun a : Fin 12 × Fin 12 => a.1 ≠ a.2), g z := by
      symm
      apply Finset.sum_filter_of_ne
      rintro ⟨r,s⟩ _ h he
      change r = s at he
      subst s
      exact h (hdiag r)
    _ = ∑ z : PairOff, g z.val := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ z : Fin 66 × Bool, g (encodeOrdered z).val :=
      (Equiv.sum_comp E (fun z : PairOff => g z.val)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      rfl

def tapeProd (K : Type*) [Field K] (w : Idx → K × K) (b : Idx → Bool) : K :=
  ∏ i : Idx, tapeCoordinate K w (i,b i)

theorem tapeProd_binomial (K : Type*) [Field K] (w : Idx → K × K)
    (k : Idx) (a b : Idx → Bool) (ha : a k = false) (hb : b k = false) :
    tapeProd K w a * tapeProd K w (insertB k b) =
      tapeProd K w (insertB k a) * tapeProd K w b := by
  classical
  let p (x : Idx → Bool) := ∏ j ∈ Finset.univ.erase k, tapeCoordinate K w (j,x j)
  have hn (x : Idx → Bool) (hx : x k=false) : tapeProd K w x = (w k).1 * p x := by
    unfold tapeProd p
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp [hx,tapeCoordinate]
  have hi (x : Idx → Bool) : tapeProd K w (insertB k x) = (w k).2 * p x := by
    unfold tapeProd p
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [insertB, ite_true, tapeCoordinate]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [hn a ha, hn b hb, hi a, hi b]
  ring

theorem mixed_zero_of_tape_combo (K : Type*) [Field K] [CharZero K]
    (w : Idx → K×K) (c : Fin 12 → K)
    (hc : ∀ b : Idx → Bool, tapeProd K w b = ∑ r, c r * affineBoolEval K b r) :
    ∀ r s : Fin 12, r ≠ s → c r * c s = 0 := by
  let m (j : Fin 66) := c (colR j) * c (colS j)
  have hq : affineQuad K *ᵥ m = 0 := by
    funext i
    change ∑ j, affineQuad K i j * m j = 0
    let k := kb i
    let a := ba i
    let b := bb i
    have hA (r : Fin 12) := affine_eval_insert K k a (selected_not_in i).1 r
    have hB (r : Fin 12) := affine_eval_insert K k b (selected_not_in i).2 r
    have he : tapeProd K w a * tapeProd K w (insertB k b) -
        tapeProd K w (insertB k a) * tapeProd K w b = 0 :=
      sub_eq_zero.mpr (tapeProd_binomial K w k a b (selected_not_in i).1 (selected_not_in i).2)
    let g (rs : Fin 12 × Fin 12) :=
      c rs.1 * c rs.2 *
        (affineBoolEval K a rs.1 * affineBoolEval K (insertB k b) rs.2 -
          affineBoolEval K (insertB k a) rs.1 * affineBoolEval K b rs.2)
    have hgg (r : Fin 12) : g (r,r) = 0 := by
      unfold g
      rw [hA, hB]
      ring
    have hgg' (j : Fin 66) :
        g (colR j,colS j) + g (colS j,colR j) = affineQuad K i j * m j := by
      simp only [g, affineQuad,m,hA,hB,k,a,b]
      ring
    have expand (f h : Fin 12 → K) :
        (∑ r, f r) * (∑ s, h s) = ∑ r, ∑ s, f r * h s := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
    have hkernel : (∑ r : Fin 12, ∑ s : Fin 12, g (r,s)) = 0 := by
      simp only [hc, expand, ← Finset.sum_sub_distrib] at he
      simpa only [g, mul_sub, mul_assoc, mul_comm, mul_left_comm] using he
    rw [sum_offdiag g hgg] at hkernel
    simpa only [hgg'] using hkernel
  have hz : m = 0 := by
    have hAI : IsUnit (affineQuad K).det := isUnit_iff_ne_zero.mpr (actual_quad_nonsingular K)
    have hh := congrArg (fun v => (affineQuad K)⁻¹ *ᵥ v) hq
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAI, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  intro r s h
  obtain ⟨j,hs|hs⟩ := pair_coverage r s h
  · simpa [m,hs.1,hs.2] using congrFun hz j
  · simpa [m,hs.1,hs.2,mul_comm] using congrFun hz j

#print axioms mixed_zero_of_tape_combo
#print axioms actual_quad_nonsingular
end AtlasK4LiteralQuadrics
