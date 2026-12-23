module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact cyclotomic transfer for a five-phase geometric matrix certificate.
The shift by one uses only the small Eisenstein/monic-division closure. -/
namespace ATLAS.OrderFive
open Polynomial

/-- Φ₅(X+1). -/
noncomputable def shiftedPhiFive : ℤ[X] :=
  X^4 + C 5*X^3 + C 10*X^2 + C 10*X + C 5

private theorem shiftedPhiFive_degree_le : shiftedPhiFive.natDegree≤4 := by
  unfold shiftedPhiFive
  repeat first | apply natDegree_add_le_of_degree_le
  all_goals simp

private theorem shiftedPhiFive_coeff_four : shiftedPhiFive.coeff 4=1 := by
  norm_num [shiftedPhiFive,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X,coeff_X_pow,coeff_add,coeff_C]

theorem shiftedPhiFive_monic : shiftedPhiFive.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one 4 shiftedPhiFive_degree_le shiftedPhiFive_coeff_four

private theorem shiftedPhiFive_degree : shiftedPhiFive.degree=4 := by
  rw [degree_eq_natDegree shiftedPhiFive_monic.ne_zero,
    natDegree_eq_of_le_of_coeff_ne_zero shiftedPhiFive_degree_le (by simp [shiftedPhiFive_coeff_four])]
  norm_num

theorem shiftedPhiFive_irreducible : Irreducible shiftedPhiFive := by
  let P : Ideal ℤ := Ideal.span {(5:ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (5:ℤ)≠0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  refine irreducible_of_eisenstein_criterion hP ?_ (fun n hn => ?_) ?_ ?_ shiftedPhiFive_monic.isPrimitive
  · rw [shiftedPhiFive_monic.leadingCoeff]
    intro h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  · rw [shiftedPhiFive_degree] at hn
    have hn' : n<4 := by exact_mod_cast hn
    interval_cases n <;>
      norm_num [P,Ideal.mem_span_singleton,shiftedPhiFive,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X,coeff_X_pow,coeff_add,coeff_C]
  · rw [shiftedPhiFive_degree]
    norm_num
  · have h0 : shiftedPhiFive.coeff 0=5 := by
      norm_num [shiftedPhiFive,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X,coeff_X_pow,coeff_add,coeff_C]
    rw [h0]
    norm_num [P,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

private theorem aeval_map_from_int {K : Type*} [Field K] [CharZero K]
    (p : ℤ[X]) (z : K) :
    aeval z (p.map (algebraMap ℤ ℚ))=p.eval₂ (Int.castRingHom K) z := by
  rw [aeval_def,eval₂_map]
  congr 1
  ext x
  simp

/-- An integral monic rationally irreducible polynomial cuts out the same
vanishing ideal over the integers at a characteristic-zero root. -/
theorem monic_int_dvd_of_eval₂_zero {K : Type*} [Field K] [CharZero K]
    {f p : ℤ[X]} (hf : f.Monic) (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) (z : K)
    (hroot : f.eval₂ (Int.castRingHom K) z=0) (hzero : p.eval₂ (Int.castRingHom K) z=0) :
    f ∣ p := by
  have hf' : aeval z (f.map (algebraMap ℤ ℚ))=0 := by rwa [aeval_map_from_int]
  have hp' : aeval z (p.map (algebraMap ℤ ℚ))=0 := by rwa [aeval_map_from_int]
  have hdiv := (hirr.dvd_iff_aeval_eq_zero hf').mp hp'
  exact (Polynomial.map_dvd_map (algebraMap ℤ ℚ)
    (FaithfulSMul.algebraMap_injective ℤ ℚ) hf).mp hdiv

private theorem shiftedPhiFive_rat_irreducible :
    Irreducible (shiftedPhiFive.map (algebraMap ℤ ℚ)) :=
  (shiftedPhiFive_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
    shiftedPhiFive_irreducible

private theorem shiftedPhiFive_root {K : Type*} [Field K] [CharZero K] {z : K}
    (hz : IsPrimitiveRoot z 5) :
    shiftedPhiFive.eval₂ (Int.castRingHom K) (z-1)=0 := by
  have hprod : shiftedPhiFive.eval₂ (Int.castRingHom K) (z-1)*(z-1)=0 := by
    calc
      _ = z^5-1 := by
        simp only [shiftedPhiFive,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,map_ofNat]
        ring
      _ = _ := by rw [hz.pow_eq_one,sub_self]
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr (hz.ne_one (by norm_num)))

theorem mod101_primitive_root_36 : IsPrimitiveRoot (36 : ZMod 101) 5 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro j hj hj5
  interval_cases j <;> decide

theorem shiftedPhiFive_eval_35_mod101 :
    shiftedPhiFive.eval₂ (Int.castRingHom (ZMod 101)) 35 = 0 := by
  simp only [shiftedPhiFive,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,map_ofNat]
  decide

private theorem eval₂_after_shift {K : Type*} [CommRing K] (p : ℤ[X]) (z : K) :
    (p.comp (X+1)).eval₂ (Int.castRingHom K) (z-1)=p.eval₂ (Int.castRingHom K) z := by
  rw [eval₂_comp]
  simp

/-- Exact transfer of a nonzero mod-101 evaluation at the phase 36 to
every primitive order-five complex phase (in fact any characteristic-zero field). -/
theorem eval₂_primitive_five_ne_zero_of_mod101_at_36 {K : Type*} [Field K] [CharZero K]
    (p : ℤ[X]) (z : K) (hz : IsPrimitiveRoot z 5)
    (hmod : p.eval₂ (Int.castRingHom (ZMod 101)) 36≠0) :
    p.eval₂ (Int.castRingHom K) z≠0 := by
  intro hVan
  have hdiv : shiftedPhiFive ∣ p.comp (X+1) :=
    monic_int_dvd_of_eval₂_zero shiftedPhiFive_monic shiftedPhiFive_rat_irreducible (z-1)
      (shiftedPhiFive_root hz) ((eval₂_after_shift p z).trans hVan)
  obtain ⟨u,hu⟩ := hdiv
  apply hmod
  have he := congrArg (fun v : ℤ[X] => v.eval₂ (Int.castRingHom (ZMod 101)) 35) hu
  rw [eval₂_mul,shiftedPhiFive_eval_35_mod101,zero_mul] at he
  change (p.comp (X+1)).eval₂ (Int.castRingHom (ZMod 101)) 35=0 at he
  rw [← show (36:ZMod 101)-1=35 by decide, eval₂_after_shift] at he
  exact he

/-- Literal determinant specialization; the same polynomial matrix is
evaluated in both scalar domains. -/
theorem det_primitive_five_ne_zero_of_mod101_at_36 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ℤ[X])) (z : ℂ) (hz : IsPrimitiveRoot z 5)
    (hmod : (M.map (eval₂RingHom (Int.castRingHom (ZMod 101)) 36)).det≠0) :
    (M.map (eval₂RingHom (Int.castRingHom ℂ) z)).det≠0 := by
  change ((eval₂RingHom (Int.castRingHom (ZMod 101)) 36).mapMatrix M).det≠0 at hmod
  change ((eval₂RingHom (Int.castRingHom ℂ) z).mapMatrix M).det≠0
  rw [← RingHom.map_det] at hmod ⊢
  exact eval₂_primitive_five_ne_zero_of_mod101_at_36 M.det z hz hmod

#print axioms shiftedPhiFive_irreducible
#print axioms monic_int_dvd_of_eval₂_zero
#print axioms mod101_primitive_root_36
#print axioms shiftedPhiFive_eval_35_mod101
#print axioms eval₂_primitive_five_ne_zero_of_mod101_at_36
#print axioms det_primitive_five_ne_zero_of_mod101_at_36
end ATLAS.OrderFive
