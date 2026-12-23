module

public import AtlasK4Phase202Definition
public import AtlasK4PolynomialCharacters
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace AtlasK4Phase202
open AtlasK4PolynomialOrbit MvPolynomial

theorem phase_bits (j : Fin n) (k : Fin 5) (i : Idx) :
    (phaseMask j (Fin.ofNat 5 (k.val + 1))).testBit (g i).val =
      (phaseMask j k).testBit i.val := by
  revert j k i
  decide +kernel

theorem phase_exponent_shift (j : Fin n) (k : Fin 5) :
    (exponent j k).mapDomain (vmove gp) = exponent j (Fin.ofNat 5 (k.val + 1)) := by
  classical
  unfold exponent maskExp
  change (Finsupp.mapDomain.addMonoidHom (vmove gp)) (∑ i : Idx,
    Finsupp.single (i,(phaseMask j k).testBit i.val) 1) = _
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp gp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  simp only [vmove]
  change Finsupp.single (g i,(phaseMask j k).testBit i.val) 1 =
    Finsupp.single (g i,(phaseMask j (Fin.ofNat 5 (k.val + 1))).testBit (g i).val) 1
  rw [phase_bits]

theorem phase_coefficient_shift (R : Type*) [CommRing R]
    (p : MvPolynomial Vars R) (j : Fin n) (k : Fin 5) :
    (rename (vmove gp) p).coeff (exponent j (Fin.ofNat 5 (k.val + 1))) =
      p.coeff (exponent j k) := by
  have he : Function.Injective (vmove gp) := by
    intro a b h
    have hf := congrArg (fun t : Vars => t.1) h
    have hs := congrArg (fun t : Vars => t.2) h
    exact Prod.ext (gp.injective hf) hs
  rw [← phase_exponent_shift]
  exact coeff_rename_mapDomain _ he _ _

#print axioms phase_coefficient_shift

noncomputable def test {R : Type*} [CommRing R] (x : R) (j : Fin n)
    (p : MvPolynomial Vars R) : R :=
  ∑ k : Fin 5, (p.coeff (exponent j k)) * x^k.val

private theorem test_expand {R : Type*} [CommRing R] (x : R) (j : Fin n)
    (p : MvPolynomial Vars R) :
    test x j p = p.coeff (exponent j 0) + p.coeff (exponent j 1) * x
      + p.coeff (exponent j 2) * x^2 + p.coeff (exponent j 3) * x^3
      + p.coeff (exponent j 4) * x^4 := by
  unfold test
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
  rw [show (Fin.succ (0 : Fin 4)) = (1 : Fin 5) by decide,
      show (Fin.succ (0 : Fin 3)).succ = (2 : Fin 5) by decide,
      show (Fin.succ (0 : Fin 2)).succ.succ = (3 : Fin 5) by decide,
      show (Fin.succ (0 : Fin 1)).succ.succ.succ = (4 : Fin 5) by decide]
  ring

theorem phase_test_character {R : Type*} [CommRing R] (x : R) (hx : x^5 = 1)
    (j : Fin n) (p : MvPolynomial Vars R) :
    test x j (rename (vmove gp) p) = x * test x j p := by
  rw [test_expand, test_expand]
  have h0 := phase_coefficient_shift R p j 4
  have h1 := phase_coefficient_shift R p j 0
  have h2 := phase_coefficient_shift R p j 1
  have h3 := phase_coefficient_shift R p j 2
  have h4 := phase_coefficient_shift R p j 3
  change (rename (vmove gp) p).coeff (exponent j 0) = p.coeff (exponent j 4) at h0
  change (rename (vmove gp) p).coeff (exponent j 1) = p.coeff (exponent j 0) at h1
  change (rename (vmove gp) p).coeff (exponent j 2) = p.coeff (exponent j 1) at h2
  change (rename (vmove gp) p).coeff (exponent j 3) = p.coeff (exponent j 2) at h3
  change (rename (vmove gp) p).coeff (exponent j 4) = p.coeff (exponent j 3) at h4
  rw [h0,h1,h2,h3,h4]
  linear_combination -(p.coeff (exponent j 4)) * hx

#print axioms phase_test_character

end AtlasK4Phase202
