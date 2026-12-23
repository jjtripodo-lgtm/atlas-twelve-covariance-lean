module

public import DataCert
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable def Quad.evalReal (D : Rat) (x : Quad) : ℝ := (x.p : ℝ) + (x.q : ℝ) * Real.sqrt (D : ℝ)

theorem positive_sound (D : Rat) (x : Quad) (hD : 0 < D)
    (h : positive D x = true) : 0 < x.evalReal D := by
  have hDR : 0 ≤ (D : ℝ) := by exact_mod_cast hD.le
  let s := Real.sqrt (D : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (D : ℝ) := Real.sq_sqrt hDR
  change 0 < (x.p : ℝ) + (x.q : ℝ) * s
  unfold positive at h
  split at h
  next hq =>
    rw [hq]
    simp at h ⊢
    exact_mod_cast h
  next hq =>
    split at h
    next hp =>
      have hpR : (0 : ℝ) ≤ x.p := by exact_mod_cast hp
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hqPos | hbig
      · have hqR : (0 : ℝ) < x.q := by exact_mod_cast hqPos
        have hDRpos : 0 < (D : ℝ) := by exact_mod_cast hD
        have hsPos : 0 < s := Real.sqrt_pos.2 hDRpos
        exact add_pos_of_nonneg_of_pos hpR (mul_pos hqR hsPos)
      · have hbigR : (D : ℝ) * x.q * x.q < (x.p : ℝ) * x.p := by exact_mod_cast hbig
        have hsquare : ((x.q : ℝ) * s)^2 < (x.p : ℝ)^2 := by
          rw [mul_pow, hs2]
          nlinarith
        by_contra! hneg
        nlinarith [sq_nonneg ((x.q : ℝ) * s + (x.p : ℝ)),
          mul_nonneg hpR (neg_nonneg.mpr hneg)]
    next hp =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hqPos,hbig⟩
      have hpR : (x.p : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hp)
      have hqR : (0 : ℝ) < x.q := by exact_mod_cast hqPos
      have hbigR : (x.p : ℝ) * x.p < (D : ℝ) * x.q * x.q := by exact_mod_cast hbig
      have hsquare : (x.p : ℝ)^2 < ((x.q : ℝ) * s)^2 := by
        rw [mul_pow, hs2]
        nlinarith
      have hqs := mul_nonneg hqR.le hs
      by_contra! hneg
      nlinarith [sq_nonneg ((x.q : ℝ) * s + (x.p : ℝ)),
        mul_nonneg hqs (neg_nonneg.mpr hneg)]

theorem evalReal_plus (D : Rat) (x y : Quad) :
    (plus x y).evalReal D = x.evalReal D + y.evalReal D := by
  simp only [Quad.evalReal, plus, Rat.cast_add]
  ring

theorem evalReal_minus (D : Rat) (x y : Quad) :
    (minus x y).evalReal D = x.evalReal D - y.evalReal D := by
  simp only [Quad.evalReal, minus, neg, plus, Rat.cast_neg, Rat.cast_add]
  ring

theorem evalReal_mul (D : Rat) (x y : Quad) (hD : 0 ≤ D) :
    (mul D x y).evalReal D = x.evalReal D * y.evalReal D := by
  have hDR : 0 ≤ (D : ℝ) := by exact_mod_cast hD
  have hS := Real.sq_sqrt hDR
  simp only [Quad.evalReal, mul, Rat.cast_mul, Rat.cast_add]
  linear_combination -(x.q : ℝ) * (y.q : ℝ) * hS

theorem real_distinct_of_certificate (D : Rat) (x y : Quad) (hD : 0 < D)
    (h : (positive D (minus x y) || positive D (minus y x)) = true) :
    x.evalReal D ≠ y.evalReal D := by
  simp only [Bool.or_eq_true] at h
  rcases h with hab | hba
  · have hp := positive_sound D (minus x y) hD hab
    rw [evalReal_minus] at hp
    linarith
  · have hp := positive_sound D (minus y x) hD hba
    rw [evalReal_minus] at hp
    linarith

theorem real_distinct0 : ((X00[0]!)[0]!).evalReal D0 ≠ ((X01[0]!)[0]!).evalReal D0 :=
  real_distinct_of_certificate _ _ _ (of_decide_eq_true (by with_unfolding_all rfl)) distinct0
theorem real_distinct1 : ((X10[0]!)[0]!).evalReal D1 ≠ ((X11[0]!)[0]!).evalReal D1 :=
  real_distinct_of_certificate _ _ _ (of_decide_eq_true (by with_unfolding_all rfl)) distinct1
theorem real_distinct2 : ((X20[0]!)[0]!).evalReal D2 ≠ ((X21[0]!)[0]!).evalReal D2 :=
  real_distinct_of_certificate _ _ _ (of_decide_eq_true (by with_unfolding_all rfl)) distinct2

#print axioms positive_sound
#print axioms evalReal_plus
#print axioms evalReal_minus
#print axioms evalReal_mul
#print axioms real_distinct0
#print axioms real_distinct1
#print axioms real_distinct2

theorem certificate_residuals_real (D : Rat) (Obs : List (List Rat))
    (X U V : List (List Quad)) (I J : List Nat)
    (hc : cert D Obs X U V I J = true) (i : Nat) (hi : i < 6) :
    0 < (1 : ℝ) - ((X[i]!)[i]!).evalReal D := by
  unfold cert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hD : D > 0 := by tauto
  have hRows : ((List.range 6).all fun i =>
      decide ((Obs[i]!)[i]! = 1) && positive D (minus (rq 1) ((X[i]!)[i]!)) &&
      (List.range 6).all (fun j => decide ((X[i]!)[j]! = (X[j]!)[i]!) &&
       (i == j || decide ((X[i]!)[j]! = rq (Obs[i]!)[j]!)))) = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using (show _ from hc.1.1.1.1.2)
  have hrow := List.all_eq_true.mp hRows i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  have hr := positive_sound _ _ hD hrow.1.2
  rw [evalReal_minus] at hr
  simpa [Quad.evalReal, rq] using hr

#print axioms certificate_residuals_real

theorem sylvester_certificate_real (D : Rat) (X : List (List Quad)) (hD : 0 < D)
    (hc : sylvester D X = true) :
    let a := ((X[0]!)[0]!).evalReal D; let b := ((X[0]!)[1]!).evalReal D
    let c := ((X[0]!)[2]!).evalReal D; let d := ((X[1]!)[1]!).evalReal D
    let e := ((X[1]!)[2]!).evalReal D; let f := ((X[2]!)[2]!).evalReal D
    0 < a ∧ 0 < a*d-b*b ∧
      0 < a*(d*f-e*e)-b*(b*f-e*c)+c*(b*e-c*d) := by
  unfold sylvester at hc
  simp only [Bool.and_eq_true] at hc
  have h1 := positive_sound _ _ hD hc.1.1
  have h2 := positive_sound _ _ hD hc.1.2
  have h3 := positive_sound _ _ hD hc.2
  simp only [evalReal_plus, evalReal_minus, evalReal_mul _ _ _ hD.le] at h2 h3
  exact ⟨h1,h2,h3⟩

#print axioms sylvester_certificate_real
