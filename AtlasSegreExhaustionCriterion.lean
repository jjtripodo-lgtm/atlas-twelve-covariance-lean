module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace AtlasSegreExhaust
open Finset Matrix
open scoped Matrix
variable {K : Type} [Field K]

section General
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Product-coordinate vector of a projective tape. No numeric chart is
needed, and a nonzero tape never has all product coordinates zero. -/
def segre (w : I → K × K) (u : Finset I) : K :=
  ∏ i : I, if i ∈ u then (w i).2 else (w i).1

theorem segre_ne_zero (w : I → K×K) (h : ∀ i, (w i).1≠0 ∨ (w i).2≠0) :
    ∃ u, segre w u≠0 := by
  classical
  refine ⟨univ.filter fun i => (w i).1=0,?_⟩
  apply prod_ne_zero_iff.mpr
  intro i _
  by_cases hi : (w i).1=0
  · simp [hi,(h i).resolve_left (by simp [hi])]
  · simp [hi]

def affineTape (d : I → K) : I → K×K := fun i => (1,d i)

theorem segre_from_seed (w : I → K×K) (d : I → K) (a : K) (ha : a≠0)
    (hw : ∀ u, segre w u = a*segre (affineTape d) u) :
    ∀ i, (w i).1≠0 ∧ (w i).2=(w i).1*d i := by
  classical
  have h0 : (∏ i : I,(w i).1) = a := by
    simpa [segre,affineTape] using hw ∅
  intro i
  have hp : (∏ j : I,(w j).1)≠0 := by rwa [h0]
  have hi : (w i).1≠0 := prod_ne_zero_iff.mp hp i (mem_univ i)
  let R := ∏ j ∈ (univ : Finset I).erase i, (w j).1
  have hR : R≠0 := prod_ne_zero_iff.mpr fun j _ => prod_ne_zero_iff.mp hp j (mem_univ j)
  rw [← mul_prod_erase _ _ (mem_univ i)] at h0
  change (w i).1*R=a at h0
  have H := hw {i}
  have ht : segre w {i} = (w i).2*R := by
    unfold segre
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [mem_singleton]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  have hs : segre (affineTape d) {i} = d i := by
    unfold segre
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [mem_singleton,affineTape]
    have h1 : (∏ j ∈ (univ : Finset I).erase i, if j=i then d j else 1)=1 := by
      apply prod_eq_one
      intro j hj
      simp [(mem_erase.mp hj).1]
    rw [h1,mul_one]
    simp
  rw [ht,hs,← h0,mul_right_comm] at H
  exact ⟨hi,mul_right_cancel₀ hR H⟩

omit [DecidableEq J] in
/-- A pure product point whose coordinates are a mixture of certified
affine seed coordinates must be one of those seeds if every mixed
coefficient product vanishes. This does not assume all roots are
already in the ordinary affine chart. -/
theorem exhaust_of_mixed_zero (d : J → I → K) (w : I → K×K)
    (h : ∀ i, (w i).1≠0 ∨ (w i).2≠0)
    (c : J → K)
    (hc : ∀ u, segre w u = ∑ j : J,c j*segre (affineTape (d j)) u)
    (hm : ∀ j k, j≠k → c j*c k=0) :
    ∃ j, ∀ i, (w i).1≠0 ∧ (w i).2=(w i).1*d j i := by
  classical
  obtain ⟨u,hu⟩ := segre_ne_zero w h
  have hj : ∃ j, c j≠0 := by
    by_contra! hn
    exact hu (by simp [hc,hn])
  obtain ⟨j,hj⟩ := hj
  have hsingle (k : J) (hkj : k≠j) : c k=0 :=
    (mul_eq_zero.mp (hm j k hkj.symm)).resolve_left hj
  refine ⟨j,segre_from_seed w (d j) (c j) hj (fun u => ?_)⟩
  rw [hc,sum_eq_single j]
  · intro k _ hk
    rw [hsingle k hk,zero_mul]
  · simp

end General

section LinearCertificate
variable {Q J : Type} [Fintype Q] [DecidableEq Q] [Fintype J] [LinearOrder J]
abbrev Mixed (J : Type) [LT J] := {jk : J×J // jk.1<jk.2}

noncomputable def mixedVector (c : J → K) : Mixed J → K :=
  fun jk => c jk.val.1*c jk.val.2

omit [DecidableEq Q] [Fintype J] in
/-- A left inverse of the restricted quadric coefficient matrix forces
every mixed coefficient to vanish; it certifies exhaustion after the
separate Segre-span step. -/
theorem mixed_zero_of_certificate
    [Fintype (Mixed J)]
    (c : J → K) (A : Matrix Q (Mixed J) K) (B : Matrix (Mixed J) Q K)
    (hBA : B*A=1) (hA : A*ᵥmixedVector c=0) :
    ∀ j k, j≠k → c j*c k=0 := by
  classical
  have h0 : mixedVector c = 0 := by
    have h := congrArg (fun x => B *ᵥ x) hA
    rwa [mulVec_mulVec,hBA,one_mulVec,mulVec_zero] at h
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hj | hk
  · exact congrFun h0 ⟨(j,k),hj⟩
  · rw [mul_comm]
    exact congrFun h0 ⟨(k,j),hk⟩

end LinearCertificate
#print axioms exhaust_of_mixed_zero
#print axioms mixed_zero_of_certificate
end AtlasSegreExhaust
