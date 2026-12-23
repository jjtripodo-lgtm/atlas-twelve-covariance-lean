module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AtlasPackedDot
open Finset

def pack {n : ℕ} (B : ℕ) (x : Fin n → ℕ) := ∑ i : Fin n, x i * B^i.val

def packRev {n : ℕ} (B : ℕ) (x : Fin n → ℕ) := ∑ i : Fin n, x i * B^(n-1-i.val)

theorem dotDigit {n B M : ℕ} (hn : 2≤n) (hb : n*n*M*M < B)
    (x y : Fin n → ℕ) (hx : ∀ i, x i ≤ M) (hy : ∀ i, y i ≤ M) :
    pack B x * packRev B y / B^(n-1) % B = ∑ i : Fin n, x i*y i := by
  classical
  let lo : Finset (Fin n×Fin n) := univ.filter fun p => p.1<p.2
  let eqs : Finset (Fin n×Fin n) := univ.filter fun p => p.1=p.2
  let hi : Finset (Fin n×Fin n) := univ.filter fun p => p.2<p.1
  let f (p : Fin n×Fin n) := x p.1 * y p.2 * B^(p.1.val+(n-1-p.2.val))
  let g (p : Fin n×Fin n) := x p.1 * y p.2 * B^(p.1.val-p.2.val-1)
  let low : ℕ := ∑ p ∈ lo,f p
  let top : ℕ := ∑ p ∈ hi,g p
  let dot : ℕ := ∑ i : Fin n,x i*y i
  have hB : 0<B := by omega
  have hB' : 1≤B := hB
  have hlo : low < B^(n-1) := by
    have hL : low ≤ (∑ _p ∈ lo, M*M*B^(n-2)) := by
      apply sum_le_sum
      intro p hp
      have hh := (mem_filter.mp hp).2
      have he : p.1.val+(n-1-p.2.val) ≤ n-2 := by
        change p.1.val<p.2.val at hh
        omega
      exact Nat.mul_le_mul (Nat.mul_le_mul (hx _) (hy _)) (Nat.pow_le_pow_right hB' he)
    rw [sum_const,nsmul_eq_mul] at hL
    have hc : lo.card≤n*n := by
      have HH := card_le_card (filter_subset (fun p : Fin n×Fin n => p.1<p.2) univ)
      simpa [lo,Fintype.card_prod] using HH
    have hLL := hL.trans (Nat.mul_le_mul_right _ hc)
    have he : n-1=(n-2)+1 := by omega
    rw [he,pow_succ]
    apply lt_of_le_of_lt hLL
    rw [show n*n*(M*M*B^(n-2))=B^(n-2)*(n*n*M*M) by ring]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos hB)
  have hdot : dot<B := by
    have hL : dot≤∑ _i : Fin n,M*M := by
      apply sum_le_sum
      intro i _
      exact Nat.mul_le_mul (hx i) (hy i)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hL
    have hNN : n≤n*n := by
      have := Nat.mul_le_mul_left n (show 1≤n by omega)
      simpa using this
    apply lt_of_le_of_lt (hL.trans (Nat.mul_le_mul_right _ hNN))
    simpa only [mul_assoc] using hb
  have hE : univ = (lo∪eqs)∪hi := by
    ext p
    simp only [mem_univ, true_iff, mem_union,lo,eqs,hi,mem_filter,true_and]
    exact or_assoc.mpr (lt_trichotomy p.1 p.2)
  have d1 : Disjoint lo eqs := by
    rw [disjoint_left]
    intro p hp hq
    exact (ne_of_lt (mem_filter.mp hp).2) (mem_filter.mp hq).2
  have d2 : Disjoint (lo∪eqs) hi := by
    rw [disjoint_left]
    intro p hp hq
    rcases mem_union.mp hp with hp | hp
    · exact (lt_asymm (mem_filter.mp hp).2) (mem_filter.mp hq).2
    · exact (ne_of_gt (mem_filter.mp hq).2) (mem_filter.mp hp).2
  have heqs : (∑ p ∈ eqs,f p)=dot*B^(n-1) := by
    unfold dot
    rw [sum_mul]
    apply sum_bij (fun p hp => p.1)
    · intro p hp
      exact mem_univ _
    · intro a ha b hb h
      have heqa := (mem_filter.mp ha).2
      have heqb := (mem_filter.mp hb).2
      exact Prod.ext h (heqa.symm.trans (h.trans heqb))
    · intro i hi
      exact ⟨(i,i),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    · intro p hp
      have hh := (mem_filter.mp hp).2
      have he : p.1.val+(n-1-p.2.val)=n-1 := by rw [← hh]; omega
      dsimp [f]
      rw [he,← hh]
  have hh : (∑ p ∈ hi,f p)=top*B^n := by
    unfold top
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    unfold f g
    have hlt := (mem_filter.mp hp).2
    have he : p.1.val+(n-1-p.2.val) = (p.1.val-p.2.val-1)+n := by
      change p.2.val<p.1.val at hlt
      omega
    rw [he,pow_add]
    ring
  have hmul : pack B x * packRev B y = (∑ p : Fin n×Fin n,f p) := by
    unfold pack packRev
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [univ_product_univ.symm,sum_product]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [pow_add]
    ring
  rw [hmul,hE,sum_union d2,sum_union d1,heqs,hh]
  change (low+dot*B^(n-1)+top*B^n)/B^(n-1)%B=dot
  have he : B^n = B * B^(n-1) := by
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ,mul_comm]
  rw [he,show low+dot*B^(n-1)+top*(B*B^(n-1)) =
     low+(dot+top*B)*B^(n-1) by ring]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB),Nat.div_eq_of_lt hlo,zero_add]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hdot]

def digit (B a i : ℕ) : ℕ := a / B^i % B

theorem pack_decode {B : ℕ} (_hB : 0<B) (n a : ℕ) :
    pack B (fun i : Fin n => digit B a i.val) = a % B^n := by
  induction n generalizing a with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    unfold pack
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    have hs : (∑ i : Fin n, digit B a (i.val+1)*B^(i.val+1)) =
        (∑ i : Fin n, digit B (a/B) i.val * B^i.val)*B := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [pow_succ,← mul_assoc]
      congr 1
      unfold digit
      rw [pow_succ,mul_comm _ B,← Nat.div_div_eq_div_mul]
    rw [hs,show (∑ i : Fin n, digit B (a/B) i.val*B^i.val) = pack B (fun i : Fin n => digit B (a/B) i.val) from rfl,ih]
    rw [show digit B a 0=a%B by simp [digit],pow_succ]
    have H := Nat.mod_add_div (a%(B^n*B)) B
    rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self,Nat.mul_comm B (a/B%B^n)] at H
    exact H

theorem packRev_decode {B : ℕ} (hB : 0<B) (n a : ℕ) :
    packRev B (fun i : Fin n => digit B a (n-1-i.val)) = a % B^n := by
  rw [← pack_decode hB]
  unfold packRev pack
  apply sum_bij (fun i _ => i.rev)
  · intro i _
    exact mem_univ _
  · intro i hi j hj h
    exact Fin.rev_involutive.injective h
  · intro i _
    exact ⟨i.rev,mem_univ _,Fin.rev_rev i⟩
  · intro i _
    have hr : i.rev.val=n-1-i.val := by
      simp only [Fin.val_rev]
      omega
    simp only [hr]

#print axioms dotDigit
#print axioms pack_decode
#print axioms packRev_decode

end AtlasPackedDot
