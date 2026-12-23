module

public import AtlasDiagonalProjectiveBoundary

@[expose] public section

namespace AtlasGraphSym
open Matrix Algebra Cardinal
variable {K : Type} [Field K]

section Local
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Before normalization, the projective tape has first coordinate diag(s) and
second coordinate F diag(s)+diag(t). Its range really is the normalized plane. -/
theorem boundary_homogeneous_range (A : Matrix α α K) (B : Matrix α β K)
    (C : Matrix β α K) (D : Matrix β β K)
    (s t : α ⊕ β → K) (hs : ∀ i, s (.inl i) ≠ 0)
    (hz : ∀ i, s (.inr i) = 0) (ht : ∀ i, t (.inr i) ≠ 0) :
    LinearMap.range ((diagonal s).mulVecLin.prod
      (fromBlocks A B C D * diagonal s + diagonal t).mulVecLin) =
      LinearMap.range (boundaryPlaneMap A C (fun i => t (.inl i) / s (.inl i))) := by
  obtain ⟨c,hc,hs',ht'⟩ := boundary_homogeneous_normalization s t hs hz ht
  let d (i : α) := t (.inl i) / s (.inl i)
  have hY : fromBlocks A B C D * diagonal s + diagonal t =
      boundaryResidual A C d * diagonal c := by
    rw [hs',ht', ← Matrix.mul_assoc, ← Matrix.add_mul, boundary_data_shear]
  rw [hY,hs',Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
  change LinearMap.range ((boundaryPlaneMap A C d).comp (diagonal c).mulVecLin) = _
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hc))

end Local

section Global
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Every nonzero homogeneous tape with at least one infinite coordinate admits
an ordering by a genuinely proper active subset. -/
theorem exists_homogeneous_boundary_order (n : ℕ) (hc : Fintype.card ι = n)
    (s t : ι → K) (hpair : ∀ i, s i = 0 → t i ≠ 0) (hinf : ∃ i, s i = 0) :
    ∃ (a : Fin n) (e : Fin a.val ⊕ Fin (n-a.val) ≃ ι),
      (∀ i, s (e (.inl i)) ≠ 0) ∧
      (∀ i, s (e (.inr i)) = 0) ∧ (∀ i, t (e (.inr i)) ≠ 0) := by
  classical
  let S : Set ι := {i | s i ≠ 0}
  let a := Fintype.card S
  have hcompl : Fintype.card ↥Sᶜ = n-a := by
    change Fintype.card {i // ¬ i ∈ S} = _
    rw [Fintype.card_subtype_compl,hc]
  have hne : Nonempty ↥Sᶜ := by
    obtain ⟨i,hi⟩ := hinf
    exact ⟨⟨i,by simpa [S] using hi⟩⟩
  have ha : a < n := by
    have h := Fintype.card_pos_iff.mpr hne
    rw [hcompl] at h
    omega
  let ea : Fin a ≃ S := (Fintype.equivFin _).symm
  let eb : Fin (n-a) ≃ ↥Sᶜ := (Fintype.equivFinOfCardEq hcompl).symm
  let e := (Equiv.sumCongr ea eb).trans (Equiv.Set.sumCompl S)
  refine ⟨⟨a,ha⟩, e, fun i => (ea i).property, ?_, ?_⟩
  · intro i
    change s (eb i).val = 0
    by_contra h
    exact (eb i).property h
  · intro i
    change t (eb i).val ≠ 0
    apply hpair
    by_contra h
    exact (eb i).property h

/-- The same nonzero observed polynomial excludes all raw homogeneous
representatives in any proper boundary ordering, at the critical triangular size. -/
theorem homogeneous_projective_boundary_hypersurface (n k : ℕ)
    (hn : n = (k+1).choose 2) :
    ∃ p : MvPolynomial (OffDiag ι) K, p ≠ 0 ∧
      ∀ (a : Fin n) (e : Fin a.val ⊕ Fin (n-a.val) ≃ ι)
        (M : Matrix ι ι K) (hs : M.IsSymm)
        (s t : (Fin a.val ⊕ Fin (n-a.val)) → K),
        (∀ i, s (.inl i) ≠ 0) → (∀ i, s (.inr i) = 0) → (∀ i, t (.inr i) ≠ 0) →
        k ≤ Module.finrank K (LinearMap.range ((diagonal s).mulVecLin.prod
          (M.submatrix e e * diagonal s + diagonal t).mulVecLin) ⊓ AtlasGraph.graph 0 :
            Submodule K (((Fin a.val ⊕ Fin (n-a.val)) → K) ×
              ((Fin a.val ⊕ Fin (n-a.val)) → K))) →
        MvPolynomial.eval (offDiagData M hs) p = 0 := by
  obtain ⟨p,hp,he⟩ := all_projective_boundary_plane_hypersurface (K := K) (ι := ι) n k hn
  refine ⟨p,hp,?_⟩
  intro a e M hs s t hsa hz ht h
  rw [← fromBlocks_toBlocks (M.submatrix e e), boundary_homogeneous_range _ _ _ _ s t hsa hz ht] at h
  exact he a e M hs _ h

end Global
end AtlasGraphSym
#print axioms AtlasGraphSym.boundary_homogeneous_range
#print axioms AtlasGraphSym.exists_homogeneous_boundary_order
#print axioms AtlasGraphSym.homogeneous_projective_boundary_hypersurface
