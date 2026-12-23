module

public import AtlasK4RealChamber
public import AtlasLoadingExists
public import AtlasLoadingRotation

@[expose] public section

namespace AtlasCovarianceLoadings
open AtlasGraphSym AtlasK4PolynomialOrbit AtlasK4RealChamber AtlasLoadingRotation Matrix Set
open scoped Matrix Topology

/-- Diagonal coordinates of all real six-factor Gram components compatible
with observed covariance and strictly positive uniqueness residual. -/
def loadingDiagonals (y : OffDiag Idx → ℝ) (t : Idx → ℝ) : Set (Idx → ℝ) :=
  {d | (∃ L : Matrix Idx (Fin 6) ℝ, L * Lᵀ = loadReal y + diagonal d) ∧
    ∀ i, 0 < t i - d i}

/-- Rank-six PSD components really have six-column real loadings. -/
theorem loading_of_rank_six (A : Matrix Idx Idx ℝ) (hp : A.PosSemidef)
    (hr : A.rank = 6) : ∃ L : Matrix Idx (Fin 6) ℝ, L * Lᵀ = A ∧ L.rank = 6 := by
  obtain ⟨L,hL,hrL⟩ := exists_rank_loading A hp
  let e : Fin 6 ≃ Fin A.rank := finCongr hr.symm
  let M : Matrix Idx (Fin 6) ℝ := L.submatrix id e
  have hm : M * Mᵀ = A := calc
    M * Mᵀ = L * Lᵀ := by
      ext i j
      simp only [Matrix.mul_apply,Matrix.transpose_apply,M,Matrix.submatrix_apply,id_eq]
      exact Equiv.sum_comp e (fun k => L i k * L j k)
    _ = A := hL
  exact ⟨M,hm,by rw [← Matrix.rank_self_mul_transpose M,hm,hr]⟩

/-- On the open covariance chamber, the physical six-factor decompositions
are exactly the counted PSD components, with loading ambiguity only orthogonal. -/
theorem covariance_twelve_loading_classes :
    ∃ V : Set ((OffDiag Idx → ℝ) × (Idx → ℝ)), IsOpen V ∧
      (AtlasK4RealChamber.center,fun _ => 13598513) ∈ V ∧
      ∀ w ∈ V, (loadReal w.1 + diagonal w.2).PosDef ∧
        (loadingDiagonals w.1 w.2).ncard = 12 ∧
        ∀ d ∈ loadingDiagonals w.1 w.2,
          (∀ i, 0 < w.2 i - d i) ∧
          ∀ L M : Matrix Idx (Fin 6) ℝ,
            L * Lᵀ = loadReal w.1 + diagonal d →
            M * Mᵀ = loadReal w.1 + diagonal d →
            L.rank = 6 ∧ M.rank = 6 ∧
              loadReal w.1 + diagonal w.2 = L * Lᵀ + diagonal (fun i => w.2 i - d i) ∧
              ∃ U : Matrix (Fin 6) (Fin 6) ℝ, M = L * U ∧ U * Uᵀ = 1 := by
  obtain ⟨_,_,_,V,hV,hc,_,h⟩ := open_covariance_exactly_twelve
  refine ⟨V,hV,hc,?_⟩
  intro w hw
  obtain ⟨hp,hcount,hr⟩ := h w hw
  have he : loadingDiagonals w.1 w.2 = covariancePSD w.1 w.2 := by
    ext d
    constructor
    · rintro ⟨⟨L,hL⟩,ht⟩
      refine ⟨⟨?_,?_⟩,ht⟩
      · rw [← hL]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose L
      · rw [← hL,Matrix.rank_self_mul_transpose]
        simpa using (Matrix.rank_le_card_width L)
    · intro hd
      obtain ⟨L,hL,_⟩ := loading_of_rank_six _ hd.1.1 (hr d hd).1
      exact ⟨⟨L,hL⟩,hd.2⟩
  refine ⟨hp,he ▸ hcount,?_⟩
  intro d hd
  have hd' : d ∈ covariancePSD w.1 w.2 := he ▸ hd
  obtain ⟨r6,hpos,hfac⟩ := hr d hd'
  refine ⟨hpos,?_⟩
  intro L M hL hM
  have hLr : L.rank = 6 := by rw [← Matrix.rank_self_mul_transpose L,hL,r6]
  have hMr : M.rank = 6 := by rw [← Matrix.rank_self_mul_transpose M,hM,r6]
  exact ⟨hLr,hMr,by rw [hL,hfac],(gram_eq_iff_orthogonal L M (by simpa using hLr) (by simpa using hMr)).mp
    (hL.trans hM.symm)⟩

#print axioms covariance_twelve_loading_classes
end AtlasCovarianceLoadings
