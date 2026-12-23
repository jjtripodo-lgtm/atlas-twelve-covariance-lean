module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace AtlasLocal

variable {K O M C : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup O] [NormedSpace K O] [CompleteSpace O]
  [NormedAddCommGroup M] [NormedSpace K M] [CompleteSpace M]
  [NormedAddCommGroup C] [NormedSpace K C]

/-- Lower-triangular derivative of `(observed, constraint)`. -/
def liftedEquiv (A : O →L[K] C) (B : M ≃L[K] C) : (O × M) ≃L[K] (O × C) :=
  (ContinuousLinearEquiv.refl K O).skewProd B A

omit [CompleteSpace O] [CompleteSpace M] in
theorem lifted_derivative
    {f : O × M → C} {u : O × M} {A : O →L[K] C} {B : M ≃L[K] C}
    (hd : HasStrictFDerivAt f (A.coprod (B : M →L[K] C)) u) :
    HasStrictFDerivAt (fun z => (z.1, f z))
      (liftedEquiv A B : (O × M) →L[K] (O × C)) u := by
  have he : (liftedEquiv A B : (O × M) →L[K] (O × C)) =
      (ContinuousLinearMap.fst K O M).prod (A.coprod (B : M →L[K] C)) := by
    apply ContinuousLinearMap.ext
    intro z
    simp [liftedEquiv, add_comm]
  rw [he]
  exact hasStrictFDerivAt_fst.prodMk hd

/-- The level set through the base point is locally exactly one graph over observations. -/
theorem local_branch
    {f : O × M → C} {u : O × M} {A : O →L[K] C} {B : M ≃L[K] C}
    (hd : HasStrictFDerivAt f (A.coprod (B : M →L[K] C)) u) :
    ∃ ψ : O → M, ψ u.1 = u.2 ∧
      HasStrictFDerivAt ψ (-((B.symm : C →L[K] M).comp A)) u.1 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u) ∧
      (∀ᶠ z in 𝓝 u, f z = f u ↔ ψ z.1 = z.2) := by
  let F : O × M → O × C := fun z => (z.1, f z)
  let e := liftedEquiv A B
  have hf : HasStrictFDerivAt F (e : (O × M) →L[K] (O × C)) u := lifted_derivative hd
  let g : O × C → O × M := hf.localInverse F e u
  let j : O → O × C := fun x => (x, f u)
  let ψ : O → M := fun x => (g (j x)).2
  have hj : HasStrictFDerivAt j (ContinuousLinearMap.inl K O C) u.1 := by
    simpa [j, ContinuousLinearMap.inl] using
      (hasStrictFDerivAt_id u.1).prodMk (hasStrictFDerivAt_const (f u) u.1)
  have hgu : g (j u.1) = u := hf.localInverse_apply_image
  have hdt : HasStrictFDerivAt ψ
      ((ContinuousLinearMap.snd K O M).comp
        ((e.symm : (O × C) →L[K] (O × M)).comp (ContinuousLinearMap.inl K O C))) u.1 := by
    exact (hf.to_localInverse.comp u.1 hj).snd
  have hde : ((ContinuousLinearMap.snd K O M).comp
      ((e.symm : (O × C) →L[K] (O × M)).comp (ContinuousLinearMap.inl K O C))) =
      -((B.symm : C →L[K] M).comp A) := by
    ext x
    simp [e, liftedEquiv]
  rw [hde] at hdt
  have hright : ∀ᶠ x in 𝓝 u.1, F (g (j x)) = j x :=
    hj.continuousAt.tendsto.eventually hf.eventually_right_inverse
  have hsol : ∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u := by
    filter_upwards [hright] with x hx
    have hfirst : (g (j x)).1 = x := congrArg Prod.fst hx
    have hsecond : f (g (j x)) = f u := congrArg Prod.snd hx
    have hp : (x, ψ x) = g (j x) := Prod.ext hfirst.symm rfl
    rw [hp]
    exact hsecond
  have hleft : ∀ᶠ z in 𝓝 u, g (F z) = z := hf.eventually_left_inverse
  have hsol' : ∀ᶠ z in 𝓝 u, f (z.1, ψ z.1) = f u :=
    continuous_fst.continuousAt.tendsto.eventually hsol
  refine ⟨ψ, congrArg Prod.snd hgu, hdt, hsol, ?_⟩
  filter_upwards [hleft, hsol'] with z hz hzs
  constructor
  · intro h
    have hF : F z = j z.1 := Prod.ext rfl h
    rw [hF] at hz
    exact congrArg Prod.snd hz
  · intro h
    rw [h] at hzs
    exact hzs

#print axioms lifted_derivative
#print axioms local_branch


/-- Two regular solutions at the same observed point persist as distinct solutions,
even imposing any open side constraints containing the respective base points. -/
theorem two_branches_persist
    {f : O × M → C} {x₀ : O} {y₀ y₁ : M}
    {A₀ A₁ : O →L[K] C} {B₀ B₁ : M ≃L[K] C}
    {S₀ S₁ : Set (O × M)}
    (h₀ : HasStrictFDerivAt f (A₀.coprod (B₀ : M →L[K] C)) (x₀, y₀))
    (h₁ : HasStrictFDerivAt f (A₁.coprod (B₁ : M →L[K] C)) (x₀, y₁))
    (hlevel : f (x₀, y₀) = f (x₀, y₁)) (hdist : y₀ ≠ y₁)
    (o₀ : IsOpen S₀) (o₁ : IsOpen S₁)
    (s₀ : (x₀, y₀) ∈ S₀) (s₁ : (x₀, y₁) ∈ S₁) :
    ∀ᶠ x in 𝓝 x₀, ∃ z₀ z₁,
      z₀ ≠ z₁ ∧ (x, z₀) ∈ S₀ ∧ (x, z₁) ∈ S₁ ∧
      f (x, z₀) = f (x₀, y₀) ∧ f (x, z₁) = f (x₀, y₀) := by
  obtain ⟨ψ₀, e₀, d₀, v₀, _⟩ := local_branch h₀
  obtain ⟨ψ₁, e₁, d₁, v₁, _⟩ := local_branch h₁
  have c₀ := d₀.continuousAt
  have c₁ := d₁.continuousAt
  have hs₀ : ∀ᶠ x in 𝓝 x₀, (x, ψ₀ x) ∈ S₀ := by
    apply (continuousAt_id.prodMk c₀).tendsto.eventually
    change S₀ ∈ 𝓝 (x₀, ψ₀ x₀)
    rw [show ψ₀ x₀ = y₀ from e₀]
    exact o₀.mem_nhds s₀
  have hs₁ : ∀ᶠ x in 𝓝 x₀, (x, ψ₁ x) ∈ S₁ := by
    apply (continuousAt_id.prodMk c₁).tendsto.eventually
    change S₁ ∈ 𝓝 (x₀, ψ₁ x₀)
    rw [show ψ₁ x₀ = y₁ from e₁]
    exact o₁.mem_nhds s₁
  have hd : ∀ᶠ x in 𝓝 x₀, ψ₀ x ≠ ψ₁ x := by
    have hp : (ψ₀ x₀, ψ₁ x₀) ∈ {v : M × M | v.1 ≠ v.2} := by
      simpa only [Set.mem_ofPred_eq, e₀, e₁] using hdist
    have he : ∀ᶠ v in 𝓝 (ψ₀ x₀, ψ₁ x₀), v ∈ {v : M × M | v.1 ≠ v.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hp
    exact (c₀.prodMk c₁).tendsto.eventually he
  filter_upwards [hd, hs₀, hs₁, v₀, v₁] with x ex hS0 hS1 hV0 hV1
  exact ⟨ψ₀ x, ψ₁ x, ex, hS0, hS1, hV0, hV1.trans hlevel.symm⟩

#print axioms two_branches_persist

end AtlasLocal
