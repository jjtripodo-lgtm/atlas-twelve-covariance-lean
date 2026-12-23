module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace AtlasGraph

variable {R : Type*} [CommRing R] {V W : Type*}
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

def graph (f : V →ₗ[R] W) : Submodule R (V × W) where
  carrier := {p | p.2 = f p.1}
  zero_mem' := by simp
  add_mem' := by intro p q hp hq; change p.2 = f p.1 at hp; change q.2 = f q.1 at hq; simp [hp,hq]
  smul_mem' := by intro c p hp; change p.2 = f p.1 at hp; simp [hp]

@[simp] theorem mem_graph {f : V →ₗ[R] W} {p : V × W} :
    p ∈ graph f ↔ p.2 = f p.1 := Iff.rfl

def graphMeetKer (f g : V →ₗ[R] W) :
    ((graph f) ⊓ (graph g) : Submodule R (V × W)) ≃ₗ[R] LinearMap.ker (f - g) where
  toFun p := ⟨p.val.1, by
    have hp : p.val.2 = f p.val.1 := (mem_graph.mp p.property.1)
    have hq : p.val.2 = g p.val.1 := (mem_graph.mp p.property.2)
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hp.symm.trans hq))⟩
  invFun x := ⟨(x.val,f x.val), by
    refine ⟨rfl, ?_⟩
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl ((mem_graph.mp p.property.1).symm)
  right_inv x := rfl
  map_add' p q := rfl
  map_smul' c p := rfl

def graphTranslation (f : V →ₗ[R] W) : (V × W) ≃ₗ[R] (V × W) where
  toFun p := (p.1,p.2 + f p.1)
  invFun p := (p.1,p.2 - f p.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Prod.ext rfl (sub_add_cancel _ _)
  map_add' p q := by
    apply Prod.ext
    · rfl
    · change (p.2 + q.2) + f (p.1 + q.1) = (p.2+f p.1) + (q.2+f q.1)
      rw [map_add, add_add_add_comm]
  map_smul' r p := by
    apply Prod.ext
    · rfl
    · change (r • p.2) + f (r • p.1) = r • (p.2 + f p.1)
      rw [map_smul, smul_add]

theorem translated_graph_membership (f g : V →ₗ[R] W) (p : V × W) :
    graphTranslation f p ∈ graph (g + f) ↔ p ∈ graph g := by
  change p.2 + f p.1 = g p.1 + f p.1 ↔ p.2 = g p.1
  exact ⟨add_right_cancel, fun h => congrArg (· + f p.1) h⟩

theorem graph_symplectic_iff (f : V →ₗ[R] Module.Dual R V) :
    (∀ (p q : V × Module.Dual R V), p ∈ graph f → q ∈ graph f →
      p.2 q.1 - q.2 p.1 = 0) ↔ ∀ x y : V, f x y = f y x := by
  constructor
  · intro h x y
    exact sub_eq_zero.mp (h (x,f x) (y,f y) rfl rfl)
  · intro h p q hp hq
    rw [mem_graph.mp hp, mem_graph.mp hq, h, sub_self]

theorem graph_orthogonal_iff (f : V →ₗ[R] Module.Dual R V) :
    (∀ (p q : V × Module.Dual R V), p ∈ graph f → q ∈ graph f →
      p.2 q.1 + q.2 p.1 = 0) ↔ ∀ x y : V, f x y + f y x = 0 := by
  constructor
  · intro h x y
    exact h (x,f x) (y,f y) rfl rfl
  · intro h p q hp hq
    rw [mem_graph.mp hp, mem_graph.mp hq]
    exact h p.1 q.1

variable {K : Type*} [Field K] {V' W' : Type*}
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

theorem graphMeetFinrank (f g : V' →ₗ[K] W') :
    Module.finrank K ((graph f) ⊓ (graph g) : Submodule K (V' × W')) =
      Module.finrank K (LinearMap.ker (f - g)) :=
  (graphMeetKer f g).finrank_eq

theorem matrixGraphNullity {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    (A + B).rank +
      Module.finrank K ((graph (Matrix.toLin' A)) ⊓ (graph (-Matrix.toLin' B)) :
        Submodule K ((Fin n → K) × (Fin n → K))) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (A + B).mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at h
  rw [graphMeetFinrank, sub_neg_eq_add, ← map_add]
  rw [Matrix.toLin'_apply', Matrix.rank]
  exact h

theorem matrixGraphRankIncidence {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) {k : ℕ}
    (hk : k ≤ n) :
    (A + B).rank ≤ n - k ↔
      k ≤ Module.finrank K ((graph (Matrix.toLin' A)) ⊓ (graph (-Matrix.toLin' B)) :
        Submodule K ((Fin n → K) × (Fin n → K))) := by
  have h := matrixGraphNullity A B
  omega


def vertical : Submodule R (V × W) := LinearMap.ker (LinearMap.fst R V W)

@[simp] theorem mem_vertical {p : V × W} :
    p ∈ (vertical : Submodule R (V × W)) ↔ p.1 = 0 := Iff.rfl

theorem graph_isCompl_vertical (f : V →ₗ[R] W) : IsCompl (graph f) vertical := by
  apply IsCompl.of_eq
  · apply disjoint_iff.mp
    rw [Submodule.disjoint_def]
    intro p hp hv
    have h1 := mem_vertical.mp hv
    have h2 := mem_graph.mp hp
    exact Prod.ext h1 (by rw [h2, h1, map_zero]; rfl)
  · apply top_unique
    intro p hp
    apply Submodule.mem_sup.mpr
    refine ⟨(p.1, f p.1), rfl, (0, p.2 - f p.1), rfl, ?_⟩
    apply Prod.ext
    · exact add_zero _
    · change f p.1 + (p.2 - f p.1) = p.2
      rw [add_comm, sub_add_cancel]

def firstOnSubmodule (L : Submodule R (V × W)) : L →ₗ[R] V :=
  (LinearMap.fst R V W).comp L.subtype

theorem firstOnSubmodule_bijective (L : Submodule R (V × W))
    (h : IsCompl L vertical) : Function.Bijective (firstOnSubmodule L) := by
  constructor
  · intro p q heq
    apply Subtype.ext
    have hdiff : (p : V × W) - (q : V × W) ∈ L := L.sub_mem p.property q.property
    have hv : (p : V × W) - (q : V × W) ∈ (vertical : Submodule R (V × W)) := by
      change (p : V × W).1 = (q : V × W).1 at heq
      exact mem_vertical.mpr (sub_eq_zero.mpr heq)
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp h.disjoint _ hdiff hv)
  · intro x
    have hm : (x, (0 : W)) ∈ L ⊔ (vertical : Submodule R (V × W)) := by
      rw [h.sup_eq_top]
      trivial
    obtain ⟨p, hp, q, hq, heq⟩ := Submodule.mem_sup.mp hm
    have h1 := congrArg Prod.fst heq
    change p.1 + q.1 = x at h1
    rw [mem_vertical.mp hq, add_zero] at h1
    exact ⟨⟨p,hp⟩,h1⟩

noncomputable def firstOnSubmoduleEquiv (L : Submodule R (V × W))
    (h : IsCompl L vertical) : L ≃ₗ[R] V :=
  LinearEquiv.ofBijective (firstOnSubmodule L) (firstOnSubmodule_bijective L h)

noncomputable def graphCoordinate (L : Submodule R (V × W))
    (h : IsCompl L vertical) : V →ₗ[R] W :=
  (LinearMap.snd R V W).comp (L.subtype.comp (firstOnSubmoduleEquiv L h).symm.toLinearMap)

theorem graph_graphCoordinate (L : Submodule R (V × W))
    (h : IsCompl L vertical) : graph (graphCoordinate L h) = L := by
  ext p
  change p.2 = ((firstOnSubmoduleEquiv L h).symm p.1 : V × W).2 ↔ p ∈ L
  have hfirst : (((firstOnSubmoduleEquiv L h).symm p.1 : L) : V × W).1 = p.1 :=
    (firstOnSubmoduleEquiv L h).apply_symm_apply p.1
  constructor
  · intro hsecond
    have heq : p = ((firstOnSubmoduleEquiv L h).symm p.1 : V × W) :=
      Prod.ext hfirst.symm hsecond
    rw [heq]
    exact ((firstOnSubmoduleEquiv L h).symm p.1).property
  · intro hp
    have hback : (firstOnSubmoduleEquiv L h).symm p.1 = (⟨p, hp⟩ : L) :=
      (firstOnSubmoduleEquiv L h).symm_apply_apply ⟨p,hp⟩
    rw [hback]

theorem graph_injective : Function.Injective (graph : (V →ₗ[R] W) → Submodule R (V × W)) := by
  intro f g h
  ext x
  have hp : (x, f x) ∈ graph f := rfl
  rw [h] at hp
  exact mem_graph.mp hp

theorem isCompl_vertical_iff_graph (L : Submodule R (V × W)) :
    IsCompl L vertical ↔ ∃! f : V →ₗ[R] W, graph f = L := by
  constructor
  · intro h
    refine ⟨graphCoordinate L h, graph_graphCoordinate L h, ?_⟩
    intro f hf
    exact graph_injective (hf.trans (graph_graphCoordinate L h).symm)
  · rintro ⟨f, hf, -⟩
    rw [← hf]
    exact graph_isCompl_vertical f

theorem matrixGraphRankExact {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) {k : ℕ}
    (hk : k ≤ n) :
    (A + B).rank = n - k ↔
      k = Module.finrank K ((graph (Matrix.toLin' A)) ⊓ (graph (-Matrix.toLin' B)) :
        Submodule K ((Fin n → K) × (Fin n → K))) := by
  have h := matrixGraphNullity A B
  omega


theorem graphTranslation_preserves_alternating
    (f : V →ₗ[R] Module.Dual R V) (hf : ∀ x y, f x y = f y x)
    (p q : V × Module.Dual R V) :
    (graphTranslation f p).2 (graphTranslation f q).1 -
      (graphTranslation f q).2 (graphTranslation f p).1 = p.2 q.1 - q.2 p.1 := by
  change (p.2 + f p.1) q.1 - (q.2 + f q.1) p.1 = _
  rw [LinearMap.add_apply, LinearMap.add_apply, hf p.1 q.1]
  abel

theorem graphTranslation_preserves_symmetric
    (f : V →ₗ[R] Module.Dual R V) (hf : ∀ x y, f x y + f y x = 0)
    (p q : V × Module.Dual R V) :
    (graphTranslation f p).2 (graphTranslation f q).1 +
      (graphTranslation f q).2 (graphTranslation f p).1 = p.2 q.1 + q.2 p.1 := by
  change (p.2 + f p.1) q.1 + (q.2 + f q.1) p.1 = _
  rw [LinearMap.add_apply, LinearMap.add_apply, add_add_add_comm, hf p.1 q.1, add_zero]


def planeGraphResidual (L : Submodule R (V × W)) (f : V →ₗ[R] W) : L →ₗ[R] W :=
  (LinearMap.snd R V W).comp L.subtype - f.comp (firstOnSubmodule L)

def planeGraphMeetKer (L : Submodule R (V × W)) (f : V →ₗ[R] W) :
    ((L ⊓ graph f : Submodule R (V × W))) ≃ₗ[R] LinearMap.ker (planeGraphResidual L f) where
  toFun x := ⟨⟨x.val, x.property.1⟩, by
    apply LinearMap.mem_ker.mpr
    change x.val.2 - f x.val.1 = 0
    exact sub_eq_zero.mpr (mem_graph.mp x.property.2)⟩
  invFun x := ⟨x.val.val, ⟨x.val.property, by
    apply mem_graph.mpr
    have hx := LinearMap.mem_ker.mp x.property
    change x.val.val.2 - f x.val.val.1 = 0 at hx
    exact sub_eq_zero.mp hx⟩⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' c x := rfl

theorem planeGraphNullity (L : Submodule K (V' × W')) [Module.Finite K L]
    (f : V' →ₗ[K] W') :
    Module.finrank K (LinearMap.range (planeGraphResidual L f)) +
      Module.finrank K ((L ⊓ graph f : Submodule K (V' × W'))) = Module.finrank K L := by
  rw [(planeGraphMeetKer L f).finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem planeGraphRankIncidence (L : Submodule K (V' × W')) [Module.Finite K L]
    (f : V' →ₗ[K] W') {k : ℕ} (hk : k ≤ Module.finrank K L) :
    Module.finrank K (LinearMap.range (planeGraphResidual L f)) ≤ Module.finrank K L - k ↔
      k ≤ Module.finrank K ((L ⊓ graph f : Submodule K (V' × W'))) := by
  have h := planeGraphNullity L f
  omega

theorem graphChartChange (e : (V × W) ≃ₗ[R] (V × W)) (f : V →ₗ[R] W)
    (h : Function.Bijective (fun x : V => (e (x, f x)).1)) :
    ∃! g : V →ₗ[R] W, (graph f).map e.toLinearMap = graph g := by
  let fg : V →ₗ[R] V :=
    (LinearMap.fst R V W).comp (e.toLinearMap.comp ((LinearMap.id : V →ₗ[R] V).prod f))
  let sg : V →ₗ[R] W :=
    (LinearMap.snd R V W).comp (e.toLinearMap.comp ((LinearMap.id : V →ₗ[R] V).prod f))
  let E := LinearEquiv.ofBijective fg h
  let g := sg.comp E.symm.toLinearMap
  have heq : (graph f).map e.toLinearMap = graph g := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, heq⟩ := Submodule.mem_map.mp hp
      have hq' := mem_graph.mp hq
      have hq'' : q = (q.1, f q.1) := Prod.ext rfl hq'
      have hp' : p = e (q.1,f q.1) := by
        rw [← hq'']
        exact heq.symm
      apply mem_graph.mpr
      rw [hp']
      change sg q.1 = sg (E.symm (E q.1))
      rw [E.symm_apply_apply]
    · intro hp
      apply Submodule.mem_map.mpr
      refine ⟨(E.symm p.1, f (E.symm p.1)), rfl, ?_⟩
      apply Prod.ext
      · exact E.apply_symm_apply p.1
      · exact (mem_graph.mp hp).symm
  exact ⟨g, heq, fun g' hg' => graph_injective (hg'.symm.trans heq)⟩

theorem exists_graph_disjoint_of_finrank
    (L : Submodule K (V' × W')) [Module.Finite K L] [Module.Finite K W']
    (hdim : Module.finrank K L = Module.finrank K W') :
    ∃ f : V' →ₗ[K] W', Disjoint L (graph f) := by
  let F := firstOnSubmodule L
  let S := (LinearMap.snd K V' W').comp L.subtype
  let K₀ := LinearMap.ker F
  let S₀ : K₀ →ₗ[K] W' := S.comp K₀.subtype
  have hi : Function.Injective S₀ := by
    intro x y heq
    apply Subtype.ext
    apply Subtype.ext
    have hx := LinearMap.mem_ker.mp x.property
    have hy := LinearMap.mem_ker.mp y.property
    change x.val.val.1 = 0 at hx
    change y.val.val.1 = 0 at hy
    change x.val.val.2 = y.val.val.2 at heq
    exact Prod.ext (hx.trans hy.symm) heq
  let T₀ := LinearMap.range S₀
  let s₀ : K₀ ≃ₗ[K] T₀ := LinearEquiv.ofInjective S₀ hi
  obtain ⟨K₁, hk⟩ := K₀.exists_isCompl
  obtain ⟨T₁, ht⟩ := T₀.exists_isCompl
  have : Module.Free K K₀ := Module.Free.of_divisionRing K K₀
  have : Module.Free K K₁ := Module.Free.of_divisionRing K K₁
  have : Module.Free K T₀ := Module.Free.of_divisionRing K T₀
  have : Module.Free K T₁ := Module.Free.of_divisionRing K T₁
  have hd₁ : Module.finrank K K₁ = Module.finrank K T₁ := by
    have h₁ := (Submodule.prodEquivOfIsCompl K₀ K₁ hk).finrank_eq
    have h₂ := (Submodule.prodEquivOfIsCompl T₀ T₁ ht).finrank_eq
    have h₀ := s₀.finrank_eq
    rw [Module.finrank_prod] at h₁ h₂
    omega
  let s₁ : K₁ ≃ₗ[K] T₁ := LinearEquiv.ofFinrankEq _ _ hd₁
  let H : L ≃ₗ[K] W' :=
    (Submodule.prodEquivOfIsCompl K₀ K₁ hk).symm ≪≫ₗ
      (LinearEquiv.prodCongr s₀ s₁) ≪≫ₗ Submodule.prodEquivOfIsCompl T₀ T₁ ht
  have hH (x : K₀) : H x.val = S x.val := by
    change (Submodule.prodEquivOfIsCompl T₀ T₁ ht)
      (LinearEquiv.prodCongr s₀ s₁ ((Submodule.prodEquivOfIsCompl K₀ K₁ hk).symm x.val)) = _
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    change (Submodule.prodEquivOfIsCompl T₀ T₁ ht) (s₀ x, s₁ 0) = _
    rw [map_zero, Submodule.coe_prodEquivOfIsCompl']
    simp only [Submodule.coe_zero, add_zero]
    rfl
  let D := S - H.toLinearMap
  have hker : K₀ ≤ LinearMap.ker D := by
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hH ⟨x,hx⟩).symm)
  let d₀ := K₀.liftQ D hker
  let d₁ : LinearMap.range F →ₗ[K] W' := d₀.comp F.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f, hf⟩ := LinearMap.exists_extend d₁
  have hfF (x : L) : f (F x) = D x := by
    let y : LinearMap.range F := ⟨F x, ⟨x,rfl⟩⟩
    have hy := congrArg (fun z : LinearMap.range F →ₗ[K] W' => z y) hf
    change f (F x) = d₀ (F.quotKerEquivRange.symm y) at hy
    rw [F.quotKerEquivRange_symm_apply_image x y.property] at hy
    exact hy
  refine ⟨f, Submodule.disjoint_def.mpr ?_⟩
  intro x hx hxf
  let y : L := ⟨x,hx⟩
  have h₁ : S y = f (F y) := mem_graph.mp hxf
  have h₂ : f (F y) = S y - H y := hfF y
  have hh : H y = 0 := by
    have hm : S y - H y = S y - 0 := by
      rw [sub_zero]
      exact (h₁.trans h₂).symm
    exact sub_right_inj.mp hm
  have hy : y = 0 := H.injective (hh.trans H.map_zero.symm)
  exact congrArg Subtype.val hy

end AtlasGraph
#print axioms AtlasGraph.planeGraphMeetKer
#print axioms AtlasGraph.planeGraphRankIncidence
#print axioms AtlasGraph.graphChartChange
#print axioms AtlasGraph.exists_graph_disjoint_of_finrank
#print axioms AtlasGraph.graph_isCompl_vertical
#print axioms AtlasGraph.firstOnSubmodule_bijective
#print axioms AtlasGraph.graph_graphCoordinate
#print axioms AtlasGraph.isCompl_vertical_iff_graph
#print axioms AtlasGraph.matrixGraphRankExact
#print axioms AtlasGraph.matrixGraphRankIncidence
#print axioms AtlasGraph.graphTranslation_preserves_alternating
#print axioms AtlasGraph.graphTranslation_preserves_symmetric
