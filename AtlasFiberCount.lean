module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Finite

@[expose] public section

namespace AtlasFiber
open Set Filter
open scoped Topology
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

def fiber (S : Set X) (f : X → Y) (v : Y) : Set X :=
  {x ∈ S | f x = v}

/-- The local output of a branch theorem, with a fixed source chart. -/
def LocalSheet (S : Set X) (f : X → Y) (v : Y) (a : X) : Prop :=
  ∃ U : Set X, ∃ b : Y → X, IsOpen U ∧ a ∈ U ∧ b v = a ∧ ContinuousAt b v ∧
    ∀ᶠ w in 𝓝 v, b w ∈ fiber S f w ∧
      ∀ x, x ∈ U → x ∈ fiber S f w → x = b w

/-- Finite regular sheets of a continuous map on a compact hull give
a local bijection of entire fibers, including when the base fiber is empty. -/
theorem eventually_full_fiber_equiv (S : Set X) (f : X → Y) (v : Y)
    (hS : IsCompact S) (hf : Continuous f) (hfin : (fiber S f v).Finite)
    (hl : ∀ a ∈ fiber S f v, LocalSheet S f v a) :
    ∀ᶠ w in 𝓝 v, Nonempty (fiber S f v ≃ fiber S f w) := by
  classical
  let R := fiber S f v
  let _ : Finite R := hfin
  obtain ⟨V,hV,hsep⟩ := hfin.t2_separation
  have hh (a : R) := hl a.val a.property
  choose U b ho ha hbase hc hbranch using hh
  let W : R → Set X := fun a => U a ∩ V a.val
  let cover : Set X := ⋃ a : R, W a
  have hcov : IsOpen cover := isOpen_iUnion fun a => (ho a).inter (hV a.val).2
  have hpoint (a : R) : a.val ∈ W a := ⟨ha a,(hV a.val).1⟩
  have hfibCover : R ⊆ cover := fun a ha' => mem_iUnion.mpr ⟨⟨a,ha'⟩,hpoint ⟨a,ha'⟩⟩
  have hno : v ∉ f '' (S ∩ coverᶜ) := by
    rintro ⟨x, ⟨hxS,hxc⟩, hxv⟩
    exact hxc (hfibCover ⟨hxS,hxv⟩)
  have hclosed : IsClosed (f '' (S ∩ coverᶜ)) :=
    ((hS.inter_right hcov.isClosed_compl).image hf).isClosed
  have hAvoid : ∀ᶠ w in 𝓝 v, w ∉ f '' (S ∩ coverᶜ) :=
    hclosed.isOpen_compl.mem_nhds hno
  have hNeighborhood (a : R) : ∀ᶠ w in 𝓝 v, b a w ∈ W a := by
    have ho' : IsOpen (W a) := (ho a).inter (hV a.val).2
    have hn : W a ∈ 𝓝 (b a v) := by rw [hbase]; exact ho'.mem_nhds (hpoint a)
    exact (hc a).tendsto.eventually hn
  have hbAll : ∀ᶠ w in 𝓝 v, ∀ a : R, b a w ∈ W a ∧ b a w ∈ fiber S f w ∧
      ∀ x, x ∈ U a → x ∈ fiber S f w → x = b a w :=
    eventually_all.mpr fun a => (hNeighborhood a).and (hbranch a)
  filter_upwards [hAvoid,hbAll] with w hAvoid' hAll
  let F : R → fiber S f w := fun a => ⟨b a w,(hAll a).2.1⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · intro a d had
    apply Subtype.ext
    by_contra hn
    have hdis : Disjoint (V a.val) (V d.val) := hsep a.property d.property hn
    have eqv : b a w = b d w := congrArg Subtype.val had
    exact Set.disjoint_left.mp hdis (hAll a).1.2 (eqv ▸ (hAll d).1.2)
  · intro x
    have hxC : x.val ∈ cover := by
      by_contra hxc
      exact hAvoid' ⟨x.val,⟨x.property.1,hxc⟩,x.property.2⟩
    obtain ⟨a,haC⟩ := mem_iUnion.mp hxC
    exact ⟨a,Subtype.ext ((hAll a).2.2 x.val haC.1 x.property).symm⟩

theorem eventually_fiber_count (S : Set X) (f : X → Y) (v : Y)
    (hS : IsCompact S) (hf : Continuous f) (hfin : (fiber S f v).Finite)
    (hl : ∀ a ∈ fiber S f v, LocalSheet S f v a) :
    ∀ᶠ w in 𝓝 v, (fiber S f w).ncard = (fiber S f v).ncard :=
  (eventually_full_fiber_equiv S f v hS hf hfin hl).mono fun _ ⟨e⟩ =>
    (Set.ncard_congr' e).symm

/-- Restriction to the good-value locus is locally constant. It suffices
that the sheet and base-finiteness hypotheses hold at every value there. -/
theorem good_locus_fiber_count_locallyConstant (S : Set X) (f : X → Y)
    (G : Set Y) (hS : IsCompact S) (hf : Continuous f)
    (hh : ∀ v ∈ G, (fiber S f v).Finite ∧ ∀ a ∈ fiber S f v, LocalSheet S f v a) :
    IsLocallyConstant (fun v : G => (fiber S f v.val).ncard) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro v
  exact continuous_subtype_val.continuousAt.tendsto.eventually
    (eventually_fiber_count S f v.val hS hf (hh _ v.property).1 (hh _ v.property).2)

/-- Constant fiber count on any connected component of the good-value locus. -/
theorem good_locus_count_connectedComponent (S : Set X) (f : X → Y)
    (G : Set Y) (hS : IsCompact S) (hf : Continuous f)
    (hh : ∀ v ∈ G, (fiber S f v).Finite ∧ ∀ a ∈ fiber S f v, LocalSheet S f v a)
    {v w : G} (hvw : w ∈ connectedComponent v) :
    (fiber S f v.val).ncard = (fiber S f w.val).ncard :=
  (good_locus_fiber_count_locallyConstant S f G hS hf hh).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent hvw

#print axioms eventually_full_fiber_equiv
#print axioms good_locus_fiber_count_locallyConstant
#print axioms good_locus_count_connectedComponent

/-- Compactness and the local uniqueness portions of the sheets already
imply finite base fiber; no separately assumed global degree bound is needed. -/
theorem finite_fiber_of_localSheets (S : Set X) (f : X → Y) (v : Y)
    (hS : IsCompact S) (hf : Continuous f)
    (hl : ∀ a ∈ fiber S f v, LocalSheet S f v a) :
    (fiber S f v).Finite := by
  have hCompact : IsCompact (fiber S f v) :=
    hS.inter_right (isClosed_eq hf continuous_const)
  apply hCompact.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro a ha
  obtain ⟨U,b,hU,hUa,hb,_,hbr⟩ := hl a ha
  refine ⟨U,hU,?_⟩
  ext x
  simp only [mem_inter_iff,mem_singleton_iff]
  constructor
  · exact fun ⟨hxU,hx⟩ => (hbr.self_of_nhds.2 x hxU hx).trans hb
  · rintro rfl
    exact ⟨hUa,ha⟩

/-- Output shape of a parameterized local graph, such as the exact-rank
Schur graph restricted to a region where branch points are feasible. -/
theorem localSheet_of_productGraph {O M : Type*} [TopologicalSpace O]
    [TopologicalSpace M] (S : Set (O × M)) (u : O × M) (ψ : O → M)
    (hψ : ψ u.1 = u.2) (hc : ContinuousAt ψ u.1)
    (hbranch : ∀ᶠ x in 𝓝 u.1, (x,ψ x) ∈ S)
    (hgraph : ∀ᶠ z in 𝓝 u, z ∈ S → ψ z.1 = z.2) :
    LocalSheet S Prod.fst u.1 u := by
  obtain ⟨U,hsub,hU,hUa⟩ := mem_nhds_iff.mp hgraph
  let b : O → O × M := fun z => (z,ψ z)
  refine ⟨U,b,hU,hUa,Prod.ext rfl hψ,continuousAt_id.prodMk hc,?_⟩
  filter_upwards [hbranch] with x hx
  refine ⟨⟨hx,rfl⟩,?_⟩
  intro z hzU hz
  exact Prod.ext hz.2 ((hsub hzU hz.1).symm.trans (congrArg ψ hz.2))

theorem good_locus_count_component_of_localSheets (S : Set X) (f : X → Y)
    (G : Set Y) (hS : IsCompact S) (hf : Continuous f)
    (hl : ∀ v ∈ G, ∀ a ∈ fiber S f v, LocalSheet S f v a)
    {v w : G} (hvw : w ∈ connectedComponent v) :
    (fiber S f v.val).ncard = (fiber S f w.val).ncard :=
  good_locus_count_connectedComponent S f G hS hf
    (fun v hv => ⟨finite_fiber_of_localSheets S f v hS hf (hl v hv),hl v hv⟩) hvw

#print axioms finite_fiber_of_localSheets
#print axioms localSheet_of_productGraph
#print axioms good_locus_count_component_of_localSheets

end AtlasFiber
