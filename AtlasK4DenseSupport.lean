module

public import AtlasK4DenseSources
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace AtlasK4DenseSources

theorem core_keys_nodup : ∀ i : Fin k, ((core i).map Prod.fst).Nodup := by decide +kernel

def fixtureSupport (i : Fin k) (p : ℕ × ℕ) : Bool :=
  decide ((p.1 &&& ((src i).1 &&& (src i).2)) = p.1)

theorem core_supported : ∀ i : Fin k, (core i).all (fixtureSupport i) := by decide +kernel

theorem key_common (i : Fin k) (p : ℕ × ℕ) (hp : p ∈ core i) :
    p.1 &&& ((src i).1 &&& (src i).2) = p.1 := by
  have h := (List.all_eq_true.mp (core_supported i)) p hp
  simpa [fixtureSupport] using h

theorem unique_key {α β : Type*} {l : List (α × β)}
    (h : (l.map Prod.fst).Nodup) {x y : α × β} (hx : x ∈ l) (hy : y ∈ l)
    (k : x.1 = y.1) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.mem_cons] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨y,hy,k.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨x,hx,k⟩))
    · exact ih h.2 hx hy

theorem find_core_exact (i : Fin k) (j : Fin 128)
    (hin : dm i j &&& (src i).1 = dm i j) :
    (core i).find? (fun q => q.1 == dm i j) = some (dm i j,residue i j) := by
  have h := (checked i j).2
  rw [ite_eq_left hin] at h
  have hp : (dm i j,residue i j) ∈ core i := List.mem_of_getElem? h.1
  cases e : (core i).find? (fun q => q.1 == dm i j) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp e) _ hp (by simp))
  | some p =>
    have hp' := List.mem_of_find?_eq_some e
    have hk : p.1 = dm i j := beq_iff_eq.mp
      (List.find?_some (p := fun q : ℕ × ℕ => q.1 == dm i j) e)
    rw [unique_key (core_keys_nodup i) hp' hp hk]

#print axioms find_core_exact
end AtlasK4DenseSources
