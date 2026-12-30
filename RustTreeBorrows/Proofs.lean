module
public import RustTreeBorrows.Semantics

@[expose] public section

namespace RustTreeBorrows

def splitState (xs : List UInt32) (m : Nat) : TbState :=
  ⟨xs, [⟨0, none, false, false, List.replicate xs.length .active⟩,
        ⟨1, some 0, false, false, rangePerms xs.length 0 m⟩,
        ⟨2, some 0, false, false, rangePerms xs.length m xs.length⟩], 3⟩

theorem split_exact (xs : List UInt32) (m : Nat) (hm : m ≤ xs.length) :
    (TbState.init xs).splitAtMut 0 m = .ok (splitState xs m, 1, 2) := by
  simp [TbState.splitAtMut, TbState.findNode, TbState.init, splitState, Nat.not_lt.mpr hm]

theorem split_wf (xs : List UInt32) (m : Nat) : (splitState xs m).WellFormed := by
  simp [TbState.WellFormed, splitState, rangePerms, List.nodup_cons]

theorem range_lookup (n lo hi k : Nat) (hk : k < n) :
    (rangePerms n lo hi)[k]? = some (if lo ≤ k ∧ k < hi then Perm.active else .disabled) := by
  have h : k < (rangePerms n lo hi).length := by simpa [rangePerms]
  rw [List.getElem?_eq_getElem h]
  simp [rangePerms]

theorem ranges_disjoint (n m k : Nat) (hk : k < n) :
    ¬ ((rangePerms n 0 m)[k]? = some Perm.active ∧
         (rangePerms n m n)[k]? = some Perm.active) := by
  rw [range_lookup n 0 m k hk, range_lookup n m n k hk]
  by_cases h : k < m
  · simp [Nat.not_le.mpr h]
  · simp [h]

/-- Compute the entire post-state, including all untouched indices. -/
theorem swap_exact (xs : List UInt32) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) :
    (TbState.init xs).swapDisjoint 0 i j =
      .ok (.init ((xs.set i xs[j]).set j xs[i])) := by
  have hj' : j < (xs.set i xs[j]).length := by simpa
  have gi : (TbState.init xs).values[i]? = some xs[i] := List.getElem?_eq_getElem hi
  have gj : (TbState.init xs).values[j]? = some xs[j] := List.getElem?_eq_getElem hj
  simp only [TbState.swapDisjoint, gi, gj, root_read xs i hi, root_read xs j hj,
    root_write xs i xs[j] hi, root_write _ j xs[i] hj']

theorem swapped_values (xs : List UInt32) (i j : Nat) (hi : i < xs.length)
    (hj : j < xs.length) (hne : i ≠ j) :
    ((xs.set i xs[j]).set j xs[i])[i]? = xs[j]? ∧
    ((xs.set i xs[j]).set j xs[i])[j]? = xs[i]? := by
  have hj' : j < (xs.set i xs[j]).length := by simpa
  constructor
  · rw [List.getElem?_set_ne hne.symm, List.getElem?_set_self hi, List.getElem?_eq_getElem hj]
  · rw [List.getElem?_set_self hj', List.getElem?_eq_getElem hi]

end RustTreeBorrows
