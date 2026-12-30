module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import RustTreeBorrows

@[expose] public section

namespace RustTreeBorrows

/-- Theorem 1: Tree Borrows monotonicity — once a tag is `Perm.disabled`, no valid
transition (child or foreign, read or write) can ever resurrect it. -/
theorem tb_disabled_is_absorbing (pos : RelPos) (ak : AccessKind) (prot im : Bool) (p' : Perm)
    (h : tbTransition Perm.disabled pos ak prot im = TbRes.ok p') :
    p' = Perm.disabled := by
  exact disabled_result pos ak prot im p' h

/-- Theorem 2: `TbState.access` preserves `WellFormed` (unique tags, matching permission lengths,
and tag bounds). -/
theorem tb_step_preserves_well_formed (s s' : TbState) (t : Tag) (off : Nat)
    (ak : AccessKind) (v : Option UInt32)
    (hwf : s.WellFormed) (hacc : s.access t off ak v = TbRes.ok s') :
    s'.WellFormed := by
  exact access_wf s s' t off ak v hwf hacc

/-- Theorem 3: `splitAtMut` on any valid initial state and `mid ≤ vals.length` succeeds,
preserves `WellFormed`, and assigns strictly disjoint `Active` offset ranges to `tL` and `tR`. -/
theorem split_at_mut_ub_free_and_disjoint (vals : List UInt32) (mid : Nat)
    (hmid : mid ≤ vals.length) :
    ∃ s' tL tR,
      (TbState.init vals).splitAtMut 0 mid = TbRes.ok (s', tL, tR) ∧
      s'.WellFormed ∧
      ∀ k < vals.length,
        ¬ ((rangePerms vals.length 0 mid)[k]? = some Perm.active ∧
           (rangePerms vals.length mid vals.length)[k]? = some Perm.active) := by
  exact ⟨splitState vals mid, 1, 2, split_exact vals mid hmid, split_wf vals mid,
    ranges_disjoint vals.length mid⟩

/-- Theorem 4: `swapDisjoint` on `TbState.init vals` with `i < vals.length`, `j < vals.length`,
and `i ≠ j` is UB-free and swaps the exact elements at indices `i` and `j`. -/
theorem swap_disjoint_sound (vals : List UInt32) (i j : Nat)
    (hi : i < vals.length) (hj : j < vals.length) (hne : i ≠ j) :
    ∃ s',
      (TbState.init vals).swapDisjoint 0 i j = TbRes.ok s' ∧
      s'.values[i]? = vals[j]? ∧
      s'.values[j]? = vals[i]? := by
  exact ⟨_, swap_exact vals i j hi hj, swapped_values vals i j hi hj hne⟩

/-- Theorem 5 (BugInjection Disproofs): All 4 planted Rust aliasing/bounds mutants
provably trigger UB in the Tree Borrows semantics. -/
theorem bug_injection_all_four_disproved :
    ¬ tbIsOk mutant1OverlappingMut ∧
    ¬ tbIsOk mutant2WriteThroughFrozen ∧
    ¬ tbIsOk mutant3ProtectorViolation ∧
    ¬ tbIsOk mutant4OobNonNull := by
  exact reject_all

end RustTreeBorrows
