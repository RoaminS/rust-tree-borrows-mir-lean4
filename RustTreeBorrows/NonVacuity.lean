module
public import RustTreeBorrows.Proofs

@[expose] public section

namespace RustTreeBorrows

theorem disabled_witness :
    tbTransition .disabled .foreign .write true true = .ok .disabled := by rfl

theorem access_witness :
    (TbState.init [10, 20]).WellFormed ∧
    (TbState.init [10, 20]).access 0 1 .write (some 99) = .ok (.init [10, 99]) := by
  exact ⟨by simp [TbState.WellFormed, TbState.init], rfl⟩

theorem split_witness :
    1 ≤ ([10, 20] : List UInt32).length ∧
    (TbState.init [10, 20]).splitAtMut 0 1 = .ok (splitState [10, 20] 1, 1, 2) ∧
    (splitState [10, 20] 1).nodes.map BorrowNode.perms =
      [[.active, .active], [.active, .disabled], [.disabled, .active]] :=
  ⟨by decide, rfl, rfl⟩

theorem swap_witness :
    0 < ([10, 20] : List UInt32).length ∧ 1 < ([10, 20] : List UInt32).length ∧
    (0 : Nat) ≠ 1 ∧ (TbState.init [10, 20]).swapDisjoint 0 0 1 = .ok (.init [20, 10]) :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- Same frozen write as the second mutant with the interior flag enabled. -/
theorem myCell_witness :
    (match (TbState.init [10, 20]).reborrow 0 .frozen false true with
     | .ub r => TbRes.ub r
     | .ok (s, t) =>
       match s.access t 0 .write (some 99) with
       | .ub r => TbRes.ub r
       | .ok s' => TbRes.ok s'.values) = .ok [99, 20] := by rfl

end RustTreeBorrows
