module
public import RustTreeBorrows.Model

@[expose] public section

namespace RustTreeBorrows

/-- The first write disables the other reservation. The second write fails. -/
theorem overlap_reason : mutant1OverlappingMut = .ub .disabledAccess := by rfl

theorem frozen_reason : mutant2WriteThroughFrozen = .ub .frozenWrite := by rfl

theorem protector_reason : mutant3ProtectorViolation = .ub .protectorViolation := by rfl

theorem bounds_reason : mutant4OobNonNull = .ub .outOfBounds := by rfl

theorem overlap_rejected : ¬ tbIsOk mutant1OverlappingMut := by
  rw [overlap_reason]
  exact id

theorem frozen_rejected : ¬ tbIsOk mutant2WriteThroughFrozen := by
  rw [frozen_reason]
  exact id

theorem protector_rejected : ¬ tbIsOk mutant3ProtectorViolation := by
  rw [protector_reason]
  exact id

theorem bounds_rejected : ¬ tbIsOk mutant4OobNonNull := by
  rw [bounds_reason]
  exact id

theorem reject_all :
    ¬ tbIsOk mutant1OverlappingMut ∧ ¬ tbIsOk mutant2WriteThroughFrozen ∧
    ¬ tbIsOk mutant3ProtectorViolation ∧ ¬ tbIsOk mutant4OobNonNull :=
  ⟨overlap_rejected, frozen_rejected, protector_rejected, bounds_rejected⟩

end RustTreeBorrows
