module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

/-!
# VC02 — Formal Core Rust MIR & Tree Borrows Aliasing Semantics (POPL'25) + Verified Unsafe Rust Primitives & BugInjection Disproofs

Canonical sealed Challenge interface (Palomar P1-P3 & O9 compliant).
All definitions below mirror `RustTreeBorrows/Model.lean` verbatim.
-/

namespace RustTreeBorrows

/-- Unique borrow tag identifying a node in the Tree Borrows hierarchy. -/
abbrev Tag := Nat

/-- Tree Borrows permission state per `(Tag, Offset)` (Villani-Jung-Dreyer, POPL'25). -/
inductive Perm where
  | reserved : Perm    -- Two-phase / freshly reborrowed `&mut`, not yet written
  | active   : Perm    -- Active unique mutable borrow (`&mut` after first write)
  | frozen   : Perm    -- Shared read-only borrow (`&T` for `Freeze` types)
  | disabled : Perm    -- Invalidated tag; any subsequent access is UB
  deriving DecidableEq, Repr

/-- Kind of memory access. -/
inductive AccessKind where
  | read  : AccessKind
  | write : AccessKind
  deriving DecidableEq, Repr

/-- Relative position of an accessed tag with respect to a node in the borrow tree. -/
inductive RelPos where
  | child   : RelPos   -- Accessed tag is the node itself or a descendant
  | foreign : RelPos   -- Accessed tag is outside the node's subtree
  deriving DecidableEq, Repr

/-- Tree Borrows UB classification. -/
inductive TbUB where
  | unknownTag         : TbUB
  | outOfBounds        : TbUB
  | disabledAccess     : TbUB
  | frozenWrite        : TbUB
  | protectorViolation : TbUB
  deriving DecidableEq, Repr

inductive TbRes (α : Type) where
  | ok : α → TbRes α
  | ub : TbUB → TbRes α
  deriving DecidableEq, Repr

/-- Core POPL'25 Tree Borrows single-node transition function.
Returns `TbRes.ub` on illegal access or protector violation, else updated permission. -/
def tbTransition (p : Perm) (pos : RelPos) (ak : AccessKind) (protectedTag : Bool)
    (interiorMut : Bool) : TbRes Perm :=
  match pos, ak, p with
  -- Child accesses (access through this tag or a descendant)
  | RelPos.child, AccessKind.read,  Perm.reserved => TbRes.ok Perm.reserved
  | RelPos.child, AccessKind.read,  Perm.active   => TbRes.ok Perm.active
  | RelPos.child, AccessKind.read,  Perm.frozen   => TbRes.ok Perm.frozen
  | RelPos.child, AccessKind.read,  Perm.disabled => TbRes.ub TbUB.disabledAccess
  | RelPos.child, AccessKind.write, Perm.reserved => TbRes.ok Perm.active
  | RelPos.child, AccessKind.write, Perm.active   => TbRes.ok Perm.active
  | RelPos.child, AccessKind.write, Perm.frozen   =>
      if interiorMut then TbRes.ok Perm.frozen else TbRes.ub TbUB.frozenWrite
  | RelPos.child, AccessKind.write, Perm.disabled => TbRes.ub TbUB.disabledAccess
  -- Foreign accesses (access outside this tag's subtree)
  | RelPos.foreign, AccessKind.read, Perm.reserved => TbRes.ok Perm.reserved
  | RelPos.foreign, AccessKind.read, Perm.active   =>
      if protectedTag then TbRes.ub TbUB.protectorViolation else TbRes.ok Perm.frozen
  | RelPos.foreign, AccessKind.read, Perm.frozen   => TbRes.ok Perm.frozen
  | RelPos.foreign, AccessKind.read, Perm.disabled => TbRes.ok Perm.disabled
  | RelPos.foreign, AccessKind.write, Perm.reserved =>
      if protectedTag then TbRes.ub TbUB.protectorViolation else TbRes.ok Perm.disabled
  | RelPos.foreign, AccessKind.write, Perm.active =>
      if protectedTag then TbRes.ub TbUB.protectorViolation else TbRes.ok Perm.disabled
  | RelPos.foreign, AccessKind.write, Perm.frozen =>
      if interiorMut then TbRes.ok Perm.frozen
      else if protectedTag then TbRes.ub TbUB.protectorViolation
      else TbRes.ok Perm.disabled
  | RelPos.foreign, AccessKind.write, Perm.disabled => TbRes.ok Perm.disabled

/-- Borrow tree node for one allocation, storing per-offset permissions. -/
structure BorrowNode where
  tag : Tag
  parent : Option Tag
  protectedTag : Bool
  interiorMut : Bool
  perms : List Perm
  deriving DecidableEq, Repr

/-- Single-allocation Core Rust MIR + Tree Borrows machine state. -/
structure TbState where
  values : List UInt32
  nodes : List BorrowNode
  nextTag : Tag
  deriving DecidableEq, Repr

def TbState.findNode (s : TbState) (t : Tag) : Option BorrowNode :=
  s.nodes.find? (fun n => n.tag == t)

/-- Bounded ancestor check (`fuel` bounds tree depth, ensuring pure structural recursion). -/
def isDescendantAux (nodes : List BorrowNode) : Nat → Tag → Tag → Bool
  | 0, _, _ => false
  | fuel + 1, cur, anc =>
    if cur == anc then true
    else
      match nodes.find? (fun n => n.tag == cur) with
      | none => false
      | some nd =>
        match nd.parent with
        | none => false
        | some par => isDescendantAux nodes fuel par anc

def relPos (s : TbState) (accessed nodeTag : Tag) : RelPos :=
  if isDescendantAux s.nodes (s.nodes.length + 1) accessed nodeTag then
    RelPos.child
  else
    RelPos.foreign

def updateNodesAtOffset (s : TbState) (accessed : Tag) (off : Nat) (ak : AccessKind) :
    List BorrowNode → TbRes (List BorrowNode)
  | [] => TbRes.ok []
  | nd :: rest =>
    match nd.perms[off]? with
    | none => TbRes.ub TbUB.outOfBounds
    | some p =>
      let pos := relPos s accessed nd.tag
      match tbTransition p pos ak nd.protectedTag nd.interiorMut with
      | TbRes.ub r => TbRes.ub r
      | TbRes.ok p' =>
        match updateNodesAtOffset s accessed off ak rest with
        | TbRes.ub r => TbRes.ub r
        | TbRes.ok rest' =>
          TbRes.ok ({ nd with perms := nd.perms.set off p' } :: rest')

def TbState.reborrow (s : TbState) (parentTag : Tag) (initPerm : Perm)
    (protectedTag : Bool) (interiorMut : Bool) : TbRes (TbState × Tag) :=
  match s.findNode parentTag with
  | none => TbRes.ub TbUB.unknownTag
  | some _ =>
    let t := s.nextTag
    let nd : BorrowNode := {
      tag := t,
      parent := some parentTag,
      protectedTag := protectedTag,
      interiorMut := interiorMut,
      perms := List.replicate s.values.length initPerm
    }
    TbRes.ok ({ s with nodes := s.nodes ++ [nd], nextTag := t + 1 }, t)

def TbState.access (s : TbState) (t : Tag) (off : Nat) (ak : AccessKind)
    (newVal : Option UInt32 := none) : TbRes TbState :=
  match s.findNode t with
  | none => TbRes.ub TbUB.unknownTag
  | some _ =>
    if off ≥ s.values.length then TbRes.ub TbUB.outOfBounds
    else
      match updateNodesAtOffset s t off ak s.nodes with
      | TbRes.ub r => TbRes.ub r
      | TbRes.ok nodes' =>
        let vals' := match ak, newVal with
          | AccessKind.write, some v => s.values.set off v
          | _, _ => s.values
        TbRes.ok { s with values := vals', nodes := nodes' }

/-- Well-formedness invariant of a Tree Borrows state. -/
def TbState.WellFormed (s : TbState) : Prop :=
  (s.nodes.map BorrowNode.tag).Nodup ∧
  (∀ nd ∈ s.nodes, nd.perms.length = s.values.length ∧ nd.tag < s.nextTag)

def TbState.init (vals : List UInt32) : TbState :=
  {
    values := vals,
    nodes := [{ tag := 0, parent := none, protectedTag := false, interiorMut := false,
                perms := List.replicate vals.length Perm.active }],
    nextTag := 1
  }

/-- Disjoint range reborrow used by `split_at_mut`: grants `Active` on `[lo, hi)` and `Disabled` elsewhere. -/
def rangePerms (len lo hi : Nat) : List Perm :=
  (List.range len).map (fun i => if lo ≤ i ∧ i < hi then Perm.active else Perm.disabled)

def TbState.splitAtMut (s : TbState) (parentTag : Tag) (mid : Nat) :
    TbRes (TbState × Tag × Tag) :=
  match s.findNode parentTag with
  | none => TbRes.ub TbUB.unknownTag
  | some _ =>
    if mid > s.values.length then TbRes.ub TbUB.outOfBounds
    else
      let tL := s.nextTag
      let tR := s.nextTag + 1
      let nL : BorrowNode := {
        tag := tL, parent := some parentTag, protectedTag := false, interiorMut := false,
        perms := rangePerms s.values.length 0 mid
      }
      let nR : BorrowNode := {
        tag := tR, parent := some parentTag, protectedTag := false, interiorMut := false,
        perms := rangePerms s.values.length mid s.values.length
      }
      TbRes.ok ({ s with nodes := s.nodes ++ [nL, nR], nextTag := s.nextTag + 2 }, tL, tR)

/-- Swap two distinct offsets `i ≠ j` under root tag 0. -/
def TbState.swapDisjoint (s : TbState) (t : Tag) (i j : Nat) : TbRes TbState :=
  match s.values[i]?, s.values[j]? with
  | some vi, some vj =>
    match s.access t i AccessKind.read with
    | TbRes.ub r => TbRes.ub r
    | TbRes.ok s1 =>
      match s1.access t j AccessKind.read with
      | TbRes.ub r => TbRes.ub r
      | TbRes.ok s2 =>
        match s2.access t i AccessKind.write (some vj) with
        | TbRes.ub r => TbRes.ub r
        | TbRes.ok s3 => s3.access t j AccessKind.write (some vi)
  | _, _ => TbRes.ub TbUB.outOfBounds

def tbIsOk {α : Type} : TbRes α → Prop
  | TbRes.ok _ => True
  | TbRes.ub _ => False

/-- BugInjection Mutant 1: Overlapping `&mut` tags at offset 0 (write t2 disables t1, write t1 -> UB). -/
def mutant1OverlappingMut : TbRes TbState :=
  let s0 := TbState.init [10, 20]
  match s0.reborrow 0 Perm.reserved false false with
  | TbRes.ub r => TbRes.ub r
  | TbRes.ok (s1, t1) =>
    match s1.reborrow 0 Perm.reserved false false with
    | TbRes.ub r => TbRes.ub r
    | TbRes.ok (s2, t2) =>
      match s2.access t1 0 AccessKind.write (some 1) with
      | TbRes.ub r => TbRes.ub r
      | TbRes.ok s3 =>
        match s3.access t2 0 AccessKind.write (some 2) with
        | TbRes.ub r => TbRes.ub r
        | TbRes.ok s4 => s4.access t1 0 AccessKind.write (some 3)

/-- BugInjection Mutant 2: Writing through a `Frozen` shared reference (`interiorMut = false`). -/
def mutant2WriteThroughFrozen : TbRes TbState :=
  let s0 := TbState.init [10, 20]
  match s0.reborrow 0 Perm.frozen false false with
  | TbRes.ub r => TbRes.ub r
  | TbRes.ok (s1, tShr) => s1.access tShr 0 AccessKind.write (some 99)

/-- BugInjection Mutant 3: Foreign write violating a protected `&mut` tag. -/
def mutant3ProtectorViolation : TbRes TbState :=
  let s0 := TbState.init [10, 20]
  match s0.reborrow 0 Perm.reserved true false with
  | TbRes.ub r => TbRes.ub r
  | TbRes.ok (s1, _tProt) => s1.access 0 0 AccessKind.write (some 55)

/-- BugInjection Mutant 4: Out-of-bounds write at offset 4 on 3-element allocation. -/
def mutant4OobNonNull : TbRes TbState :=
  let s0 := TbState.init [1, 2, 3]
  s0.access 0 4 AccessKind.write (some 7)

end RustTreeBorrows

namespace RustTreeBorrows

/-- Theorem 1: Tree Borrows monotonicity — once a tag is `Perm.disabled`, no valid
transition (child or foreign, read or write) can ever resurrect it. -/
theorem tb_disabled_is_absorbing (pos : RelPos) (ak : AccessKind) (prot im : Bool) (p' : Perm)
    (h : tbTransition Perm.disabled pos ak prot im = TbRes.ok p') :
    p' = Perm.disabled := by
  sorry

/-- Theorem 2: `TbState.access` preserves `WellFormed` (unique tags, matching permission lengths,
and tag bounds). -/
theorem tb_step_preserves_well_formed (s s' : TbState) (t : Tag) (off : Nat)
    (ak : AccessKind) (v : Option UInt32)
    (hwf : s.WellFormed) (hacc : s.access t off ak v = TbRes.ok s') :
    s'.WellFormed := by
  sorry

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
  sorry

/-- Theorem 4: `swapDisjoint` on `TbState.init vals` with `i < vals.length`, `j < vals.length`,
and `i ≠ j` is UB-free and swaps the exact elements at indices `i` and `j`. -/
theorem swap_disjoint_sound (vals : List UInt32) (i j : Nat)
    (hi : i < vals.length) (hj : j < vals.length) (hne : i ≠ j) :
    ∃ s',
      (TbState.init vals).swapDisjoint 0 i j = TbRes.ok s' ∧
      s'.values[i]? = vals[j]? ∧
      s'.values[j]? = vals[i]? := by
  sorry

/-- Theorem 5 (BugInjection Disproofs): All 4 planted unsafe Rust aliasing/bounds mutants
provably trigger UB in the Tree Borrows semantics. -/
theorem bug_injection_all_four_disproved :
    ¬ tbIsOk mutant1OverlappingMut ∧
    ¬ tbIsOk mutant2WriteThroughFrozen ∧
    ¬ tbIsOk mutant3ProtectorViolation ∧
    ¬ tbIsOk mutant4OobNonNull := by
  sorry

end RustTreeBorrows
