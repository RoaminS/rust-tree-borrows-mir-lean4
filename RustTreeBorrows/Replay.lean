module
public import RustTreeBorrows.Model
public meta import RustTreeBorrows.Model

@[expose] public section

namespace RustTreeBorrows.Replay

/-- Executable cross-check with the first 512 vectors in differential_check.py.
The guard is a test only. No theorem depends on it. -/
def checkVector (t : Nat) : Bool :=
  let x := (20261230 + t * 1664525) % 4294967296
  let n := x % 17
  let m := x / 17 % (n + 2)
  let i := x / 101 % (n + 1)
  let j := x / 257 % (n + 1)
  let a := (List.range n).map fun k => UInt32.ofNat (x + k * 1013904223)
  let s := TbState.init a
  let splitOK := match s.splitAtMut 0 m with
    | .ub .outOfBounds => decide (n < m)
    | .ub _ => false
    | .ok (u, l, r) =>
      match u.findNode l, u.findNode r with
      | some left, some right =>
        decide (m ≤ n) && u.values == a && l != r &&
        decide (left.perms = List.replicate m Perm.active ++ List.replicate (n-m) .disabled) &&
        decide (right.perms = List.replicate m Perm.disabled ++ List.replicate (n-m) .active)
      | _, _ => false
  let swapOK := match s.swapDisjoint 0 i j, a[i]?, a[j]? with
    | .ub .outOfBounds, _, _ => decide (n ≤ i ∨ n ≤ j)
    | .ok u, some vi, some vj => u.values == (a.set i vj).set j vi
    | _, _, _ => false
  let cellOK := match (TbState.init [~~~(UInt32.ofNat x)]).reborrow 0 .frozen false true with
    | .ok (u, tag) =>
      match u.access tag 0 .write (some (UInt32.ofNat x)) with
      | .ok w => w.values == [UInt32.ofNat x]
      | _ => false
    | _ => false
  splitOK && swapOK && cellOK

#guard (List.range 512).all checkVector

end RustTreeBorrows.Replay
