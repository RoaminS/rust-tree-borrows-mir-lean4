module
public import RustTreeBorrows.Model

@[expose] public section

namespace RustTreeBorrows

theorem disabled_result (pos : RelPos) (ak : AccessKind) (prot im : Bool) (p' : Perm)
    (h : tbTransition .disabled pos ak prot im = .ok p') : p' = .disabled := by
  cases pos <;> cases ak <;> cases h <;> rfl

/-- A successful traversal preserves the ordered tag list and each node's width.
The original state stays fixed throughout the recursive ancestor queries. -/
theorem update_shape (s : TbState) (t : Tag) (k : Nat) (ak : AccessKind)
    (xs ys : List BorrowNode) (h : updateNodesAtOffset s t k ak xs = .ok ys) :
    ys.map BorrowNode.tag = xs.map BorrowNode.tag ∧
    ∀ y ∈ ys, ∃ x ∈ xs, y.tag = x.tag ∧ y.perms.length = x.perms.length := by
  induction xs generalizing ys with
  | nil =>
    cases h
    simp
  | cons x xs ih =>
    rw [updateNodesAtOffset] at h
    split at h
    · contradiction
    · dsimp only at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i zs hz
          cases h
          obtain ⟨tags, origin⟩ := ih zs hz
          refine ⟨congrArg (List.cons x.tag) tags, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨x, List.mem_cons_self, rfl, List.length_set⟩
          · obtain ⟨z, hz', eqs⟩ := origin y hy
            exact ⟨z, List.mem_cons_of_mem _ hz', eqs⟩

theorem access_wf (s s' : TbState) (t : Tag) (off : Nat) (ak : AccessKind)
    (v : Option UInt32) (hwf : s.WellFormed) (h : s.access t off ak v = .ok s') :
    s'.WellFormed := by
  unfold TbState.access at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i ys hy
        obtain ⟨tags, origin⟩ := update_shape s t off ak s.nodes ys hy
        cases h
        refine ⟨?_, ?_⟩
        · change (ys.map BorrowNode.tag).Nodup
          rw [tags]
          exact hwf.1
        intro y hmem
        obtain ⟨x, hx, ht, hl⟩ := origin y hmem
        obtain ⟨width, bound⟩ := hwf.2 x hx
        refine ⟨?_, ht.symm ▸ bound⟩
        cases ak <;> cases v <;> simp [hl, width]

/-- Every in-range root access leaves the entire permission vector intact. -/
theorem root_update (xs : List UInt32) (k : Nat) (hk : k < xs.length) (ak : AccessKind) :
    updateNodesAtOffset (.init xs) 0 k ak (TbState.init xs).nodes =
      .ok (TbState.init xs).nodes := by
  have hb : k < (List.replicate xs.length Perm.active).length := by simpa
  have get : (List.replicate xs.length Perm.active)[k]? = some .active := by
    rw [List.getElem?_eq_getElem hb, List.getElem_replicate]
  have keep : (List.replicate xs.length Perm.active).set k .active =
      List.replicate xs.length Perm.active := by
    simp
  have pos : relPos (.init xs) 0 0 = .child := rfl
  change updateNodesAtOffset (.init xs) 0 k ak
    [⟨0, none, false, false, List.replicate xs.length .active⟩] = _
  cases ak <;> simp only [updateNodesAtOffset, get, pos, tbTransition, keep] <;> rfl

theorem root_read (xs : List UInt32) (k : Nat) (hk : k < xs.length) :
    (TbState.init xs).access 0 k .read = .ok (.init xs) := by
  have find : (TbState.init xs).findNode 0 =
      some ⟨0, none, false, false, List.replicate xs.length .active⟩ := rfl
  have inside : ¬ k ≥ (TbState.init xs).values.length := Nat.not_le.mpr hk
  simp only [TbState.access, find, inside, ↓reduceIte, root_update xs k hk .read]

theorem root_write (xs : List UInt32) (k : Nat) (v : UInt32) (hk : k < xs.length) :
    (TbState.init xs).access 0 k .write (some v) = .ok (.init (xs.set k v)) := by
  have find : (TbState.init xs).findNode 0 =
      some ⟨0, none, false, false, List.replicate xs.length .active⟩ := rfl
  have inside : ¬ k ≥ (TbState.init xs).values.length := Nat.not_le.mpr hk
  simp only [TbState.access, find, inside, ↓reduceIte, root_update xs k hk .write]
  simp [TbState.init]

end RustTreeBorrows
