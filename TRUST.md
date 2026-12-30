# Trust and scope

## Logical claims
The contract is the single-allocation machine in Challenge.lean.
Model.lean duplicates its definitions. The Lean 4.36.0 kernel checks proof
terms against these definitions. The comparator checks the five exports.
The permitted axioms are propext, Classical.choice and Quot.sound.
Reproduction also assumes an intact toolchain, locked libraries, comparator,
host compiler, OS and hardware. No theorem calls a native decision procedure.
The recorded remote comparator run fell back to unsandboxed execution because bubblewrap was unavailable; use a sandbox-capable host for independent validation of untrusted submissions.

* Successful transitions from Disabled return Disabled. Child accesses fail.
* Successful access preserves unique tags, widths and the next-tag bound.
  WellFormed says nothing about acyclicity or validity of parent links.
* Initial splits at valid midpoints succeed with disjoint active ranges.
  split_exact fixes both nodes and tags. swap_exact gives the full final
  array for valid root indices. The exported swap requires distinct indices.
* Four closed traces fail with disabledAccess, frozenWrite, protectorViolation
  and outOfBounds. In trace one both siblings start Reserved. The first
  write disables the other reservation, so write two fails.
* NonVacuity gives concrete successful calls including a frozen cell write.

## Experimental evidence
Python and rustc compare u32 contents, bounds responses, split mutations,
swap, FIFO wraparound and cell writes. Rust traces implement a guarded
root/child write subset with repaired controls. They never execute actual UB.
Replay.lean tests 512 common inputs on split permissions, swap and cell write
at build time. Its executable guard is outside the logical argument.
A FIFO is a separate test oracle. The model has no ring data structure.

## Limits and related work
A word offset represents one u32. There is no MIR extraction, byte layout,
allocator, retagging protocol, lifetime proof, concurrency or compiler proof.
Neither Rust source refinement nor equivalence to Miri follows from this work.
The sealed comments mislabel the venue. The reference is Villani, Hostert,
Dreyer and Jung, [Tree Borrows](https://doi.org/10.1145/3735592), PLDI 2025.
This fragment simplifies reservations, protectors and interior mutability.
Related work includes [Anneal](https://github.com/google/anneal),
[lean-miri](https://github.com/proofs-rs/lean-miri),
[Aeneas](https://github.com/AeneasVerif/aeneas) and
[code-verification](https://github.com/google-deepmind/code-verification).
