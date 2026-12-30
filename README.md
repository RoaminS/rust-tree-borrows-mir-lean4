# A Lean allocation model for Rust borrowing

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25813933.svg)](https://doi.org/10.5281/zenodo.25813933)

Each tag has one permission per u32 offset. An access walks the node list,
classifies the accessing tag relative to each node and either returns the
updated state or reports the first error. This is a small MIR-inspired
fragment of [Tree Borrows](https://doi.org/10.1145/3735592) (PLDI 2025).

## Reproduce the executable checks

From the repository root with Python 3.10+ and rustc 1.94 on PATH, run

```sh
python3 -I -B deliverable/differential_check.py
```

The driver compiles the primitives and guarded mutation traces with warnings
as errors. Seed 20261230 yields 512 shared inputs and 160 additional boundary
cases. It checks every returned word, including untouched elements. Each
mutant must fail at the expected write and its corrected control must finish.
A compile-only negative test checks that a ring cursor cannot outlive its buffer.

## Check the formal claims

With the pinned Lean and Mathlib environment and the Lake comparator available,
run the following in the verification environment from the repository root.

```sh
lake build && lake comparator --config comparator.json
```

Solution.lean exports five claims. The induction in Semantics.lean preserves
the tag sequence and tracks each output node back to an input of equal width.
Proofs.lean constructs the split state and reduces swap to two reads and two
writes. BugInjection.lean identifies each error. NonVacuity.lean exercises
successful premises. Replay.lean also evaluates the shared inputs during build.

See [TRUST.md](TRUST.md) for the precise distinction between the formal
results, the compiled Rust experiments and the full language.

## Toolchain & Comparator Verification

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Pinned Mathlib4 commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`fc4f59e5` in `lake-manifest.json`)
- **Kernel check:** run `lake build && lake comparator --config comparator.json` from the repository root.
- **Specification surface:** `Challenge.lean` deliberately contains five `sorry` theorem stubs (zero `sorry` in definitions and zero `sorry` in `Solution.lean` or any proof module); permitted axioms are strictly `[propext, Classical.choice, Quot.sound]`.

## Related Formalizations & References

- [Tree Borrows](https://doi.org/10.1145/3735592) (Villani, Hostert, Dreyer, Jung, PLDI 2025) — full Rust aliasing specification.
- [`google/anneal`](https://github.com/google/anneal) — Rust MIR formal verifier in Lean 4 with Tree Borrows.
- [`proofs-rs/lean-miri`](https://github.com/proofs-rs/lean-miri) — Lean 4 port of Miri.
- [`AeneasVerif/aeneas`](https://github.com/AeneasVerif/aeneas) — safe Rust-to-Lean functional translation.
- [`google-deepmind/code-verification`](https://github.com/google-deepmind/code-verification) & [Verina](https://arxiv.org/abs/2505.23135) — Lean 4 verified-code methodology.
