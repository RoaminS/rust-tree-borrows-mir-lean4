"""Run from the checkout root with python3 -I -B deliverable/differential_check.py."""
import json
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
MASK = 2**32 - 1
SEED = 20261230


def vectors():
    # The first 512 inputs also run through Model.lean in Replay.lean.
    for t in range(512):
        x = (SEED + t * 1664525) & MASK
        n = x % 17
        yield (x // 17 % (n + 2), x // 101 % (n + 1), x // 257 % (n + 1),
               x, [(x + k * 1013904223) & MASK for k in range(n)])
    rng = random.Random(SEED)
    for n in [0, 1, 2, 3, 31, 64, 257, 1024]:
        for mid in (0, n // 2, n, n + 1, MASK):
            for i, j in [(0, 0), (0, max(0, n-1)), (n, 0), (0, MASK)]:
                a = [rng.getrandbits(32) for _ in range(n)]
                if n:
                    a[0], a[-1] = 0, MASK
                yield mid, i, j, rng.getrandbits(32), a


def expected(mid, i, j, v, a):
    n = len(a)
    if mid <= n:
        left, right = a[:mid], a[mid:]
        out = [len(left), len(right), *left, *right]
        out.extend(x ^ (1 if k < mid else 2) for k, x in enumerate(a))
    else:
        out = [-1, *a]
    b = a.copy()
    valid = i < n and j < n
    if valid:
        b[i], b[j] = a[j], a[i]
    return [*out, int(valid), *b, v, *(a + [v] if n else [-1])]


def execute(tmp, source, data="", flags=()):
    binary = Path(tmp) / source.stem
    subprocess.run(["rustc", "--edition=2021", "-O", "-Dwarnings", *flags,
                    str(source), "-o", str(binary)], check=True)
    return subprocess.run([str(binary)], input=data, text=True, capture_output=True,
                          check=True, timeout=30).stdout.splitlines()


def check_cursor_lifetime(tmp):
    # Compile only. An escaping cursor must be rejected before code generation.
    probe = """mod tb_primitives;
fn main() {
    let mut ring = {
        let mut a = [0];
        tb_primitives::VcRingCursor::from_slice(&mut a).unwrap()
    };
    ring.push(1);
}
"""
    result = subprocess.run(
        ["rustc", "--edition=2021", "--cfg", "differential", "--emit=metadata",
         "-o", str(Path(tmp) / "probe.rmeta"), "-"],
        cwd=SRC / "rust", input=probe, text=True, capture_output=True, timeout=30)
    assert result.returncode != 0 and "error[E0597]" in result.stderr, result.stderr


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    cases = list(vectors())
    data = "".join(" ".join(map(str, (m, i, j, v, *a))) + "\n" for m, i, j, v, a in cases)
    with tempfile.TemporaryDirectory() as tmp:
        check_cursor_lifetime(tmp)
        assert execute(tmp, SRC / "rust/tb_primitives.rs") == ["VC02_RUST_DRIVER_PASS"]
        rows = execute(tmp, SRC / "rust/differential.rs", data, ("--cfg", "differential"))
        assert len(rows) == len(cases) >= 500
        for number, (row, case) in enumerate(zip(rows, cases)):
            assert list(map(int, row.split())) == expected(*case), (number, case, row)
        manifest = json.loads((SRC / "mutants/mutants.json").read_text())["mutants"]
        traces = execute(tmp, SRC / "mutants/traces.rs")
        faults = ["disabledAccess", "frozenWrite", "protectorViolation", "outOfBounds"]
        ids = ["overlapping_mut_alias", "write_through_frozen", "protector_violation",
               "oob_nonnull_cursor"]
        assert len(manifest) == len(traces) == len(faults) == 4
        for k, (item, trace, fault) in enumerate(zip(manifest, traces, faults), 1):
            assert item["id"] == f"m{k}_{ids[k-1]}" and item["expected_ub"] == fault
            assert trace == f"{k} {2 if k == 1 else 1} {fault} {3 if k == 1 else 1} ok", trace
    print(f"PASS seed={SEED} vectors={len(rows)} mutants={len(traces)}/4 controls=4/4 lifetime=E0597")


if __name__ == "__main__":
    main()
