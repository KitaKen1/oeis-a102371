# A Lean proof of OEIS A102371

This repository proves the identity registered as the current
[Formal Conjectures target for OEIS A102371](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/102371.lean):

```text
a(n) = 2^n - 1 - A105033(n - 1)    (n ≥ 1).
```

The `lean/` directory imports the Formal Conjectures definitions directly. The `lean4web/`
directory contains a mathlib-only version that reproduces the same definitions.

**Try it in Lean4Web:**
[open the standalone proof](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Foeis-a102371%2Frefs%2Fheads%2Fmain%2Flean4web%2FOeisA102371Lean4Web.lean)

## Formal Conjectures target

The upstream `research open` theorem currently contains both `answer(sorry)` and `by sorry`.
This repository proves the corresponding statement with the explicit answer `True`:

```lean
theorem oeis_a102371_solved :
    answer(True) ↔ ∀ n : ℕ, 0 < n →
      OeisA102371.a n = 2 ^ n - 1 - OeisA105033.a (n - 1)
```

This supplies the proof needed to change this particular Lean target from `research open` to
`research solved`. The upstream Formal Conjectures file itself is not modified here.

## Mathematical explanation (AI generated)

Let `R(n)` denote the finite sum subtracted in the definition of `A105033(n)`, and define

```text
S(n) = n - R(n),    C(n) = R(n) + 1.
```

The Lean proof establishes

```text
S(n) + C(n) = n + 1,
C(n + 1) = 2 · (S(n) AND C(n)) + 1,
S(n + 1) = S(n) XOR C(n).
```

The second identity is proved by matching every bit of `C(n)` with the condition selecting a
summand in `R(n)`. The third then follows from the binary full-adder identity

```text
(x XOR y) + 2 · (x AND y) = x + y.
```

Finally, the proof establishes the fixed-width complement identity

```text
(2^w - (b + 1)) XOR (2^w + c)
  = 2^(w + 1) - ((b XOR c) + 1)
```

and applies it inductively to the recurrence defining A102371.

## Files

| Directory | Lean version | Purpose |
|---|---:|---|
| `lean/` | `v4.27.0` | Formal Conjectures version, pinned to commit `2411d22e...` |
| `lean4web/` | `v4.34.0-rc1` | Mathlib-only standalone proof for the current Lean4Web version |

Each directory contains a proof file, `lakefile.toml`, `lean-toolchain`, and a generated
`lake-manifest.json`.

## Verification

Formal Conjectures version:

```bash
cd lean
lake update
lake exe cache get
lake build
```

Lean4Web / standalone version:

```bash
cd lean4web
lake update
lake exe cache get
lake build
```

Both builds have been checked successfully. The proof files use no `sorry`, `admit`, custom
axiom, `native_decide`, or `unsafe` theorem. Their final `#print axioms` commands report only
Lean's standard axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Status boundary

This repository solves exactly the current Formal Conjectures Lean target displayed above.
Changing the upstream status from `open` to `solved` and having that change accepted are
separate steps. No additional generalization concerning A102371 or A105033 is claimed here.

## Sources

- [OEIS A102371](https://oeis.org/A102371)
- [OEIS A105033](https://oeis.org/A105033)
- [Formal Conjectures: `OEIS/102371.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/102371.lean)

## AI usage disclosure

This formalization was developed with assistance from OpenAI Codex.
