# Lean 4 formal proofs — portfolio

Machine-checked proofs, verified by the Lean 4 kernel (`lake build` + `#print axioms`).

## `sum_odd` — sum of the first n odd numbers

For every `n : ℕ`, `∑ i ∈ range n, (2*i + 1) = n^2`.

```lean
theorem sum_odd (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih]
      ring
```

Verified output:

```
'sum_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `native_decide`, no added axioms.

## Check it yourself

```bash
lake exe cache get   # ~5 GB of precompiled Mathlib
lake build
```

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`.
