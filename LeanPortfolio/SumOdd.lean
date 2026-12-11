import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Sum of the first n odd numbers

For every natural number `n`,

  `1 + 3 + 5 + ... + (2n - 1) = n²`

Machine-checked in Lean 4 / Mathlib. The proof is by induction; the inductive
step is closed by `ring`.
-/

open Finset

theorem sum_odd (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih]
      ring

#print axioms sum_odd
