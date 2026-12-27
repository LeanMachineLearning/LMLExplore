/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Defs
import Mathlib.Order.WellFounded

/-!
# The window of a strictly increasing sequence that contains a number

A strictly increasing sequence `s : ℕ → ℕ` cuts the numbers `n ≥ s 0` into the windows
`[s k, s (k + 1))`. The index of the window of `n` is the largest `k` with `s k ≤ n`. As `k ≤ s k`,
it is `Nat.findGreatest (fun k ↦ s k ≤ n) n`. This is the index of the current phase of an algorithm
whose phase `k` starts at time `s k`.

## Main statements

* `StrictMono.le_findGreatest_iff`: the index of the window of `n` is at least `k` iff `s k ≤ n`.
* `StrictMono.findGreatest_eq_iff`: the index of the window of `n` is `k` iff
  `s k ≤ n < s (k + 1)`.
-/

public section

namespace StrictMono

variable {s : ℕ → ℕ} {n k : ℕ}

/-- For `s` strictly increasing with `s 0 ≤ n`, the largest `j ≤ n` with `s j ≤ n` is at least `k`
iff `s k ≤ n`. -/
theorem le_findGreatest_iff (hs : StrictMono s) (h0 : s 0 ≤ n) :
    k ≤ Nat.findGreatest (fun j ↦ s j ≤ n) n ↔ s k ≤ n :=
  ⟨fun h ↦ (hs.monotone h).trans
      (Nat.findGreatest_spec (P := fun j ↦ s j ≤ n) (Nat.zero_le n) h0),
    fun h ↦ Nat.le_findGreatest (hs.le_apply.trans h) h⟩

/-- For `s` strictly increasing with `s 0 ≤ n`, the largest `j ≤ n` with `s j ≤ n` is `k` iff `n` is
in the window `[s k, s (k + 1))`. -/
theorem findGreatest_eq_iff (hs : StrictMono s) (h0 : s 0 ≤ n) :
    Nat.findGreatest (fun j ↦ s j ≤ n) n = k ↔ s k ≤ n ∧ n < s (k + 1) := by
  rw [← hs.le_findGreatest_iff h0, ← not_le, ← hs.le_findGreatest_iff h0]
  omega

end StrictMono
