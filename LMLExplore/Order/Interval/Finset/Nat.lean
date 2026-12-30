/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite intervals of natural numbers

## Main statements

* `Finset.Icc_div_subset_Icc_div_mul`: if `r / m ≤ t ≤ r`, the interval from `t / d` to `t` is in
  the one from `r / (m d)` to `r`.
-/

public section

namespace Finset

/-- If `t` is between `r / m` and `r`, the interval from `t / d` to `t` is contained in the interval
from `r / (m * d)` to `r`. -/
lemma Icc_div_subset_Icc_div_mul {r m t : ℕ} (ht : t ∈ Icc (r / m) r) (d : ℕ) :
    Icc (t / d) t ⊆ Icc (r / (m * d)) r := by
  rw [mem_Icc] at ht
  exact Icc_subset_Icc ((Nat.div_div_eq_div_mul r m d).ge.trans (Nat.div_le_div_right ht.1)) ht.2

end Finset
