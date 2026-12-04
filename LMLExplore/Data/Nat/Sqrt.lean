/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Monotone.Defs

/-!
# Monotonicity of the integer square root

`Nat.sqrt` is monotone, as `Real.sqrt` is (`Real.sqrt_monotone`). With `Monotone.pow_const`, the
time map `k ↦ Nat.sqrt k ^ 2`, which rounds `k` down to a perfect square, is monotone: it is the
clock of a filtration sampled at the ends of the blocks `[j ^ 2, (j + 1) ^ 2)` of observations.

## Main statements

* `Nat.sqrt_monotone`: `Nat.sqrt` is monotone.
-/

public section

namespace Nat

/-- The integer square root is monotone. -/
theorem sqrt_monotone : Monotone Nat.sqrt := fun _ _ h ↦ sqrt_le_sqrt h

end Nat
