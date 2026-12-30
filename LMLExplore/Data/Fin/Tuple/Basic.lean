/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Constant tuples

## Main statements

* `Fin.snoc_const`: appending `a` to the constant tuple `a` of length `n` gives the constant tuple
  `a` of length `n + 1`.
-/

public section

namespace Fin

/-- Appending `a` to the constant tuple `a` gives a constant tuple. -/
@[simp]
lemma snoc_const {α : Type*} (n : ℕ) (a : α) :
    (snoc (fun _ : Fin n ↦ a) a : Fin (n + 1) → α) = fun _ ↦ a :=
  funext (lastCases (snoc_last _ _) fun i ↦ snoc_castSucc _ _ i)

end Fin
