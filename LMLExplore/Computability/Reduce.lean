/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Computability.Reduce

/-!
# Preimages of computable predicates

This file adds to `Mathlib.Computability.Reduce` the composition of a computable predicate with a
computable function.

## Main statements

* `ComputablePred.comp`: the preimage of a computable predicate under a computable function is
  computable.
-/

public section

namespace ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- The preimage of a computable predicate under a computable function is computable. -/
protected theorem comp {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) :=
  computable_of_manyOneReducible (.mk p hf) hp

end ComputablePred
