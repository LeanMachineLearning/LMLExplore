/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.Kernel.Reachability

/-!
# The communicating class of an irreducible kernel

A kernel on a space `S` is irreducible for the counting measure if and only if every state reaches
every other state (Tau Ceti's `ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches`).
All the states then form one communicating class.

## Main statements

* `ProbabilityTheory.Kernel.communicatingClass_eq_univ`: for a kernel that is irreducible for the
  counting measure, the communicating class of every state is the whole space.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S}

/-- The communicating class of a state of an irreducible kernel is the whole space. -/
@[simp]
lemma communicatingClass_eq_univ [IsIrreducible Measure.count κ] (x : S) :
    κ.communicatingClass x = Set.univ :=
  Set.eq_univ_of_forall fun y ↦
    (mem_communicatingClass_iff x y).2 (isIrreducible_count_iff_forall_communicates.1 ‹_› x y)

end ProbabilityTheory.Kernel
