/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.ConditionalLaws
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Stopping

/-!
# Switching from a sequence of observations to another one

Let `X` and `Y` be two sequences of observations, and let `τ` be a stopping time. The *switched
sequence* follows `X` before `τ` and `Y` from `τ` on: its term `n` is `X n` if `n < τ` and `Y n` if
`τ ≤ n`. If `X` and `Y` have the conditional laws `G` and `H` for a filtration of which `τ` is a
stopping time, then the switched sequence has the conditional laws `G n` for `n < τ` and `H n`
for `τ ≤ n`.

Let now `X` and `Y` be independent of each other, each of them a sequence of independent variables,
with the same laws `μ n`: for instance two independent i.i.d. sequences with the same law. Then the
switched sequence has the same law as `X` and `Y`. The decision to switch at time `n` can depend on
the first `n` terms of both sequences.

More generally, the choice between `X n` and `Y n` can be made anew at every `n`, on an event `s n`
of the past.

## Main statements

* `ProbabilityTheory.HasCondLaws.ite_lt_of_isStoppingTime`: the conditional laws of the switched
  sequence.
* `ProbabilityTheory.hasLaw_piecewise_infinitePi`: the sequence that takes its term `n` in one of
  two independent sequences of the same product law, on an event of the first `n` terms of the two
  sequences, and in the other one elsewhere, has the same law.
* `ProbabilityTheory.hasLaw_ite_lt_infinitePi`: **the switched sequence of two independent i.i.d.
  sequences with the same law is i.i.d. with this law**, stated for a product of laws `μ n`.

## Implementation notes

The statements are adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/SwitchedSequence.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the two sequences are the coordinates of a
product space and the events only depend on the first one.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {P : Measure Ω}
  {X Y : ℕ → Ω → 𝓧}

/-- **The conditional laws of a switched sequence.** Let `X` and `Y` have the conditional laws `G`
and `H` for the filtration `ℱ`, and let `τ` be a stopping time of `ℱ`. The sequence that is equal to
`X` before `τ` and to `Y` from `τ` on has the conditional laws `G n` for `n < τ` and `H n` for
`τ ≤ n`. -/
theorem HasCondLaws.ite_lt_of_isStoppingTime {G H : ℕ → Ω → Measure 𝓧} {ℱ : Filtration ℕ mΩ}
    (hX : HasCondLaws X G ℱ P) (hY : HasCondLaws Y H ℱ P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) :
    HasCondLaws (fun (n : ℕ) ω ↦ if n < τ ω then X n ω else Y n ω)
      (fun (n : ℕ) ω ↦ if n < τ ω then G n ω else H n ω) ℱ P :=
  hX.piecewise hY (s := fun n ↦ {ω | n < τ ω}) fun n ↦ hτ.measurableSet_gt n

variable {μ : ℕ → Measure 𝓧} [∀ n, IsProbabilityMeasure (μ n)]

/-- **Choosing each term in one of two independent sequences.** Let `X` and `Y` be independent
sequences with the same product law `Measure.infinitePi μ`, and let `s n` be an event of the first
`n` terms of the two sequences. The sequence of term `X n` on `s n` and `Y n` elsewhere has the same
law. -/
theorem hasLaw_piecewise_infinitePi (hXm : ∀ n, Measurable (X n))
    (hYm : ∀ n, Measurable (Y n)) (hX : HasLaw (fun ω n ↦ X n ω) (Measure.infinitePi μ) P)
    (hY : HasLaw (fun ω n ↦ Y n ω) (Measure.infinitePi μ) P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P) {s : ℕ → Set Ω}
    [∀ n, DecidablePred (· ∈ s n)]
    (hs : ∀ n, MeasurableSet[(Filtration.naturalLT X hXm ⊔ Filtration.naturalLT Y hYm) n] (s n)) :
    HasLaw (fun ω n ↦ (s n).piecewise (X n) (Y n) ω) (Measure.infinitePi μ) P := by
  have hY' := hasCondLaws_naturalLT_sup_of_indepFun hYm hXm hY hXY.symm
  rw [sup_comm] at hY'
  have h := (hasCondLaws_naturalLT_sup_of_indepFun hXm hYm hX hXY).piecewise hY' hs
  simp only [Set.piecewise_same] at h
  exact h.hasLaw_infinitePi_of_const

/-- **The switched sequence of two independent i.i.d. sequences.** Let `X` and `Y` be independent
sequences with the same product law `Measure.infinitePi μ`, for instance i.i.d. sequences if `μ` is
constant, and let `τ` be a stopping time of the filtration of the first `n` terms of the two
sequences. The sequence that is equal to `X` before `τ` and to `Y` from `τ` on has the same law. -/
theorem hasLaw_ite_lt_infinitePi (hXm : ∀ n, Measurable (X n))
    (hYm : ∀ n, Measurable (Y n)) (hX : HasLaw (fun ω n ↦ X n ω) (Measure.infinitePi μ) P)
    (hY : HasLaw (fun ω n ↦ Y n ω) (Measure.infinitePi μ) P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.naturalLT X hXm ⊔ Filtration.naturalLT Y hYm) τ) :
    HasLaw (fun ω (n : ℕ) ↦ if n < τ ω then X n ω else Y n ω) (Measure.infinitePi μ) P :=
  hasLaw_piecewise_infinitePi hXm hYm hX hY hXY (s := fun n ↦ {ω | n < τ ω}) fun n ↦
    hτ.measurableSet_gt n

end ProbabilityTheory
