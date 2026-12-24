/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.HasCondDistrib
public import Mathlib.Basic.Real.ENatENNReal
public import TauCeti.Probability.Process.PathLaw.Shift
import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.Process.Stopping

/-!
# The Markov property of a sequence of independent variables at a fixed time

Let `ω` be a sequence of independent terms, the term `ω i` with values in `X i` and with law `μ i`:
the law of `ω` is the product `Measure.infinitePi μ`. Neither the spaces `X i` nor the laws `μ i`
need be the same. The information of the first `n` terms is time `n` of the filtration
`Filtration.piLT`, and the next terms are the sequence `fun k ↦ ω (k + n)`, which is
`(shift 𝓧)^[n] ω` for sequences in one space `𝓧`.

Given the first `n` terms, the next ones are independent, with laws `μ n, μ (n + 1), …`. This file
states this Markov property at the time `n` as a conditional law, for the integrals of functions of
the first `n` terms and of the next ones, and for events. It also shows that waiting for `n` terms,
and then applying to the next ones a stopping time chosen from the first `n`, is a stopping time,
and computes its mean.

What is chosen from the first `n` terms is a variable `Z` with values in any measurable space `α`,
measurable for `Filtration.piLT n`. A function chosen from the first `n` terms is `f (Z ω, ·)`, for
a function `f` on the product of `α` and of the space of the next terms, and a random time chosen
from them is `σ (Z ω)`, for a family of random times `σ z`. Two cases are:
* `Z = id`, from the space of `ω` with the σ-algebra `Filtration.piLT n` to itself: the function
  `f (ω, ·)` depends on `ω` through its first `n` terms, without any other restriction;
* a countable `α` with measurable singletons: `f` is measurable as soon as every `f (z, ·)` is
  (Mathlib's `measurable_from_prod_countable_right`).

## Main statements

* `ProbabilityTheory.isStoppingTime_natCast_add_comp_add_right_piLT`: for `Z` known at time `n`, the
  time `n + σ (Z ω) (fun k ↦ ω (k + n))` is a stopping time of `Filtration.piLT`;
  `ProbabilityTheory.isStoppingTime_natCast_add_shift_iterate_piLT` is the case of sequences in one
  space and of countably many stopping times `σ z`.
* `ProbabilityTheory.hasCondDistrib_comp_add_right_infinitePi`: the Markov property at the time `n`.
  Given the first `n` terms, the next ones have the law `Measure.infinitePi fun k ↦ μ (k + n)`.
* `ProbabilityTheory.setLIntegral_prodMk_comp_add_right_infinitePi`: the integral of
  `f (Z ω, fun k ↦ ω (k + n))` over an event `A` of the first `n` terms is that of the integral of
  `f (Z ω, ·)` under the law of the next terms;
  `ProbabilityTheory.setLIntegral_prodMk_shift_iterate_infinitePi` is the case of an i.i.d. law.
* `ProbabilityTheory.infinitePi_inter_preimage_prodMk_comp_add_right`: the same for the probability
  of an event of `Z` and of the next terms.
* `ProbabilityTheory.setLIntegral_toENNReal_natCast_add_infinitePi`: the mean, over an event `A` of
  the first `n` terms, of a random time that waits for `n` terms.

## Implementation notes

The file is adapted from `EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Restart.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has the case of an i.i.d. law and of an
integer `Z`.

For an i.i.d. law, the product of a function of the first `n` terms and of a function of the next
ones is treated in `MeasureTheory.lintegral_mul_comp_shift_iterate`, and the strong Markov property
at a stopping time in `LMLExplore/Probability/ProductMeasure/Restart.lean`.
-/

public section

open MeasureTheory
open TauCeti.Probability (shift shift_iterate_eq_reindex)
open scoped ENNReal

namespace ProbabilityTheory

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {α : Type*} [mα : MeasurableSpace α] {n : ℕ}

/-! ### Waiting for the first terms -/

/-- **Waiting for `n` terms, and then applying to the next ones a stopping time chosen from the
first `n`, is a stopping time.** The choice is a variable `Z` that is measurable for the first `n`
terms, and the random times `σ z` on the next terms are such that the event `σ z ω' ≤ k` is
jointly measurable in `z` and in the first `k` terms of `ω'`. When `Z` takes countably many values,
it is enough that every `σ z` is a stopping time
(`MeasureTheory.isStoppingTime_natCast_add_comp_of_countable`). -/
theorem isStoppingTime_natCast_add_comp_add_right_piLT {Z : (Π i, X i) → α}
    (hZ : Measurable[Filtration.piLT n] Z) {σ : α → (Π k, X (k + n)) → WithTop ℕ}
    (hσ : ∀ k : ℕ, MeasurableSet[mα.prod (Filtration.piLT k)]
      {p : α × (Π k, X (k + n)) | σ p.1 p.2 ≤ k}) :
    IsStoppingTime Filtration.piLT fun ω : Π i, X i ↦ n + σ (Z ω) fun k ↦ ω (k + n) :=
  isStoppingTime_natCast_add_comp (fun _ ↦ Filtration.measurable_piLT_iff.2 fun _ hi ↦
    Filtration.measurable_piLT_apply (Nat.add_lt_add_right hi n)) hZ hσ

/-- **Waiting for `n` terms, and then applying to the next ones one of countably many stopping
times, chosen from the first `n` terms**, for sequences in one space: if `Z`, with values in a
countable space with measurable singletons, is measurable for the first `n` terms and every `σ z` is
a stopping time, then `n + σ (Z ω) ((shift 𝓧)^[n] ω)` is a stopping time. -/
theorem isStoppingTime_natCast_add_shift_iterate_piLT {𝓧 : Type*} [MeasurableSpace 𝓧]
    [Countable α] [MeasurableSingletonClass α] {Z : (ℕ → 𝓧) → α}
    (hZ : Measurable[Filtration.piLT n] Z) {σ : α → (ℕ → 𝓧) → WithTop ℕ}
    (hσ : ∀ z, IsStoppingTime Filtration.piLT (σ z)) :
    IsStoppingTime Filtration.piLT fun ω : ℕ → 𝓧 ↦ n + σ (Z ω) ((shift 𝓧)^[n] ω) :=
  isStoppingTime_natCast_add_comp_of_countable
    (fun k ↦ measurable_piLT_shift_iterate (Nat.add_comm n k).le) hZ hσ

/-! ### The Markov property at a fixed time -/

variable (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **The Markov property at the time `n` of a sequence of independent terms.** Under a product of
probability measures `μ i`, given the first `n` terms, that is, time `n` of `Filtration.piLT`, the
next terms have the law `Measure.infinitePi fun k ↦ μ (k + n)`, whatever the first `n` terms. -/
theorem hasCondDistrib_comp_add_right_infinitePi (n : ℕ) :
    HasCondDistrib (m𝓧 := Filtration.piLT n) (fun (ω : Π i, X i) k ↦ ω (k + n)) id
      (@Kernel.const _ _ (Filtration.piLT n) _ (Measure.infinitePi fun k ↦ μ (k + n)))
      (Measure.infinitePi μ) := by
  refine hasCondDistrib_id_const_of_indep (Filtration.piLT.le n) ?_
    ⟨(Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)).aemeasurable,
    Measure.map_infinitePi_infinitePi_of_inj (add_left_injective n)⟩
  rw [Filtration.piLT_eq_naturalLT]
  exact Filtration.indep_naturalLT_of_forall_not_lt measurable_pi_apply
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id) fun k ↦ by omega

/-- **The Markov property at the time `n`, for functions chosen from the first `n` terms.** Let `A`
be an event of the first `n` terms, `Z` a variable that is measurable for these terms, and `f` a
nonnegative function that is jointly measurable in the value of `Z` and in the next terms. Under a
product of probability measures `μ i`, the integral over `A` of `f` at `Z` and at the next terms is
the integral over `A` of the mean of `f (Z ω, ·)` under the law of the next terms. -/
theorem setLIntegral_prodMk_comp_add_right_infinitePi {A : Set (Π i, X i)}
    (hA : MeasurableSet[Filtration.piLT n] A) {Z : (Π i, X i) → α}
    (hZ : Measurable[Filtration.piLT n] Z) {f : α × (Π k, X (k + n)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (Z ω, fun k ↦ ω (k + n)) ∂Measure.infinitePi μ =
      ∫⁻ ω in A, ∫⁻ ω', f (Z ω, ω') ∂Measure.infinitePi (fun k ↦ μ (k + n))
        ∂Measure.infinitePi μ :=
  -- `f (Z ·, ·)` is measurable for the product of `Filtration.piLT n` and of the next terms
  ((hasCondDistrib_comp_add_right_infinitePi μ n).restrict_preimage
    hA).lintegral_comp_prodMk_eq_lintegral_lintegral (g := fun p ↦ f (Z p.1, p.2))
    (hf.comp ((hZ.comp measurable_fst).prodMk measurable_snd))

/-- **The Markov property at the time `n`, for events.** Let `A` be an event of the first `n` terms,
`Z` a variable that is measurable for these terms, and `s` a measurable set of pairs of a value of
`Z` and of a sequence of next terms. Under a product of probability measures `μ i`, the probability
that `A` holds and that `Z` and the next terms form a pair in `s` is the integral over `A` of the
probability of the section of `s` at `Z ω` under the law of the next terms. -/
theorem infinitePi_inter_preimage_prodMk_comp_add_right {A : Set (Π i, X i)}
    (hA : MeasurableSet[Filtration.piLT n] A) {Z : (Π i, X i) → α}
    (hZ : Measurable[Filtration.piLT n] Z) {s : Set (α × (Π k, X (k + n)))} (hs : MeasurableSet s) :
    Measure.infinitePi μ (A ∩ (fun ω ↦ (Z ω, fun k ↦ ω (k + n))) ⁻¹' s) =
      ∫⁻ ω in A, Measure.infinitePi (fun k ↦ μ (k + n)) (Prod.mk (Z ω) ⁻¹' s)
        ∂Measure.infinitePi μ := by
  have hY : Measurable fun ω : Π i, X i ↦ (Z ω, fun k ↦ ω (k + n)) :=
    (hZ.mono (Filtration.piLT.le n) le_rfl).prodMk (by fun_prop)
  have h := setLIntegral_prodMk_comp_add_right_infinitePi μ hA hZ (measurable_one.indicator hs)
  rw [Set.inter_comm, ← Measure.restrict_apply (hY hs), ← lintegral_indicator_one (hY hs)]
  -- the indicator of a preimage is, by definition, the composition of the indicator with the map
  exact h.trans (lintegral_congr fun ω ↦ lintegral_indicator_one (measurable_prodMk_left hs))

/-- **The mean of a random time that waits for `n` terms.** Let `A` be an event of the first `n`
terms, `Z` a variable that is measurable for these terms, and `σ z` random times on the next terms,
jointly measurable in `z` and in these terms. Under a product of probability measures `μ i`, the
integral over `A` of the time `n + σ (Z ω)`, read on the next terms, is `n` times the probability of
`A` plus the integral over `A` of the mean of `σ (Z ω)` under the law of the next terms. -/
theorem setLIntegral_toENNReal_natCast_add_infinitePi {A : Set (Π i, X i)}
    (hA : MeasurableSet[Filtration.piLT n] A) {Z : (Π i, X i) → α}
    (hZ : Measurable[Filtration.piLT n] Z) {σ : α → (Π k, X (k + n)) → WithTop ℕ}
    (hσ : Measurable fun p : α × (Π k, X (k + n)) ↦ σ p.1 p.2) :
    ∫⁻ ω in A, ENat.toENNReal (n + σ (Z ω) fun k ↦ ω (k + n) : WithTop ℕ)
        ∂Measure.infinitePi μ =
      n * Measure.infinitePi μ A + ∫⁻ ω in A, ∫⁻ ω', ENat.toENNReal (σ (Z ω) ω')
        ∂Measure.infinitePi (fun k ↦ μ (k + n)) ∂Measure.infinitePi μ := by
  simp_rw [ENat.toENNReal_withTop_add, ENat.toENNReal_withTop_natCast]
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  congr 1
  exact setLIntegral_prodMk_comp_add_right_infinitePi μ hA hZ
    ((measurable_of_countable fun t : WithTop ℕ ↦ ENat.toENNReal t).comp hσ)

/-- **The Markov property at the time `n` of an i.i.d. sequence, for functions chosen from the first
`n` terms.** Under the i.i.d. law of a probability measure `P`, for an event `A` of the first `n`
terms, a variable `Z` that is measurable for these terms and a measurable `f ≥ 0`, the integral over
`A` of `f (Z ω, ·)` at the shifted sequence is the integral over `A` of its mean under the same
i.i.d. law. -/
theorem setLIntegral_prodMk_shift_iterate_infinitePi {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P : Measure 𝓧) [IsProbabilityMeasure P] {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[Filtration.piLT n] A) {Z : (ℕ → 𝓧) → α}
    (hZ : Measurable[Filtration.piLT n] Z) {f : α × (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (Z ω, (shift 𝓧)^[n] ω) ∂Measure.infinitePi (fun _ ↦ P) =
      ∫⁻ ω in A, ∫⁻ ω', f (Z ω, ω') ∂Measure.infinitePi (fun _ ↦ P)
        ∂Measure.infinitePi (fun _ ↦ P) := by
  rw [shift_iterate_eq_reindex]
  exact setLIntegral_prodMk_comp_add_right_infinitePi (fun _ ↦ P) hA hZ hf

end ProbabilityTheory
