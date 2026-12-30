/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ProductMeasure
import LMLExplore.Algebra.BigOperators.Group.Finset.Indicator
import LMLExplore.Algebra.GroupWithZero.Indicator
import LMLExplore.Data.ENat.Basic
import LMLExplore.Logic.Function.DependsOn
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Probability.Process.StoppedValue

/-!
# Restarting at a stopping time of an i.i.d. sequence

The observations are the coordinates of `ℕ → 𝓧`. A random time `σ : (ℕ → 𝓧) → ℕ`, counted in
observations, is a stopping time of the filtration `Filtration.piLT` of the observations exactly
when it is measurable and determined by the observations before it, `DependsOnBefore σ σ`
(`ProbabilityTheory.isStoppingTime_piLT_iff_dependsOnBefore`). Below, a stopping time `σ` means
such a random time; the lemmas assume `DependsOnBefore σ σ`, and `Measurable σ` where it is
needed. A function `f` is known at time `σ` when it is determined by the observations before
`σ`, `DependsOnBefore σ f`.

Under an i.i.d. law the observations after a stopping time `σ` are independent of what is known at
time `σ`, and they are again i.i.d. with the same law: on the event `{σ ≤ N}`, the expectation of
`f * g σ ∘ (shift 𝓧)^[σ]` splits along the values of `σ` into products of expectations
(`ProbabilityTheory.DependsOnBefore.lintegral_indicator_mul_comp_shift_iterate`). This is the
strong Markov property of an i.i.d. sequence at a stopping time, on the event that it is at most
`N`.

Restarting a round of duration `σ` and payoff `V` on the fresh observations each time it ends gives
the restart times `restartTime σ j`, the number of observations used by the first `j` rounds, and
the products `restartPayoff σ V j` of the payoffs of the first `j` rounds. The restart times are
determined by the observations before them, and measurable when `σ` is, so they are stopping
times; the payoffs of the first `j` rounds are known at time `restartTime σ j`.

When every round uses at least one observation, the rounds completed within the first `n`
observations are the first `restartCount σ n` ones. Under an i.i.d. law, Wald's identity at the
restart times gives the elementary renewal bound `n + 1 ≤ 𝔼 σ (1 + 𝔼 (restartCount σ n))`, for
every `n`: a round restarted each time it ends is completed at least about `n / 𝔼 σ` times within
`n` observations, in expectation. The round in progress after `n` observations is not a typical
round, since longer rounds are more likely to be in progress at a given time: the expectation of a
function `f ≥ 0` of this round is at most `𝔼 (σ f)`, for every `n`.

## Main definitions

* `ProbabilityTheory.DependsOnBefore σ f`: `f` is determined by the first `σ` observations
  (`ProbabilityTheory.dependsOnBefore_iff`).
* `ProbabilityTheory.restartTime σ j`: the number of observations used by the first `j` rounds of
  duration `σ`, each restarted on the fresh observations at the end of the previous one.
* `ProbabilityTheory.restartPayoff σ V j`: the product of the payoffs `V` of these `j` rounds.
* `ProbabilityTheory.restartCount σ n`: the number of these rounds completed within the first `n`
  observations, nondecreasing in `n` (`ProbabilityTheory.monotone_restartCount`).

## Main statements

* `ProbabilityTheory.isStoppingTime_piLT_iff_dependsOnBefore`: the stopping times of the
  filtration `Filtration.piLT` of the observations are the measurable random times determined by
  the observations before them.
* `ProbabilityTheory.DependsOnBefore.lintegral_indicator_mul_comp_shift_iterate`,
  `ProbabilityTheory.DependsOnBefore.lintegral_indicator_mul_comp_shift_iterate_eq_mul`,
  `ProbabilityTheory.DependsOnBefore.lintegral_indicator_comp_shift_iterate`,
  `ProbabilityTheory.DependsOnBefore.integral_indicator_comp_shift_iterate`: the strong Markov
  property of an i.i.d. sequence at a stopping time `σ`, on the event `{σ ≤ N}`.
* `ProbabilityTheory.DependsOnBefore.lintegral_indicator_mul_comp_shift_iterate_le_mul`: the
  inequality that follows from it when the functions of the observations after time `σ` have
  expectations at most `c`.
* `ProbabilityTheory.dependsOnBefore_restartTime`,
  `ProbabilityTheory.dependsOnBefore_restartPayoff`: the restart times are determined by the
  observations before them (with `ProbabilityTheory.measurable_restartTime`, they are stopping
  times), and the payoffs of the first `j` rounds are known at the end of these rounds.
* `Measurable.restartTime`, `Measurable.restartPayoff`, `Measurable.restartCount`: the restart
  times, the products of payoffs and the numbers of completed rounds are jointly measurable in the
  round and in the observations, for rounds that depend measurably on a parameter.
* `ProbabilityTheory.restartTime_le_iff_le_restartCount`: when every round uses at least one
  observation, the first `j` rounds end within the first `n` observations exactly when
  `j ≤ restartCount σ n`.
* `ProbabilityTheory.measurable_toNat_min_and_dependsOnBefore`: a stopping time capped at a
  constant is a round, measurable and determined by the observations before it.
* `ProbabilityTheory.lintegral_sum_range_restartCount_add_one`: Wald's identity for the rounds that
  start within the first `n` observations, under an i.i.d. law.
* `ProbabilityTheory.lintegral_comp_shift_iterate_restartTime_restartCount_le`: the expectation of a
  function `f ≥ 0` of the unfinished round is at most `𝔼 (σ f)`, under an i.i.d. law.
* `ProbabilityTheory.natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount`: the
  elementary renewal bound `n + 1 ≤ 𝔼 σ (1 + 𝔼 (restartCount σ n))` under an i.i.d. law.
* `ProbabilityTheory.add_one_div_sub_one_le_integral_restartCount_toNat_min`: for a stopping time
  `T ≥ 1` capped at a constant, `(n + 1) / 𝔼 T - 1 ≤ 𝔼 (restartCount (min T M) n)`.

## Implementation notes

The definitions and the restart lemmas are adapted from
`EValuesResearch/Results/BipolarRateAux.lean` (commit `dd4072f`) in the paper project
`RemyDegenne/evalues_research`, where they are used to prove the Wald inequality at the bipolar
rate of [EVR26, Note 01].

The number of completed rounds and the elementary renewal bound are adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `625030a`, where they serve the restarted alarm of the
proof of Theorem 4.8 of [Ram26]. Tau Ceti's renewal theory (`TauCeti.Probability.renewalCountNat`)
takes i.i.d. increments as given; here the durations of the rounds are a stopping time read on the
successive fresh observations, and the bound follows from the strong Markov property at the restart
times, without the law of the durations.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 01,
  `results/01-bipolar-rate.md`.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory
open TauCeti.Probability (shift measurable_shift_iterate)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-! ### Functions determined by the observations before a random time -/

/-- `f` is determined by the first `σ` observations: if `σ ω ≤ u` and `ω'` agrees with `ω` on the
first `u` observations, then `f ω' = f ω`. For `f = σ`, this says that `σ` is determined by the
observations before it; together with `Measurable σ`, this is the same as `σ` being a stopping
time of `Filtration.piLT` counted in observations
(`ProbabilityTheory.isStoppingTime_piLT_iff_dependsOnBefore`). -/
def DependsOnBefore {β : Type*} (σ : (ℕ → 𝓧) → ℕ) (f : (ℕ → 𝓧) → β) : Prop :=
  ∀ ⦃u : ℕ⦄ ⦃ω ω' : ℕ → 𝓧⦄, (∀ i < u, ω i = ω' i) → σ ω ≤ u → f ω' = f ω

/-- The defining property of `DependsOnBefore`. -/
lemma dependsOnBefore_iff {β : Type*} {σ : (ℕ → 𝓧) → ℕ} {f : (ℕ → 𝓧) → β} :
    DependsOnBefore σ f ↔
      ∀ ⦃u : ℕ⦄ ⦃ω ω' : ℕ → 𝓧⦄, (∀ i < u, ω i = ω' i) → σ ω ≤ u → f ω' = f ω :=
  Iff.rfl

namespace DependsOnBefore

variable {σ : (ℕ → 𝓧) → ℕ} {β : Type*} {f : (ℕ → 𝓧) → β}

/-- For a stopping time `σ`, whether `σ = t` is determined by the first `t` observations. -/
lemma eq_iff_of_eqOn (hσ : DependsOnBefore σ σ) {t : ℕ} {ω ω' : ℕ → 𝓧}
    (h : ∀ i < t, ω i = ω' i) : σ ω' = t ↔ σ ω = t :=
  ⟨fun h' ↦ (hσ (fun i hi ↦ (h i hi).symm) h'.le).trans h', fun h' ↦ (hσ h h'.le).trans h'⟩

/-- For a stopping time `σ`, whether `σ ≤ N` is determined by the first `N` observations. -/
lemma le_iff_of_eqOn (hσ : DependsOnBefore σ σ) {N : ℕ} {ω ω' : ℕ → 𝓧}
    (h : ∀ i < N, ω i = ω' i) : σ ω' ≤ N ↔ σ ω ≤ N :=
  ⟨fun h' ↦ hσ (fun i hi ↦ (h i hi).symm) h' ▸ h', fun h' ↦ (hσ h h').symm ▸ h'⟩

/-- On the event `{σ = t}`, a function known at the stopping time `σ` is a function of the first
`t` observations. -/
lemma dependsOn_indicator_eq [Zero β] (hσ : DependsOnBefore σ σ) (hf : DependsOnBefore σ f)
    (t : ℕ) : DependsOn ({ω | σ ω = t}.indicator f) (Set.Iio t) :=
  dependsOn_indicator_of_eqOn (fun _ _ h ↦ hσ.eq_iff_of_eqOn h) fun _ _ h hω ↦ hf h hω.le

/-- On the event `{σ ≤ N}`, a function known at the stopping time `σ` is a function of the first
`N` observations. -/
lemma dependsOn_indicator_le [Zero β] (hσ : DependsOnBefore σ σ) (hf : DependsOnBefore σ f)
    (N : ℕ) : DependsOn ({ω | σ ω ≤ N}.indicator f) (Set.Iio N) :=
  dependsOn_indicator_of_eqOn (fun _ _ h ↦ hσ.le_iff_of_eqOn h) fun _ _ h hω ↦ hf h hω

end DependsOnBefore

/-- **Stopping times counted in observations.** A random time `σ` with values in `ℕ` is a stopping
time of the filtration `Filtration.piLT` of the observations, whose time `n` has seen the first
`n` observations, exactly when it is measurable and determined by the observations before it. -/
theorem isStoppingTime_piLT_iff_dependsOnBefore {σ : (ℕ → 𝓧) → ℕ} :
    IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (fun ω ↦ (σ ω : WithTop ℕ)) ↔
      Measurable σ ∧ DependsOnBefore σ σ := by
  refine ⟨fun hσ ↦ ⟨hσ.measurable'.untopA, fun u ω ω' h hu ↦ ?_⟩,
    fun ⟨hσm, hσ⟩ n ↦ ?_⟩
  · exact WithTop.coe_injective (hσ.eq_of_forall_lt rfl fun i hi ↦ h i (by omega))
  · have hm : Measurable fun ω ↦ σ ω ≤ n :=
      measurable_mem.2 (hσm (MeasurableSet.of_discrete (s := {m : ℕ | m ≤ n})))
    have hmn := Filtration.measurable_piLT_of_dependsOn hm
      fun ω ω' h ↦ propext (hσ.le_iff_of_eqOn fun i hi ↦ (h i hi).symm)
    convert (@measurable_mem _ {ω | σ ω ≤ n} (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) n)).1 hmn
      using 1
    ext ω
    simp

/-- **A stopping time capped at a constant is a round.** For a stopping time `T` of the filtration
`Filtration.piLT` of the observations, with values in `WithTop ℕ`, and a constant `M`, the random
time `min T M`, read in `ℕ`, is measurable and determined by the observations before it. -/
theorem measurable_toNat_min_and_dependsOnBefore {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) T) (M : ℕ) :
    Measurable (fun ω ↦ ENat.toNat (min (T ω) M : WithTop ℕ)) ∧
      DependsOnBefore (fun ω ↦ ENat.toNat (min (T ω) M : WithTop ℕ))
        (fun ω ↦ ENat.toNat (min (T ω) M : WithTop ℕ)) := by
  refine isStoppingTime_piLT_iff_dependsOnBefore.1 ?_
  -- `min T M` is finite, so it is the cast of its value in `ℕ`
  convert hT.min_const M using 2 with ω
  exact ENat.natCast_toNat_min _ M

/-! ### The strong Markov property at a stopping time -/

/-- A random sequence shifted by a random number of terms is measurable. -/
lemma measurable_shift_iterate_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : Ω → ℕ}
    {x : Ω → ℕ → 𝓧} (hT : Measurable T) (hx : Measurable x) :
    Measurable fun a ↦ (shift 𝓧)^[T a] (x a) :=
  measurable_apply_of_countable (u := fun t a ↦ (shift 𝓧)^[t] (x a))
    (fun t ↦ (measurable_shift_iterate t).comp hx) hT

/-- A measurable function of the observations after a measurable random time `T`, which may depend
on the value of `T`, is measurable. -/
lemma measurable_comp_shift_iterate {β : Type*} [MeasurableSpace β] {f : ℕ → (ℕ → 𝓧) → β}
    {T : (ℕ → 𝓧) → ℕ} (hf : ∀ t, Measurable (f t)) (hT : Measurable T) :
    Measurable fun ω ↦ f (T ω) ((shift 𝓧)^[T ω] ω) :=
  measurable_apply_of_countable (fun t ↦ (hf t).comp (measurable_shift_iterate t)) hT

namespace DependsOnBefore

variable {σ : (ℕ → 𝓧) → ℕ}

/-- **The strong Markov property of an i.i.d. sequence at a stopping time.** Under an i.i.d. law,
on the event that the stopping time `σ` is at most `N`, a function `f` known at time `σ` and a
function `g σ` of the observations after time `σ` have the expectation of their product given by
the sum over the values `t ≤ N` of `σ` of the product of the expectations of `f` on `{σ = t}` and
of `g t`: the observations after time `σ` are independent of what is known at time `σ`, and they
are again i.i.d. with the same law. -/
theorem lintegral_indicator_mul_comp_shift_iterate (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : DependsOnBefore σ f) (hfm : Measurable f)
    {g : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hg : ∀ t, Measurable (g t)) (P : Measure 𝓧)
    [IsProbabilityMeasure P] (N : ℕ) :
    ∫⁻ ω, {ω | σ ω ≤ N}.indicator (fun ω ↦ f ω * g (σ ω) ((shift 𝓧)^[σ ω] ω)) ω
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      ∑ t ∈ Finset.range (N + 1),
        (∫⁻ ω, {ω | σ ω = t}.indicator f ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) *
          ∫⁻ ω, g t ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  have hft (t : ℕ) : Measurable ({ω | σ ω = t}.indicator f) :=
    hfm.indicator (hσm (measurableSet_singleton t))
  have hsum (ω : ℕ → 𝓧) :
      {ω | σ ω ≤ N}.indicator (fun ω ↦ f ω * g (σ ω) ((shift 𝓧)^[σ ω] ω)) ω =
        ∑ t ∈ Finset.range (N + 1), {ω | σ ω = t}.indicator f ω * g t ((shift 𝓧)^[t] ω) := by
    rw [← Finset.sum_range_indicator_setOf_eq]
    exact Finset.sum_congr rfl fun t _ ↦
      (Set.indicator_setOf_eq_mul_apply σ t f (fun s ω ↦ g s ((shift 𝓧)^[s] ω)) ω).symm
  simp_rw [hsum]
  refine (lintegral_finsetSum _ fun t _ ↦
    (hft t).mul ((hg t).comp (measurable_shift_iterate t))).trans ?_
  exact Finset.sum_congr rfl fun t _ ↦
    lintegral_mul_comp_shift_iterate P (Filtration.measurable_piLT_of_dependsOn (hft t)
      (hσ.dependsOn_indicator_eq hf t)) (hg t)

/-- **The strong Markov inequality of an i.i.d. sequence at a stopping time.** Under an i.i.d. law,
on the event that the stopping time `σ` is at most `N`, the product of a function `f` known at time
`σ` and of a function `g σ` of the observations after time `σ` has expectation at most `c` times the
expectation of `f` on `{σ ≤ N}`, when `g t` has expectation at most `c` for every `t ≤ N`. -/
theorem lintegral_indicator_mul_comp_shift_iterate_le_mul (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : DependsOnBefore σ f) (hfm : Measurable f)
    {g : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hg : ∀ t, Measurable (g t)) (P : Measure 𝓧)
    [IsProbabilityMeasure P] {N : ℕ} {c : ℝ≥0∞}
    (hgc : ∀ t ≤ N, ∫⁻ ω, g t ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ c) :
    ∫⁻ ω, {ω | σ ω ≤ N}.indicator (fun ω ↦ f ω * g (σ ω) ((shift 𝓧)^[σ ω] ω)) ω
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
      (∫⁻ ω, {ω | σ ω ≤ N}.indicator f ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) * c := by
  rw [hσ.lintegral_indicator_mul_comp_shift_iterate hσm hf hfm hg P N,
    ← sum_range_lintegral_indicator_setOf_eq hσm.aemeasurable hfm.aemeasurable, Finset.sum_mul]
  gcongr with t ht
  exact hgc t (Finset.mem_range_succ_iff.1 ht)

/-- **The strong Markov property of an i.i.d. sequence at a stopping time**, for a function `g` that
does not depend on the value of the stopping time. Under an i.i.d. law, on the event that the
stopping time `σ` is at most `N`, the product of a function `f` known at time `σ` and of a function
`g` of the observations after time `σ` has expectation the product of the expectation of `f` on
`{σ ≤ N}` and of the expectation of `g`. -/
theorem lintegral_indicator_mul_comp_shift_iterate_eq_mul (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : DependsOnBefore σ f) (hfm : Measurable f)
    {g : (ℕ → 𝓧) → ℝ≥0∞} (hg : Measurable g) (P : Measure 𝓧) [IsProbabilityMeasure P] (N : ℕ) :
    ∫⁻ ω, {ω | σ ω ≤ N}.indicator (fun ω ↦ f ω * g ((shift 𝓧)^[σ ω] ω)) ω
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      (∫⁻ ω, {ω | σ ω ≤ N}.indicator f ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) *
        ∫⁻ ω, g ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  rw [hσ.lintegral_indicator_mul_comp_shift_iterate hσm hf hfm (g := fun _ ↦ g) (fun _ ↦ hg) P N,
    ← Finset.sum_mul,
    sum_range_lintegral_indicator_setOf_eq hσm.aemeasurable hfm.aemeasurable]

/-- **The strong Markov property of an i.i.d. sequence at a stopping time**, for a measurable
function `g` with values in `ℝ≥0∞`. Under an i.i.d. law, on the event that the stopping time `σ`
is at most `N`, the function `g` of the observations after time `σ` has expectation the measure of
`{σ ≤ N}` times the expectation of `g`. -/
theorem lintegral_indicator_comp_shift_iterate (hσ : DependsOnBefore σ σ) (hσm : Measurable σ)
    (P : Measure 𝓧) [IsProbabilityMeasure P] {g : (ℕ → 𝓧) → ℝ≥0∞} (hg : Measurable g) (N : ℕ) :
    ∫⁻ ω, {ω | σ ω ≤ N}.indicator (fun ω ↦ g ((shift 𝓧)^[σ ω] ω)) ω
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | σ ω ≤ N} *
        ∫⁻ ω, g ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  have h := hσ.lintegral_indicator_mul_comp_shift_iterate_eq_mul hσm (f := 1)
    (dependsOnBefore_iff.2 fun _ _ _ _ _ ↦ rfl) measurable_one hg P N
  simp only [Pi.one_apply, one_mul] at h
  rw [h, lintegral_indicator_one (s := {ω | σ ω ≤ N}) (hσm measurableSet_Iic)]

/-- **The strong Markov property of an i.i.d. sequence at a stopping time**, for a real
integrable function `g`. Under an i.i.d. law, on the event that the stopping time `σ` is at most
`N`, the function `g` of the observations after time `σ` has expectation the probability of
`{σ ≤ N}` times the expectation of `g`. -/
theorem integral_indicator_comp_shift_iterate (hσ : DependsOnBefore σ σ) (hσm : Measurable σ)
    (P : Measure 𝓧) [IsProbabilityMeasure P] {g : (ℕ → 𝓧) → ℝ} (hg : Measurable g)
    (hgi : Integrable g (Measure.infinitePi fun _ : ℕ ↦ P)) (N : ℕ) :
    ∫ ω, {ω | σ ω ≤ N}.indicator (fun ω ↦ g ((shift 𝓧)^[σ ω] ω)) ω
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      (Measure.infinitePi (fun _ : ℕ ↦ P)).real {ω | σ ω ≤ N} *
        ∫ ω, g ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hs (t : ℕ) : MeasurableSet {ω | σ ω = t} := hσm (measurableSet_singleton t)
  have hf (t : ℕ) : Measurable ({ω | σ ω = t}.indicator (1 : (ℕ → 𝓧) → ℝ)) :=
    measurable_one.indicator (hs t)
  have hfg (t : ℕ) : Integrable (fun ω ↦
      {ω | σ ω = t}.indicator (1 : (ℕ → 𝓧) → ℝ) ω * g ((shift 𝓧)^[t] ω)) μ := by
    have h := ((measurePreserving_shift_iterate P t).integrable_comp_of_integrable hgi).indicator
      (hs t)
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : σ ω = t <;> simp [Set.indicator, hω]
  have hsum (ω : ℕ → 𝓧) : {ω | σ ω ≤ N}.indicator (fun ω ↦ g ((shift 𝓧)^[σ ω] ω)) ω =
      ∑ t ∈ Finset.range (N + 1),
        {ω | σ ω = t}.indicator (1 : (ℕ → 𝓧) → ℝ) ω * g ((shift 𝓧)^[t] ω) := by
    rw [← Finset.sum_range_indicator_setOf_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Set.indicator_setOf_eq_mul_apply σ t 1 (fun s ω ↦ g ((shift 𝓧)^[s] ω))]
    simp only [Pi.one_apply, one_mul]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun t _ ↦ hfg t]
  calc ∑ t ∈ Finset.range (N + 1), ∫ ω,
        {ω | σ ω = t}.indicator (1 : (ℕ → 𝓧) → ℝ) ω * g ((shift 𝓧)^[t] ω) ∂μ
  _ = ∑ t ∈ Finset.range (N + 1),
        (∫ ω, {ω | σ ω = t}.indicator (1 : (ℕ → 𝓧) → ℝ) ω ∂μ) * ∫ ω, g ω ∂μ :=
    Finset.sum_congr rfl fun t _ ↦ integral_mul_comp_shift_iterate P
      (Filtration.measurable_piLT_of_dependsOn (hf t)
        (hσ.dependsOn_indicator_eq (fun _ _ _ _ _ ↦ rfl) t)) hg
  _ = μ.real {ω | σ ω ≤ N} * ∫ ω, g ω ∂μ := by
    rw [← Finset.sum_mul, ← integral_finsetSum (f := fun t ω ↦
      {ω | σ ω = t}.indicator (1 : (ℕ → 𝓧) → ℝ) ω) _ fun t _ ↦
        (integrable_const (1 : ℝ)).indicator (hs t)]
    simp_rw [Finset.sum_range_indicator_setOf_eq]
    rw [integral_indicator_one (s := {ω | σ ω ≤ N}) (hσm measurableSet_Iic)]

end DependsOnBefore

/-! ### Restarting a round on the fresh observations

A round is a pair of a duration `σ : (ℕ → 𝓧) → ℕ`, the number of observations that it uses, and a
payoff `V : (ℕ → 𝓧) → ℝ≥0∞`. Restarting the round on the fresh observations at its end gives the
restart times `restartTime σ j` and the products `restartPayoff σ V j` of the payoffs of the first
`j` rounds. -/

section Restart

variable (σ : (ℕ → 𝓧) → ℕ) (V : (ℕ → 𝓧) → ℝ≥0∞)

/-- The number of observations used by the first `j` rounds, when a round that uses `σ ω`
observations is restarted on the fresh observations at its end. -/
def restartTime : ℕ → (ℕ → 𝓧) → ℕ
  | 0 => fun _ ↦ 0
  | j + 1 => fun ω ↦ restartTime j ω + σ ((shift 𝓧)^[restartTime j ω] ω)

/-- The product of the payoffs `V` of the first `j` restarted rounds. -/
noncomputable def restartPayoff : ℕ → (ℕ → 𝓧) → ℝ≥0∞
  | 0 => fun _ ↦ 1
  | j + 1 => fun ω ↦ restartPayoff j ω * V ((shift 𝓧)^[restartTime σ j ω] ω)

/-- The first `0` rounds use no observation. -/
@[simp]
lemma restartTime_zero (ω : ℕ → 𝓧) : restartTime σ 0 ω = 0 :=
  (rfl)

/-- The round after the first `j` ones is played on the observations after them. -/
lemma restartTime_succ (j : ℕ) (ω : ℕ → 𝓧) :
    restartTime σ (j + 1) ω = restartTime σ j ω + σ ((shift 𝓧)^[restartTime σ j ω] ω) :=
  (rfl)

/-- The payoff of no round is `1`. -/
@[simp]
lemma restartPayoff_zero (ω : ℕ → 𝓧) : restartPayoff σ V 0 ω = 1 :=
  (rfl)

/-- The payoff of `j + 1` rounds is that of the first `j` times that of the next one. -/
lemma restartPayoff_succ (j : ℕ) (ω : ℕ → 𝓧) :
    restartPayoff σ V (j + 1) ω =
      restartPayoff σ V j ω * V ((shift 𝓧)^[restartTime σ j ω] ω) :=
  (rfl)

/-- The restart times are nondecreasing in the number of rounds. -/
lemma monotone_restartTime (ω : ℕ → 𝓧) : Monotone fun j ↦ restartTime σ j ω :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- The first `j` rounds use the sum of their durations. -/
lemma restartTime_eq_sum (j : ℕ) (ω : ℕ → 𝓧) :
    restartTime σ j ω = ∑ i ∈ Finset.range j, σ ((shift 𝓧)^[restartTime σ i ω] ω) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Finset.sum_range_succ, ← ih, restartTime_succ]

/-- The payoff of the first `j` rounds is the product of their payoffs. -/
lemma restartPayoff_eq_prod (j : ℕ) (ω : ℕ → 𝓧) :
    restartPayoff σ V j ω = ∏ i ∈ Finset.range j, V ((shift 𝓧)^[restartTime σ i ω] ω) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Finset.prod_range_succ, ← ih, restartPayoff_succ]

variable {σ V}

/-- If every round uses at least one observation, `j` rounds use at least `j` observations. -/
lemma le_restartTime (hσ1 : ∀ ω, 1 ≤ σ ω) (j : ℕ) (ω : ℕ → 𝓧) : j ≤ restartTime σ j ω := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact Nat.add_le_add ih (hσ1 _)

/-- If every round uses at least one observation, the restart times are increasing in the number of
rounds. -/
lemma strictMono_restartTime (hσ1 : ∀ ω, 1 ≤ σ ω) (ω : ℕ → 𝓧) :
    StrictMono fun j ↦ restartTime σ j ω :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_add_of_pos_right (hσ1 _)

/-- The restart times are jointly measurable in the duration of the rounds and in the observations:
for a duration `σ a` that is jointly measurable in a parameter `a` and in the observations, and for
observations `x a` that are a measurable function of `a`. -/
lemma _root_.Measurable.restartTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {σ : Ω → (ℕ → 𝓧) → ℕ}
    {x : Ω → ℕ → 𝓧} (hσ : Measurable (Function.uncurry σ)) (hx : Measurable x) (j : ℕ) :
    Measurable fun a ↦ ProbabilityTheory.restartTime (σ a) j (x a) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact ih.add (hσ.comp (measurable_id.prodMk (measurable_shift_iterate_apply ih hx)))

/-- The products of the payoffs of the restarted rounds are jointly measurable in the duration and
in the payoff of the rounds and in the observations: for a duration `σ a` and a payoff `V a` that
are jointly measurable in a parameter `a` and in the observations, and for observations `x a` that
are a measurable function of `a`. -/
lemma _root_.Measurable.restartPayoff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {σ : Ω → (ℕ → 𝓧) → ℕ} {V : Ω → (ℕ → 𝓧) → ℝ≥0∞} {x : Ω → ℕ → 𝓧}
    (hσ : Measurable (Function.uncurry σ)) (hV : Measurable (Function.uncurry V))
    (hx : Measurable x) (j : ℕ) :
    Measurable fun a ↦ ProbabilityTheory.restartPayoff (σ a) (V a) j (x a) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact ih.mul (hV.comp (measurable_id.prodMk
      (measurable_shift_iterate_apply (hσ.restartTime hx j) hx)))

/-- The restart times are measurable. -/
lemma measurable_restartTime (hσm : Measurable σ) (j : ℕ) : Measurable (restartTime σ j) :=
  Measurable.restartTime (σ := fun _ : ℕ → 𝓧 ↦ σ) (hσm.comp measurable_snd) measurable_id j

/-- The products of the payoffs of the restarted rounds are measurable. -/
lemma measurable_restartPayoff (hσm : Measurable σ) (hVm : Measurable V) (j : ℕ) :
    Measurable (restartPayoff σ V j) :=
  Measurable.restartPayoff (σ := fun _ : ℕ → 𝓧 ↦ σ) (V := fun _ : ℕ → 𝓧 ↦ V)
    (hσm.comp measurable_snd) (hVm.comp measurable_snd) measurable_id j

/-- **The restart times are determined by the observations before them.** If the duration `σ` of
a round is determined by the observations before it, so is the number of observations used by the
first `j` restarted rounds. Together with `measurable_restartTime`, the restart times are stopping
times of `Filtration.piLT` (`isStoppingTime_piLT_iff_dependsOnBefore`). -/
lemma dependsOnBefore_restartTime (hσ : DependsOnBefore σ σ) (j : ℕ) :
    DependsOnBefore (restartTime σ j) (restartTime σ j) := by
  intro t ω ω' h hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [restartTime_succ] at hj
    rw [restartTime_succ, restartTime_succ, ih (by omega),
      hσ (shift_iterate_eqOn h (restartTime σ j ω)) (by omega)]

/-- **The payoffs of the restarted rounds are known at their end.** If the duration `σ` of a round
is determined by the observations before it and its payoff `V` is known at time `σ`, the payoff
of the first `j` restarted rounds is known at the time `restartTime σ j` that they end. -/
lemma dependsOnBefore_restartPayoff (hσ : DependsOnBefore σ σ) (hV : DependsOnBefore σ V)
    (j : ℕ) : DependsOnBefore (restartTime σ j) (restartPayoff σ V j) := by
  intro t ω ω' h hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [restartTime_succ] at hj
    rw [restartPayoff_succ, restartPayoff_succ, dependsOnBefore_restartTime hσ j h (by omega),
      ih (by omega), hV (shift_iterate_eqOn h (restartTime σ j ω)) (by omega)]

/-- The payoff of the first `j` rounds, each paying `c ρ ^ σ`, is `c ^ j ρ ^ (restartTime σ j)`. -/
@[simp]
lemma restartPayoff_const_mul_pow (c ρ : ℝ≥0∞) (j : ℕ) (ω : ℕ → 𝓧) :
    restartPayoff σ (fun ω ↦ c * ρ ^ σ ω) j ω = c ^ j * ρ ^ restartTime σ j ω := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [restartPayoff_succ, restartTime_succ, ih, pow_succ, pow_add]
    ring

end Restart

/-! ### The number of completed rounds

When every round uses at least one observation, the rounds that end within the first `n`
observations are the first `restartCount σ n` ones (`restartTime_le_iff_le_restartCount`). Under an
i.i.d. law, Wald's identity at the restart times gives the elementary renewal bound
`n + 1 ≤ 𝔼 σ (1 + 𝔼 (restartCount σ n))`: the rounds that start within the first `n` observations
use more than `n` observations, and each of them uses `𝔼 σ` in expectation. -/

section Count

variable {σ : (ℕ → 𝓧) → ℕ}

variable (σ) in
/-- The number of restarted rounds of duration `σ` completed within the first `n` observations:
the number of `k < n` with `restartTime σ (k + 1) ≤ n`. When every round uses at least one
observation, no round after the `n`-th ends by time `n`, so these are all the completed rounds
(`ProbabilityTheory.restartTime_le_iff_le_restartCount`). -/
def restartCount (n : ℕ) (ω : ℕ → 𝓧) : ℕ :=
  Nat.count (fun k ↦ restartTime σ (k + 1) ω ≤ n) n

/-- The number of completed rounds, by definition. -/
lemma restartCount_def (n : ℕ) (ω : ℕ → 𝓧) :
    restartCount σ n ω = Nat.count (fun k ↦ restartTime σ (k + 1) ω ≤ n) n :=
  (rfl)

/-- No round is completed within no observation. -/
@[simp]
lemma restartCount_zero (ω : ℕ → 𝓧) : restartCount σ 0 ω = 0 := by
  rw [restartCount_def, Nat.count_zero]

/-- At most `n` rounds are completed within the first `n` observations. -/
lemma restartCount_le (n : ℕ) (ω : ℕ → 𝓧) : restartCount σ n ω ≤ n := by
  rw [restartCount_def]
  exact Nat.count_le _

/-- The number of completed rounds grows with the number of observations. -/
lemma monotone_restartCount (ω : ℕ → 𝓧) : Monotone fun n ↦ restartCount σ n ω := fun n m hnm ↦ by
  simp only [restartCount_def]
  exact (Nat.count_monotone _ hnm).trans (Nat.count_mono_left fun _ _ hk ↦ hk.trans hnm)

/-- **The completed rounds.** When every round uses at least one observation, the first `j`
rounds end within the first `n` observations exactly when `j` is at most the number
`restartCount σ n` of rounds completed within the first `n` observations. -/
lemma restartTime_le_iff_le_restartCount (hσ1 : ∀ ω, 1 ≤ σ ω) {j n : ℕ} {ω : ℕ → 𝓧} :
    restartTime σ j ω ≤ n ↔ j ≤ restartCount σ n ω := by
  -- `J` is the first round that ends after time `n`; it is at most `n + 1`
  have h : ∃ j, n < restartTime σ j ω :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_restartTime hσ1 (n + 1) ω)⟩
  set J := Nat.find h
  have hJn : J ≤ n + 1 :=
    Nat.find_min' h (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_restartTime hσ1 (n + 1) ω))
  have hJ1 : 1 ≤ J := (Nat.find_pos h).2 (by simp)
  have hJ (i : ℕ) : restartTime σ i ω ≤ n ↔ i < J :=
    ⟨fun hi ↦ lt_of_not_ge fun hJi ↦ (Nat.find_spec h).not_ge
      ((monotone_restartTime σ ω hJi).trans hi), fun hi ↦ not_lt.1 (Nat.find_min h hi)⟩
  have hcount : restartCount σ n ω = J - 1 := by
    rw [restartCount_def, Nat.count_eq_card_filter_range, ← Finset.card_range (J - 1)]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, hJ]
    omega
  rw [hJ, hcount]
  omega

/-- The rounds completed within the first `n` observations end by time `n`. -/
lemma restartTime_restartCount_le (hσ1 : ∀ ω, 1 ≤ σ ω) (n : ℕ) (ω : ℕ → 𝓧) :
    restartTime σ (restartCount σ n ω) ω ≤ n :=
  (restartTime_le_iff_le_restartCount hσ1).2 le_rfl

/-- The round after those completed within the first `n` observations ends after time `n`. -/
lemma lt_restartTime_restartCount_add_one (hσ1 : ∀ ω, 1 ≤ σ ω) (n : ℕ) (ω : ℕ → 𝓧) :
    n < restartTime σ (restartCount σ n ω + 1) ω :=
  not_le.1 fun h ↦ (Nat.lt_succ_self _).not_ge ((restartTime_le_iff_le_restartCount hσ1).1 h)

/-- The number of completed rounds is jointly measurable in the duration of the rounds and in the
observations: for a duration `σ a` that is jointly measurable in a parameter `a` and in the
observations, and for observations `x a` that are a measurable function of `a`. -/
lemma _root_.Measurable.restartCount {Ω : Type*} {mΩ : MeasurableSpace Ω} {σ : Ω → (ℕ → 𝓧) → ℕ}
    {x : Ω → ℕ → 𝓧} (hσ : Measurable (Function.uncurry σ)) (hx : Measurable x) (n : ℕ) :
    Measurable fun a ↦ ProbabilityTheory.restartCount (σ a) n (x a) := by
  simp only [restartCount_def, Nat.count_eq_card_filter_range, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun k _ ↦
    (measurable_from_nat (f := fun t : ℕ ↦ if t ≤ n then 1 else 0)).comp
      (hσ.restartTime hx (k + 1))

/-- The number of completed rounds is measurable. -/
lemma measurable_restartCount (hσm : Measurable σ) (n : ℕ) : Measurable (restartCount σ n) :=
  Measurable.restartCount (σ := fun _ : ℕ → 𝓧 ↦ σ) (hσm.comp measurable_snd) measurable_id n

/-- The number of rounds completed within the first `n` observations is a function of these
observations. -/
lemma dependsOn_restartCount (hσ : DependsOnBefore σ σ) (n : ℕ) :
    DependsOn (restartCount σ n) (Set.Iio n) := fun ω ω' h ↦ by
  simp only [restartCount_def, Nat.count_eq_card_filter_range]
  rw [Finset.filter_congr fun k _ ↦
    (dependsOnBefore_restartTime hσ (k + 1)).le_iff_of_eqOn fun i hi ↦ h i hi]

/-- The integral of the number of rounds completed within the first `n` observations is the sum
over `k < n` of the measures of the events that the first `k + 1` rounds end within them. -/
lemma lintegral_restartCount (hσm : Measurable σ) (μ : Measure (ℕ → 𝓧)) (n : ℕ) :
    ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂μ =
      ∑ k ∈ Finset.range n, μ {ω | restartTime σ (k + 1) ω ≤ n} := by
  have hm (k : ℕ) : MeasurableSet {ω | restartTime σ (k + 1) ω ≤ n} :=
    measurable_restartTime hσm (k + 1) measurableSet_Iic
  have hpt (ω : ℕ → 𝓧) : (restartCount σ n ω : ℝ≥0∞) =
      ∑ k ∈ Finset.range n, {ω | restartTime σ (k + 1) ω ≤ n}.indicator 1 ω := by
    rw [restartCount_def, Nat.count_eq_card_filter_range, Finset.natCast_card_filter]
    simp [Set.indicator_apply]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun k _ ↦ measurable_one.indicator (hm k)]
  simp_rw [lintegral_indicator_one (hm _)]

/-- The rounds that start within the first `n` observations are the first `restartCount σ n + 1`
ones. -/
private lemma sum_range_restartCount_add_one {M : Type*} [AddCommMonoid M] (hσ1 : ∀ ω, 1 ≤ σ ω)
    (n : ℕ) (ω : ℕ → 𝓧) (g : ℕ → (ℕ → 𝓧) → M) :
    ∑ j ∈ Finset.range (restartCount σ n ω + 1), g j ω =
      ∑ j ∈ Finset.range (n + 1), {ω | restartTime σ j ω ≤ n}.indicator (g j) ω := by
  have hN := restartCount_le (σ := σ) n ω
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, restartTime_le_iff_le_restartCount hσ1]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **Wald's identity for the restarted rounds.** Let the duration `σ ≥ 1` of a round be a stopping
time (measurable and determined by the observations before it), and let `f` be a measurable function
with values in `ℝ≥0∞`, read for each round on the observations from its start on. Under the i.i.d.
law of a probability measure `Q`, the sum of the values of `f` for the rounds that start within the
first `n` observations, the `N_n = restartCount σ n` completed ones and the next one, has
expectation `𝔼 f (1 + 𝔼 N_n)`. -/
theorem lintegral_sum_range_restartCount_add_one (hσ : DependsOnBefore σ σ) (hσm : Measurable σ)
    (hσ1 : ∀ ω, 1 ≤ σ ω) (Q : Measure 𝓧) [IsProbabilityMeasure Q] {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) :
    ∫⁻ ω, ∑ j ∈ Finset.range (restartCount σ n ω + 1), f ((shift 𝓧)^[restartTime σ j ω] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      (∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) *
        (1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) := by
  have hTm (j : ℕ) := measurable_restartTime hσm j
  -- each round that starts within the first `n` observations reads fresh observations
  calc ∫⁻ ω, ∑ j ∈ Finset.range (restartCount σ n ω + 1), f ((shift 𝓧)^[restartTime σ j ω] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ = ∑ j ∈ Finset.range (n + 1), ∫⁻ ω, {ω | restartTime σ j ω ≤ n}.indicator
        (fun ω ↦ f ((shift 𝓧)^[restartTime σ j ω] ω)) ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
    refine (lintegral_congr fun ω ↦ sum_range_restartCount_add_one hσ1 n ω
      fun j ω ↦ f ((shift 𝓧)^[restartTime σ j ω] ω)).trans (lintegral_finsetSum _ fun j _ ↦ ?_)
    exact (measurable_comp_shift_iterate (fun _ ↦ hf) (hTm j)).indicator
      (hTm j measurableSet_Iic)
  _ = (∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) * ∑ j ∈ Finset.range (n + 1),
        Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | restartTime σ j ω ≤ n} := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ ((dependsOnBefore_restartTime hσ
      j).lintegral_indicator_comp_shift_iterate (hTm j) Q hf n).trans (mul_comm _ _)
  _ = _ := by
    rw [lintegral_restartCount hσm, Finset.sum_range_succ', add_comm]
    simp

/-- **The elementary renewal bound.** Let the duration `σ ≥ 1` of a round be a stopping time
(measurable and determined by the observations before it). Under the i.i.d. law of a probability
measure `Q`, the expected number `𝔼 N_n` of restarted rounds completed within the first `n`
observations has `n + 1 ≤ 𝔼 σ (1 + 𝔼 N_n)`. -/
theorem natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount
    (hσ : DependsOnBefore σ σ) (hσm : Measurable σ) (hσ1 : ∀ ω, 1 ≤ σ ω) (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (n : ℕ) :
    (n + 1 : ℝ≥0∞) ≤ (∫⁻ ω, (σ ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) *
      (1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) := by
  -- the rounds that start within the first `n` observations use more than `n` observations
  rw [← lintegral_sum_range_restartCount_add_one hσ hσm hσ1 Q
    (f := fun ω ↦ (σ ω : ℝ≥0∞)) (measurable_from_nat.comp hσm) n]
  calc (n + 1 : ℝ≥0∞) = ∫⁻ _, (n + 1 : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by simp
  _ ≤ _ := lintegral_mono fun ω ↦ by
    have h := lt_restartTime_restartCount_add_one hσ1 n ω
    rw [restartTime_eq_sum] at h
    exact_mod_cast h

/-- **At most one round starts at each time.** When every round uses at least one observation, the
measures of the events that the first `j` rounds end exactly at time `t`, for `j` in a finite set,
sum to at most the total mass. -/
lemma sum_measure_restartTime_eq_le (hσm : Measurable σ) (hσ1 : ∀ ω, 1 ≤ σ ω)
    (μ : Measure (ℕ → 𝓧)) (s : Finset ℕ) (t : ℕ) :
    ∑ j ∈ s, μ {ω | restartTime σ j ω = t} ≤ μ Set.univ := by
  refine sum_measure_le_measure_univ (fun j _ ↦
    (measurable_restartTime hσm j (measurableSet_singleton t)).nullMeasurableSet)
      fun i _ j _ hij ↦ Disjoint.aedisjoint (Set.disjoint_left.2 fun ω hi hj ↦ hij ?_)
  rw [Set.mem_ofPred_eq] at hi hj
  exact (strictMono_restartTime hσ1 ω).injective (hi.trans hj.symm)

/-- **The unfinished round.** Let the duration `σ ≥ 1` of a round be a stopping time (measurable and
determined by the observations before it), and let `f` be a measurable function with values in
`ℝ≥0∞`, read for each round on the observations from its start on. Under the i.i.d. law of a
probability measure `Q`, the value of `f` for the round that is not finished after `n` observations,
the one after the `restartCount σ n` completed ones, has expectation at most `𝔼 (σ f)`, for
every `n`. -/
theorem lintegral_comp_shift_iterate_restartTime_restartCount_le (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) (hσ1 : ∀ ω, 1 ≤ σ ω) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    ∫⁻ ω, f ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      ∫⁻ ω, σ ω * f ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hTm (j : ℕ) := measurable_restartTime hσm j
  -- `f` on the event that a round is longer than `s`
  set g : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun s ↦ {ω | s < σ ω}.indicator f
  have hg (s : ℕ) : Measurable (g s) := hf.indicator (hσm measurableSet_Ioi)
  -- Step 1: the unfinished round starts at a time `t ≤ n` and is longer than `n - t`
  have hpt (ω : ℕ → 𝓧) : f ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) ≤
      ∑ j ∈ Finset.range (n + 1), {ω | restartTime σ j ω ≤ n}.indicator
        (fun ω ↦ g (n - restartTime σ j ω) ((shift 𝓧)^[restartTime σ j ω] ω)) ω := by
    have h1 := restartTime_restartCount_le hσ1 n ω
    have h2 := lt_restartTime_restartCount_add_one hσ1 n ω
    rw [restartTime_succ] at h2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ ↦ zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (restartCount_le (σ := σ) n ω))))
    rw [Set.indicator_of_mem h1]
    exact (Set.indicator_of_mem (s := {ω | _ < σ ω}) (by rw [Set.mem_ofPred_eq]; omega) f).symm
  -- Step 2: integrate, at most one round starting at each time `t`
  calc ∫⁻ ω, f ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) ∂μ
  _ ≤ ∑ j ∈ Finset.range (n + 1), ∫⁻ ω, {ω | restartTime σ j ω ≤ n}.indicator
        (fun ω ↦ g (n - restartTime σ j ω) ((shift 𝓧)^[restartTime σ j ω] ω)) ω ∂μ := by
    refine (lintegral_mono hpt).trans_eq (lintegral_finsetSum _ fun j _ ↦ ?_)
    exact (measurable_comp_shift_iterate (fun t ↦ hg (n - t)) (hTm j)).indicator
      (hTm j measurableSet_Iic)
  _ = ∑ t ∈ Finset.range (n + 1), (∑ j ∈ Finset.range (n + 1), μ {ω | restartTime σ j ω = t}) *
        ∫⁻ ω, g (n - t) ω ∂μ := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := (dependsOnBefore_restartTime hσ j).lintegral_indicator_mul_comp_shift_iterate (hTm j)
      (f := 1) (dependsOnBefore_iff.2 fun _ _ _ _ _ ↦ rfl) measurable_one
      (g := fun t ↦ g (n - t)) (fun t ↦ hg _) Q n
    simp only [Pi.one_apply, one_mul] at h
    exact h.trans (Finset.sum_congr rfl fun t _ ↦ by
      rw [lintegral_indicator_one (s := {ω | restartTime σ j ω = t})
        (hTm j (measurableSet_singleton t))])
  _ ≤ ∑ t ∈ Finset.range (n + 1), ∫⁻ ω, g (n - t) ω ∂μ :=
    Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_left'
      ((sum_measure_restartTime_eq_le hσm hσ1 μ _ t).trans_eq measure_univ)
  _ = ∫⁻ ω, ∑ s ∈ Finset.range (n + 1), g s ω ∂μ := by
    rw [lintegral_finsetSum _ fun s _ ↦ hg s,
      ← Finset.sum_range_reflect (fun s ↦ ∫⁻ ω, g s ω ∂μ)]
    simp
  _ ≤ ∫⁻ ω, σ ω * f ω ∂μ := lintegral_mono fun ω ↦ by
    -- Step 3: `∑ s ≤ n, 𝟙{s < σ} ≤ σ`
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    calc _ ≤ (Finset.range (σ ω)).card :=
          Finset.card_le_card fun s hs ↦ Finset.mem_range.2 (Finset.mem_filter.1 hs).2
    _ = σ ω := Finset.card_range _

/-- **The renewal bound for a capped stopping time.** Let `T ≥ 1` be a stopping time of
`Filtration.piLT`, with values in `WithTop ℕ`, and `M ≥ 1`. Under the i.i.d. law of a probability
measure `Q` under which `T` has a finite expectation `𝔼 T`, the number `N_n` of rounds of duration
`min T M`, restarted each time they end, completed within the first `n` observations satisfies
`(n + 1) / 𝔼 T - 1 ≤ 𝔼 N_n`. -/
theorem add_one_div_sub_one_le_integral_restartCount_toNat_min {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) T) (hT1 : ∀ ω, 1 ≤ T ω)
    {M : ℕ} (hM : 1 ≤ M) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) (n : ℕ) :
    ((n : ℝ) + 1) / (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal - 1 ≤
      ∫ ω, (restartCount (fun ω ↦ ENat.toNat (min (T ω) M : WithTop ℕ)) n ω : ℝ)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
  obtain ⟨hσm, hσ⟩ := measurable_toNat_min_and_dependsOnBefore hT M
  set μ := ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  set EN := ∫⁻ ω, (restartCount (fun ω ↦ ENat.toNat (min (T ω) M : WithTop ℕ)) n ω : ℝ≥0∞)
    ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hENtop : EN ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ?_
    calc EN ≤ ∫⁻ _, (n : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
          lintegral_mono fun ω ↦ by exact_mod_cast restartCount_le n ω
    _ = n := by simp
  -- Step 1: the renewal bound for the capped rounds, which are no longer than `T`
  have h1 : ((n : ℝ≥0∞) + 1) ≤ μ * (1 + EN) := by
    exact (natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount hσ hσm
      (fun ω ↦ ENat.one_le_toNat_min (hT1 ω) hM) Q n).trans (mul_le_mul' (lintegral_mono
        fun ω ↦ ENat.natCast_toNat_min_le_toENNReal (T ω) M) le_rfl)
  -- Step 2: in `ℝ`, where `𝔼 T > 0`
  have h2 : (n : ℝ) + 1 ≤ μ.toReal * (1 + EN.toReal) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hμ (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, hENtop⟩)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hENtop, ENNReal.toReal_one,
      ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top, ENNReal.toReal_natCast,
      ENNReal.toReal_one] at this
  have hμ0 : 0 < μ.toReal := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) ENNReal.toReal_nonneg, zero_mul] at h2
    linarith [n.cast_nonneg (α := ℝ)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
    (measurable_from_nat.comp (measurable_restartCount hσm n)).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [div_sub_one hμ0.ne', div_le_iff₀ hμ0]
  linarith

end Count

end ProbabilityTheory
