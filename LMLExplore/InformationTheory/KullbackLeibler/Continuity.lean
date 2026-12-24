/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Finite
import LMLExplore.MeasureTheory.Measure.SetwiseConvergence
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Limits of the relative entropy on a finite space

Let `μs i` and `νs i` be measures on a finite space with measurable singletons, whose masses on the
points converge along a filter to those of finite measures `μ` and `ν`. The relative entropies
`klDiv (μs i) (νs i)` then converge to `klDiv μ ν` as soon as every point that `μs i` charges
frequently along the filter is charged by `μ` or by `ν`. The value `∞` is included: if `μ` charges a
point that `ν` does not charge, the relative entropies tend to `∞`.

The condition on the points holds in particular
* if `μs i = μ` for every `i`: for a fixed `μ`, `klDiv μ ν` is a continuous function of the masses
  of `ν`, with values in `[0, ∞]`;
* if `ν` charges every point;
* if `νs i = ν` for every `i` and `μs i ≪ ν` eventually.

It cannot be removed: for two points `a` and `b`, with the masses `1 / n` and `exp (- n ^ 2)` of `a`
under two probability measures `μs n` and `νs n`, both sequences converge to the point mass at `b`,
and the relative entropies tend to `∞`.

The case of an infinite limit does not use that the space is finite. On any measurable space,
`klDiv (μs i) (νs i)` tends to `∞` if some set has a mass bounded away from `0` under `μs i` and a
mass that tends to `0` under `νs i`.

## Main statements

* `InformationTheory.tendsto_klDiv_nhds_top_of_tendsto_measure_zero`: the relative entropies tend to
  `∞` if the masses of a set are bounded away from `0` under the first measures and tend to `0`
  under the second ones.
* `InformationTheory.tendsto_klDiv_of_tendsto_measure_singleton`: on a finite space, the relative
  entropies converge, infinite values included, when the masses of the points converge and every
  point of mass `0` under both limits has eventually mass `0` under the first measures.

## Implementation notes

`InformationTheory.tendsto_klDiv_of_tendsto_measure_singleton` is adapted from
`eventually_klDiv_le_of_tendsto_measureReal_singleton` in
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/FiniteTilt.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which is the upper bound of the limit superior
for a fixed first probability measure and a finite limit.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InformationTheory

variable {α ι : Type*} {mα : MeasurableSpace α} {l : Filter ι} {μ ν : Measure α}
  {μs νs : ι → Measure α}

/-- **Relative entropies that tend to infinity.** On any measurable space, let `μs i` and `νs i` be
eventually finite measures. If a set `s` has eventually a mass at least `c ≠ 0` under `μs i`, and if
its mass under `νs i` tends to `0`, then `klDiv (μs i) (νs i)` tends to `∞`. The set `s` need not be
measurable. -/
theorem tendsto_klDiv_nhds_top_of_tendsto_measure_zero (hμs : ∀ᶠ i in l, IsFiniteMeasure (μs i))
    (hνs : ∀ᶠ i in l, IsFiniteMeasure (νs i)) {s : Set α} {c : ℝ≥0∞} (hc : c ≠ 0)
    (hμ : ∀ᶠ i in l, c ≤ μs i s) (hν : Tendsto (fun i ↦ νs i s) l (𝓝 0)) :
    Tendsto (fun i ↦ klDiv (μs i) (νs i)) l (𝓝 ∞) := by
  refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun C ↦ ?_
  have hc1 : min c 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1)
  have hc0 : 0 < (min c 1).toReal := ENNReal.toReal_pos (by simp [hc]) hc1
  -- the entropy inequality `t μ(s) - (exp t - 1) ν(s) ≤ KL(μ ‖ ν)`, at a `t` with
  -- `t * min c 1 = C + 1`
  set t : ℝ := (C + 1) / (min c 1).toReal
  have ht0 : 0 ≤ t := by positivity
  have ht : t * (min c 1).toReal = C + 1 := div_mul_cancel₀ _ hc0.ne'
  have hν' : Tendsto (fun i ↦ (Real.exp t - 1) * (νs i).real s) l (𝓝 0) := by
    simpa [measureReal_def] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hν).const_mul (Real.exp t - 1)
  filter_upwards [hμs, hνs, hμ, hν'.eventually_lt_const one_pos] with i _ _ hμi hνi
  refine lt_of_lt_of_le ?_ (TauCeti.ofReal_mul_measureReal_sub_le_klDiv (s := s) t)
  have hle : (min c 1).toReal ≤ (μs i).real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((min_le_left c 1).trans hμi)
  have := mul_le_mul_of_nonneg_left hle ht0
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg C.coe_nonneg]
  linarith

/-- **Continuity of the relative entropy on a finite space.** On a finite space with measurable
singletons, let the masses `μs i {x}` and `νs i {x}` tend to `μ {x}` and `ν {x}` along a filter for
every point `x`, with `μ` and `ν` finite measures. If every point of mass `0` under both `μ` and `ν`
has eventually mass `0` under `μs i`, then `klDiv (μs i) (νs i)` tends to `klDiv μ ν`, which may be
infinite. The last hypothesis holds if `μs i = μ` for every `i`, and if `ν` charges every point. -/
theorem tendsto_klDiv_of_tendsto_measure_singleton [Finite α] [MeasurableSingletonClass α]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x})))
    (hν : ∀ x, Tendsto (fun i ↦ νs i {x}) l (𝓝 (ν {x})))
    (h : ∀ x, μ {x} = 0 → ν {x} = 0 → ∀ᶠ i in l, μs i {x} = 0) :
    Tendsto (fun i ↦ klDiv (μs i) (νs i)) l (𝓝 (klDiv μ ν)) := by
  have := Fintype.ofFinite α
  have hμ' := tendsto_measure_of_tendsto_measure_singleton hμ
  have hν' := tendsto_measure_of_tendsto_measure_singleton hν
  have hμs : ∀ᶠ i in l, IsFiniteMeasure (μs i) :=
    ((hμ' univ).eventually_lt_const (measure_lt_top μ univ)).mono fun _ hi ↦ ⟨hi⟩
  have hνs : ∀ᶠ i in l, IsFiniteMeasure (νs i) :=
    ((hν' univ).eventually_lt_const (measure_lt_top ν univ)).mono fun _ hi ↦ ⟨hi⟩
  by_cases hac : μ ≪ ν
  swap
  · -- a `ν`-null set that `μ` charges makes the relative entropies tend to `∞`
    obtain ⟨s, hνs0, hμs0⟩ : ∃ s, ν s = 0 ∧ μ s ≠ 0 := by
      contrapose! hac
      exact fun s hs ↦ hac s hs
    obtain ⟨c, hc0, hc⟩ := exists_between (pos_iff_ne_zero.2 hμs0)
    rw [klDiv_of_not_ac hac]
    exact tendsto_klDiv_nhds_top_of_tendsto_measure_zero hμs hνs hc0.ne'
      ((hμ' s).eventually_const_le hc) (by simpa only [hνs0] using hν' s)
  -- otherwise the relative entropies are eventually finite sums, which converge term by term
  have hμr (s : Set α) : Tendsto (fun i ↦ (μs i).real s) l (𝓝 (μ.real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ s)).comp (hμ' s)
  have hνr (s : Set α) : Tendsto (fun i ↦ (νs i).real s) l (𝓝 (ν.real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν s)).comp (hν' s)
  have hterm (x : α) : Tendsto
      (fun i ↦ (μs i).real {x} * Real.log ((μs i).real {x} / (νs i).real {x})) l
      (𝓝 (μ.real {x} * Real.log (μ.real {x} / ν.real {x}))) := by
    rcases eq_or_ne (ν {x}) 0 with hx | hx
    · simp only [measureReal_def, hac hx, ENNReal.toReal_zero, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h x (hac hx) hx] with i hi
      simp [hi]
    · -- `x * log (x / y) = y * (x / y * log (x / y))` is continuous where `y ≠ 0`
      have hx' : ν.real {x} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hx
      have hlim := (hνr {x}).mul ((Real.continuous_mul_log.tendsto _).comp
        ((hμr {x}).div (hνr {x}) hx'))
      rw [← mul_assoc, mul_div_cancel₀ _ hx'] at hlim
      refine hlim.congr' ?_
      filter_upwards [(hνr {x}).eventually_ne hx'] with i hi
      simp only [Function.comp_apply, Pi.div_apply]
      rw [← mul_assoc, mul_div_cancel₀ _ hi]
  have hlim := ENNReal.tendsto_ofReal
    (((tendsto_finsetSum Finset.univ fun x _ ↦ hterm x).add (hνr univ)).sub (hμr univ))
  rw [← LMLExplore.toReal_klDiv_eq_sum_mul_log_div hac,
    ENNReal.ofReal_toReal (klDiv_ne_top hac .of_finite)] at hlim
  refine hlim.congr' ?_
  filter_upwards [hμs, hνs, eventually_absolutelyContinuous_of_tendsto_measure_singleton hν
    fun x hx ↦ h x (hac hx) hx] with i _ _ hi
  rw [← LMLExplore.toReal_klDiv_eq_sum_mul_log_div hi,
    ENNReal.ofReal_toReal (klDiv_ne_top hi .of_finite)]

end InformationTheory
