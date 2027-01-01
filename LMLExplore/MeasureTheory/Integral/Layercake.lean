/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
import LMLExplore.Basic.ENNReal.Floor
import LMLExplore.Data.ENat.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Layer cake formula: Fatou's lemma from the tails, power tails and finitely many levels

The layer cake formula `∫⁻ f ∂μ = ∫_0^∞ μ {t < f} dt` holds for every almost everywhere measurable
`f : α → ℝ≥0∞`. It is the case `p = 1` of Tau Ceti's formula for `∫⁻ f ^ p ∂μ`,
`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`. Mathlib has it with `{t ≤ f}`,
`MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le`, and with `{t < f}` for real functions.

The formula writes the integral of `f` in terms of its tails `μ {t < f}`, so Fatou's lemma holds
for functions `f i` on different measure spaces, as soon as the tails of the limit `g` are at most
the inferior limits of the tails of the `f i`.

By the layer cake formula, the expectation of the positive part of a real random variable `f` is
`E[f⁺] = ∫_0^∞ P(x < f) dx`. If `P(x < f) ≤ c x ^ p` for every level `x > b > 0`, with `p < -1`,
then bounding the tail probability by `1` below `b` and by `c x ^ p` above gives
`∫_0^∞ P(x < f) dx ≤ b - c b ^ (p + 1) / (p + 1)`.

For a quadratic tail `P(x < f) ≤ a / x ²` and the level `b = √a`, this gives `E[f⁺] ≤ 2 √a`. The
proof of [LS, Theorem 9.1] uses this to bound the expected amount by which the index of an optimal
arm under the MOSS algorithm falls below its mean.

A discrete form of the layer cake formula bounds the integral of a function `g ≤ 1` by finitely
many events: for `k : ℕ`, the levels `{j < k g}`, `j < k`, have total measure between `k ∫⁻ g ∂μ`
and `k ∫⁻ g ∂μ + μ univ`, since at least `k g x` and at most `k g x + 1` of the numbers `j < k` lie
below `k g x`. This replaces a test by finitely many events, up to an error `1 / k`, for set
functions on which only the values on finitely many sets are controlled. Comparing `‖f‖` with its
ceiling, the tail-sum formula for `WithTop ℕ`-valued functions bounds `∫⁻ ‖f‖ₑ ∂μ` by the measures
of the sets `{n < ‖f‖}`.

## Main statements

* `MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt`: the layer cake formula with strict
  superlevel sets, for a function with values in `ℝ≥0∞`.
* `MeasureTheory.lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure`:
  **Fatou's lemma from the tails**: if `μ' {t < g} ≤ liminf (μ i {t < f i})` along a filter for
  every level `t`, then `∫⁻ g ∂μ' ≤ liminf (∫⁻ f i ∂μ i)`. The functions `f i` and `g` may be
  defined on different spaces.
* `MeasureTheory.lintegral_Ioi_measure_lt_le_of_le_rpow`: if `P(x < f) ≤ c x ^ p` for every
  `x > b > 0`, with `p < -1`, then
  `∫⁻ x in Ioi 0, P {ω | x < f ω} ≤ ofReal (b - c b ^ (p + 1) / (p + 1))`.
* `MeasureTheory.lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le`: if
  `P(x < f) ≤ a / x ^ 2` for every `x > 0`, then `∫⁻ ω, ofReal (f ω) ∂P ≤ ofReal (2 √a)`.
* `MeasureTheory.integral_le_add_two_mul_sqrt_of_measure_lt_sub_le`: if `f ≥ 0`, `b ≥ 0` and
  `P(x < f - b) ≤ a / x ^ 2` for every `x > 0`, then `∫ ω, f ω ∂P ≤ b + 2 √a`.
* `MeasureTheory.sum_measure_lt_eq_lintegral`: for an almost everywhere measurable `g`,
  `∑ j < k, μ {j < k g} = ∫⁻ #{j < k | j < k g} ∂μ`.
* `MeasureTheory.mul_lintegral_le_sum_measure_lt`,
  `MeasureTheory.sum_measure_lt_le_mul_lintegral_add`: for an almost everywhere measurable `g ≤ 1`,
  `k ∫⁻ g ∂μ ≤ ∑ j < k, μ {j < k g} ≤ k ∫⁻ g ∂μ + μ univ`.
* `MeasureTheory.lintegral_enorm_le_tsum_measure_lt`: `∫⁻ ‖f‖ₑ ∂μ ≤ ∑' n, μ {n < ‖f‖}`.

## Implementation notes

Fatou's lemma from the tails is adapted from `lintegral_ofReal_le_liminf_of_measure_lt` in
`EValuesResearch/ForLMLExplore/MeasureTheory/Function/ConvergenceInDistributionTail.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has it for real functions on one space and
countably generated filters.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  proof of Theorem 9.1.
-/

public section

open Filter Set Real

open scoped ENNReal Topology

namespace MeasureTheory

/-- **The layer cake formula** for an almost everywhere measurable function with values in `ℝ≥0∞`,
with the strict superlevel sets `{t < f}`. See
`MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le` for the sets `{t ≤ f}`. -/
theorem lintegral_eq_lintegral_measure_ofReal_lt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi 0, μ {x | .ofReal t < f x} := by
  simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf one_pos

/-- **Fatou's lemma from the tails.** Let `g` and the `f i` be almost everywhere measurable
functions with values in `ℝ≥0∞`, on measure spaces that may differ. If
`μ' {t < g} ≤ liminf (μ i {t < f i})` along a filter for every level `t`, then
`∫⁻ g ∂μ' ≤ liminf (∫⁻ f i ∂μ i)`. The filter is arbitrary. -/
theorem lintegral_le_liminf_lintegral_of_forall_measure_lt_le_liminf_measure
    {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} {l : Filter ι} {f : ∀ i, Ω i → ℝ≥0∞}
    {g : Ω' → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) (hg : AEMeasurable g μ')
    (h : ∀ t, μ' {ω | t < g ω} ≤ liminf (fun i ↦ μ i {ω | t < f i ω}) l) :
    ∫⁻ ω, g ω ∂μ' ≤ liminf (fun i ↦ ∫⁻ ω, f i ω ∂μ i) l := by
  -- the bounds hold at the levels of a countable dense set `s` along a countably generated filter
  -- `l'`, coarser than `l`
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  have := hs.to_subtype
  let l' : Filter ι := ⨅ q : s,
    comap (fun i ↦ min (μ' {ω | q < g ω}) (μ i {ω | q < f i ω})) (𝓝 (μ' {ω | q < g ω}))
  have hl : l ≤ l' := le_iInf fun q ↦ tendsto_iff_comap.1 <| tendsto_order.2
    ⟨fun a ha ↦ (eventually_lt_of_lt_liminf (ha.trans_le (h _))).mono fun i hi ↦ lt_min ha hi,
      fun a ha ↦ .of_forall fun i ↦ (min_le_left _ _).trans_lt ha⟩
  have hq (q : s) : μ' {ω | q < g ω} ≤ liminf (fun i ↦ μ i {ω | q < f i ω}) l' := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le (by isBoundedDefault) ?_
    have hlim : Tendsto (fun i ↦ min (μ' {ω | q < g ω}) (μ i {ω | q < f i ω})) l'
        (𝓝 (μ' {ω | q < g ω})) := tendsto_iff_comap.2 (iInf_le _ q)
    exact (hlim.eventually (lt_mem_nhds ha)).mono fun i hi ↦ (hi.trans_le (min_le_right _ _)).le
  -- then they hold along `l'` at every level
  have ht (t : ℝ≥0∞) : μ' {ω | t < g ω} ≤ liminf (fun i ↦ μ i {ω | t < f i ω}) l' := by
    have hU : {ω | t < g ω} = ⋃ q : {q : s // t < q}, {ω | (q : ℝ≥0∞) < g ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
      refine ⟨fun hω ↦ ?_, fun ⟨q, _, htq, hqω⟩ ↦ htq.trans hqω⟩
      obtain ⟨q, hqs, htq, hqω⟩ := hsd.exists_between hω
      exact ⟨q, hqs, htq, hqω⟩
    have hd : Directed (· ⊆ ·) fun q : {q : s // t < q} ↦ {ω | (q : ℝ≥0∞) < g ω} :=
      directed_of_isDirected_ge fun q r hqr ω hω ↦ lt_of_le_of_lt (α := ℝ≥0∞) hqr hω
    rw [hU, hd.measure_iUnion]
    exact iSup_le fun q ↦ (hq q).trans <| liminf_le_liminf <| .of_forall fun i ↦
      measure_mono fun ω hω ↦ q.property.trans hω
  calc ∫⁻ ω, g ω ∂μ'
  _ = ∫⁻ t in Ioi 0, μ' {ω | .ofReal t < g ω} := lintegral_eq_lintegral_measure_ofReal_lt μ' hg
  _ ≤ ∫⁻ t in Ioi 0, liminf (fun i ↦ μ i {ω | .ofReal t < f i ω}) l' :=
    lintegral_mono fun t ↦ ht _
  _ ≤ liminf (fun i ↦ ∫⁻ t in Ioi 0, μ i {ω | .ofReal t < f i ω}) l' :=
    lintegral_liminf_le fun i ↦ Antitone.measurable fun s t hst ↦
      measure_mono fun ω hω ↦ (ENNReal.ofReal_le_ofReal hst).trans_lt hω
  _ = liminf (fun i ↦ ∫⁻ ω, f i ω ∂μ i) l' := by
    simp only [← lintegral_eq_lintegral_measure_ofReal_lt _ (hf _)]
  _ ≤ liminf (fun i ↦ ∫⁻ ω, f i ω ∂μ i) l := liminf_le_liminf_of_le hl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {a : ℝ}

/-- **Layer cake bound from a power tail.** If `P(x < f) ≤ c x ^ p` for every level `x > b`, where
`b > 0` and `p < -1`, then bounding the tail probability by `1` below the level `b` and by `c x ^ p`
above it gives `∫⁻ x in Ioi 0, P {ω | x < f ω} ≤ ofReal (b - c b ^ (p + 1) / (p + 1))`. -/
theorem lintegral_Ioi_measure_lt_le_of_le_rpow {b c p : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hp : p < -1)
    (h : ∀ x > b, P {ω | x < f ω} ≤ ENNReal.ofReal (c * x ^ p)) :
    ∫⁻ x in Ioi 0, P {ω | x < f ω} ≤ ENNReal.ofReal (b - c * b ^ (p + 1) / (p + 1)) := by
  have h_integrable : IntegrableOn (fun x ↦ c * x ^ p) (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt hp hb).const_mul c
  calc ∫⁻ x in Ioi 0, P {ω | x < f ω}
  _ = (∫⁻ x in Ioc 0 b, P {ω | x < f ω}) + ∫⁻ x in Ioi b, P {ω | x < f ω} := by
    rw [← Ioc_union_Ioi_eq_Ioi hb.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  _ ≤ (∫⁻ _ in Ioc 0 b, 1) + ∫⁻ x in Ioi b, ENNReal.ofReal (c * x ^ p) :=
    add_le_add (setLIntegral_mono measurable_const fun _ _ ↦ prob_le_one)
      (setLIntegral_mono (by fun_prop) h)
  _ = ENNReal.ofReal b + ENNReal.ofReal (c * (-b ^ (p + 1) / (p + 1))) := by
    rw [← integral_Ioi_rpow_of_lt hp hb, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal h_integrable ?_]
    · simp
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : b < x) ↦ by
      positivity [(hb.trans hx).le]
  _ = ENNReal.ofReal (b - c * b ^ (p + 1) / (p + 1)) := by
    have hp1 : p + 1 < 0 := by linarith
    rw [← ENNReal.ofReal_add hb.le
      (mul_nonneg hc (div_nonneg_of_nonpos (neg_nonpos.2 (rpow_pos_of_pos hb _).le) hp1.le))]
    congr 1
    ring

/-- **Expectation from a quadratic tail.** If a real random variable `f` on a probability space
satisfies `P(x < f) ≤ a / x ^ 2` for every `x > 0`, then the expectation of its positive part is
at most `2 √a`: `∫⁻ ω, ofReal (f ω) ∂P ≤ ofReal (2 * √a)`. -/
theorem lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le (hf : AEMeasurable f P) (ha : 0 ≤ a)
    (h : ∀ x > 0, P {ω | x < f ω} ≤ ENNReal.ofReal (a / x ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (2 * √a) := by
  -- the layer cake formula for the positive part of `f`
  have h_layer : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ∫⁻ x in Ioi 0, P {ω | x < f ω} := by
    rw [lintegral_eq_lintegral_measure_ofReal_lt P hf.ennreal_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mem_Ioi.1 hx).le]
  rw [h_layer]
  rcases ha.eq_or_lt with rfl | ha
  · -- for `a = 0`, every tail probability vanishes
    calc ∫⁻ x in Ioi 0, P {ω | x < f ω}
    _ ≤ ∫⁻ _ in Ioi (0 : ℝ), 0 :=
      setLIntegral_mono measurable_const fun x hx ↦ by simpa using h x hx
    _ ≤ ENNReal.ofReal (2 * √0) := by simp
  -- split the levels at `√a`: below, bound the probability by `1`; above, by `a x ^ (-2)`
  have hb0 : 0 < √a := sqrt_pos.mpr ha
  refine (lintegral_Ioi_measure_lt_le_of_le_rpow hb0 ha.le (by norm_num : (-2 : ℝ) < -1)
    fun x hx ↦ (h x (hb0.trans hx)).trans_eq ?_).trans_eq ?_
  · rw [rpow_neg (hb0.trans hx).le, rpow_two, div_eq_mul_inv]
  · rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
    congr 1
    field_simp
    rw [sq_sqrt ha.le]
    ring

/-- **Expectation from a quadratic tail above a level.** Let `f` be almost everywhere nonnegative
and almost everywhere strongly measurable, and `a, b ≥ 0`. If `P(x < f - b) ≤ a / x ^ 2` for every
`x > 0`, then `E[f] ≤ b + 2 √a`. -/
theorem integral_le_add_two_mul_sqrt_of_measure_lt_sub_le {b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hf : AEStronglyMeasurable f P) (hf0 : 0 ≤ᵐ[P] f)
    (h : ∀ x > 0, P {ω | x < f ω - b} ≤ ENNReal.ofReal (a / x ^ 2)) :
    ∫ ω, f ω ∂P ≤ b + 2 * √a := by
  have hle := lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le (hf.aemeasurable.sub_const b) ha h
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hf]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂P
  _ ≤ ∫⁻ ω, (ENNReal.ofReal b + ENNReal.ofReal (f ω - b)) ∂P := lintegral_mono fun ω ↦ by
    simpa using ENNReal.ofReal_add_le (p := b) (q := f ω - b)
  _ ≤ ENNReal.ofReal b + ENNReal.ofReal (2 * √a) := by
    rw [lintegral_add_left measurable_const]
    simpa using add_le_add_right hle (ENNReal.ofReal b)
  _ = ENNReal.ofReal (b + 2 * √a) := (ENNReal.ofReal_add hb (by positivity)).symm

/-! ### A discrete layer cake formula -/

section Discrete

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {g : α → ℝ≥0∞}

/-- **A discrete layer cake formula.** The levels `{j < k g}`, `j < k`, of an almost everywhere
measurable function `g` have total measure `∫⁻ #{j < k | j < k g} ∂μ`. -/
theorem sum_measure_lt_eq_lintegral (hg : AEMeasurable g μ) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x} =
      ∫⁻ x, (((Finset.range k).filter fun j : ℕ ↦ (j : ℝ≥0∞) < k * g x).card : ℝ≥0∞) ∂μ := by
  have hA (j : ℕ) : NullMeasurableSet {x | (j : ℝ≥0∞) < k * g x} μ :=
    nullMeasurableSet_lt aemeasurable_const (hg.const_mul _)
  calc ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x}
      = ∑ j ∈ Finset.range k, ∫⁻ x, {x | (j : ℝ≥0∞) < k * g x}.indicator 1 x ∂μ := by
        simp_rw [lintegral_indicator_one₀ (hA _)]
    _ = ∫⁻ x, ∑ j ∈ Finset.range k, {x | (j : ℝ≥0∞) < k * g x}.indicator 1 x ∂μ :=
        (lintegral_finsetSum' _ fun j _ ↦ aemeasurable_one.indicator₀ (hA j)).symm
    _ = _ := by simp [Set.indicator_apply]

/-- **A discrete layer cake bound from below.** For an almost everywhere measurable `g ≤ 1` and
`k : ℕ`, the levels `{j < k g}`, `j < k`, have total measure at least `k ∫⁻ g ∂μ`. -/
theorem mul_lintegral_le_sum_measure_lt (hg : AEMeasurable g μ) (hg1 : g ≤ 1) (k : ℕ) :
    k * ∫⁻ x, g x ∂μ ≤ ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x} := by
  rw [sum_measure_lt_eq_lintegral hg, ← lintegral_const_mul'' _ hg]
  exact lintegral_mono fun x ↦ ENNReal.le_card_filter_natCast_lt
    (mul_le_of_le_one_right zero_le (hg1 x))

/-- **A discrete layer cake bound from above.** For an almost everywhere measurable `g` and
`k : ℕ`, the levels `{j < k g}`, `j < k`, have total measure at most `k ∫⁻ g ∂μ + μ univ`. -/
theorem sum_measure_lt_le_mul_lintegral_add (hg : AEMeasurable g μ) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ {x | (j : ℝ≥0∞) < k * g x} ≤ k * ∫⁻ x, g x ∂μ + μ univ := by
  rw [sum_measure_lt_eq_lintegral hg, ← lintegral_const_mul'' _ hg, ← lintegral_one,
    ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun x ↦ ENNReal.card_filter_natCast_lt_le_add_one k _

/-- The lower integral of `‖f‖` is at most the sum over `n : ℕ` of the measures of the sets
`{n < ‖f‖}`. With `ProbabilityTheory.tsum_prob_mem_Ioi_lt_top`, a real random variable is
integrable exactly when these probabilities are summable. -/
theorem lintegral_enorm_le_tsum_measure_lt {E : Type*} [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∑' n : ℕ, μ {x | (n : ℝ) < ‖f x‖} := by
  -- compare `‖f‖` with `⌈‖f‖⌉₊` and apply the tail-sum formula to the latter
  have hceil : AEMeasurable (fun x ↦ ((⌈‖f x‖⌉₊ : ℕ) : WithTop ℕ)) μ :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → WithTop ℕ))).comp_aemeasurable
      (Nat.measurable_ceil.comp_aemeasurable hf.norm.aemeasurable)
  calc ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ x, ENat.toENNReal ((⌈‖f x‖⌉₊ : ℕ) : WithTop ℕ) ∂μ :=
        lintegral_mono fun x ↦ by
        rw [← ofReal_norm, ENat.toENNReal_withTop_natCast, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    _ = ∑' n : ℕ, μ {x | (n : WithTop ℕ) < (⌈‖f x‖⌉₊ : ℕ)} :=
        lintegral_toENNReal_eq_tsum_measure_lt hceil
    _ = ∑' n : ℕ, μ {x | (n : ℝ) < ‖f x‖} := by simp_rw [Nat.cast_lt, Nat.lt_ceil]

end Discrete

end MeasureTheory
