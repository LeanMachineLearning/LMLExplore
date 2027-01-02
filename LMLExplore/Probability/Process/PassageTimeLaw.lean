/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.PassageScale
import LMLExplore.Data.EReal.ENat
import LMLExplore.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Tail bounds for a statistic with a drift at the time scale of a level

Let `Φ n` be a statistic of the first `n` observations, with values in `[-∞, ∞]`, such as
`n * d - r n * V n` with a drift `d > 0`, a normalizing sequence `r`
(`Asymptotics.IsNormalizingSequence`) and variables `V n` that converge in law to a real variable
`V`. Let `ϱ b = Asymptotics.passageScale r d b`. For a large level `b`, this file bounds both tails
of `Φ` at deterministic times of the form `b / d + y * ϱ b`, up to a negligible multiple of `ϱ b`,
and the upper tail of random times at which `Φ` passes `b`. Each bound follows from the bound of one
tail of `Φ n`:
- `limsup P(n * d - y * r n ≤ Φ n) ≤ P(V ≤ y)` for every `y`, which states that `Φ n` is not too
  large;
- `limsup P(Φ n ≤ n * d - y * r n) ≤ P(y ≤ V)` for every `y`, which states that `Φ n` is not too
  small.

Here `V` is a real variable that is almost everywhere measurable for a finite measure.

The bounds at a deterministic time `n b` that depends on the level are
`limsup P(b - t b ≤ Φ (n b)) ≤ P(V ≤ y)` and `limsup P(Φ (n b) ≤ b + t b) ≤ P(y ≤ V)`, if
`(n b - b / d) / ϱ b → y` and if `t b` is negligible in front of `ϱ b`.

For random times `τ i` and levels `b i → ∞`, the file bounds the upper tail: if `Φ n` is small
whenever `τ i` is after `n`, then `limsup P(b i / d + y * ϱ (b i) ≤ τ i) ≤ P(y ≤ V)`. The condition
is needed only at countably many times, `⌊b i / d + q * ϱ (b i)⌋₊` for `q` rational, and at each of
them `Φ n` may exceed the level by a constant that depends on `q`. Hence the bound holds for the
first time at which `Φ n` passes the level, and also for a test that looks at the data at these
times only and divides its error probability between them.

The file does not bound the lower tail of random times. The bounds above concern `Φ` at one time,
and `Φ` may pass the level before the time `n` and be below it at the time `n`. A bound of
`P(τ i ≤ n)` needs a further argument that controls `Φ` before the time `n`. For sequential tests
it is the constraint on their level, in `LMLExplore/EValues/BipolarRate/SecondOrder/LimitLaw.lean`.

## Main statements

* `Asymptotics.IsNormalizingSequence.limsup_measure_sub_le_le` and
  `Asymptotics.IsNormalizingSequence.limsup_measure_le_add_le`: the bounds at deterministic times.
* `Asymptotics.IsNormalizingSequence.limsup_measure_le_toENNReal_le`: the bound of the upper tail of
  the random times.

## Implementation notes

The statistic has values in `[-∞, ∞]`, as the logarithm of an e-variable, and random times have
values in `WithTop ℕ`; their events are stated in `[-∞, ∞]`.

This file is adapted from `EValuesResearch/Results/SecondOrderRate/Transfer.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the random times are first passage times.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Asymptotics.IsNormalizingSequence

variable {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {μ' : Measure Ω'} [IsFiniteMeasure μ'] {l : Filter ι} {Φ : ℕ → Ω → EReal} {V : Ω' → ℝ}
  {r : ℕ → ℝ} {d : ℝ}

/-- Let `limsup P(n * d - y * r n ≤ Φ n) ≤ P(V ≤ y)` for every `y`, with a normalizing sequence `r`
and `d > 0`. If `(n b - b / d) / ϱ b → y` and `t b / ϱ b → 0`, with the scale
`ϱ b = passageScale r d b`, then `limsup P(b - t b ≤ Φ (n b)) ≤ P(V ≤ y)` as `b → ∞`: at the time
`n b`, the statistic is above the level `b` with probability at most `P(V ≤ y)` in the limit. -/
theorem limsup_measure_sub_le_le (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hV : AEMeasurable V μ')
    (hΦ : ∀ y : ℝ, limsup (fun n : ℕ ↦ P {ω | ((n * d - y * r n : ℝ) : EReal) ≤ Φ n ω}) atTop ≤
      μ' {ω | V ω ≤ y})
    {n : ℝ → ℕ} {t : ℝ → ℝ} {y : ℝ}
    (hn : Tendsto (fun b ↦ ((n b : ℝ) - b / d) / passageScale r d b) atTop (𝓝 y))
    (ht : Tendsto (fun b ↦ t b / passageScale r d b) atTop (𝓝 0)) :
    limsup (fun b ↦ P {ω | ((b - t b : ℝ) : EReal) ≤ Φ (n b) ω}) atTop ≤ μ' {ω | V ω ≤ y} := by
  have hn' := hr.tendsto_atTop_of_tendsto hd hn
  have hr0 : ∀ᶠ n in atTop, 0 < r n := (eventually_ne_atTop 0).mono hr.pos
  refine (limsup_congr ?_).trans_le (limsup_measure_le_of_monotone_of_tendsto
    (μ := fun _ ↦ P) (A := fun n x ↦ {ω | ((n * d - x * r n : ℝ) : EReal) ≤ Φ n ω}) ?_ hV
    (Eventually.of_forall hΦ).frequently hn' (hr.tendsto_mul_sub_add_div hd hn ht))
  · filter_upwards [hn'.eventually hr0] with b hb
    rw [div_mul_cancel₀ _ hb.ne']
    congr! 5
    ring
  · filter_upwards [hr0] with n hn x x' hx ω hω
    exact le_trans (EReal.coe_le_coe_iff.2 (by gcongr)) hω

/-- Let `limsup P(Φ n ≤ n * d - y * r n) ≤ P(y ≤ V)` for every `y`, with a normalizing sequence `r`
and `d > 0`. If `(n b - b / d) / ϱ b → y` and `t b / ϱ b → 0`, with the scale
`ϱ b = passageScale r d b`, then `limsup P(Φ (n b) ≤ b + t b) ≤ P(y ≤ V)` as `b → ∞`: at the time
`n b`, the statistic is below the level `b` with probability at most `P(y ≤ V)` in the limit. -/
theorem limsup_measure_le_add_le (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hV : AEMeasurable V μ')
    (hΦ : ∀ y : ℝ, limsup (fun n : ℕ ↦ P {ω | Φ n ω ≤ ((n * d - y * r n : ℝ) : EReal)}) atTop ≤
      μ' {ω | y ≤ V ω})
    {n : ℝ → ℕ} {t : ℝ → ℝ} {y : ℝ}
    (hn : Tendsto (fun b ↦ ((n b : ℝ) - b / d) / passageScale r d b) atTop (𝓝 y))
    (ht : Tendsto (fun b ↦ t b / passageScale r d b) atTop (𝓝 0)) :
    limsup (fun b ↦ P {ω | Φ (n b) ω ≤ ((b + t b : ℝ) : EReal)}) atTop ≤ μ' {ω | y ≤ V ω} := by
  have hn' := hr.tendsto_atTop_of_tendsto hd hn
  have hr0 : ∀ᶠ n in atTop, 0 < r n := (eventually_ne_atTop 0).mono hr.pos
  have ht' : Tendsto (fun b ↦ -t b / passageScale r d b) atTop (𝓝 0) := by
    simpa only [neg_div, neg_zero] using ht.neg
  refine (limsup_congr ?_).trans_le (limsup_measure_le_of_antitone_of_tendsto
    (μ := fun _ ↦ P) (A := fun n x ↦ {ω | Φ n ω ≤ ((n * d - x * r n : ℝ) : EReal)}) ?_ hV
    (Eventually.of_forall hΦ).frequently hn' (hr.tendsto_mul_sub_add_div hd hn ht'))
  · filter_upwards [hn'.eventually hr0] with b hb
    rw [div_mul_cancel₀ _ hb.ne']
    congr! 5
    ring
  · filter_upwards [hr0] with n hn x x' hx ω hω
    exact le_trans hω (EReal.coe_le_coe_iff.2 (by gcongr))

/-- **The upper tail of passage times.** Let `limsup P(Φ n ≤ n * d - y * r n) ≤ P(y ≤ V)` for every
`y`, with a normalizing sequence `r` and `d > 0`, and let `b i → ∞`. Let `τ i` be random times such
that, for every rational `q` and a constant `c` that depends on `q`, eventually almost surely: if
`τ i` is after the time `n = ⌊b i / d + q * ϱ (b i)⌋₊`, then `Φ n ≤ b i + c`, where
`ϱ b = passageScale r d b`. Then `limsup P(b i / d + y * ϱ (b i) ≤ τ i) ≤ P(y ≤ V)` for every real
`y`. -/
theorem limsup_measure_le_toENNReal_le (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hV : AEMeasurable V μ')
    (hΦ : ∀ y : ℝ, limsup (fun n : ℕ ↦ P {ω | Φ n ω ≤ ((n * d - y * r n : ℝ) : EReal)}) atTop ≤
      μ' {ω | y ≤ V ω})
    {b : ι → ℝ} (hb : Tendsto b l atTop) {τ : ι → Ω → WithTop ℕ}
    (hτ : ∀ q : ℚ, ∃ c : ℝ, ∀ᶠ i in l, ∀ᵐ ω ∂P,
      ((⌊b i / d + q * passageScale r d (b i)⌋₊ : ℕ) : WithTop ℕ) < τ i ω →
        Φ ⌊b i / d + q * passageScale r d (b i)⌋₊ ω ≤ ((b i + c : ℝ) : EReal)) (y : ℝ) :
    limsup (fun i ↦ P {ω | ((b i / d + y * passageScale r d (b i) : ℝ) : EReal) ≤
      ((ENat.toENNReal (τ i ω) : ℝ≥0∞) : EReal)}) l ≤ μ' {ω | y ≤ V ω} := by
  -- It suffices to bound the tails of `τ i` at the times `⌊b i / d + q * ϱ (b i)⌋₊`, `q` rational.
  have hs := (hr.tendsto_passageScale hd).comp hb
  have hz : Tendsto (fun i ↦ y - (passageScale r d (b i))⁻¹) l (𝓝 y) := by
    simpa using hs.inv_tendsto_atTop.const_sub y
  refine (limsup_le_limsup ?_).trans (limsup_measure_le_of_antitone_of_tendsto (u := fun i ↦ i)
    (μ := fun _ ↦ P)
    (A := fun i x ↦ {ω | ((⌊b i / d + x * passageScale r d (b i)⌋₊ : ℕ) : WithTop ℕ) < τ i ω})
    ?_ hV ?_ tendsto_id hz)
  · filter_upwards [hs.eventually_gt_atTop 0,
      ((hr.tendsto_add_mul_passageScale hd y).comp hb).eventually_ge_atTop 1] with i hi hi1
    refine measure_mono fun ω hω ↦ ?_
    simp only [Function.comp_apply] at hi hi1
    have h : b i / d + (y - (passageScale r d (b i))⁻¹) * passageScale r d (b i) =
      b i / d + y * passageScale r d (b i) - 1 := by field_simp; ring
    rw [mem_ofPred_eq, h, ← ENat.coe_lt_coe_toENNReal_iff_natFloor_lt (by linarith)]
    exact (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_le hω
  · filter_upwards [hs.eventually_gt_atTop 0] with i hi x x' hx ω hω
    simp only [Function.comp_apply, mem_ofPred_eq] at hi hω ⊢
    refine lt_of_le_of_lt ?_ hω
    gcongr
  · -- The bound at a rational level `q`: if `τ i` is after the time `n`, then `Φ n ≤ b i + c`.
    have hq (q : ℚ) : limsup (fun i ↦ P {ω | ((⌊b i / d + q * passageScale r d (b i)⌋₊ : ℕ) :
        WithTop ℕ) < τ i ω}) l ≤ μ' {ω | q ≤ V ω} := by
      obtain ⟨c, hc⟩ := hτ q
      have h := hr.limsup_measure_le_add_le hd hV hΦ
        (hr.tendsto_natFloor_sub_div_passageScale hd q)
        ((hr.tendsto_passageScale hd).const_div_atTop c)
      refine (limsup_le_limsup ?_).trans ((hb.limsup_comp_le_limsup).trans h)
      exact hc.mono fun i hi ↦ measure_mono_ae hi
    refine frequently_iff.2 fun {U} hU ↦ ?_
    obtain ⟨a, ha, hU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
    exact ⟨q, hU ⟨hq1, hq2⟩, hq q⟩

end Asymptotics.IsNormalizingSequence
