/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Total variation distance between product measures

The total variation distance between two products of `n` measures of mass at most `C` is at most
`C ^ (n - 1)` times the sum of the distances between the factors. For probability measures, and more
generally for measures of mass at most one, the constant is `1`:

```text
etvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, etvDist (μ i) (ν i).
```

In particular `n` independent observations of two laws `μ` and `ν` are at distance at most
`n * etvDist μ ν`. The `n`-fold products of a sequence of finite measures that converges to `ν` in
total variation converge to the `n`-fold product of `ν`, since their masses are bounded.

## Main statements

* `MeasureTheory.etvDist_pi_le_pow_mul_sum`: the total variation distance between two products of
  `n` measures of mass at most `C` is at most `C ^ (n - 1)` times the sum of the distances between
  the factors.
* `MeasureTheory.etvDist_pi_le_sum`: for measures of mass at most one, it is at most the sum of the
  distances between the factors.
* `MeasureTheory.etvDist_pi_const_le_pow_mul_card_mul`: the distance between the `n`-fold products
  of two measures of mass at most `C` is at most `C ^ (n - 1) * n` times the distance between them.
* `MeasureTheory.tvDist_pi_le_sum`: the real-valued form of `MeasureTheory.etvDist_pi_le_sum`.
* `MeasureTheory.norm_integral_pi_sub_integral_pi_le`: the means of a function bounded in norm by
  `C` under two products of probability measures differ by at most `C` times the sum of the
  distances between the factors.
* `MeasureTheory.abs_integral_pi_div_sub_integral_pi_div_le`: the means of a function of `m`
  coordinates bounded by `C` under the `m`-fold products of two probability measures, divided by
  `m`, differ by at most `C` times the distance between the measures.
* `MeasureTheory.lt_integral_pi_div_of_lt_of_etvDist_lt`: a function of `m` coordinates whose
  normalized mean under `μ ^ m` exceeds `r'` has normalized mean above `r` under `ν ^ m` for every
  `ν` near `μ` in total variation, through a third measure, at a distance fixed by `r' - r`.

## Implementation notes

The proof goes through a common minorant of two finite measures
(`MeasureTheory.exists_le_le_add_etvDist`): on a Hahn decomposition `s` of `(μ, ν)`, the measure
`ρ = μ.restrict s + ν.restrict sᶜ` is below `μ` and `ν`, with
`μ univ + ν univ = 2 * ρ univ + etvDist μ ν`. The product of the minorants is below both products
(`MeasureTheory.Measure.pi_mono`) and has mass `∏ i, ρ i univ`, so the distance between the products
is at most `(∏ i, μ i univ - ∏ i, ρ i univ) + (∏ i, ν i univ - ∏ i, ρ i univ)`. Each difference is
at most `C ^ (n - 1)` times the sum of the differences of the factors
(`ENNReal.prod_sub_prod_le_pow_mul_sum_sub`).

The argument is adapted from the Lean proof of [EVR26, Note 22] in
`EValuesResearch/Results/PowerlessNulls.lean` (commit `dd4072f`) of the paper project
`RemyDegenne/evalues_research`, which uses common minorants and the bound
`1 - ∏ i, m i ≤ ∑ i, (1 - m i)` for probability measures.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 22, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}

/-- **Total variation distance between product measures.** The total variation distance between
two finite products of measures of mass at most `C` is at most `C ^ (Fintype.card ι - 1)` times the
sum of the distances between the factors. -/
theorem etvDist_pi_le_pow_mul_sum {μ ν : ∀ i, Measure (X i)} {C : ℝ≥0∞}
    (hμ : ∀ i, μ i univ ≤ C) (hν : ∀ i, ν i univ ≤ C) :
    etvDist (Measure.pi μ) (Measure.pi ν) ≤
      C ^ (Fintype.card ι - 1) * ∑ i, etvDist (μ i) (ν i) := by
  by_cases hfin : ∀ i, IsFiniteMeasure (μ i) ∧ IsFiniteMeasure (ν i)
  swap
  · -- the distance to an infinite measure is infinite, and `C` is not zero
    obtain ⟨i, hi⟩ := not_forall.1 hfin
    have hC : C ≠ 0 := by
      rintro rfl
      exact hi ⟨⟨(hμ i).trans_lt ENNReal.zero_lt_top⟩, ⟨(hν i).trans_lt ENNReal.zero_lt_top⟩⟩
    have hsum : ∑ i, etvDist (μ i) (ν i) = ∞ :=
      ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ i, etvDist_of_not_isFiniteMeasure hi⟩
    rw [hsum, ENNReal.mul_top (pow_ne_zero _ hC)]
    exact le_top
  have (i : ι) : IsFiniteMeasure (μ i) := (hfin i).1
  have (i : ι) : IsFiniteMeasure (ν i) := (hfin i).2
  choose ρ hρμ hρν hρ using fun i ↦ exists_le_le_add_etvDist (μ i) (ν i)
  have (i : ι) : IsFiniteMeasure (ρ i) := isFiniteMeasure_of_le (μ i) (hρμ i)
  calc etvDist (Measure.pi μ) (Measure.pi ν)
  _ ≤ etvDist (Measure.pi μ) (Measure.pi ρ) + etvDist (Measure.pi ρ) (Measure.pi ν) :=
    etvDist_triangle _ _ _
  _ = (∏ i, μ i univ - ∏ i, ρ i univ) + (∏ i, ν i univ - ∏ i, ρ i univ) := by
    rw [etvDist_of_ge (Measure.pi_mono hρμ), etvDist_of_le (Measure.pi_mono hρν)]
    simp only [Measure.pi_univ]
  _ ≤ C ^ (Fintype.card ι - 1) * ∑ i, (μ i univ - ρ i univ) +
      C ^ (Fintype.card ι - 1) * ∑ i, (ν i univ - ρ i univ) :=
    add_le_add (ENNReal.prod_sub_prod_le_pow_mul_sum_sub _ fun i _ ↦ hμ i)
      (ENNReal.prod_sub_prod_le_pow_mul_sum_sub _ fun i _ ↦ hν i)
  _ = C ^ (Fintype.card ι - 1) * ∑ i, etvDist (μ i) (ν i) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr! 2 with i
    rw [(ENNReal.cancel_of_ne (measure_ne_top _ _)).tsub_add_tsub_comm
      (ENNReal.cancel_of_ne (measure_ne_top _ _)) (hρμ i univ) (hρν i univ), hρ i, two_mul]
    exact ENNReal.add_sub_cancel_left (by finiteness)

/-- **Total variation distance between products of measures of mass at most one.** The total
variation distance between two finite products of measures of mass at most `1`, for instance
probability measures, is at most the sum of the distances between the factors. -/
theorem etvDist_pi_le_sum {μ ν : ∀ i, Measure (X i)} (hμ : ∀ i, μ i univ ≤ 1)
    (hν : ∀ i, ν i univ ≤ 1) :
    etvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, etvDist (μ i) (ν i) := by
  simpa using etvDist_pi_le_pow_mul_sum hμ hν

/-- **Total variation distance between powers of a measure.** The distance between the `ι`-fold
products of two measures `μ` and `ν` of mass at most `C` is at most
`C ^ (Fintype.card ι - 1) * Fintype.card ι` times the distance between `μ` and `ν`. -/
theorem etvDist_pi_const_le_pow_mul_card_mul {Y : Type*} {mY : MeasurableSpace Y}
    {μ ν : Measure Y} {C : ℝ≥0∞} (hμ : μ univ ≤ C) (hν : ν univ ≤ C) :
    etvDist (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ ν) ≤
      C ^ (Fintype.card ι - 1) * Fintype.card ι * etvDist μ ν :=
  (etvDist_pi_le_pow_mul_sum (fun _ ↦ hμ) fun _ ↦ hν).trans_eq (by simp [mul_assoc])

/-- **Total variation distance between product measures, in `ℝ`.** The real-valued form of
`MeasureTheory.etvDist_pi_le_sum`: the distance between two finite products of measures of mass at
most `1` is at most the sum of the distances between the factors. -/
theorem tvDist_pi_le_sum {μ ν : ∀ i, Measure (X i)} (hμ : ∀ i, μ i univ ≤ 1)
    (hν : ∀ i, ν i univ ≤ 1) :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i) := by
  have (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  have (i : ι) : IsFiniteMeasure (ν i) := ⟨(hν i).trans_lt ENNReal.one_lt_top⟩
  simp only [tvDist]
  rw [← ENNReal.toReal_sum fun i _ ↦ etvDist_ne_top (μ i) (ν i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ etvDist_ne_top (μ i) (ν i))
    (etvDist_pi_le_sum hμ hν)

/-- **Means under products of probability measures are Lipschitz in the factors.** For a function
`f` bounded in norm by `C`, the means of `f` under the products `Measure.pi μ` and `Measure.pi ν`
of probability measures differ by at most `C * ∑ i, tvDist (μ i) (ν i)`. -/
theorem norm_integral_pi_sub_integral_pi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {f : (∀ i, X i) → E}
    (hfμ : AEStronglyMeasurable f (Measure.pi μ)) (hfν : AEStronglyMeasurable f (Measure.pi ν))
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂Measure.pi μ - ∫ x, f x ∂Measure.pi ν‖ ≤ C * ∑ i, tvDist (μ i) (ν i) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  exact (norm_integral_sub_integral_le_mul_tvDist hfμ hfν (ae_of_all _ hC)
    (ae_of_all _ hC)).trans
    (mul_le_mul_of_nonneg_left (tvDist_pi_le_sum (fun _ ↦ prob_le_one) fun _ ↦ prob_le_one)
      ((norm_nonneg _).trans (hC x)))

/-- **Normalized means under powers are Lipschitz in total variation.** For a real function `f` of
`m` coordinates bounded in absolute value by `C`, the means of `f` under the `m`-fold products of
two probability measures `μ` and `ν`, divided by `m`, differ by at most `C * tvDist μ ν`. -/
theorem abs_integral_pi_div_sub_integral_pi_div_le {Y : Type*} {mY : MeasurableSpace Y}
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : ℕ}
    {f : (Fin m → Y) → ℝ} (hfμ : AEStronglyMeasurable f (Measure.pi fun _ ↦ μ))
    (hfν : AEStronglyMeasurable f (Measure.pi fun _ ↦ ν)) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂Measure.pi fun _ ↦ μ) / m - (∫ x, f x ∂Measure.pi fun _ ↦ ν) / m| ≤
      C * tvDist μ ν := by
  have h := norm_integral_pi_sub_integral_pi_le (fun _ : Fin m ↦ μ) (fun _ ↦ ν) hfμ hfν hC
  rw [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← sub_div, abs_div, Nat.abs_cast]
  rcases (Nat.cast_nonneg (α := ℝ) m).eq_or_lt with h0 | hpos
  · obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : Fin m ↦ μ)
    rw [← h0, div_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hC x)) tvDist_nonneg
  · rw [div_le_iff₀ hpos]
    linarith

/-- **Normalized means on a ball in total variation.** Let `f` be a real function of `m`
coordinates bounded in absolute value by `C`, whose mean under the `m`-fold product of a probability
measure `μ`, divided by `m`, exceeds `r'`. If `μ` is within `ρ` of a measure `η` in total
variation, and `C * (ρ + ρ') ≤ r' - r`, then for every probability measure `ν` within `ρ'` of `η`,
the mean of `f` under the `m`-fold product of `ν`, divided by `m`, exceeds `r`. -/
theorem lt_integral_pi_div_of_lt_of_etvDist_lt {Y : Type*} {mY : MeasurableSpace Y}
    {μ ν η : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : ℕ}
    {f : (Fin m → Y) → ℝ} (hfμ : AEStronglyMeasurable f (Measure.pi fun _ ↦ μ))
    (hfν : AEStronglyMeasurable f (Measure.pi fun _ ↦ ν)) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {r r' ρ ρ' : ℝ} (hμη : etvDist μ η < ENNReal.ofReal ρ) (hνη : etvDist ν η < ENNReal.ofReal ρ')
    (hr : C * (ρ + ρ') ≤ r' - r) (hμ : r' < (∫ x, f x ∂Measure.pi fun _ ↦ μ) / m) :
    r < (∫ x, f x ∂Measure.pi fun _ ↦ ν) / m := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : Fin m ↦ μ)
  have hρ : 0 ≤ ρ := ENNReal.ofReal_pos.1 (hμη.trans_le' zero_le) |>.le
  have hρ' : 0 ≤ ρ' := ENNReal.ofReal_pos.1 (hνη.trans_le' zero_le) |>.le
  -- the triangle inequality through `η`
  have hd : etvDist μ ν < ENNReal.ofReal (ρ + ρ') :=
    calc etvDist μ ν ≤ etvDist μ η + etvDist η ν := etvDist_triangle _ _ _
    _ < ENNReal.ofReal ρ + ENNReal.ofReal ρ' := by
      rw [etvDist_comm η]
      exact ENNReal.add_lt_add hμη hνη
    _ = ENNReal.ofReal (ρ + ρ') := (ENNReal.ofReal_add hρ hρ').symm
  have htv : C * tvDist μ ν ≤ C * (ρ + ρ') :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_lt_of_lt_ofReal hd).le ((abs_nonneg _).trans (hC x))
  linarith [(abs_le.1 (abs_integral_pi_div_sub_integral_pi_div_le μ ν hfμ hfν hC)).2]

end MeasureTheory
