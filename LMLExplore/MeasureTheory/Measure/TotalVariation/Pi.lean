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

The total variation distance between two finite products of probability measures is at most the
sum of the distances between the factors:

```text
etvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, etvDist (μ i) (ν i).
```

In particular `n` independent observations of `μ` and of `ν` are at distance at most
`n * etvDist μ ν`, so that the `n`-fold products of a sequence of laws that converges to `ν` in
total variation converge to the `n`-fold product of `ν`.

## Main statements

* `MeasureTheory.etvDist_pi_le_sum`: the total variation distance between products of
  probability measures is at most the sum of the distances between the factors.
* `MeasureTheory.etvDist_pi_const_le_card_mul`: the distance between the `ι`-fold products of two
  probability measures is at most `Fintype.card ι` times the distance between them.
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
`μ univ + ν univ = 2 * ρ univ + etvDist μ ν`. For probability measures the product of
the minorants is below both products (`MeasureTheory.Measure.pi_mono`) and has mass
`∏ i, ρ i univ`, so the distance between the products is at most
`2 * (1 - ∏ i, ρ i univ) ≤ ∑ i, 2 * (1 - ρ i univ)` (`ENNReal.one_sub_prod_le_sum_one_sub`).

The argument, common minorants and the bound `1 - ∏ i, m i ≤ ∑ i, (1 - m i)`, is adapted from
the Lean proof of [EVR26, Note 22] in `EValuesResearch/Results/PowerlessNulls.lean`
(commit `dd4072f`) of the paper project `RemyDegenne/evalues_research`.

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
two finite products of probability measures is at most the sum of the distances between the
factors. -/
theorem etvDist_pi_le_sum (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    etvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, etvDist (μ i) (ν i) := by
  choose ρ hρμ hρν hρ using fun i ↦ exists_le_le_add_etvDist (μ i) (ν i)
  have (i : ι) : IsFiniteMeasure (ρ i) := isFiniteMeasure_of_le (μ i) (hρμ i)
  calc etvDist (Measure.pi μ) (Measure.pi ν)
  _ ≤ etvDist (Measure.pi μ) (Measure.pi ρ) + etvDist (Measure.pi ρ) (Measure.pi ν) :=
    etvDist_triangle _ _ _
  _ = 2 * (1 - ∏ i, ρ i univ) := by
    rw [etvDist_of_ge (Measure.pi_mono hρμ), etvDist_of_le (Measure.pi_mono hρν)]
    simp [Measure.pi_univ, two_mul]
  _ ≤ 2 * ∑ i, (1 - ρ i univ) := by
    gcongr; exact ENNReal.one_sub_prod_le_sum_one_sub _ _
  _ = ∑ i, 2 * (1 - ρ i univ) := Finset.mul_sum _ _ _
  _ ≤ ∑ i, etvDist (μ i) (ν i) := by
    gcongr with i
    rw [ENNReal.mul_sub fun _ _ ↦ ENNReal.ofNat_ne_top, mul_one, tsub_le_iff_left]
    simpa [one_add_one_eq_two] using (hρ i).le

/-- **Total variation distance between i.i.d. products.** The distance between the `ι`-fold
products of two probability measures `μ` and `ν` is at most `Fintype.card ι * etvDist μ ν`. -/
theorem etvDist_pi_const_le_card_mul {Y : Type*} {mY : MeasurableSpace Y} (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ ν) ≤
      Fintype.card ι * etvDist μ ν :=
  (etvDist_pi_le_sum _ _).trans_eq (by simp)

/-- **Total variation distance between product measures, in `ℝ`.** The real-valued form of
`MeasureTheory.etvDist_pi_le_sum`: the distance between two finite products of probability
measures is at most the sum of the distances between the factors. -/
theorem tvDist_pi_le_sum (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i) := by
  simp only [tvDist]
  rw [← ENNReal.toReal_sum fun i _ ↦ etvDist_ne_top (μ i) (ν i)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ etvDist_ne_top (μ i) (ν i))
    (etvDist_pi_le_sum μ ν)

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
    (mul_le_mul_of_nonneg_left (tvDist_pi_le_sum μ ν) ((norm_nonneg _).trans (hC x)))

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
