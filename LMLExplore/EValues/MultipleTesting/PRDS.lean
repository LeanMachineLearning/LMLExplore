/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH.Basic
import LMLExplore.Probability.Independence.Basic
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.MeasureTheory.Measure.Basic
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import LMLExplore.Topology.Instances.ENNReal.Lemmas

/-!
# Positive regression dependence and the lemma of Blanchard and Roquain

P-values `p : ι → Ω → ℝ≥0∞` are positively regression dependent on a set `N` of hypotheses
(`ProbabilityTheory.IsPRDS`) when, for every `i ∈ N` and every measurable upper set `D` of vectors
of p-values, the conditional probability `P (p ∈ D ∣ p i ≤ s)` is nondecreasing in `s` [Goe26,
(11)]. This is the weak form of the condition of [BY01], conditioning on `p i ≤ s` rather than on
`p i = s`. The sets `D` are upper sets, as in [BY01; BR08], so that `{x | f x ≤ t}` qualifies for
every coordinatewise nonincreasing `f`; [Goe26, (11)] in v2 writes "decreasing sets" instead, a
degenerate condition: taking `D = {x | x i ≤ s}`, it forces each `p i`, `i ∈ N`, to be almost
surely constant under a probability measure (hence at least `1` for a p-variable), so that the
lemma of Blanchard and Roquain holds trivially under it, and it is not the condition of [BY01;
BR08]. P-values that are all nondecreasing functions of one statistic are PRDS on every set of
hypotheses (`ProbabilityTheory.isPRDS_of_monotone`), p-values each of which, for `i ∈ N`, is
independent of the others are PRDS on `N` (`ProbabilityTheory.isPRDS_of_indepFun`), and PRDS passes
to subsets of hypotheses (`ProbabilityTheory.IsPRDS.mono`). Both sufficient conditions come from
one inequality between conditional probabilities
(`MeasureTheory.measure_inter_mul_le_of_sdiff_subset`), the second through its form for an event
monotone in an independent variable (`ProbabilityTheory.IndepFun.measure_inter_mul_le`).

Under PRDS, a p-variable `p i` with `i ∈ N` earns an e-value against every coordinatewise
nonincreasing threshold `f`: `𝔼[𝟙{p i ≤ f p} / f p] ≤ 1`, the lemma of Blanchard and Roquain
[BR08; Goe26, Theorem 5] (`ProbabilityTheory.IsPRDS.lintegral_indicator_le_inv_le_one`). Its
two-variable form (`ProbabilityTheory.IsPVar.lintegral_indicator_le_inv_le_one`) asks of a
p-variable `U` and a variable `V` only that `P (V ≤ t ∣ U ≤ s)` be nondecreasing in `s`.
Averaging these e-values over a set `S` of hypotheses, against thresholds `a #S p` that depend on
the size of `S`, gives the threshold statistics (`ProbabilityTheory.thresholdECollection`), which
form an e-collection when the thresholds are measurable and nonincreasing
(`ProbabilityTheory.isECollection_thresholdECollection`) [Goe26, Theorem 8, for any such
thresholds], whose e-closure controls the false discovery rate by the e-Closure Principle; this
is the construction of closed BH, which picks particular thresholds.

E-values `E : ι → Ω → ℝ≥0∞` are PRDS on `N` (`ProbabilityTheory.IsUpperPRDS`) when the
conditional probability `P (E ∈ D ∣ t ≤ E i)` is nonincreasing in `t` for every `i ∈ N` and every
measurable lower set `D` [WR22, §3; FDR09]: the same condition for the upper tails. E-values are
PRDS exactly when the p-values `E⁻¹` are, the PRDS of e-values passes to coordinatewise
nondecreasing transforms, and the calibrations of PRDS p-values by nonincreasing calibrators are
PRDS e-values [WR22, Fact 1]. The lemma of Blanchard and Roquain for upper tails
[WR22, Lemma 1 (ii)] bounds `𝔼[f E * 𝟙{f E ≤ E i}]` by `⨆ x, x * P (x ≤ E'_i)` for a
coordinatewise nonincreasing threshold `f`, with `E'_i` the rounding of `E i` down to the values
of `f`; it follows from the lemma for p-values applied to `c / E'_i` and `c / f E`, with `c` the
bound. Applied to the threshold of e-BH, whose values are the `K / (α * j)`, it bounds the false
discovery rate of e-BH on PRDS e-values by
`K⁻¹ * ∑ k ∈ N, max_{1 ≤ j ≤ K} (K / j) * P (K / j ≤ α * E k)`, with `K` the number of
hypotheses [WR22, Theorem 4]. When every term of this sum is at most `α`, as for the PRDS
e-values boosted by the factors of [WR22, (8)], e-BH has false discovery rate at most
`α * #N / K`. The Benjamini–Hochberg procedure, e-BH applied to `p⁻¹`, is the case of PRDS
p-values: its false discovery rate is at most `α * #N / K` [BY01, Theorem 1.2; WR22, Theorem 1].
Two new upper-tail results formalize the Blanchard–Roquain bound of case (iii)
[WR22, Lemma 1 (iii)]. The first, `lintegral_indicator_le_lintegral_sSup_inter_Iic`,
bounds the integral of `V` on the event `V ≤ W` by the integral of `W` rounded
pointwise down to the supremum of admissible values at most `W`, with no
independence assumption. The second,
`IndepFun.setLIntegral_indicator_le_measure_mul_lintegral_sSup_inter_Iic`,
localizes this bound to a measurable event in an independent variable, with
right-hand side equal to the measure of that event times the same unrestricted
integral. The distinct tail-probability supremum bound in case (i)
[WR22, Lemma 1 (i)] remains open.

## Main definitions

* `ProbabilityTheory.IsPRDS p P N`: the p-values `p` are PRDS on the hypotheses `N` under `P`.
* `ProbabilityTheory.thresholdECollection p a`: the threshold statistics of the thresholds `a`,
  the candidate e-collection of [Goe26, (9)].
* `ProbabilityTheory.IsUpperPRDS E P N`: the e-values `E` are PRDS on the hypotheses `N` under
  `P`.

## Main statements

* `ProbabilityTheory.IsPVar.lintegral_indicator_le_inv_le_one`: the lemma of Blanchard and
  Roquain for a p-variable `U` and a variable `V` that depends positively on it.
* `ProbabilityTheory.isPRDS_of_monotone`: nondecreasing functions of one statistic are PRDS.
* `ProbabilityTheory.isPRDS_of_indepFun`: p-values each independent of the other p-values are
  PRDS.
* `ProbabilityTheory.IsPRDS.lintegral_indicator_le_inv_le_one`: the lemma of Blanchard and
  Roquain [Goe26, Theorem 5].
* `ProbabilityTheory.IsPRDS.sum_lintegral_indicator_le_inv_le_card`: summed over the hypotheses
  of `N`, these e-values have expectations summing to at most `#N`.
* `ProbabilityTheory.isECollection_thresholdECollection`: under PRDS, the threshold statistics of
  measurable nonincreasing thresholds form an e-collection [Goe26, Theorem 8].
* `ProbabilityTheory.measure_inter_mul_le_of_isUpperSet`: if `P (A ∣ b ≤ W)` is nonincreasing in
  `b`, then `P (A ∣ W ∈ U)` is nondecreasing in the upper set `U` for the inclusion.
* `ProbabilityTheory.IsUpperPRDS.measure_inter_mul_le_of_isUpperSet`,
  `ProbabilityTheory.IsUpperPRDS.measure_inter_mul_le_of_monotone`: PRDS e-values satisfy the
  PRDS condition for every upper tail event of `E i`, strict ones included, and for the events
  `a ≤ φ (E i)` with `φ` nondecreasing.
* `ProbabilityTheory.IsUpperPRDS.comp_monotone`, `ProbabilityTheory.isUpperPRDS_inv_iff`,
  `ProbabilityTheory.IsPRDS.isUpperPRDS_comp`: PRDS e-values are invariant under coordinatewise
  nondecreasing transforms, PRDS e-values are the inverses of PRDS p-values, and calibrated PRDS
  p-values are PRDS e-values [WR22, Fact 1].
* `ProbabilityTheory.lintegral_indicator_le_le_iSup_mul`: the lemma of Blanchard and Roquain for
  upper tails, for two variables.
* `ProbabilityTheory.lintegral_indicator_le_lintegral_sSup_inter_Iic`: the arbitrary-dependence
  Blanchard–Roquain upper-tail bound [WR22, Lemma 1 (iii)].
* `ProbabilityTheory.IndepFun.setLIntegral_indicator_le_measure_mul_lintegral_sSup_inter_Iic`:
  localization of the case (iii) bound to a measurable event in an independent variable,
  with the event probability multiplying the unrestricted integral of rounded `W`,
  obtained by independence from the unrestricted case (iii) bound.
* `ProbabilityTheory.IsUpperPRDS.lintegral_indicator_le_le_iSup_mul`,
  `ProbabilityTheory.IsUpperPRDS.lintegral_indicator_le_le_biSup_mul`: the lemma of Blanchard and
  Roquain for upper tails [WR22, Lemma 1 (ii)], and its form for thresholds with finitely many
  values.
* `ProbabilityTheory.iSup_mul_measure_le_sSup_inter_Iic_le_biSup`: rounding a variable `W` down to
  a finite set `G` of values, `x * P (x ≤ sSup (G ∩ Iic W))` is at most `⨆ g ∈ G, g * P (g ≤ W)`.
* `ProbabilityTheory.IsUpperPRDS.lintegral_fdp_eBH_le`: the false discovery rate of e-BH applied
  to PRDS e-values [WR22, Theorem 4].
* `ProbabilityTheory.IsUpperPRDS.lintegral_fdp_eBH_le_of_mul_measure_le`: e-BH applied to PRDS
  e-values whose tails satisfy the condition of the boosting factors has false discovery rate at
  most `α * #N / K` [WR22, Theorem 4 with (8)].
* `ProbabilityTheory.IsPRDS.lintegral_fdp_eBH_inv_le`: the false discovery rate of BH under PRDS
  is at most `α * #N / K` [BY01, Theorem 1.2].

## Implementation notes

The lemma of Blanchard and Roquain is proved for every distribution of `V`, with no
discretization: on the geometric grid `ρ ^ j`, `j : ℤ`, for `ρ > 1`, the expectation is at most
`ρ` times the sum of the increments of the nondecreasing ratios
`P (V ≤ ρ ^ j, U ≤ ρ ^ j) / P (U ≤ ρ ^ j)`, which telescopes to at most `ρ`; then `ρ` decreases
to `1`.

PRDS of e-values conditions on the events `t ≤ E i`. A nondecreasing transform `φ` turns them into
the events `t ≤ φ (E i)`, which are events `E i ∈ U` for upper sets `U`, possibly strict
`s < E i`. The PRDS condition passes to them by monotone convergence, writing a nonempty upper set
of `ℝ≥0∞` as the union of the intervals `Ici (u n)` for an antitone sequence `u`
(`ENNReal.exists_antitone_eq_iUnion_Ici`).

## References

* [BR08] G. Blanchard and É. Roquain, *Two simple sufficient conditions for FDR control*,
  Electron. J. Stat. 2 (2008).
* [BY01] Y. Benjamini and D. Yekutieli, *The control of the false discovery rate in multiple
  testing under dependency*, Ann. Statist. 29 (2001).
* [FDR09] H. Finner, T. Dickhaus and M. Roters, *On the false discovery rate and an asymptotically
  optimal rejection curve*, Ann. Statist. 37 (2009).
* [Goe26] J. Goeman, *A uniform improvement of the Benjamini–Hochberg procedure via e-Closure*,
  arXiv:2606.01854v2.
* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U V : Ω → ℝ≥0∞}

section TwoVariables

/-- The conditional probability `P (V ≤ t ∣ U ≤ t)`, as the ratio
`P (V ≤ t, U ≤ t) / P (U ≤ t)`, which is `0` when `P (U ≤ t) = 0`. -/
private noncomputable def condRatio (P : Measure Ω) (U V : Ω → ℝ≥0∞) (t : ℝ≥0∞) : ℝ≥0∞ :=
  P ({ω | V ω ≤ t} ∩ {ω | U ω ≤ t}) / P {ω | U ω ≤ t}

variable {a b : ℝ≥0∞}

private lemma condRatio_le_one : condRatio P U V a ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono Set.inter_subset_right)

/-- The ratio at `b` recovers the joint probability. -/
private lemma condRatio_mul (hb : P {ω | U ω ≤ b} ≠ ∞) :
    condRatio P U V b * P {ω | U ω ≤ b} = P ({ω | V ω ≤ b} ∩ {ω | U ω ≤ b}) := by
  by_cases h0 : P {ω | U ω ≤ b} = 0
  · rw [h0, mul_zero, eq_comm, ← nonpos_iff_eq_zero, ← h0]
    exact measure_mono Set.inter_subset_right
  · exact ENNReal.div_mul_cancel h0 hb

/-- The weak positive dependence of `V` on `U`, at the level `a` and the times `a ≤ b`, bounds
`P (V ≤ a, U ≤ b)` below by the ratio at `a` times `P (U ≤ b)`. -/
private lemma condRatio_mul_le (ha : P {ω | U ω ≤ a} ≠ ∞)
    (hUV : P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ a}) * P {ω | U ω ≤ b} ≤
      P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ b}) * P {ω | U ω ≤ a}) :
    condRatio P U V a * P {ω | U ω ≤ b} ≤ P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ b}) := by
  by_cases h0 : P {ω | U ω ≤ a} = 0
  · have : P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ a}) = 0 :=
      le_antisymm (h0 ▸ measure_mono Set.inter_subset_right) zero_le
    simp [condRatio, this]
  · rw [condRatio, div_eq_mul_inv, mul_right_comm]
    calc P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ a}) * P {ω | U ω ≤ b} * (P {ω | U ω ≤ a})⁻¹
        ≤ P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ b}) * P {ω | U ω ≤ a} * (P {ω | U ω ≤ a})⁻¹ := by
          gcongr
      _ = P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ b}) := by
          rw [mul_assoc, ENNReal.mul_inv_cancel h0 ha, mul_one]

/-- The ratio is nondecreasing under the weak positive dependence of `V` on `U`. -/
private lemma condRatio_le_condRatio (ha : P {ω | U ω ≤ a} ≠ ∞) (hb : P {ω | U ω ≤ b} ≠ ∞)
    (hab : a ≤ b)
    (hUV : P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ a}) * P {ω | U ω ≤ b} ≤
      P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ b}) * P {ω | U ω ≤ a}) :
    condRatio P U V a ≤ condRatio P U V b := by
  by_cases h0 : P {ω | U ω ≤ b} = 0
  · have : P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ a}) = 0 := le_antisymm
      ((measure_mono Set.inter_subset_right).trans (h0 ▸ measure_mono fun ω (h : U ω ≤ a) ↦
        h.trans hab)) zero_le
    simp [condRatio, this]
  · refine (ENNReal.mul_le_mul_iff_left h0 hb).1 ?_
    rw [condRatio_mul hb]
    exact (condRatio_mul_le ha hUV).trans
      (measure_mono (Set.inter_subset_inter_left _ fun ω (h : V ω ≤ a) ↦ h.trans hab))

/-- The probability that `V` lies in `(a, b]` and `U` below `b` is at most the increment of the
ratio between `a` and `b`, times `P (U ≤ b)`. -/
private lemma measure_diff_inter_le (hU : Measurable U) (hV : Measurable V)
    (ha : P {ω | U ω ≤ a} ≠ ∞) (hb : P {ω | U ω ≤ b} ≠ ∞) (hab : a ≤ b)
    (hUV : P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ a}) * P {ω | U ω ≤ b} ≤
      P ({ω | V ω ≤ a} ∩ {ω | U ω ≤ b}) * P {ω | U ω ≤ a}) :
    P (({ω | V ω ≤ b} \ {ω | V ω ≤ a}) ∩ {ω | U ω ≤ b}) ≤
      (condRatio P U V b - condRatio P U V a) * P {ω | U ω ≤ b} := by
  have hsub : {ω | V ω ≤ a} ∩ {ω | U ω ≤ b} ⊆ {ω | V ω ≤ b} ∩ {ω | U ω ≤ b} :=
    Set.inter_subset_inter_left _ fun ω (h : V ω ≤ a) ↦ h.trans hab
  have hm : MeasurableSet ({ω | V ω ≤ a} ∩ {ω | U ω ≤ b}) :=
    (measurableSet_le hV measurable_const).inter (measurableSet_le hU measurable_const)
  rw [Set.inter_sdiff_distrib_right, measure_sdiff hsub hm.nullMeasurableSet
    (ne_top_of_le_ne_top hb (measure_mono Set.inter_subset_right)), ENNReal.sub_mul fun _ _ ↦ hb,
    condRatio_mul hb]
  exact tsub_le_tsub_left (condRatio_mul_le ha hUV) _

/-- On the geometric grid of ratio `ρ`, the event where `V` lies in `(ρ ^ j, ρ ^ (j + 1)]` and `U`
below `ρ ^ (j + 1)`, weighted by `1 / ρ ^ j`, has mass at most `ρ` times the increment of the
ratio between `ρ ^ j` and `ρ ^ (j + 1)`, when `U` is a p-variable. -/
private lemma inv_zpow_mul_measure_le (hU : IsPVar U {P}) (hV : Measurable V) {ρ : ℝ≥0∞}
    (hρ : 1 < ρ) (hρ' : ρ ≠ ∞) (j : ℤ)
    (hUV : P ({ω | V ω ≤ ρ ^ j} ∩ {ω | U ω ≤ ρ ^ j}) * P {ω | U ω ≤ ρ ^ (j + 1)} ≤
      P ({ω | V ω ≤ ρ ^ j} ∩ {ω | U ω ≤ ρ ^ (j + 1)}) * P {ω | U ω ≤ ρ ^ j}) :
    (ρ ^ j)⁻¹ * P (({ω | V ω ≤ ρ ^ (j + 1)} \ {ω | V ω ≤ ρ ^ j}) ∩ {ω | U ω ≤ ρ ^ (j + 1)}) ≤
      (condRatio P U V (ρ ^ (j + 1)) - condRatio P U V (ρ ^ j)) * ρ := by
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hwtop (k : ℤ) : ρ ^ k ≠ ∞ := ENNReal.zpow_ne_top hρ0 hρ' k
  have hq (k : ℤ) : P {ω | U ω ≤ ρ ^ k} ≠ ∞ :=
    ne_top_of_le_ne_top (hwtop k) (hU.measure_le_le P rfl _)
  calc (ρ ^ j)⁻¹ * P (({ω | V ω ≤ ρ ^ (j + 1)} \ {ω | V ω ≤ ρ ^ j}) ∩ {ω | U ω ≤ ρ ^ (j + 1)})
      ≤ (ρ ^ j)⁻¹ * ((condRatio P U V (ρ ^ (j + 1)) - condRatio P U V (ρ ^ j)) * ρ ^ (j + 1)) := by
        gcongr
        exact (measure_diff_inter_le hU.measurable hV (hq j) (hq (j + 1))
          (ENNReal.zpow_le_of_le hρ.le (by omega)) hUV).trans
          (by gcongr; exact hU.measure_le_le P rfl _)
    _ = (condRatio P U V (ρ ^ (j + 1)) - condRatio P U V (ρ ^ j)) * ρ * ((ρ ^ j)⁻¹ * ρ ^ j) := by
        rw [ENNReal.zpow_add hρ0 hρ', zpow_one]
        ring
    _ = (condRatio P U V (ρ ^ (j + 1)) - condRatio P U V (ρ ^ j)) * ρ := by
        rw [ENNReal.inv_mul_cancel (ENNReal.zpow_pos hρ0 hρ' j).ne' (hwtop j), mul_one]

/-- Where `U ≠ 0`, the e-value `𝟙{U ≤ V} / V` is at most the sum over `j : ℤ` of `1 / ρ ^ j` on
the events where `V` lies in `(ρ ^ j, ρ ^ (j + 1)]` and `U` below `ρ ^ (j + 1)`. -/
private lemma indicator_le_inv_le_tsum {ρ : ℝ≥0∞} (hρ : 1 < ρ) {ω : Ω} (hω : U ω ≠ 0) :
    {ω | U ω ≤ V ω}.indicator (fun ω ↦ (V ω)⁻¹) ω ≤ ∑' j : ℤ,
      (({ω | V ω ≤ ρ ^ (j + 1)} \ {ω | V ω ≤ ρ ^ j}) ∩ {ω | U ω ≤ ρ ^ (j + 1)}).indicator
        (fun _ ↦ (ρ ^ j)⁻¹) ω := by
  by_cases h : U ω ≤ V ω
  swap
  · simp [h]
  rcases eq_or_ne (V ω) ∞ with hVt | hVt
  · simp [hVt]
  obtain ⟨j, hj1, hj2⟩ :=
    ENNReal.exists_mem_Ioc_zpow ((pos_iff_ne_zero.2 hω).trans_le h).ne' hVt hρ
  refine le_trans ?_ (le_tsum _ j)
  rw [Set.indicator_of_mem (s := {ω | U ω ≤ V ω}) h, Set.indicator_of_mem
    (s := ({ω | V ω ≤ ρ ^ (j + 1)} \ {ω | V ω ≤ ρ ^ j}) ∩ {ω | U ω ≤ ρ ^ (j + 1)})
    ⟨⟨hj2, not_le.2 hj1⟩, h.trans hj2⟩]
  exact ENNReal.inv_le_inv.2 hj1.le

/-- **The lemma of Blanchard and Roquain** for two variables [BR08], the form of [Goe26,
Theorem 5] for a single variable `V` in place of `f p`: if `U` is a p-variable for `P` and `V`
depends positively on `U`, in the sense that `P (V ≤ t ∣ U ≤ s)` is nondecreasing in `s` for
every `t`, then `𝔼[𝟙{U ≤ V} / V] ≤ 1`. The variable `V` may take the values `0` and `∞`, with
`1 / 0 = ∞` and `1 / ∞ = 0`. -/
theorem IsPVar.lintegral_indicator_le_inv_le_one (hU : IsPVar U {P}) (hV : Measurable V)
    (hUV : ∀ t ⦃s s'⦄, s ≤ s' → P ({ω | V ω ≤ t} ∩ {ω | U ω ≤ s}) * P {ω | U ω ≤ s'} ≤
      P ({ω | V ω ≤ t} ∩ {ω | U ω ≤ s'}) * P {ω | U ω ≤ s}) :
    ∫⁻ ω, {ω | U ω ≤ V ω}.indicator (fun ω ↦ (V ω)⁻¹) ω ∂P ≤ 1 := by
  -- It suffices to prove the bound `ρ` for every `1 < ρ < ∞`.
  suffices h : ∀ ρ : ℝ≥0∞, 1 < ρ → ρ ≠ ∞ →
      ∫⁻ ω, {ω | U ω ≤ V ω}.indicator (fun ω ↦ (V ω)⁻¹) ω ∂P ≤ ρ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ h _ ?_ (by finiteness)
    exact ENNReal.lt_add_right ENNReal.one_ne_top (by simpa using hε.ne')
  intro ρ hρ hρ'
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hwtop (j : ℤ) : ρ ^ j ≠ ∞ := ENNReal.zpow_ne_top hρ0 hρ' j
  have hq (j : ℤ) : P {ω | U ω ≤ ρ ^ j} ≠ ∞ :=
    ne_top_of_le_ne_top (hwtop j) (hU.measure_le_le P rfl _)
  have hstep (j : ℤ) : ρ ^ j ≤ ρ ^ (j + 1) := ENNReal.zpow_le_of_le hρ.le (by omega)
  -- On the grid of the powers `ρ ^ j`, the ratios `c j` are nondecreasing and at most `1`.
  set c : ℤ → ℝ≥0∞ := fun j ↦ condRatio P U V (ρ ^ j)
  have hc : Monotone c := monotone_int_of_le_succ fun j ↦
    condRatio_le_condRatio (hq j) (hq (j + 1)) (hstep j) (hUV _ (hstep j))
  -- The events where `V` lies in `(ρ ^ j, ρ ^ (j + 1)]` and `U` below `ρ ^ (j + 1)`.
  set A : ℤ → Set Ω := fun j ↦
    ({ω | V ω ≤ ρ ^ (j + 1)} \ {ω | V ω ≤ ρ ^ j}) ∩ {ω | U ω ≤ ρ ^ (j + 1)}
  have hA (j : ℤ) : MeasurableSet (A j) :=
    ((measurableSet_le hV measurable_const).diff (measurableSet_le hV measurable_const)).inter
      (measurableSet_le hU.measurable measurable_const)
  -- Almost surely `U ≠ 0`, and then `𝟙{U ≤ V} / V ≤ ∑ j, 𝟙_{A j} / ρ ^ j`.
  have hU0 : ∀ᵐ ω ∂P, U ω ≠ 0 := by
    have : P {ω | U ω ≤ 0} = 0 := le_antisymm (hU.measure_le_le P rfl 0) zero_le
    rw [ae_iff]
    simpa using this
  have hpt : ∀ᵐ ω ∂P, {ω | U ω ≤ V ω}.indicator (fun ω ↦ (V ω)⁻¹) ω ≤
      ∑' j, (A j).indicator (fun _ ↦ (ρ ^ j)⁻¹) ω := by
    filter_upwards [hU0] with ω hω using indicator_le_inv_le_tsum hρ hω
  calc ∫⁻ ω, {ω | U ω ≤ V ω}.indicator (fun ω ↦ (V ω)⁻¹) ω ∂P
      ≤ ∫⁻ ω, ∑' j, (A j).indicator (fun _ ↦ (ρ ^ j)⁻¹) ω ∂P := lintegral_mono_ae hpt
    _ = ∑' j, (ρ ^ j)⁻¹ * P (A j) := by
        rw [lintegral_tsum fun j ↦ (aemeasurable_const.indicator (hA j))]
        exact tsum_congr fun j ↦ lintegral_indicator_const (hA j) _
    _ ≤ ∑' j, (c (j + 1) - c j) * ρ := tsum_le_tsum fun j ↦
        inv_zpow_mul_measure_le hU hV hρ hρ' j (hUV _ (hstep j))
    _ = (∑' j, (c (j + 1) - c j)) * ρ := ENNReal.tsum_mul_right
    _ ≤ 1 * ρ := by
        gcongr
        exact (ENNReal.tsum_sub_le_iSup hc).trans (iSup_le fun j ↦ condRatio_le_one)
    _ = ρ := one_mul ρ

end TwoVariables

section UpperTail

variable {W : Ω → ℝ≥0∞}

/-- Blanchard–Roquain upper-tail bound under arbitrary dependence, Lemma 1(iii) of
[WR22]. The rounding cutoff is `sSup (G ∩ Set.Iic (W ω))`, and the only assumption on `V`
is that `V ω ∈ G` for every `ω`. -/
theorem lintegral_indicator_le_lintegral_sSup_inter_Iic
    {G : Set ℝ≥0∞} (hV : ∀ ω, V ω ∈ G) :
    ∫⁻ ω, Set.indicator {ω | V ω ≤ W ω} V ω ∂P ≤
      ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) ∂P := by
  apply lintegral_mono
  intro ω
  by_cases h : V ω ≤ W ω
  · rw [Set.indicator_of_mem (by exact h)]
    exact le_sSup ⟨hV ω, h⟩
  · rw [Set.indicator_of_notMem (by exact h)]
    exact bot_le

/-- Event localization of [WR22, Lemma 1 (iii)].
If `W` and `Y` are independent measurable variables and `s` is a measurable
set in the codomain of `Y`, then for every `V` taking values in
`G` and possibly depending on both `W` and `Y`, the integral of `V` over
`V ≤ W` restricted to the event `Y ⁻¹' s` is at most `P (Y ⁻¹' s)` times
the unrestricted integral of the rounding
`ω ↦ sSup (G ∩ Set.Iic (W ω))`. -/
theorem IndepFun.setLIntegral_indicator_le_measure_mul_lintegral_sSup_inter_Iic
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} {s : Set β} {G : Set ℝ≥0∞}
    (hWY : IndepFun W Y P) (hW : Measurable W) (hY : Measurable Y)
    (hs : MeasurableSet s) (hV : ∀ ω, V ω ∈ G) :
    ∫⁻ ω in Y ⁻¹' s, {ω | V ω ≤ W ω}.indicator V ω ∂P ≤
      P (Y ⁻¹' s) * ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) ∂P := by
  -- Step 1: the rounding map is monotone, hence measurable.
  have hmono : Monotone (fun t : ℝ≥0∞ ↦ sSup (G ∩ Set.Iic t)) := by
    intro a b hab
    apply sSup_le
    intro x hx
    exact le_sSup ⟨hx.1, le_trans hx.2 hab⟩
  have hRmeas : Measurable (fun ω ↦ sSup (G ∩ Set.Iic (W ω))) :=
    hmono.measurable.comp hW
  -- Step 2: apply the arbitrary-dependence bound under the restricted measure.
  have hfirst := lintegral_indicator_le_lintegral_sSup_inter_Iic
    (W := W) (V := V) (P := P.restrict (Y ⁻¹' s)) hV
  -- Step 3: the restricted integral of the rounded variable factors by independence.
  have hfact : ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) ∂(P.restrict (Y ⁻¹' s)) ≤
      P (Y ⁻¹' s) * ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) ∂P := by
    have hmeas_ind : Measurable (s.indicator fun _ : β ↦ (1 : ℝ≥0∞)) :=
      measurable_const.indicator hs
    have hcomp_meas : Measurable
        (fun ω ↦ s.indicator (fun _ : β ↦ (1 : ℝ≥0∞)) (Y ω)) :=
      hmeas_ind.comp hY
    have hindep := hWY.comp hmono.measurable hmeas_ind
    have hprod : ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) ∂(P.restrict (Y ⁻¹' s)) =
        ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) *
          s.indicator (fun _ : β ↦ (1 : ℝ≥0∞)) (Y ω) ∂P := by
      rw [← lintegral_indicator (hY hs) (fun ω ↦ sSup (G ∩ Set.Iic (W ω)))]
      apply lintegral_congr
      intro ω
      by_cases hω : Y ω ∈ s <;> simp [hω]
    have hcomp_eq : ∀ ω, s.indicator (fun _ : β ↦ (1 : ℝ≥0∞)) (Y ω) =
        (Y ⁻¹' s).indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω := by
      intro ω
      exact (Set.indicator_comp_right Y (s := s)
        (g := fun _ : β ↦ (1 : ℝ≥0∞)) (x := ω)).symm
    have hfact_eq : ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) *
          s.indicator (fun _ : β ↦ (1 : ℝ≥0∞)) (Y ω) ∂P =
        P (Y ⁻¹' s) * ∫⁻ ω, sSup (G ∩ Set.Iic (W ω)) ∂P := by
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        hRmeas.aemeasurable hcomp_meas.aemeasurable hindep]
      rw [lintegral_congr hcomp_eq, lintegral_indicator_const (hY hs),
        one_mul, mul_comm]
    rw [hprod]
    exact hfact_eq.le
  exact hfirst.trans hfact

/-- **The lemma of Blanchard and Roquain for upper tails**, the form of [WR22, Lemma 1 (ii)] for
a single variable `V` in place of `f X`: if `P (v ≤ V ∣ b ≤ W)` is nonincreasing in `b` for every
`v`, then `𝔼[V * 𝟙{V ≤ W}] ≤ ⨆ x, x * P (x ≤ W)`. The variables may take the values `0` and
`∞`. -/
theorem lintegral_indicator_le_le_iSup_mul (hV : Measurable V) (hW : Measurable W)
    (hVW : ∀ v ⦃a b⦄, a ≤ b → P ({ω | v ≤ V ω} ∩ {ω | b ≤ W ω}) * P {ω | a ≤ W ω} ≤
      P ({ω | v ≤ V ω} ∩ {ω | a ≤ W ω}) * P {ω | b ≤ W ω}) :
    ∫⁻ ω, {ω | V ω ≤ W ω}.indicator V ω ∂P ≤ ⨆ x, x * P {ω | x ≤ W ω} := by
  set c := ⨆ x, x * P {ω | x ≤ W ω}
  -- It suffices to prove the bound `c'` for every `c' ∉ {0, ∞}` above `c`.
  suffices h : ∀ c', c ≤ c' → c' ≠ 0 → c' ≠ ∞ → ∫⁻ ω, {ω | V ω ≤ W ω}.indicator V ω ∂P ≤ c' by
    exact ENNReal.le_of_forall_pos_le_add fun ε hε hc ↦ h _ le_self_add
      (by simp [hε.ne']) (by finiteness)
  intro c' hcc' hc0 hc
  have hx (x : ℝ≥0∞) : x * P {ω | x ≤ W ω} ≤ c' :=
    (le_iSup (fun x ↦ x * P {ω | x ≤ W ω}) x).trans hcc'
  -- `c' / W` is a p-variable for `P`, by Markov's inequality for `W`.
  have hU : IsPVar (fun ω ↦ c' / W ω) {P} := by
    refine ⟨hW.const_div c', ?_⟩
    rintro _ rfl s
    simp_rw [ENNReal.div_le_comm]
    rcases eq_or_ne s ∞ with rfl | hs
    · exact le_top
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [ENNReal.div_zero hc0, nonpos_iff_eq_zero]
      by_contra hpos
      exact hc (top_le_iff.1 ((ENNReal.top_mul hpos).symm.trans_le (hx ⊤)))
    · have hcs0 : c' / s ≠ 0 := ENNReal.div_ne_zero.2 ⟨hc0, hs⟩
      have hcs : c' / s ≠ ∞ := ENNReal.div_ne_top hc hs0
      refine (ENNReal.mul_le_mul_iff_right hcs0 hcs).1 ?_
      rw [ENNReal.div_mul_cancel hs0 hs]
      exact hx _
  -- The lemma of Blanchard and Roquain for the p-variable `c' / W` and the variable `c' / V`.
  have h := hU.lintegral_indicator_le_inv_le_one (V := fun ω ↦ c' / V ω) (hV.const_div c')
    fun t s s' hss' ↦ by
      simp_rw [ENNReal.div_le_comm]
      exact hVW _ (ENNReal.div_le_div_left hss' c')
  have heq (ω : Ω) : {ω | c' / W ω ≤ c' / V ω}.indicator (fun ω ↦ (c' / V ω)⁻¹) ω =
      {ω | V ω ≤ W ω}.indicator V ω * c'⁻¹ := by
    have hiff : c' / W ω ≤ c' / V ω ↔ V ω ≤ W ω := ENNReal.div_le_div_iff_left hc0 hc
    by_cases hVW' : V ω ≤ W ω
    · rw [Set.indicator_of_mem (hiff.2 hVW'), Set.indicator_of_mem (s := {ω | V ω ≤ W ω}) hVW',
        ENNReal.inv_div (Or.inr hc) (Or.inr hc0), div_eq_mul_inv]
    · rw [Set.indicator_of_notMem (mt hiff.1 hVW'),
        Set.indicator_of_notMem (s := {ω | V ω ≤ W ω}) hVW', zero_mul]
  simp_rw [heq] at h
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc0), ← div_eq_mul_inv,
    ENNReal.div_le_iff hc0 hc, one_mul] at h
  exact h

end UpperTail

section PRDS

variable {p : ι → Ω → ℝ≥0∞} {N : Set ι} {i : ι}

/-- **Positive regression dependence on a subset** (PRDS), in its weak form [Goe26, (11)]: for
every `i ∈ N` and every measurable upper set `D` of vectors of p-values, the conditional
probability `P (p ∈ D ∣ p i ≤ s)` is nondecreasing in `s`. It is stated without division, as
`P (p ∈ D, p i ≤ s) * P (p i ≤ t) ≤ P (p ∈ D, p i ≤ t) * P (p i ≤ s)` for `s ≤ t`. The sets `D`
are upper sets, as in [BY01; BR08]; [Goe26, (11)] in v2 writes "decreasing sets", a degenerate
condition that forces each `p i`, `i ∈ N`, to be almost surely constant under a probability
measure (hence at least `1` for a p-variable), and is not the condition of [BY01; BR08]. -/
def IsPRDS (p : ι → Ω → ℝ≥0∞) (P : Measure Ω) (N : Set ι) : Prop :=
  ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsUpperSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
    P ({ω | (p · ω) ∈ D} ∩ {ω | p i ω ≤ s}) * P {ω | p i ω ≤ t} ≤
      P ({ω | (p · ω) ∈ D} ∩ {ω | p i ω ≤ t}) * P {ω | p i ω ≤ s}

theorem isPRDS_iff : IsPRDS p P N ↔
    ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsUpperSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
      P ({ω | (p · ω) ∈ D} ∩ {ω | p i ω ≤ s}) * P {ω | p i ω ≤ t} ≤
        P ({ω | (p · ω) ∈ D} ∩ {ω | p i ω ≤ t}) * P {ω | p i ω ≤ s} :=
  Iff.rfl

/-- PRDS on a set of hypotheses passes to its subsets. -/
theorem IsPRDS.mono {N' : Set ι} (h : IsPRDS p P N) (hN : N' ⊆ N) : IsPRDS p P N' :=
  fun i hi ↦ h i (hN hi)

/-- Every family of p-values is PRDS on the empty set of hypotheses. -/
@[simp]
theorem isPRDS_empty : IsPRDS p P ∅ :=
  fun _ hi ↦ absurd hi (Set.notMem_empty _)

/-- **Nondecreasing functions of one statistic are PRDS**: p-values `p j = g j ∘ X` that are all
nondecreasing functions of one statistic `X` with values in a linear order are PRDS on every set
`N` of hypotheses whose p-values are measurable, under every measure. -/
theorem isPRDS_of_monotone {α : Type*} [LinearOrder α] {X : Ω → α} {g : ι → α → ℝ≥0∞}
    (hg : ∀ j, Monotone (g j)) (hm : ∀ i ∈ N, Measurable fun ω ↦ g i (X ω)) :
    IsPRDS (fun j ω ↦ g j (X ω)) P N := by
  intro i hi D _ hD s t hst
  have hle (u : ℝ≥0∞) : MeasurableSet {ω | g i (X ω) ≤ u} :=
    measurableSet_le (hm i hi) measurable_const
  refine measure_inter_mul_le_of_sdiff_subset (fun ω h ↦ h.trans hst) (hle s) ?_
  -- Above a point of `A ∩ Bs`, the points of `Bt \ Bs` are in the upper set `A`.
  rintro ⟨ω₀, hω₀A, hω₀B⟩ ω ⟨-, hωs⟩
  have hlt : X ω₀ < X ω := lt_of_not_ge fun h ↦ hωs ((hg i h).trans hω₀B)
  exact hD (fun j ↦ hg j hlt.le) hω₀A

/-- **P-values independent of the others are PRDS**: if each p-value `p i` with `i ∈ N` is
independent of the other p-values `(p j)_{j ≠ i}` under a finite measure, the p-values are PRDS on
`N`. -/
theorem isPRDS_of_indepFun [IsFiniteMeasure P] (hp : ∀ j, Measurable (p j))
    (h : ∀ i ∈ N, IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P) : IsPRDS p P N := by
  classical
  intro i hi D hDm hD s t hst
  -- The vector of p-values is `φ (p i, (p j)_{j ≠ i})`, monotone in `p i`.
  set φ := (Equiv.piSplitAt i fun _ ↦ ℝ≥0∞).symm
  -- `Equiv.piSplitAt i _ x` is `(x i, fun j ↦ x j)` by definition (`Equiv.piSplitAt_apply`).
  have hpφ (ω : Ω) : φ (p i ω, fun j : {j // j ≠ i} ↦ p j ω) = (p · ω) :=
    (Equiv.piSplitAt i fun _ ↦ ℝ≥0∞).symm_apply_apply (p · ω)
  have hD' : {ω | (p · ω) ∈ D} = {ω | (p i ω, fun j : {j // j ≠ i} ↦ p j ω) ∈ φ ⁻¹' D} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hpφ]
  rw [hD']
  refine (h i hi).measure_inter_mul_le (hp i)
    (measurable_pi_iff.2 fun j : {j // j ≠ i} ↦ hp j).aemeasurable
    (measurable_piSplitAt_symm i hDm)
    (fun x x' y hxx' hx ↦ hD (fun j ↦ ?_) hx) hst
  by_cases hj : j = i <;> simp [hj, hxx']

/-- **The lemma of Blanchard and Roquain** [Goe26, Theorem 5]: if the p-values `p` are PRDS on a
set `N` containing `i`, and `p i` is a p-variable for `P`, then for every measurable coordinatewise
nonincreasing threshold `f`, `𝔼[𝟙{p i ≤ f p} / f p] ≤ 1`. -/
theorem IsPRDS.lintegral_indicator_le_inv_le_one (h : IsPRDS p P N) (hi : i ∈ N)
    (hpi : IsPVar (p i) {P}) (hp : ∀ j, Measurable (p j)) {f : (ι → ℝ≥0∞) → ℝ≥0∞}
    (hf : Antitone f) (hfm : Measurable f) :
    ∫⁻ ω, {ω | p i ω ≤ f (p · ω)}.indicator (fun ω ↦ (f (p · ω))⁻¹) ω ∂P ≤ 1 :=
  hpi.lintegral_indicator_le_inv_le_one (hfm.comp (measurable_pi_iff.2 hp)) fun t _ _ hss' ↦
    h i hi {x | f x ≤ t} (measurableSet_le hfm measurable_const)
      (fun _ _ hxy hx ↦ (hf hxy).trans hx) hss'

/-- **The e-values of Blanchard and Roquain sum to at most the number of hypotheses**: if the
p-values `p` are PRDS on a finite set `S` of hypotheses whose p-values are p-variables for `P`,
then for every measurable coordinatewise nonincreasing threshold `f`,
`∑ i ∈ S, 𝔼[𝟙{p i ≤ f p} / f p] ≤ #S`. -/
theorem IsPRDS.sum_lintegral_indicator_le_inv_le_card {S : Finset ι} (h : IsPRDS p P S)
    (hpS : ∀ i ∈ S, IsPVar (p i) {P}) (hp : ∀ j, Measurable (p j)) {f : (ι → ℝ≥0∞) → ℝ≥0∞}
    (hf : Antitone f) (hfm : Measurable f) :
    ∑ i ∈ S, ∫⁻ ω, {ω | p i ω ≤ f (p · ω)}.indicator (fun ω ↦ (f (p · ω))⁻¹) ω ∂P ≤ #S :=
  (sum_le_card_nsmul _ _ 1 fun i hi ↦
    h.lintegral_indicator_le_inv_le_one (Finset.mem_coe.2 hi) (hpS i hi) hp hf hfm).trans_eq
    (by simp)

end PRDS

section UpperPRDS

/-- **Conditioning on upper sets**: if `P (A ∣ b ≤ W)` is nonincreasing in `b`, then
`P (A ∣ W ∈ U)` is nondecreasing in the upper set `U ⊆ ℝ≥0∞` for the inclusion, the events
`W ∈ U` including the strict events `b < W`. It is stated without division. -/
theorem measure_inter_mul_le_of_isUpperSet {A : Set Ω} {W : Ω → ℝ≥0∞}
    (hAW : ∀ ⦃a b⦄, a ≤ b → P (A ∩ {ω | b ≤ W ω}) * P {ω | a ≤ W ω} ≤
      P (A ∩ {ω | a ≤ W ω}) * P {ω | b ≤ W ω})
    {U U' : Set ℝ≥0∞} (hU : IsUpperSet U) (hU' : IsUpperSet U') (hUU' : U' ⊆ U) :
    P (A ∩ {ω | W ω ∈ U'}) * P {ω | W ω ∈ U} ≤ P (A ∩ {ω | W ω ∈ U}) * P {ω | W ω ∈ U'} := by
  rcases U'.eq_empty_or_nonempty with rfl | hne'
  · simp
  obtain ⟨u, hu, rfl⟩ := ENNReal.exists_antitone_eq_iUnion_Ici hU (hne'.mono hUU')
  obtain ⟨u', hu', rfl⟩ := ENNReal.exists_antitone_eq_iUnion_Ici hU' hne'
  -- By monotone convergence, the events `W ∈ ⋃ n, Ici (v n)` are limits of the events
  -- `v (n + k) ≤ W`, for every shift `k`.
  have hlim (B : Set Ω) {v : ℕ → ℝ≥0∞} (hv : Antitone v) (k : ℕ) :
      P (B ∩ {ω | W ω ∈ ⋃ n, Set.Ici (v n)}) = ⨆ n, P (B ∩ {ω | v (n + k) ≤ W ω}) := by
    have hset : B ∩ {ω | W ω ∈ ⋃ n, Set.Ici (v n)} = ⋃ n, B ∩ {ω | v (n + k) ≤ W ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ici,
        exists_and_left]
      exact and_congr_right fun _ ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨n, (hv (Nat.le_add_right n k)).trans hn⟩,
        fun ⟨n, hn⟩ ↦ ⟨n + k, hn⟩⟩
    rw [hset]
    exact Monotone.measure_iUnion fun m n hmn ↦ Set.inter_subset_inter_right _
      fun ω (h : v (m + k) ≤ W ω) ↦ (hv (by omega)).trans h
  have hlim' {v : ℕ → ℝ≥0∞} (hv : Antitone v) (k : ℕ) :
      P {ω | W ω ∈ ⋃ n, Set.Ici (v n)} = ⨆ n, P {ω | v (n + k) ≤ W ω} := by
    simpa using hlim Set.univ hv k
  -- First pass to the limit in `U`, at each point `u' n` of `U'`, then in `U'`.
  have key (n : ℕ) : P (A ∩ {ω | u' n ≤ W ω}) * P {ω | W ω ∈ ⋃ m, Set.Ici (u m)} ≤
      P (A ∩ {ω | W ω ∈ ⋃ m, Set.Ici (u m)}) * P {ω | u' n ≤ W ω} := by
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.1 (hUU' (Set.mem_iUnion.2 ⟨n, Set.self_mem_Ici⟩))
    rw [hlim' hu m₀, hlim A hu m₀, ENNReal.mul_iSup, ENNReal.iSup_mul]
    exact iSup_mono fun m ↦ hAW ((hu (Nat.le_add_left m₀ m)).trans hm₀)
  rw [hlim' hu' 0, hlim A hu' 0, ENNReal.iSup_mul, ENNReal.mul_iSup]
  exact iSup_mono fun n ↦ key (n + 0)

variable {E : ι → Ω → ℝ≥0∞} {N : Set ι} {i : ι}

/-- **Positive regression dependence of e-values on a subset** (PRDS) [WR22, §3; BY01; FDR09,
§4]: for every `i ∈ N` and every measurable lower set `D` of vectors of e-values, the conditional
probability `P (E ∈ D ∣ t ≤ E i)` is nonincreasing in `t`. It is stated without division, as
`P (E ∈ D, t ≤ E i) * P (s ≤ E i) ≤ P (E ∈ D, s ≤ E i) * P (t ≤ E i)` for `s ≤ t`. It is the
PRDS of p-values (`ProbabilityTheory.IsPRDS`) for the upper tails: `E` is PRDS exactly when the
p-values `E⁻¹` are (`ProbabilityTheory.isUpperPRDS_inv_iff`). -/
def IsUpperPRDS (E : ι → Ω → ℝ≥0∞) (P : Measure Ω) (N : Set ι) : Prop :=
  ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsLowerSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
    P ({ω | (E · ω) ∈ D} ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω} ≤
      P ({ω | (E · ω) ∈ D} ∩ {ω | s ≤ E i ω}) * P {ω | t ≤ E i ω}

theorem isUpperPRDS_iff : IsUpperPRDS E P N ↔
    ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsLowerSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
      P ({ω | (E · ω) ∈ D} ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω} ≤
        P ({ω | (E · ω) ∈ D} ∩ {ω | s ≤ E i ω}) * P {ω | t ≤ E i ω} :=
  Iff.rfl

/-- PRDS on a set of hypotheses passes to its subsets. -/
theorem IsUpperPRDS.mono {N' : Set ι} (h : IsUpperPRDS E P N) (hN : N' ⊆ N) :
    IsUpperPRDS E P N' :=
  fun i hi ↦ h i (hN hi)

/-- Every family of e-values is PRDS on the empty set of hypotheses. -/
@[simp]
theorem isUpperPRDS_empty : IsUpperPRDS E P ∅ :=
  fun _ hi ↦ absurd hi (Set.notMem_empty _)

/-- **PRDS conditions on every upper tail event**: if the e-values `E` are PRDS on `N` and
`i ∈ N`, then for every measurable lower set `D`, the conditional probability
`P (E ∈ D ∣ E i ∈ U)` is nondecreasing in the upper set `U ⊆ ℝ≥0∞` for the inclusion, the events
`E i ∈ U` including the strict events `t < E i`. -/
theorem IsUpperPRDS.measure_inter_mul_le_of_isUpperSet (h : IsUpperPRDS E P N) (hi : i ∈ N)
    {D : Set (ι → ℝ≥0∞)} (hD : MeasurableSet D) (hDl : IsLowerSet D) {U U' : Set ℝ≥0∞}
    (hU : IsUpperSet U) (hU' : IsUpperSet U') (hUU' : U' ⊆ U) :
    P ({ω | (E · ω) ∈ D} ∩ {ω | E i ω ∈ U'}) * P {ω | E i ω ∈ U} ≤
      P ({ω | (E · ω) ∈ D} ∩ {ω | E i ω ∈ U}) * P {ω | E i ω ∈ U'} :=
  ProbabilityTheory.measure_inter_mul_le_of_isUpperSet (h i hi D hD hDl) hU hU' hUU'

/-- **PRDS conditions on the upper tails of a nondecreasing transform**: if the e-values `E` are
PRDS on `N` and `i ∈ N`, then for every measurable lower set `D` and every nondecreasing `φ`, the
conditional probability `P (E ∈ D ∣ a ≤ φ (E i))` is nonincreasing in `a`. -/
theorem IsUpperPRDS.measure_inter_mul_le_of_monotone (h : IsUpperPRDS E P N) (hi : i ∈ N)
    {D : Set (ι → ℝ≥0∞)} (hD : MeasurableSet D) (hDl : IsLowerSet D) {φ : ℝ≥0∞ → ℝ≥0∞}
    (hφ : Monotone φ) {a b : ℝ≥0∞} (hab : a ≤ b) :
    P ({ω | (E · ω) ∈ D} ∩ {ω | b ≤ φ (E i ω)}) * P {ω | a ≤ φ (E i ω)} ≤
      P ({ω | (E · ω) ∈ D} ∩ {ω | a ≤ φ (E i ω)}) * P {ω | b ≤ φ (E i ω)} :=
  h.measure_inter_mul_le_of_isUpperSet hi hD hDl (U := φ ⁻¹' Set.Ici a) (U' := φ ⁻¹' Set.Ici b)
    ((IsUpperSet.Ici a).preimage hφ) ((IsUpperSet.Ici b).preimage hφ)
    (Set.preimage_mono (Set.Ici_subset_Ici.2 hab))

/-- **PRDS is invariant under coordinatewise nondecreasing transforms** [WR22, §3]: if the
e-values `E` are PRDS on `N`, so are `φ j ∘ E j` for nondecreasing `φ j`. -/
theorem IsUpperPRDS.comp_monotone (h : IsUpperPRDS E P N) {φ : ι → ℝ≥0∞ → ℝ≥0∞}
    (hφ : ∀ j, Monotone (φ j)) : IsUpperPRDS (fun j ω ↦ φ j (E j ω)) P N := by
  intro i hi D hD hDl s t hst
  exact h.measure_inter_mul_le_of_monotone hi (D := {x | (fun j ↦ φ j (x j)) ∈ D})
    ((measurable_pi_iff.2 fun j ↦ (hφ j).measurable.comp (measurable_pi_apply j)) hD)
    (fun x y hxy hy ↦ hDl (fun j ↦ hφ j (hxy j)) hy) (hφ i) hst

/-- The inverses of the vectors of a set `D` form a measurable set when `D` is measurable. -/
private lemma measurableSet_setOf_inv_mem {D : Set (ι → ℝ≥0∞)} (hD : MeasurableSet D) :
    MeasurableSet {x : ι → ℝ≥0∞ | (fun j ↦ (x j)⁻¹) ∈ D} :=
  (measurable_pi_iff.2 fun j ↦ (measurable_pi_apply j).inv) hD

/-- **The inverses of p-values are PRDS e-values exactly when the p-values are PRDS.** The
direction from e-values to p-values is part of [WR22, Fact 1]. -/
theorem isUpperPRDS_inv_iff {p : ι → Ω → ℝ≥0∞} :
    IsUpperPRDS (fun i ω ↦ (p i ω)⁻¹) P N ↔ IsPRDS p P N := by
  refine ⟨fun h i hi D hD hDu s t hst ↦ ?_, fun h i hi D hD hDl s t hst ↦ ?_⟩
  · have := h i hi {x | (fun j ↦ (x j)⁻¹) ∈ D} (measurableSet_setOf_inv_mem hD)
      (fun x y hxy hy ↦ hDu (fun j ↦ ENNReal.inv_le_inv.2 (hxy j)) hy) (ENNReal.inv_le_inv.2 hst)
    simpa only [Set.mem_ofPred_eq, inv_inv, ENNReal.inv_le_inv] using this
  · have := h i hi {x | (fun j ↦ (x j)⁻¹) ∈ D} (measurableSet_setOf_inv_mem hD)
      (fun x y hxy hx ↦ hDl (fun j ↦ ENNReal.inv_le_inv.2 (hxy j)) hx) (ENNReal.inv_le_inv.2 hst)
    simpa only [Set.mem_ofPred_eq, ENNReal.le_inv_iff_le_inv] using this

/-- **Calibrated PRDS p-values are PRDS e-values** [WR22, Fact 1]: if the p-values `p` are PRDS
on `N`, then `f j ∘ p j` are PRDS e-values on `N` for nonincreasing `f j`, such as p-to-e
calibrators. -/
theorem IsPRDS.isUpperPRDS_comp {p : ι → Ω → ℝ≥0∞} (h : IsPRDS p P N) {f : ι → ℝ≥0∞ → ℝ≥0∞}
    (hf : ∀ j, Antitone (f j)) : IsUpperPRDS (fun j ω ↦ f j (p j ω)) P N := by
  simpa using (isUpperPRDS_inv_iff.2 h).comp_monotone (φ := fun j y ↦ f j y⁻¹)
    fun j _ _ hxy ↦ hf j (ENNReal.inv_le_inv.2 hxy)

end UpperPRDS

section UpperTailPRDS

variable {E : ι → Ω → ℝ≥0∞} {N : Set ι} {i : ι}

/-- **The lemma of Blanchard and Roquain for upper tails** [WR22, Lemma 1 (ii)]: if the e-values
`E` are PRDS on a set `N` containing `i`, then for every measurable coordinatewise nonincreasing
threshold `f` with values in a set `G`, `𝔼[f E * 𝟙{f E ≤ E i}] ≤ ⨆ x, x * P (x ≤ E'_i)`, with
`E'_i = sSup (G ∩ Iic (E i))` the rounding of `E i` down to `G`. For `G` the range of `f`, the
rounding is the variable `X'_k` of [WR22, Lemma 1]. -/
theorem IsUpperPRDS.lintegral_indicator_le_le_iSup_mul (h : IsUpperPRDS E P N) (hi : i ∈ N)
    (hE : ∀ j, Measurable (E j)) {f : (ι → ℝ≥0∞) → ℝ≥0∞} (hf : Antitone f) (hfm : Measurable f)
    {G : Set ℝ≥0∞} (hG : ∀ x, f x ∈ G) :
    ∫⁻ ω, {ω | f (E · ω) ≤ E i ω}.indicator (fun ω ↦ f (E · ω)) ω ∂P ≤
      ⨆ x, x * P {ω | x ≤ sSup (G ∩ Set.Iic (E i ω))} := by
  -- The rounding `ρ` down to `G` is nondecreasing.
  set ρ : ℝ≥0∞ → ℝ≥0∞ := fun y ↦ sSup (G ∩ Set.Iic y)
  have hρ : Monotone ρ := fun y y' hyy' ↦
    sSup_le_sSup (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 hyy'))
  -- A value of `f` is at most `E i` exactly when it is at most the rounding of `E i`.
  have hset : {ω | f (E · ω) ≤ E i ω} = {ω | f (E · ω) ≤ ρ (E i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ le_sSup (⟨hG _, h⟩ : f (E · ω) ∈ G ∩ Set.Iic (E i ω)),
      fun h ↦ h.trans (sSup_le fun _ hy ↦ hy.2)⟩
  rw [hset]
  refine ProbabilityTheory.lintegral_indicator_le_le_iSup_mul (hfm.comp (measurable_pi_iff.2 hE))
    (hρ.measurable.comp (hE i)) fun v a b hab ↦ ?_
  exact h.measure_inter_mul_le_of_monotone hi (D := {x | v ≤ f x})
    (measurableSet_le measurable_const hfm) (fun x y hyx (hx : v ≤ f x) ↦ hx.trans (hf hyx)) hρ hab

/-- **Rounding down to a finite set of values**: for a finite set `G` and a variable `W`, the
supremum over `x` of `x * P (x ≤ sSup (G ∩ Iic W))` is at most `⨆ g ∈ G, g * P (g ≤ W)`. -/
theorem iSup_mul_measure_le_sSup_inter_Iic_le_biSup {W : Ω → ℝ≥0∞} (G : Finset ℝ≥0∞) :
    ⨆ x, x * P {ω | x ≤ sSup (↑G ∩ Set.Iic (W ω))} ≤ ⨆ g ∈ G, g * P {ω | g ≤ W ω} := by
  refine iSup_le fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  -- Where the rounding is at least `x`, it is a point `g ∈ G` with `x ≤ g ≤ W`.
  have key (ω : Ω) (hω : x ≤ sSup (↑G ∩ Set.Iic (W ω))) : ∃ g ∈ G, x ≤ g ∧ g ≤ W ω := by
    have hne : (↑G ∩ Set.Iic (W ω)).Nonempty :=
      Set.ne_empty_iff_nonempty.1 fun h ↦ hx0 (by simpa [h] using hω)
    obtain ⟨hG, hW⟩ := hne.csSup_mem (G.finite_toSet.inter_of_left _)
    exact ⟨_, hG, hω, hW⟩
  by_cases hG : ∃ g ∈ G, x ≤ g
  · obtain ⟨g₀, hg₀, hmin⟩ := (G.filter (x ≤ ·)).exists_min_image id (by
      obtain ⟨g, hg, hxg⟩ := hG
      exact ⟨g, mem_filter.2 ⟨hg, hxg⟩⟩)
    rw [mem_filter] at hg₀
    refine le_iSup₂_of_le g₀ hg₀.1 (mul_le_mul' hg₀.2 (measure_mono fun ω hω ↦ ?_))
    obtain ⟨g, hg, hxg, hgW⟩ := key ω hω
    exact (hmin g (mem_filter.2 ⟨hg, hxg⟩)).trans hgW
  · have hempty : {ω | x ≤ sSup (↑G ∩ Set.Iic (W ω))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        hG (let ⟨g, hg, hxg, _⟩ := key ω hω; ⟨g, hg, hxg⟩)
    rw [hempty, measure_empty, mul_zero]
    exact zero_le

/-- **The lemma of Blanchard and Roquain for upper tails, for thresholds with finitely many
values**, a consequence of [WR22, Lemma 1 (ii)]: if the e-values `E` are PRDS on a set `N`
containing `i`, then for every measurable coordinatewise nonincreasing threshold `f` with values
in a finite set `G`, `𝔼[f E * 𝟙{f E ≤ E i}] ≤ ⨆ g ∈ G, g * P (g ≤ E i)`. -/
theorem IsUpperPRDS.lintegral_indicator_le_le_biSup_mul (h : IsUpperPRDS E P N) (hi : i ∈ N)
    (hE : ∀ j, Measurable (E j)) {f : (ι → ℝ≥0∞) → ℝ≥0∞} (hf : Antitone f) (hfm : Measurable f)
    {G : Finset ℝ≥0∞} (hG : ∀ x, f x ∈ G) :
    ∫⁻ ω, {ω | f (E · ω) ≤ E i ω}.indicator (fun ω ↦ f (E · ω)) ω ∂P ≤
      ⨆ g ∈ G, g * P {ω | g ≤ E i ω} :=
  (h.lintegral_indicator_le_le_iSup_mul hi hE hf hfm (G := ↑G) hG).trans
    (iSup_mul_measure_le_sSup_inter_Iic_le_biSup G)

end UpperTailPRDS

/-- The e-value `𝟙{p i ≤ f p} / f p` of a p-value against a threshold is measurable. -/
private lemma measurable_indicator_le_inv {p : ι → Ω → ℝ≥0∞} (hp : ∀ j, Measurable (p j))
    {f : (ι → ℝ≥0∞) → ℝ≥0∞} (hf : Measurable f) (i : ι) :
    Measurable fun ω ↦ {ω | p i ω ≤ f (p · ω)}.indicator (fun ω ↦ (f (p · ω))⁻¹) ω :=
  (hf.comp (measurable_pi_iff.2 hp)).inv.indicator
    (measurableSet_le (hp i) (hf.comp (measurable_pi_iff.2 hp)))

section ECollection

variable {p : ι → Ω → ℝ≥0∞} {a : ℕ → (ι → ℝ≥0∞) → ℝ≥0∞}

/-- The **threshold statistics** of the thresholds `a`, the candidate e-collection of the form of
[Goe26, (9)]: for a set `S` of hypotheses, the average over `i ∈ S` of the statistics
`𝟙{p i ≤ a #S p} / a #S p` of the p-values against the threshold `a #S p`, which depends on the
size of `S` and on all the p-values, with `1 / 0 = ∞`. The statistic of the empty set is `0`.
They form an e-collection under the hypotheses of
`ProbabilityTheory.isECollection_thresholdECollection`. -/
noncomputable def thresholdECollection (p : ι → Ω → ℝ≥0∞) (a : ℕ → (ι → ℝ≥0∞) → ℝ≥0∞)
    (S : Finset ι) (ω : Ω) : ℝ≥0∞ :=
  (#S : ℝ≥0∞)⁻¹ * ∑ i ∈ S, {ω | p i ω ≤ a #S (p · ω)}.indicator (fun ω ↦ (a #S (p · ω))⁻¹) ω

theorem thresholdECollection_def (p : ι → Ω → ℝ≥0∞) (a : ℕ → (ι → ℝ≥0∞) → ℝ≥0∞)
    (S : Finset ι) (ω : Ω) : thresholdECollection p a S ω =
      (#S : ℝ≥0∞)⁻¹ * ∑ i ∈ S,
        {ω | p i ω ≤ a #S (p · ω)}.indicator (fun ω ↦ (a #S (p · ω))⁻¹) ω :=
  (rfl)

@[simp]
theorem thresholdECollection_empty (p : ι → Ω → ℝ≥0∞) (a : ℕ → (ι → ℝ≥0∞) → ℝ≥0∞) :
    thresholdECollection p a ∅ = 0 := by
  ext ω
  simp [thresholdECollection_def]

theorem measurable_thresholdECollection (hp : ∀ j, Measurable (p j))
    (ha : ∀ s, Measurable (a s)) (S : Finset ι) : Measurable (thresholdECollection p a S) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_indicator_le_inv hp (ha _) i)

/-- **The threshold statistics of nonincreasing thresholds form an e-collection under PRDS**
[Goe26, Theorem 8]: if each `p i` is a p-variable for `H i`, the p-values are PRDS on the true
nulls under every probability measure, and each threshold `a s` is measurable, and coordinatewise
nonincreasing for the sizes `s` of sets of hypotheses, then `thresholdECollection p a` is an
e-collection. -/
theorem isECollection_thresholdECollection [Fintype ι] {H : ι → Set (Measure Ω)}
    (hp : ∀ i, IsPVar (p i) (H i)) (ha : ∀ s ≤ Fintype.card ι, Antitone (a s))
    (ham : ∀ s, Measurable (a s))
    (hPRDS : ∀ (P : Measure Ω) [IsProbabilityMeasure P], IsPRDS p P (trueNulls H P)) :
    IsECollection (thresholdECollection p a) H where
  measurable := measurable_thresholdECollection (fun j ↦ (hp j).measurable) ham
  apply_empty := thresholdECollection_empty p a
  lintegral_le_one P _ := by
    set N := trueNulls H P
    have hg := measurable_indicator_le_inv (fun j ↦ (hp j).measurable) (ham #N)
    calc ∫⁻ ω, thresholdECollection p a N ω ∂P
        = (#N : ℝ≥0∞)⁻¹ * ∑ i ∈ N, ∫⁻ ω,
            {ω | p i ω ≤ a #N (p · ω)}.indicator (fun ω ↦ (a #N (p · ω))⁻¹) ω ∂P := by
          simp_rw [thresholdECollection_def]
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hg i),
            lintegral_finsetSum _ fun i _ ↦ hg i]
      _ ≤ (#N : ℝ≥0∞)⁻¹ * #N := by
          gcongr
          exact (hPRDS P).sum_lintegral_indicator_le_inv_le_card
            (fun i hi ↦ (hp i).anti_set (Set.singleton_subset_iff.2 (mem_trueNulls.1 hi)))
            (fun j ↦ (hp j).measurable) (ha _ (card_le_univ N)) (ham _)
      _ ≤ 1 := ENNReal.inv_mul_le_one _

end ECollection

section BH

variable [Fintype ι] [DecidableEq ι] {E : ι → Ω → ℝ≥0∞} {N : Finset ι} {α : ℝ≥0∞}

/-- **e-BH applied to PRDS e-values** [WR22, Theorem 4]: if the e-values `E` are PRDS on a set
`N` of hypotheses, then the false discovery rate of e-BH at level `α`, for the hypotheses of `N`,
is at most `K⁻¹ * ∑ k ∈ N, max_{1 ≤ j ≤ K} (K / j) * P (K / j ≤ α * E k)`, with `K` the number of
hypotheses. The e-values need not be e-variables. -/
theorem IsUpperPRDS.lintegral_fdp_eBH_le (h : IsUpperPRDS E P N) (hE : ∀ k, Measurable (E k))
    (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k ∈ N,
      ⨆ j ∈ Icc 1 (Fintype.card ι),
        (Fintype.card ι / j : ℝ≥0∞) * P {ω | (Fintype.card ι / j : ℝ≥0∞) ≤ α * E k ω} := by
  rcases N.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · simp [fdp_def]
  have : Nonempty ι := ⟨i₀⟩
  have hK0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hj1 : 1 ∈ Icc 1 (Fintype.card ι) := mem_Icc.2 ⟨le_rfl, Fintype.card_pos⟩
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp [eBH_zero, fdp_empty_right]
  rcases eq_or_ne α ∞ with rfl | hα
  · -- At the level `∞`, keep the term `j = 1`, where `K ≤ ∞ * E k` exactly when `E k ≠ 0`.
    have hset (k : ι) :
        {ω | (Fintype.card ι / (1 : ℕ) : ℝ≥0∞) ≤ ⊤ * E k ω} = {ω | E k ω ≠ 0} := by
      ext ω
      by_cases h0 : E k ω = 0 <;> simp [h0, hK0]
    calc ∫⁻ ω, fdp N (eBH (E · ω) ⊤) ∂P ≤ ∑ k ∈ N, P {ω | E k ω ≠ 0} :=
          lintegral_fdp_eBH_top_le (fun k ↦ (hE k).aemeasurable) N
      _ = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k ∈ N, Fintype.card ι * P {ω | E k ω ≠ 0} := by
          rw [← mul_sum, ← mul_assoc, ENNReal.inv_mul_cancel hK0 (ENNReal.natCast_ne_top _),
            one_mul]
      _ ≤ _ := by
          gcongr with k
          refine le_iSup₂_of_le 1 hj1 ?_
          rw [hset, Nat.cast_one, div_one]
  -- The threshold `t` of e-BH is nonincreasing in the e-values, with values `K / (α * j)`.
  have hG (x : ι → ℝ≥0∞) : eBHThreshold x α ∈
      (Icc 1 (Fintype.card ι)).image fun j : ℕ ↦ (Fintype.card ι : ℝ≥0∞) / (α * j) := by
    obtain ⟨j, hj, hjeq⟩ := exists_eBHThreshold_eq x α
    exact mem_image.2 ⟨j, hj, hjeq.symm⟩
  -- For `1 ≤ j ≤ K`, the event `K / (α * j) ≤ E k` is the event `K / j ≤ α * E k`.
  have hdiv {j : ℕ} (hj : j ∈ Icc 1 (Fintype.card ι)) (e : ℝ≥0∞) :
      (Fintype.card ι : ℝ≥0∞) / (α * j) ≤ e ↔ (Fintype.card ι / j : ℝ≥0∞) ≤ α * e := by
    have hj0 : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hj).1; omega)
    rw [ENNReal.div_le_iff (mul_ne_zero hα₀ hj0) (by finiteness),
      ENNReal.div_le_iff hj0 (ENNReal.natCast_ne_top j), mul_left_comm, mul_assoc]
  -- The false discovery rate is `α / K * ∑ k ∈ N, 𝔼[t * 𝟙{t ≤ E k}]`.
  rw [lintegral_fdp_eBH_eq (fun k ↦ (hE k).aemeasurable) hα, ENNReal.div_eq_inv_mul, mul_assoc,
    mul_sum]
  gcongr with k hk
  have hk' := h.lintegral_indicator_le_le_biSup_mul (mem_coe.2 hk) hE (antitone_eBHThreshold α)
    (measurable_eBHThreshold α) hG
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, iSup_finset_image] at hk'
  calc α * ∫⁻ ω, (if eBHThreshold (E · ω) α ≤ E k ω then eBHThreshold (E · ω) α else 0) ∂P
      ≤ α * ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / (α * j) *
          P {ω | (Fintype.card ι : ℝ≥0∞) / (α * j) ≤ E k ω} := by gcongr
    _ = ⨆ j ∈ Icc 1 (Fintype.card ι),
          (Fintype.card ι / j : ℝ≥0∞) * P {ω | (Fintype.card ι / j : ℝ≥0∞) ≤ α * E k ω} := by
        simp_rw [ENNReal.mul_iSup]
        refine iSup_congr fun j ↦ iSup_congr fun hj ↦ ?_
        simp_rw [hdiv hj]
        rw [← mul_assoc, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hα₀ hα]

/-- **e-BH controls the false discovery rate under PRDS**, the boosting of PRDS e-values
[WR22, Theorem 4 with (8)]: if the e-values `E` are PRDS on a set `N` of hypotheses and satisfy
`(K / j) * P (K / j ≤ α * E k) ≤ α` for every `k ∈ N` and `1 ≤ j ≤ K`, with `K` the number of
hypotheses, then the false discovery rate of e-BH at level `α`, for the hypotheses of `N`, is at
most `α * #N / K`. The boosted e-values `b k * E k` of PRDS e-values are PRDS
(`ProbabilityTheory.IsUpperPRDS.comp_monotone`), and the condition is the one that the boosting
factors `b k` are chosen to satisfy. -/
theorem IsUpperPRDS.lintegral_fdp_eBH_le_of_mul_measure_le (h : IsUpperPRDS E P N)
    (hE : ∀ k, Measurable (E k))
    (hα : ∀ k ∈ N, ∀ j ∈ Icc 1 (Fintype.card ι),
      (Fintype.card ι / j : ℝ≥0∞) * P {ω | (Fintype.card ι / j : ℝ≥0∞) ≤ α * E k ω} ≤ α) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤ α * #N / Fintype.card ι := by
  refine (h.lintegral_fdp_eBH_le hE α).trans ?_
  calc (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι),
        (Fintype.card ι / j : ℝ≥0∞) * P {ω | (Fintype.card ι / j : ℝ≥0∞) ≤ α * E k ω}
      ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ _k ∈ N, α := by
        gcongr with k hk
        exact iSup₂_le (hα k hk)
    _ = α * #N / Fintype.card ι := by
        rw [sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm α]

variable {p : ι → Ω → ℝ≥0∞}

/-- **The Benjamini–Hochberg procedure under PRDS** [BY01, Theorem 1.2; WR22, Theorem 1]: if the
p-values are PRDS on a set `N` of hypotheses whose p-values are p-variables for `P`, then the
false discovery rate of BH at level `α`, e-BH applied to `p⁻¹`, is at most `α * #N / K`, with `K`
the number of hypotheses. -/
theorem IsPRDS.lintegral_fdp_eBH_inv_le (h : IsPRDS p P N) (hpN : ∀ i ∈ N, IsPVar (p i) {P})
    (hp : ∀ j, Measurable (p j)) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (fun i ↦ (p i ω)⁻¹) α) ∂P ≤ α * #N / Fintype.card ι := by
  rcases N.eq_empty_or_nonempty with rfl | hN
  · simp
  rcases eq_or_ne α ∞ with rfl | hα
  · have : (#N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hN.card_pos.ne'
    simp [ENNReal.top_mul this, ENNReal.top_div]
  refine (isUpperPRDS_inv_iff.2 h).lintegral_fdp_eBH_le_of_mul_measure_le (fun j ↦ (hp j).inv)
    fun k hk j hj ↦ ?_
  -- `K / j ≤ α / p k` forces `p k ≤ α / (K / j)`, which has probability at most `α / (K / j)`.
  set c : ℝ≥0∞ := Fintype.card ι / j
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 (by
    have := (mem_Icc.1 hj).2; have := (mem_Icc.1 hj).1; omega), ENNReal.natCast_ne_top j⟩
  have hc : c ≠ ∞ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hj).1; omega))
  calc c * P {ω | c ≤ α * (p k ω)⁻¹} ≤ c * P {ω | p k ω ≤ α / c} := by
        refine mul_le_mul_right (measure_mono fun ω hω ↦ ?_) c
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc)]
        calc p k ω * c ≤ p k ω * (α * (p k ω)⁻¹) := by gcongr
          _ = α * (p k ω * (p k ω)⁻¹) := by ring
          _ ≤ α * 1 := by gcongr; exact ENNReal.mul_inv_le_one _
          _ = α := mul_one α
    _ ≤ c * (α / c) := by gcongr; exact (hpN k hk).measure_le_le P rfl _
    _ = α := ENNReal.mul_div_cancel hc0 hc

end BH

end ProbabilityTheory
