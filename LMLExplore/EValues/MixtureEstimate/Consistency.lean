/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MixtureEstimate.Basic
public import Mathlib.Probability.IdentDistrib
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Consistency of the mixture estimates of a mean

Let `π` be a finite measure carried by `[-1, 1]`, and consider the mixture estimates of the mean of
observations in `[0, 1]` with the mixing measure `π` (`ProbabilityTheory.IsMixtureEstimate`): the
minimizers over `θ ∈ [0, 1]` of the wealth `M n θ = ∫ ∏ i < n, (1 + l * (x i - θ)) ∂π(l)`. If `π`
charges `(0, ε)` and `(-ε, 0)` for every `ε > 0`, they are uniformly close to the empirical mean,
and they are strongly consistent [EVR26, Note 65, one direction of Theorem 3.1].

## Main statements

The measure `π` is finite, carried by `[-1, 1]`, and charges both sides of `0`.

* `ProbabilityTheory.ChargesBothSidesOfZero.eventually_forall_abs_sub_empiricalMean_le`: the mixture
  estimates are close to the empirical mean, uniformly over the sequences in `[0, 1]`.
* `ProbabilityTheory.ChargesBothSidesOfZero.ae_tendsto_of_isMixtureEstimate`: for pairwise
  independent observations with the same law, carried by `[0, 1]`, under a finite measure, almost
  surely, every sequence of mixture estimates converges to the mean.

## Implementation notes

Against the empirical mean, the wealth of the mixture is at most the mass of `π`. Against a mean at
distance more than `ε` below the empirical mean, the bets `l ∈ (0, ε / 2]` with `l ≤ 1 / 2` have a
wealth of at least `n * l * ε / 2`, so that the wealth of the mixture tends to infinity, uniformly
over the sequences. The means above the empirical mean are treated by symmetry.

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/Consistency.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [WR26] H. Wang and A. Ramdas, *M-estimation with e-statistics*, arXiv:2605.30485.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open MeasureTheory Filter Set
open scoped Function Topology

namespace ProbabilityTheory

variable {π : Measure ℝ} {x : ℕ → ℝ} {ε : ℝ}

/-- If a finite mixing measure carried by `[-1, 1]` charges `(0, ε)` for every `ε > 0`, then for
large `n` the mixture estimates are not far below the empirical mean, uniformly over the sequences
in `[0, 1]`. -/
private lemma eventually_forall_empiricalMean_sub_le [IsFiniteMeasure π]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hC : ∀ ε > 0, 0 < π (Ioo 0 ε)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Icc 0 1) →
      ∀ t, IsMixtureEstimate π x n t → empiricalMean x n - t ≤ ε := by
  set b := min (ε / 2) (1 / 2)
  have hb : 0 < b := lt_min (by linarith) (by norm_num)
  set K := ∫ l in Ioc 0 b, l ∂π
  have hK : 0 < K := TauCeti.setIntegral_pos_of_ae_pos
    ((hC b hb).trans_le (measure_mono Ioo_subset_Ioc_self)).ne'
    (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hl ↦ hl.1)
  have hlim : Tendsto (fun n : ℕ ↦ n * (ε / 2 * K)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [hlim.eventually_gt_atTop (π.real univ), eventually_ne_atTop 0]
    with n hn hn0 x hx t ht
  by_contra! hlt
  refine hn.not_ge ?_
  calc n * (ε / 2 * K)
    _ = ∫ l, (Ioc 0 b).indicator (fun l ↦ n * (ε / 2) * l) l ∂π := by
        rw [integral_indicator measurableSet_Ioc, integral_const_mul, mul_assoc]
    _ ≤ mixtureBetWealth π x n t := by
        rw [mixtureBetWealth_def]
        refine integral_mono_ae (((continuous_const_mul _).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)
          (integrable_constBetWealth hπ x n t) ?_
        filter_upwards [hπ] with l hl
        refine indicator_apply_le' (fun hlb ↦ ?_) fun _ ↦ constBetWealth_nonneg hx ht.mem_Icc hl
        have hl2 : |l| ≤ 1 / 2 := by
          rw [abs_of_pos hlb.1]
          exact hlb.2.trans (min_le_right _ _)
        refine le_trans ?_ (exp_le_constBetWealth hx ht.mem_Icc hl2)
        have h1 : ε / 2 * l ≤ l * (empiricalMean x n - t) - l ^ 2 := by
          nlinarith [mul_nonneg hlb.1.le (sub_nonneg.2 (hlb.2.trans (min_le_left (ε / 2) _))),
            mul_pos hlb.1 (sub_pos.2 hlt)]
        have h2 := mul_le_mul_of_nonneg_left h1 n.cast_nonneg
        linarith [Real.add_one_le_exp (n * (l * (empiricalMean x n - t) - l ^ 2))]
    _ ≤ mixtureBetWealth π x n (empiricalMean x n) :=
        ht.mixtureBetWealth_le (empiricalMean_mem_Icc hn0 hx)
    _ ≤ π.real univ := mixtureBetWealth_empiricalMean_le hπ hn0 hx

/-- **If the mixing measure charges both sides of `0`, the mixture estimates are close to the
empirical mean**, uniformly over the sequences in `[0, 1]`, for a finite mixing measure carried by
`[-1, 1]` [EVR26, Note 65, one direction of Theorem 3.1]: for every `ε > 0`, for all large `n`, from
any `n` observations in `[0, 1]`, all the mixture estimates are at distance at most `ε` of the
empirical mean. -/
theorem ChargesBothSidesOfZero.eventually_forall_abs_sub_empiricalMean_le [IsFiniteMeasure π]
    (hC : ChargesBothSidesOfZero π) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Icc 0 1) →
      ∀ t, IsMixtureEstimate π x n t → |t - empiricalMean x n| ≤ ε := by
  have hπ' : ∀ᵐ l ∂π.neg, l ∈ Icc (-1) 1 :=
    Measure.ae_neg_iff.2 (hπ.mono fun l hl ↦ ⟨neg_le_neg hl.2, by linarith [hl.1]⟩)
  have hC' := chargesBothSidesOfZero_iff.1 (chargesBothSidesOfZero_neg_iff.2 hC)
  rw [chargesBothSidesOfZero_iff] at hC
  filter_upwards [eventually_forall_empiricalMean_sub_le hπ (fun ε hε ↦ (hC ε hε).1) hε,
    eventually_forall_empiricalMean_sub_le hπ' (fun ε hε ↦ (hC' ε hε).1) hε,
    eventually_ne_atTop 0] with n h1 h2 hn x hx t ht
  have h3 := h2 (fun i ↦ 1 - x i) (fun i hi ↦ Icc.mem_iff_one_sub_mem.1 (hx i hi)) (1 - t)
    (isMixtureEstimate_neg_one_sub_iff.2 ht)
  have h4 : empiricalMean (fun i ↦ 1 - x i) n = 1 - empiricalMean x n := by
    simpa [sub_eq_add_neg] using empiricalMean_affine x 1 (-1) hn
  rw [h4] at h3
  exact abs_le.2 ⟨by linarith [h1 x hx t ht], by linarith⟩

/-- If the mixture estimates are uniformly close to the empirical mean, then they converge along
every sequence in `[0, 1]` whose empirical mean converges. -/
private lemma tendsto_of_eventually_forall_abs_sub_empiricalMean_le
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Icc 0 1) →
      ∀ t, IsMixtureEstimate π x n t → |t - empiricalMean x n| ≤ ε)
    (hx : ∀ i, x i ∈ Icc 0 1) {m : ℝ} (hm : Tendsto (empiricalMean x) atTop (𝓝 m)) {t : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate π x n (t n)) : Tendsto t atTop (𝓝 m) := by
  have h1 : Tendsto (fun n ↦ t n - empiricalMean x n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [ht, h (ε / 2) (half_pos hε)] with n hn hn'
    rw [Real.dist_0_eq_abs]
    linarith [hn' x (fun i _ ↦ hx i) _ hn]
  simpa using h1.add hm

/-- **Strong consistency of the mixture estimates** [EVR26, Note 65, one direction of Theorem 3.1].
Let `π` be a finite mixing measure carried by `[-1, 1]` that charges both sides of `0`. For pairwise
independent observations with the same law, carried by `[0, 1]`, under a finite measure, almost
surely, every sequence of mixture estimates converges to the mean of the observations. -/
theorem ChargesBothSidesOfZero.ae_tendsto_of_isMixtureEstimate [IsFiniteMeasure π]
    (hC : ChargesBothSidesOfZero π) (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, X 0 ω ∈ Icc 0 1) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ → ℝ, (∀ᶠ n in atTop, IsMixtureEstimate π (fun i ↦ X i ω) n (t n)) →
      Tendsto t atTop (𝓝 P[X 0]) := by
  have hX' : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc 0 1 := ae_all_iff.2 fun i ↦
    (hident i).symm.ae_snd (p := fun y ↦ y ∈ Icc 0 1) measurableSet_Icc hX
  filter_upwards [hX', ae_tendsto_empiricalMean
    (.of_mem_Icc 0 1 (hident 0).aemeasurable_fst hX) hindep hident] with ω h1 h2 t ht
  exact tendsto_of_eventually_forall_abs_sub_empiricalMean_le
    (fun _ hε ↦ hC.eventually_forall_abs_sub_empiricalMean_le hπ hε) h1 h2 ht

end ProbabilityTheory
