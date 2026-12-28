/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Numeraire.Duality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import LMLExplore.EValues.Numeraire.LogOptimal
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Function.LpSpace.Complete
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.Topology.Instances.EReal.Lemmas

/-!
# Entropy minimizing sequences and the reverse information projection

Let `S` be a convex null of measures of mass at most one, absolutely continuous with respect to a
σ-finite reference measure `μ`, and `Q` a probability measure; write `p` for the density of a
measure `P` with respect to `μ`. In this file the description gain of `P'` over `P` is
`∫ log (p' / p) dQ`. It is `ProbabilityTheory.descriptionGain μ Q P P'` when `P` and `P'` have
the same mass, for example for probability measures, and differs from it by `P' Ω - P Ω`
otherwise. Lardy, Grünwald and Harremoës [LGH24] define the reverse information projection of `Q`
on `S` as the limit of members `P n` of `S` whose description gains
`sup_{P' ∈ S} ∫ log (p' / p_n) dQ` tend to `0`, and Li [Li99] as the limit of members whose
relative entropies `klIntegral Q (P n)` tend to `klInf Q S`, the limits being those of the
log-densities in `L¹(Q)`. Larsson, Ramdas and Ruf show that both limits exist and are the
log-density of Statlib's `ProbabilityTheory.ripr Q S`, defined through the numeraire
[LRR25, Corollaries 4.10 and 4.11].
So the smallest relative entropy from `Q` to a convex dominated null, when it is finite, is the
relative entropy to the reverse information projection, which lies in the effective null but need
not lie in `S`.

## Main statements

* `ProbabilityTheory.tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr`: **sequences of vanishing
  description gain** converge to the reverse information projection: for `P n ∈ S` with
  `Q ≪ P n` and description gains tending to `0`, `log p_n → log p*` in `L¹(Q)`
  [LRR25, Corollary 4.10].
* `ProbabilityTheory.tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr_of_tendsto_klIntegral`:
  **entropy minimizing sequences** converge to the reverse information projection: when
  `klInf Q S < ∞`, `P n ∈ S` and `klIntegral Q (P n) → klInf Q S`, `log p_n → log p*` in `L¹(Q)`
  [LRR25, Corollary 4.11].
* `ProbabilityTheory.klIntegral_ripr_eq_klInf`: when `klInf Q S` is finite, it is the relative
  entropy from `Q` to its reverse information projection (part of [LRR25, Corollary 4.11]).
* `ProbabilityTheory.rnDeriv_ae_eq_rnDeriv_ripr_of_klIntegral_eq_klInf`: a member of `S` at which
  the relative entropy from `Q` attains `klInf Q S < ∞` has, `Q`-almost surely, the density of the
  reverse information projection (part of [LRR25, Corollary 4.11]).

## Implementation notes

The proof of Corollary 4.10 follows [LRR25]. With `u = log p_m - log p_n`, the inequality (4.5)
of [LRR25] (`MeasureTheory.lintegral_min_abs_log_sub_sq_div_nine_le`) and the convexity of `S`
bound `∫ min (|u|, u²) / 9 dQ` by the sum of the description gains of `P m` and `P n`, through the
midpoint `(P m + P n) / 2`, so that the log-densities are Cauchy in `L¹(Q)`
(`MeasureTheory.tendsto_eLpNorm_one_of_tendsto_lintegral_min_abs_sq`) and converge to some `g`
(`MeasureTheory.exists_stronglyMeasurable_tendsto_eLpNorm_sub_of_cauchy`), almost surely along a
subsequence. The measure `P* = Q.withDensity (exp g / q)` is in the effective null by Fatou's lemma
(`ProbabilityTheory.withDensity_mem_effectiveSet_of_le_liminf`) and is equivalent to `Q`. Fatou's
lemma for the extended integral (`MeasureTheory.eintegral_liminf_le`) passes the description gains
of the mixtures `(1 - t) P n + t P'` to the limit: `∫ log (1 - t + t p' / exp g) dQ ≤ 0` for
`t ∈ (0, 1)` and `P' ∈ S`, so that `∫⁻ p' / exp g dQ ≤ 1`, and `P*` is the reverse information
projection by [LRR25, Theorem 4.7] (`ProbabilityTheory.tfae_eq_ripr_of_dominated`).

The description gains need only be bounded on the members `P'` with `Q ≪ P'`, and `Q ≪ S` is not
assumed: it follows from `Q ≪ P n`. For those `P'`, `∫ log (p' / p_n) dQ` is
`klIntegral Q (P n) - klIntegral Q P'` when `klIntegral Q (P n)` is finite
(`ProbabilityTheory.eintegral_log_rnDeriv_div_eq_klIntegral_sub`), at most
`klIntegral Q (P n) - klInf Q S`: this gives Corollary 4.11 from Corollary 4.10. The paper states
both corollaries for nulls of probability measures and Mathlib's `klDiv`, which agrees with
Statlib's `klIntegral` there.

By `ProbabilityTheory.klIntegral_ripr_eq_klInf` and Statlib's `maxUtility_eq_klIntegral_ripr`, a
finite `klInf Q S` is the largest e-power of `S`. A member of `S` at which it is attained is then
a minimizer of `klIntegral Q ·` over the effective null, whose part absolutely continuous with
respect to `Q` is the reverse information projection
(`ProbabilityTheory.ripr_eq_withDensity_rnDeriv_of_klIntegral_le_maxEPower`).

The file is adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` in the paper project
`RemyDegenne/Larsson2025Numeraire` (commit `d4a60a9b6c32`). There the limit is the measure with
density `exp g` on `{q ≠ 0}`, placed in the effective null through the bipolar description of the
effective null of a dominated null [LRR25, Lemma 4.5]; Fatou's lemma suffices.

## References

* [LGH24] T. Lardy, P. Grünwald, P. Harremoës, *Reverse information projections and optimal
  e-statistics*, IEEE Trans. Inform. Theory 70 (2024), arXiv:2306.16646.
* [Li99] J. Q. Li, *Estimation of mixture models*, PhD thesis, Yale University, 1999.
* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q μ : Measure Ω}
  {P : ℕ → Measure Ω} {H : ℕ → EReal}

/-- The log-densities `log p_n` of members `P n` of a convex null whose description gains tend to
`0` are Cauchy in `L¹(Q)` [LRR25, proof of Corollary 4.10]. -/
private lemma tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    (hP : ∀ n, P n ∈ S) (hQP : ∀ n, Q ≪ P n)
    (hH : ∀ n, ∀ P' ∈ S, Q ≪ P' →
      ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / (P n).rnDeriv μ ω) ∂Q ≤ H n)
    (hH0 : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ ↦ eLpNorm (fun ω ↦ Real.log ((P n.1).rnDeriv μ ω).toReal -
      Real.log ((P n.2).rnDeriv μ ω).toReal) 1 Q) atTop (𝓝 0) := by
  have := fun n ↦ isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet (hP n))
  have hQμ : Q ≪ μ := (hQP 0).trans (hSμ _ (hP 0))
  set p : ℕ → Ω → ℝ≥0∞ := fun n ↦ (P n).rnDeriv μ
  set L : ℕ → Ω → ℝ := fun n ω ↦ Real.log (p n ω).toReal
  have hp_pos (n : ℕ) : ∀ᵐ ω ∂Q, p n ω ≠ 0 := by
    filter_upwards [(hQP n).ae_le (Measure.rnDeriv_pos (hSμ _ (hP n)))] with ω hω using hω.ne'
  have hp_top (n : ℕ) : ∀ᵐ ω ∂Q, p n ω ≠ ∞ := hQμ.ae_le (Measure.rnDeriv_ne_top _ _)
  -- Step 1: `∫ min (|u|, u²) / 9 dQ ≤ H m + H n` for `u = log p m - log p n`.
  have h_mid (m n : ℕ) : (∫⁻ ω, ENNReal.ofReal (min |L m ω - L n ω| ((L m ω - L n ω) ^ 2) / 9)
      ∂Q : EReal) ≤ H m + H n := by
    have hM : (2⁻¹ : ℝ≥0∞) • P m + (2⁻¹ : ℝ≥0∞) • P n ∈ S :=
      hconv (hP m) (hP n) zero_le zero_le ENNReal.inv_two_add_inv_two
    have hQM : Q ≪ (2⁻¹ : ℝ≥0∞) • P m + (2⁻¹ : ℝ≥0∞) • P n :=
      ((hQP m).trans (Measure.absolutelyContinuous_smul (by simp))).add_right _
    -- the density of the midpoint is `(p m + p n) / 2`
    have h_dens : ((2⁻¹ : ℝ≥0∞) • P m + (2⁻¹ : ℝ≥0∞) • P n).rnDeriv μ =ᵐ[Q]
        fun ω ↦ (p m ω + p n ω) / 2 := by
      filter_upwards [hQμ.ae_le (Measure.rnDeriv_smul_add_smul (μ := P m) (ν := P n) (ξ := μ)
        (ENNReal.inv_ne_top.2 two_ne_zero) (ENNReal.inv_ne_top.2 two_ne_zero))] with ω hω
      rw [hω, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add,
        ENNReal.div_eq_inv_mul]
    have h1 := hH m _ hM hQM
    have h2 := hH n _ hM hQM
    rw [eintegral_congr_ae (h_dens.mono fun ω hω ↦ by rw [hω])] at h1 h2
    exact (lintegral_min_abs_log_sub_sq_div_nine_le (by fun_prop) (by fun_prop) (hp_pos m)
      (hp_top m) (hp_pos n) (hp_top n)).trans (add_le_add h1 h2)
  -- Step 2: so `∫ min (|u|, u²) dQ → 0`, and `u → 0` in `L¹(Q)`.
  refine tendsto_eLpNorm_one_of_tendsto_lintegral_min_abs_sq (fun _ ↦ by fun_prop) ?_
  have hH2 : Tendsto (fun n : ℕ × ℕ ↦ H n.1 + H n.2) atTop (𝓝 0) := by
    have h := EReal.Tendsto.add (hH0.comp tendsto_fst) (hH0.comp tendsto_snd) (.inr (by simp))
      (.inr (by simp))
    simpa [Function.comp_def, ← prod_atTop_atTop_eq] using h
  have h9 : Tendsto (fun n : ℕ × ℕ ↦ ∫⁻ ω, ENNReal.ofReal
      (min |L n.1 ω - L n.2 ω| ((L n.1 ω - L n.2 ω) ^ 2) / 9) ∂Q) atTop (𝓝 0) := by
    rw [← EReal.tendsto_coe_ennreal, EReal.coe_ennreal_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH2
      (fun _ ↦ EReal.coe_ennreal_nonneg _) fun n ↦ h_mid n.1 n.2
  have h_eq (n : ℕ × ℕ) : ∫⁻ ω, ENNReal.ofReal (min |L n.1 ω - L n.2 ω| ((L n.1 ω - L n.2 ω) ^ 2))
      ∂Q = 9 * ∫⁻ ω, ENNReal.ofReal (min |L n.1 ω - L n.2 ω| ((L n.1 ω - L n.2 ω) ^ 2) / 9) ∂Q := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num),
      mul_div_cancel₀ _ (by norm_num)]
  have h := ENNReal.Tendsto.const_mul h9 (.inr (ENNReal.ofNat_ne_top (n := 9)))
  rw [mul_zero] at h
  exact h.congr fun n ↦ (h_eq n).symm

/-- **Passing the description gains to the limit.** If the densities of members `P n` of a convex
null with vanishing description gains converge `Q`-almost surely to `r`, positive `Q`-almost surely,
then `∫⁻ p' / r dQ ≤ 1` for every `P' ∈ S` [LRR25, proof of Corollary 4.10]. -/
private lemma lintegral_rnDeriv_div_le_one_of_tendsto [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    (hP : ∀ n, P n ∈ S) (hQP : ∀ n, Q ≪ P n)
    (hH : ∀ n, ∀ P' ∈ S, Q ≪ P' →
      ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / (P n).rnDeriv μ ω) ∂Q ≤ H n)
    (hH0 : Tendsto H atTop (𝓝 0)) {r : Ω → ℝ≥0∞} (hr : AEMeasurable r Q)
    (hr0 : ∀ᵐ ω ∂Q, r ω ≠ 0)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ (P n).rnDeriv μ ω) atTop (𝓝 (r ω)))
    {P' : Measure Ω} (hP' : P' ∈ S) :
    ∫⁻ ω, P'.rnDeriv μ ω / r ω ∂Q ≤ 1 := by
  have := fun n ↦ isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet (hP n))
  have := isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet hP')
  have hQμ : Q ≪ μ := (hQP 0).trans (hSμ _ (hP 0))
  refine lintegral_le_one_of_forall_eintegral_log_one_sub_add_mul_nonpos (by fun_prop)
    fun t ht ↦ ?_
  have ht_top : t ≠ ∞ := ht.2.ne_top
  have h1t : 1 - t ≠ 0 := (tsub_pos_of_lt ht.2).ne'
  have h1t_top : 1 - t ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  set F : ℕ → Ω → EReal :=
    fun n ω ↦ ENNReal.log (1 - t + t * (P'.rnDeriv μ ω / (P n).rnDeriv μ ω)) with hF_def
  -- `∫ F n dQ` is the description gain of the mixture `(1 - t) P n + t P'` over `P n`
  have hF_le (n : ℕ) : ∫ᵉ ω, F n ω ∂Q ≤ H n := by
    have hM : (1 - t) • P n + t • P' ∈ S :=
      hconv (hP n) hP' zero_le zero_le (tsub_add_cancel_of_le ht.2.le)
    have hQM : Q ≪ (1 - t) • P n + t • P' :=
      ((hQP n).trans (Measure.absolutelyContinuous_smul h1t)).add_right _
    refine (eintegral_congr_ae ?_).trans_le (hH n _ hM hQM)
    filter_upwards [hQμ.ae_le (Measure.rnDeriv_smul_add_smul (μ := P n) (ν := P') (ξ := μ)
      h1t_top ht_top), (hQP n).ae_le (Measure.rnDeriv_pos (hSμ _ (hP n))),
      hQμ.ae_le (Measure.rnDeriv_ne_top (P n) μ)] with ω hω h0 htop
    rw [hF_def, hω, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.add_div, mul_div_assoc, ENNReal.div_self h0.ne' htop, mul_one, mul_div_assoc]
  -- `F n ≥ log (1 - t)`, so that the negative part of `F n` is at most `-log (1 - t)`, and `F n`
  -- converges `Q`-almost surely
  have hc (n : ℕ) : EReal.toENNReal ∘ (fun ω ↦ -F n ω) ≤ᵐ[Q]
      fun _ ↦ ENNReal.ofReal (-Real.log (1 - t).toReal) := by
    refine ae_of_all _ fun ω ↦ ?_
    have h : ((Real.log (1 - t).toReal : ℝ) : EReal) ≤ F n ω := by
      rw [← ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h1t h1t_top),
        ENNReal.ofReal_toReal h1t_top]
      exact ENNReal.log_monotone le_self_add
    rw [Function.comp_apply, ← EReal.real_coe_toENNReal, EReal.coe_neg]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h)
  have h_tendsto : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ F n ω) atTop
      (𝓝 (ENNReal.log (1 - t + t * (P'.rnDeriv μ ω / r ω)))) := by
    filter_upwards [hlim, hr0, hQμ.ae_le (Measure.rnDeriv_ne_top P' μ)] with ω hω hr0 hp'
    exact (ENNReal.continuous_log.tendsto _).comp (tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.div tendsto_const_nhds (.inr hr0) hω (.inr hp'))
        (.inr ht_top)))
  -- Fatou's lemma
  calc ∫ᵉ ω, ENNReal.log (1 - t + t * (P'.rnDeriv μ ω / r ω)) ∂Q
  _ = ∫ᵉ ω, liminf (fun n ↦ F n ω) atTop ∂Q :=
    eintegral_congr_ae (h_tendsto.mono fun ω hω ↦ hω.liminf_eq.symm)
  _ ≤ liminf (fun n ↦ ∫ᵉ ω, F n ω ∂Q) atTop :=
    eintegral_liminf_le (fun n ↦ by fun_prop) hc (by simp [lintegral_const])
  _ ≤ liminf H atTop := liminf_le_liminf (Eventually.of_forall hF_le)
  _ = 0 := hH0.liminf_eq

/-- **The limit is the reverse information projection.** If the densities of members `P n` of a
convex null with vanishing description gains converge `Q`-almost surely to a measurable `r`,
positive `Q`-almost surely, then `r` is `Q`-almost surely the density of the reverse
information projection [LRR25, proof of Corollary 4.10]. -/
private lemma rnDeriv_ripr_ae_eq_of_tendsto [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    (hP : ∀ n, P n ∈ S) (hQP : ∀ n, Q ≪ P n)
    (hH : ∀ n, ∀ P' ∈ S, Q ≪ P' →
      ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / (P n).rnDeriv μ ω) ∂Q ≤ H n)
    (hH0 : Tendsto H atTop (𝓝 0)) {r : Ω → ℝ≥0∞} (hr : Measurable r)
    (hr0 : ∀ᵐ ω ∂Q, r ω ≠ 0)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ (P n).rnDeriv μ ω) atTop (𝓝 (r ω))) :
    (ripr Q S).rnDeriv μ =ᵐ[Q] r := by
  have hQμ : Q ≪ μ := (hQP 0).trans (hSμ _ (hP 0))
  set q : Ω → ℝ≥0∞ := Q.rnDeriv μ
  have hq : Measurable q := Measure.measurable_rnDeriv _ _
  have hQ_eq : μ.withDensity q = Q := Measure.withDensity_rnDeriv_eq Q μ hQμ
  have hq_top : ∀ᵐ ω ∂Q, q ω ≠ ∞ := hQμ.ae_le (Measure.rnDeriv_ne_top Q μ)
  -- the candidate `R = Q.withDensity (r / q)`, with density `q * (r / q)`, that is `r`, `Q`-a.s.
  set R : Measure Ω := Q.withDensity (r / q)
  have hR_eq : R = μ.withDensity (q * (r / q)) := by
    rw [withDensity_mul μ hq (hr.div hq), hQ_eq]
  have hR_dens : R.rnDeriv μ =ᵐ[Q] r := by
    have h := Measure.rnDeriv_withDensity μ (hq.mul (hr.div hq))
    rw [← hR_eq] at h
    filter_upwards [hQμ.ae_le h, Measure.rnDeriv_pos hQμ, hq_top] with ω hω h0 htop
    rw [hω, Pi.mul_apply, Pi.div_apply, ENNReal.mul_div_cancel h0.ne' htop]
  -- `R` is in the effective null by Fatou's lemma: `q * (r / q)` is at most `r` where `q ≠ 0`, and
  -- `0` elsewhere
  have hR_mem : R ∈ effectiveSet S := by
    rw [hR_eq]
    refine withDensity_mem_effectiveSet_of_le_liminf (l := atTop)
      (Eventually.of_forall fun n ↦ subset_effectiveSet (hP n)) ?_
    have h := hlim
    rw [← hQ_eq, ae_withDensity_iff hq] at h
    filter_upwards [h] with ω hω
    by_cases hq0 : q ω = 0
    · simp [hq0]
    · rw [Pi.mul_apply, Pi.div_apply, (hω hq0).liminf_eq]
      exact ENNReal.mul_div_le
  -- `R` is equivalent to `Q` and satisfies the dual condition, so it is `ripr Q S`
  have hQR : Q ≪ R := by
    refine withDensity_absolutelyContinuous' (hr.div hq).aemeasurable ?_
    filter_upwards [hr0, hq_top] with ω h0 htop
    exact (ENNReal.div_pos_iff.2 ⟨h0, htop⟩).ne'
  have h_cond (P' : Measure Ω) (hP' : P' ∈ S) :
      ∫⁻ ω, P'.rnDeriv μ ω / R.rnDeriv μ ω ∂Q ≤ 1 := by
    rw [lintegral_congr_ae (hR_dens.mono fun ω hω ↦ by rw [hω])]
    exact lintegral_rnDeriv_div_le_one_of_tendsto hS hSμ hconv hP hQP hH hH0 hr.aemeasurable hr0
      hlim hP'
  have h_eq : R = ripr Q S := ((tfae_eq_ripr_of_dominated hS hSμ hR_mem
    (withDensity_absolutelyContinuous _ _) hQR).out 1 2).2 h_cond
  rw [← h_eq]
  exact hR_dens

/-- **Sequences of vanishing description gain converge to the reverse information projection**
[LRR25, Corollary 4.10]. Let `S` be a convex null of measures of mass at most one, absolutely
continuous with respect to a σ-finite measure `μ`, and `Q` a probability measure. Let `P n ∈ S`
with `Q ≪ P n`, and let `H n → 0` bound their description gains, without the mass term of
`ProbabilityTheory.descriptionGain`: `∫ log (p' / p_n) dQ ≤ H n` for every `P' ∈ S` with
`Q ≪ P'`, with `p'` and `p_n` the densities with respect to `μ`. Then
`log p_n → log p*` in `L¹(Q)`, with `p*` the density of the reverse information projection
`ripr Q S`. -/
theorem tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    (hP : ∀ n, P n ∈ S) (hQP : ∀ n, Q ≪ P n)
    (hH : ∀ n, ∀ P' ∈ S, Q ≪ P' →
      ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / (P n).rnDeriv μ ω) ∂Q ≤ H n)
    (hH0 : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ Real.log ((P n).rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal) 1 Q) atTop (𝓝 0) := by
  have := fun n ↦ isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet (hP n))
  have hQμ : Q ≪ μ := (hQP 0).trans (hSμ _ (hP 0))
  set L : ℕ → Ω → ℝ := fun n ω ↦ Real.log ((P n).rnDeriv μ ω).toReal with hL_def
  have hL (n : ℕ) : AEStronglyMeasurable (L n) Q := by fun_prop
  -- Step 1: the log-densities converge in `L¹(Q)` to some `g`, almost surely along a subsequence.
  obtain ⟨g, hg_meas, hg⟩ := exists_stronglyMeasurable_tendsto_eLpNorm_sub_of_cauchy hL
    (tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv hS hSμ hconv hP hQP hH hH0)
  obtain ⟨ns, hns, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg).exists_seq_tendsto_ae
  -- Step 2: along it, the densities converge to `exp g`, the density of `ripr Q S`.
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ (P (ns k)).rnDeriv μ ω) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (g ω)))) := by
    filter_upwards [hns_ae, ae_all_iff.2 fun n ↦ (hQP n).ae_le (Measure.rnDeriv_pos (hSμ _ (hP n))),
      ae_all_iff.2 fun n ↦ hQμ.ae_le (Measure.rnDeriv_ne_top (P n) μ)] with ω hω h0 htop
    refine (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp hω)).congr fun k ↦ ?_
    rw [Function.comp_apply, hL_def, Real.exp_log (ENNReal.toReal_pos (h0 _).ne' (htop _)),
      ENNReal.ofReal_toReal (htop _)]
  have hR := rnDeriv_ripr_ae_eq_of_tendsto hS hSμ hconv (fun k ↦ hP (ns k)) (fun k ↦ hQP (ns k))
    (fun k ↦ hH (ns k)) (hH0.comp hns.tendsto_atTop)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg_meas.measurable))
    (ae_of_all _ fun ω ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') hlim
  -- Step 3: so `log p* = g`, `Q`-almost surely.
  refine hg.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hR] with ω hω
  rw [Pi.sub_apply, hω, Function.comp_apply, Function.comp_apply,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-! ### Entropy minimizing sequences -/

/-- For a member `P'` of `S` with `klIntegral Q P' < ∞`, `klIntegral Q P'` exceeds the relative
entropy to the reverse information projection by at most the `L¹(Q)` distance between the
log-densities. -/
private lemma klIntegral_le_klIntegral_ripr_add_eLpNorm [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) {P' : Measure Ω} (hP' : P' ∈ S)
    (hKL : klIntegral Q P' ≠ ⊤) :
    klIntegral Q P' ≤ klIntegral Q (ripr Q S) + (eLpNorm (fun ω ↦ Real.log (P'.rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal) 1 Q : EReal) := by
  have := isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet hP')
  have := isFiniteMeasure_of_mem_effectiveSet hS (ripr_mem_effectiveSet Q hS)
  have hR : ripr Q S ≪ μ :=
    absolutelyContinuous_of_mem_effectiveSet (ripr_mem_effectiveSet Q hS) hSμ
  have hQP : Q ≪ P' := absolutelyContinuous_of_klIntegral_ne_top hKL
  have hQμ : Q ≪ μ := hQP.trans (hSμ P' hP')
  have hQR : Q ≪ ripr Q S := absolutelyContinuous_ripr hS (hQP.absolutelyContinuousSet hP')
  -- `∫ log (p* / p) dQ = klIntegral Q P - klIntegral Q P*` is at most `∫ |log p - log p*| dQ`
  have h_bd : ∫ᵉ ω, ENNReal.log ((ripr Q S).rnDeriv μ ω / P'.rnDeriv μ ω) ∂Q ≤
      (eLpNorm (fun ω ↦ Real.log (P'.rnDeriv μ ω).toReal -
        Real.log ((ripr Q S).rnDeriv μ ω).toReal) 1 Q : EReal) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop), ← eintegral_coe_ennreal]
    refine eintegral_mono_ae ?_
    filter_upwards [hQP.ae_le (Measure.rnDeriv_pos (hSμ P' hP')),
      hQμ.ae_le (Measure.rnDeriv_ne_top P' μ), hQR.ae_le (Measure.rnDeriv_pos hR),
      hQμ.ae_le (Measure.rnDeriv_ne_top (ripr Q S) μ)] with ω h0 htop h0' htop'
    rw [ENNReal.log_div, ENNReal.log_pos_real h0'.ne' htop', ENNReal.log_pos_real h0.ne' htop,
      Real.eNorm_eq_ofReal_abs, EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg _),
      abs_sub_comm]
    exact_mod_cast le_abs_self _
  rw [eintegral_log_rnDeriv_div_eq_klIntegral_sub (hSμ P' hP') hR hQR hKL,
    EReal.sub_le_iff_le_add (.inl (klIntegral_ne_bot _ _)) (.inr (by simp)), add_comm] at h_bd
  exact h_bd

/-- **Entropy minimizing sequences converge to the reverse information projection**
[LRR25, Corollary 4.11]. Let `S` be a convex null of measures of mass at most one, absolutely
continuous with respect to a σ-finite measure `μ`, and `Q` a probability measure with
`klInf Q S < ∞`. If `P n ∈ S` and `klIntegral Q (P n) → klInf Q S`, then `log p_n → log p*` in
`L¹(Q)`, with `p_n` and `p*` the densities of `P n` and of the reverse information projection with
respect to `μ`. -/
theorem tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr_of_tendsto_klIntegral
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ)
    (hconv : Convex ℝ≥0∞ S) (hfin : klInf Q S ≠ ⊤) (hP : ∀ n, P n ∈ S)
    (hmin : Tendsto (fun n ↦ klIntegral Q (P n)) atTop (𝓝 (klInf Q S))) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ Real.log ((P n).rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal) 1 Q) atTop (𝓝 0) := by
  have hI_bot : klInf Q S ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (klInf_nonneg fun P hP ↦ (hS P hP).trans_eq measure_univ.symm)
  -- the relative entropies are finite from some `N` on, and bound the description gains
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hmin.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hfin)))
  have hKL (n : ℕ) : klIntegral Q (P (n + N)) ≠ ⊤ := (hN (n + N) (by omega)).ne
  rw [← tendsto_add_atTop_iff_nat N]
  refine tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr hS hSμ hconv (fun n ↦ hP (n + N))
    (fun n ↦ absolutelyContinuous_of_klIntegral_ne_top (hKL n))
    (H := fun n ↦ klIntegral Q (P (n + N)) - klInf Q S) (fun n P' hP' hQP' ↦ ?_) ?_
  · have := isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet (hP (n + N)))
    have := isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet hP')
    rw [eintegral_log_rnDeriv_div_eq_klIntegral_sub (hSμ _ (hP _)) (hSμ P' hP') hQP' (hKL n)]
    exact EReal.sub_le_sub le_rfl (klInf_le_klIntegral hP')
  · have h := EReal.Tendsto.add ((tendsto_add_atTop_iff_nat N).mpr hmin)
      (tendsto_const_nhds (x := -klInf Q S)) (.inl hfin) (.inl hI_bot)
    simpa only [← sub_eq_add_neg, EReal.sub_self hfin hI_bot] using h

/-- **The smallest relative entropy is attained at the reverse information projection** (part of
[LRR25, Corollary 4.11]). For `S`, `μ` and `Q` as in
`ProbabilityTheory.tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr_of_tendsto_klIntegral`, with
`klInf Q S < ∞`, the relative entropy from `Q` to its reverse information projection is
`klInf Q S`, the infimum over the null and not only over the effective null. -/
theorem klIntegral_ripr_eq_klInf [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    (hfin : klInf Q S ≠ ⊤) :
    klIntegral Q (ripr Q S) = klInf Q S := by
  refine le_antisymm ?_ ?_
  · -- the reverse information projection minimizes over the larger effective null
    rw [← maxUtility_eq_klIntegral_ripr hS, ← maxEPower_def]
    exact maxEPower_le_klInf fun P hP ↦ ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
  -- Step 1: a minimizing sequence `P n`.
  obtain ⟨P₀, hP₀, -⟩ := klInf_lt_top_iff.1 (lt_top_iff_ne_top.2 hfin)
  obtain ⟨K, -, hK, hK_mem⟩ := exists_seq_tendsto_sInf (⟨_, mem_image_of_mem _ hP₀⟩ :
    ((fun P ↦ klIntegral Q P) '' S).Nonempty) (OrderBot.bddBelow _)
  rw [sInf_image, ← klInf_def] at hK
  choose P hP hPK using hK_mem
  have hmin : Tendsto (fun n ↦ klIntegral Q (P n)) atTop (𝓝 (klInf Q S)) := by
    simpa only [hPK] using hK
  -- Step 2: `klIntegral Q (P n) ≤ klIntegral Q P* + ‖log p_n - log p*‖₁`, and the last term
  -- tends to `0`.
  have hL := tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr_of_tendsto_klIntegral (μ := μ) hS hSμ
    hconv hfin hP hmin
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hmin.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hfin)))
  refine le_of_tendsto_of_tendsto (g := fun n ↦ klIntegral Q (ripr Q S) +
      (eLpNorm (fun ω ↦ Real.log ((P n).rnDeriv μ ω).toReal -
        Real.log ((ripr Q S).rnDeriv μ ω).toReal) 1 Q : EReal)) hmin ?_
    (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  · simpa using EReal.Tendsto.add tendsto_const_nhds (EReal.tendsto_coe_ennreal.2 hL)
      (.inr (by simp)) (.inr (by simp))
  exact klIntegral_le_klIntegral_ripr_add_eLpNorm hS hSμ (hP n) (hN n hn).ne

/-- **A minimizer of the relative entropy has the density of the reverse information projection**
(part of [LRR25, Corollary 4.11]). For `S`, `μ` and `Q` as in
`ProbabilityTheory.tendsto_eLpNorm_log_rnDeriv_sub_log_rnDeriv_ripr_of_tendsto_klIntegral`, a
member `P'` of `S` with `klIntegral Q P' = klInf Q S < ∞` has, `Q`-almost surely, the density
with respect to `μ` of the reverse information projection. -/
theorem rnDeriv_ae_eq_rnDeriv_ripr_of_klIntegral_eq_klInf [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    (hfin : klInf Q S ≠ ⊤) {P' : Measure Ω} (hP' : P' ∈ S) (hmin : klIntegral Q P' = klInf Q S) :
    P'.rnDeriv μ =ᵐ[Q] (ripr Q S).rnDeriv μ := by
  have := isFiniteMeasure_of_mem_effectiveSet hS (subset_effectiveSet hP')
  have hQμ : Q ≪ μ :=
    (absolutelyContinuous_of_klIntegral_ne_top (by rwa [hmin])).trans (hSμ P' hP')
  -- the largest e-power is `klInf Q S`, so that `P'` attains it and the reverse information
  -- projection is the part of `P'` absolutely continuous with respect to `Q`
  have h_eq : maxEPower Q S = klInf Q S := by
    rw [maxEPower_def, maxUtility_eq_klIntegral_ripr hS, klIntegral_ripr_eq_klInf hS hSμ hconv hfin]
  rw [ripr_eq_withDensity_rnDeriv_of_klIntegral_le_maxEPower hS (subset_effectiveSet hP')
    (hmin.trans h_eq.symm).le (by rwa [h_eq])]
  -- the density of `Q.withDensity (dP'/dQ)` with respect to `μ` is `dP'/dQ * dQ/dμ = dP'/dμ`
  filter_upwards [hQμ.ae_le (Measure.rnDeriv_withDensity_left
    (Measure.measurable_rnDeriv P' Q).aemeasurable (Measure.rnDeriv_ne_top P' Q)),
    Measure.rnDeriv_mul_rnDeriv' (μ := P') hQμ] with ω h_dens h_chain
  rw [h_dens, ← h_chain, Pi.mul_apply]

end ProbabilityTheory
