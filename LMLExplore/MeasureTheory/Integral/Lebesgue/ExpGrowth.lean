/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Order.Filter.CountableInter
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# The exponential growth of functions and of their integrals

Let `f n`, for `n : ℕ`, be almost everywhere measurable functions with values in `[0, ∞]` on a
measure space. Almost everywhere, the upper exponential growth `limsup (1/n) log (f n ω)` of the
values of the functions, Mathlib's `ExpGrowth.expGrowthSup`, is at most the upper exponential growth
`limsup (1/n) log (∫⁻ f n)` of their integrals. In particular, functions of bounded integrals almost
everywhere do not grow exponentially.

## Main statements

* `MeasureTheory.ae_expGrowthSup_le_iff`: almost everywhere `expGrowthSup (f n ω) ≤ a`, if and only
  if, for every real `r > a`, almost everywhere `f n ω ≤ exp (n r)` for all large `n`.
* `MeasureTheory.ae_expGrowthSup_le_expGrowthSup_lintegral`: almost everywhere,
  `limsup (1/n) log (f n ω) ≤ limsup (1/n) log (∫⁻ f n)`.
* `MeasureTheory.ae_expGrowthSup_nonpos_of_lintegral_le`: if `∫⁻ f n ≤ C < ∞` for all large `n`,
  then almost everywhere `limsup (1/n) log (f n ω) ≤ 0`.
* `MeasureTheory.ae_expGrowthSup_add_expGrowthInf_le`: for weights `r n`, almost everywhere
  `limsup (1/n) log (f n ω) + liminf (1/n) log (r n ω) ≤ limsup (1/n) log (∫⁻ f n * r n)`.
* `MeasureTheory.ae_expGrowthSup_le_neg_expGrowthInf`: if the integrals `∫⁻ f n * r n` do not grow
  exponentially, then almost everywhere `limsup (1/n) log (f n ω) ≤ -liminf (1/n) log (r n ω)`.

## Implementation notes

`MeasureTheory.ae_expGrowthSup_le_expGrowthSup_lintegral` generalizes
`MeasureTheory.ae_forall_eventually_le_exp`, the case of bounded integrals, of
`EValuesResearch/ForLMLExplore/MeasureTheory/Integral/Lebesgue/EventuallyLeExp.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. For a real `r` above the growth of the
integrals, the integrals of the functions `f n / exp (n r)` have a finite sum, up to finitely many
of them, so that these functions tend to `0` almost everywhere
(`TauCeti.ae_tendsto_zero_of_tsum_lintegral_ne_top`).

`MeasureTheory.ae_expGrowthSup_le_neg_expGrowthInf` is adapted from
`EValuesResearch.ae_limsup_log_div_le` of `EValuesResearch/Results/DependentNulls/Lemmas.lean` at
the same commit, which bounds the integrals `∫⁻ f n * r n` by a constant.
-/

public section

open ExpGrowth Filter
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : ℕ → Ω → ℝ≥0∞}

/-- **Almost everywhere bounds on an exponential growth.** The upper exponential growth of the
values `f n ω` is almost everywhere at most `a` if and only if, for every real `r > a`, almost
everywhere `f n ω ≤ exp (n r)` for all large `n`. The functions need not be measurable. -/
theorem ae_expGrowthSup_le_iff {a : EReal} :
    (∀ᵐ ω ∂μ, expGrowthSup (fun n ↦ f n ω) ≤ a) ↔ ∀ r : ℝ, a < r →
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, f n ω ≤ ENNReal.ofReal (Real.exp (n * r)) := by
  refine ⟨fun h r hr ↦ h.mono fun ω hω ↦ expGrowthSup_le_iff_forall_real.1 hω r hr,
    fun h ↦ EReal.eventually_le_of_forall_lt_coe fun r hr ↦ (h r hr).mono fun ω hω ↦ ?_⟩
  refine expGrowthSup_le_iff_forall_real.2 fun s hs ↦ hω.mono fun n hn ↦ hn.trans ?_
  gcongr
  exact_mod_cast hs.le

/-- **Functions grow at most as fast as their integrals.** For almost everywhere measurable
functions `f n`, almost everywhere the upper exponential growth `limsup (1/n) log (f n ω)` of the
values is at most that of the integrals `∫⁻ ω, f n ω ∂μ`. -/
theorem ae_expGrowthSup_le_expGrowthSup_lintegral (hf : ∀ n, AEMeasurable (f n) μ) :
    ∀ᵐ ω ∂μ, expGrowthSup (fun n ↦ f n ω) ≤ expGrowthSup fun n ↦ ∫⁻ ω, f n ω ∂μ := by
  refine ae_expGrowthSup_le_iff.2 fun a ha ↦ ?_
  obtain ⟨b, hb, hba⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  rw [EReal.coe_lt_coe_iff] at hba
  obtain ⟨N, hN⟩ := eventually_atTop.1 (expGrowthSup_le_iff_forall_real.1 le_rfl b hb)
  -- the integrals of the functions `f n / exp (n a)`, for `n ≥ N`, have a finite sum
  have hle (n : ℕ) : ∫⁻ ω, f (n + N) ω / ENNReal.ofReal (Real.exp ((n + N : ℕ) * a)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((n + N : ℕ) * (b - a))) := by
    rw [lintegral_div_const _ (by simp [Real.exp_pos]), mul_sub, Real.exp_sub,
      ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    gcongr
    exact hN _ (Nat.le_add_left N n)
  have hsum : Summable fun n : ℕ ↦ Real.exp ((n + N : ℕ) * (b - a)) :=
    (summable_nat_add_iff N).2 (Real.summable_exp_nat_mul_iff.2 (sub_neg.2 hba))
  have hne : ∑' n, ∫⁻ ω, f (n + N) ω / ENNReal.ofReal (Real.exp ((n + N : ℕ) * a)) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum]
    exact ENNReal.ofReal_ne_top
  -- hence these functions tend to `0` almost everywhere, and are eventually at most `1`
  filter_upwards [TauCeti.ae_tendsto_zero_of_tsum_lintegral_ne_top
    (fun n ↦ (hf (n + N)).div_const _) hne] with ω hω
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [hω.eventually_le_const zero_lt_one] with n hn
  simpa using (ENNReal.div_le_iff (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 hn

/-- **Functions of bounded integrals do not grow exponentially.** If the almost everywhere
measurable functions `f n` have `∫⁻ ω, f n ω ∂μ ≤ C` for all large `n`, for a constant `C < ∞`, then
almost everywhere `limsup (1/n) log (f n ω) ≤ 0`. -/
theorem ae_expGrowthSup_nonpos_of_lintegral_le (hf : ∀ n, AEMeasurable (f n) μ) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h : ∀ᶠ n in atTop, ∫⁻ ω, f n ω ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, expGrowthSup (fun n ↦ f n ω) ≤ 0 := by
  exact (ae_expGrowthSup_le_expGrowthSup_lintegral hf).mono fun ω hω ↦
    hω.trans (expGrowthSup_nonpos_of_eventually_le hC h)

/-- **Growth against weights.** For functions `f n` and weights `r n` with almost everywhere
measurable products, almost everywhere the upper exponential growth of the values `f n ω` plus the
lower exponential growth of the weights `r n ω` is at most the upper exponential growth of the
integrals `∫⁻ ω, f n ω * r n ω ∂μ`. -/
theorem ae_expGrowthSup_add_expGrowthInf_le {r : ℕ → Ω → ℝ≥0∞}
    (hfr : ∀ n, AEMeasurable (fun ω ↦ f n ω * r n ω) μ) :
    ∀ᵐ ω ∂μ, expGrowthSup (fun n ↦ f n ω) + expGrowthInf (fun n ↦ r n ω) ≤
      expGrowthSup fun n ↦ ∫⁻ ω, f n ω * r n ω ∂μ :=
  (ae_expGrowthSup_le_expGrowthSup_lintegral hfr).mono fun _ hω ↦ le_expGrowthSup_mul.trans hω

/-- **Weights that bound a growth.** Let the products `f n * r n` be almost everywhere measurable,
with integrals `∫⁻ ω, f n ω * r n ω ∂μ` of upper exponential growth at most `0`, for instance
bounded integrals (`ExpGrowth.expGrowthSup_nonpos_of_eventually_le`). Then almost everywhere the
functions grow at most as fast as the inverses of the weights: `limsup (1/n) log (f n ω)` is at most
`-liminf (1/n) log (r n ω)`. -/
theorem ae_expGrowthSup_le_neg_expGrowthInf {r : ℕ → Ω → ℝ≥0∞}
    (hfr : ∀ n, AEMeasurable (fun ω ↦ f n ω * r n ω) μ)
    (h : expGrowthSup (fun n ↦ ∫⁻ ω, f n ω * r n ω ∂μ) ≤ 0) :
    ∀ᵐ ω ∂μ, expGrowthSup (fun n ↦ f n ω) ≤ -expGrowthInf fun n ↦ r n ω := by
  filter_upwards [ae_expGrowthSup_add_expGrowthInf_le hfr] with ω hω
  exact EReal.sub_nonpos.1 (by simpa only [sub_eq_add_neg, neg_neg] using hω.trans h)

end MeasureTheory
