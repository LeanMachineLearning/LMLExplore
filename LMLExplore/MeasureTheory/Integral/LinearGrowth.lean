/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.LinearGrowth
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Data.EReal.Inv
import LMLExplore.MeasureTheory.Integral.EReal

/-!
# The linear growth of functions and of their integrals

Let `f n`, for `n : ℕ`, be almost everywhere measurable functions with values in the extended reals
on a measure space. Mathlib's `LinearGrowth.linearGrowthInf` and `LinearGrowth.linearGrowthSup` are
the lower and the upper limits of `u n / n`, for a sequence `u` of extended reals. If the functions
`f n` are eventually at least `-n * g`, for a function `g` with a finite integral, then the integral
of the lower linear growth `liminf (1/n) f n ω` is at most the lower linear growth of the integrals
`∫ f n`. If they are eventually at most `n * g`, the upper linear growth of the integrals is at most
the integral of the upper linear growth.

For `f n ω = log (M n ω)`, the linear growths of `f` are the exponential growths of `M`, Mathlib's
`ExpGrowth.expGrowthInf` and `ExpGrowth.expGrowthSup`: these statements compare the rate of growth
of an expected logarithm with the expected value of a random rate.

## Main statements

* `MeasureTheory.eintegral_linearGrowthInf_le`: if eventually `f n ≥ -n * g` almost everywhere,
  with `∫⁻ g < ∞`, then `∫ liminf (1/n) f n ≤ liminf (1/n) ∫ f n`.
* `MeasureTheory.linearGrowthSup_eintegral_le`: if eventually `f n ≤ n * g` almost everywhere,
  with `∫⁻ g < ∞`, then `limsup (1/n) ∫ f n ≤ ∫ limsup (1/n) f n`.

## Implementation notes

`MeasureTheory.eintegral_linearGrowthInf_le` generalizes
`EValuesResearch.lintegral_le_liminf_eintegral_div` of
`EValuesResearch/Results/DependentNulls/Lemmas.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, which is the case of the logarithms of functions at least `exp (-K (n + 1))`, for a
constant `K`, under a probability measure.
-/

public section

open Filter LinearGrowth
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : ℕ → Ω → EReal} {g : Ω → ℝ≥0∞}

/-- **Fatou's lemma for a lower linear growth.** Let the functions `f n` be almost everywhere
measurable, and eventually at least `-n * g` almost everywhere, for a function `g` with
`∫⁻ g < ∞`. Then the integral of `liminf (1/n) f n ω` is at most the `liminf` of the integrals of
the functions `f n`, divided by `n`. -/
theorem eintegral_linearGrowthInf_le (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∫⁻ ω, g ω ∂μ ≠ ∞)
    (hfg : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂μ, -f n ω ≤ n * g ω) :
    ∫ᵉ ω, linearGrowthInf (fun n ↦ f n ω) ∂μ ≤ linearGrowthInf fun n ↦ ∫ᵉ ω, f n ω ∂μ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfg.and (eventually_gt_atTop 0))
  -- the rates from time `N` on, for measurable versions of the functions
  set F : ℕ → Ω → EReal := fun n ω ↦ ((((n + N : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * (hf (n + N)).mk _ ω
  have hF (n : ℕ) : F n =ᵐ[μ] fun ω ↦ f (n + N) ω / (n + N : ℕ) := by
    filter_upwards [(hf (n + N)).ae_eq_mk] with ω hω
    simp only [F]
    rw [← hω, EReal.coe_inv_mul, EReal.coe_natCast]
  have hFg (n : ℕ) : EReal.toENNReal ∘ (fun ω ↦ -F n ω) ≤ᵐ[μ] g := by
    obtain ⟨hn, hn0⟩ := hN (n + N) (Nat.le_add_left N n)
    filter_upwards [hF n, hn] with ω hω hω'
    rw [Function.comp_apply, hω, ← EReal.neg_div]
    exact (EReal.toENNReal_le_toENNReal ((EReal.div_natCast_le_iff hn0).2 hω')).trans_eq
      EReal.toENNReal_coe
  calc ∫ᵉ ω, linearGrowthInf (fun n ↦ f n ω) ∂μ
      = ∫ᵉ ω, liminf (fun n ↦ F n ω) atTop ∂μ := by
        refine eintegral_congr_ae ?_
        filter_upwards [ae_all_iff.2 hF] with ω hω
        simp_rw [hω]
        exact (liminf_nat_add (fun n : ℕ ↦ f n ω / n) N).symm
    _ ≤ liminf (fun n ↦ ∫ᵉ ω, F n ω ∂μ) atTop :=
        eintegral_liminf_le (fun n ↦ (hf (n + N)).measurable_mk.const_mul _) hFg hg
    _ = liminf (fun n ↦ (∫ᵉ ω, f (n + N) ω ∂μ) / (n + N : ℕ)) atTop := by
        refine liminf_congr (.of_forall fun n ↦ ?_)
        rw [eintegral_real_const_mul_of_nonneg (by positivity), EReal.coe_inv_mul,
          EReal.coe_natCast, eintegral_congr_ae (hf (n + N)).ae_eq_mk]
    _ = linearGrowthInf fun n ↦ ∫ᵉ ω, f n ω ∂μ :=
        liminf_nat_add (fun n : ℕ ↦ (∫ᵉ ω, f n ω ∂μ) / n) N

/-- **Fatou's lemma for an upper linear growth.** Let the functions `f n` be almost everywhere
measurable, and eventually at most `n * g` almost everywhere, for a function `g` with `∫⁻ g < ∞`.
Then the `limsup` of the integrals of the functions `f n`, divided by `n`, is at most the integral
of `limsup (1/n) f n ω`. -/
theorem linearGrowthSup_eintegral_le (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∫⁻ ω, g ω ∂μ ≠ ∞)
    (hfg : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂μ, f n ω ≤ n * g ω) :
    linearGrowthSup (fun n ↦ ∫ᵉ ω, f n ω ∂μ) ≤ ∫ᵉ ω, linearGrowthSup (fun n ↦ f n ω) ∂μ := by
  have h_int (n : ℕ) (hn : ∀ᵐ ω ∂μ, f n ω ≤ n * g ω) : EIntegrable (f n) μ := by
    refine .inl (ne_top_of_le_ne_top (b := ∫⁻ ω, n * g ω ∂μ) ?_ (lintegral_mono_ae ?_))
    · rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hg
    · filter_upwards [hn] with ω hω
      rw [← EReal.toENNReal_coe (x := n * g ω)]
      refine EReal.toENNReal_le_toENNReal ?_
      rwa [EReal.coe_ennreal_mul, ENNReal.toEReal_natCast]
  -- the upper growth is almost everywhere at most `g`
  have h_sup : EIntegrable (fun ω ↦ linearGrowthSup fun n ↦ f n ω) μ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hfg
    refine .inl (ne_top_of_le_ne_top hg (lintegral_mono_ae ?_))
    filter_upwards [(ae_ball_iff (Set.to_countable (Set.Ici N))).2 hN] with ω hω
    rw [← EReal.toENNReal_coe (x := g ω)]
    refine EReal.toENNReal_le_toENNReal (Eventually.linearGrowthSup_le ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [mul_comm] using hω n hn
  have h := eintegral_linearGrowthInf_le (f := fun n ω ↦ -f n ω) (fun n ↦ (hf n).neg) hg
    (by simpa only [neg_neg] using hfg)
  have h1 (ω : Ω) : linearGrowthInf (fun n ↦ -f n ω) = -linearGrowthSup fun n ↦ f n ω :=
    linearGrowthInf_neg
  have h2 : linearGrowthInf (fun n ↦ ∫ᵉ ω, -f n ω ∂μ) =
      -linearGrowthSup fun n ↦ ∫ᵉ ω, f n ω ∂μ :=
    (linearGrowthInf_congr (hfg.mono fun n hn ↦ eintegral_neg (h_int n hn))).trans
      linearGrowthInf_neg
  simp_rw [h1] at h
  rwa [eintegral_neg h_sup, h2, EReal.neg_le_neg_iff] at h

end MeasureTheory
