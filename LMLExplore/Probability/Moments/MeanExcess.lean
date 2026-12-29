/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import LMLExplore.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The mean excess of a cost over a threshold, up to a centred noise

Let `T ≥ 0` be a random cost and `M` a centred noise, and suppose that `T + M` exceeds a threshold
`x` by at least `H ≥ 0` on an event `G`. Outside `G`, nothing is known. Then the mean of `H` on `G`
is at most the excess `𝔼[T] - x`, up to terms that are small when `G` has a probability close to
one: `𝔼[H; G] ≤ 𝔼[T] - x + x P(Gᶜ) + √(P(Gᶜ) 𝔼[M²])`.

This turns an upper bound on a mean cost into an upper bound on the fluctuations `H` that the cost
must pay for. The motivating example is the second-order term of the sample complexity of
identification: `T` is the stopping time of a `δ`-correct algorithm divided by the optimal
characteristic time `T*`, `M` is the noise of a mixture of log-likelihood ratios at the stopping
time, `x` is close to `b = log (1 / δ)`, and `H` is the positive part of the difference between `M`
and the noise of another mixture. Since the noise is of order `√b`, a mean cost at most `b + c √b`
gives `𝔼[H; G] ≤ (c + o(1)) √b`.

## Main statements

* `ProbabilityTheory.setIntegral_le_integral_sub_add_sqrt`: the bound above.
* `ProbabilityTheory.eventually_setIntegral_le_mul_sqrt`: its asymptotic form along a filter, on
  probability spaces that may change: if `𝔼[T] ≤ b + c √b` with `b → ∞`, `𝔼[M²] ≤ V b`,
  `(b - x) / √b → 0` and `√b P(Gᶜ) → 0`, then `𝔼[H; G] ≤ (c + ε) √b` eventually, for every `ε > 0`.

## Implementation notes

The statements are adapted from the last part of `excess_limits` in
`EValuesResearch/Results/SecondOrderIdentification/DualWeightsLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The proof there truncates the stopping times;
here the Cauchy–Schwarz inequality bounds the noise outside `G`, and no truncation is needed.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 67 and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

/-- **The mean excess of a cost over a threshold.** Under a probability measure, let `T ≥ 0` be
integrable, `M` be centred and square integrable, and `G` be a measurable event on which `H ≥ 0` and
`x + H ≤ T + M`. Then the integral of `H` on `G` is at most
`𝔼[T] - x + x P(Gᶜ) + √(P(Gᶜ) 𝔼[M²])`. -/
theorem setIntegral_le_integral_sub_add_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {T M H : Ω → ℝ} {G : Set Ω} {x : ℝ} (hG : MeasurableSet G)
    (hT : Integrable T P) (hT0 : 0 ≤ᵐ[P] T) (hM : MemLp M 2 P) (hM0 : ∫ ω, M ω ∂P = 0)
    (hH0 : ∀ᵐ ω ∂P, ω ∈ G → 0 ≤ H ω) (hle : ∀ᵐ ω ∂P, ω ∈ G → x + H ω ≤ T ω + M ω) :
    ∫ ω in G, H ω ∂P ≤
      ∫ ω, T ω ∂P - x + x * P.real Gᶜ + √(P.real Gᶜ * ∫ ω, M ω ^ 2 ∂P) := by
  have hMi : Integrable M P := hM.integrable one_le_two
  -- the noise `M` is centred: on `G` its mean is minus its mean on the complement of `G`
  have h_noise : ∫ ω in G, M ω ∂P ≤ √(P.real Gᶜ * ∫ ω, M ω ^ 2 ∂P) := by
    calc ∫ ω in G, M ω ∂P = -∫ ω in Gᶜ, M ω ∂P := by
          linarith [integral_add_compl hG hMi]
    _ ≤ ∫ ω in Gᶜ, √(M ω ^ 2) ∂P := by
          simp_rw [Real.sqrt_sq_eq_abs, ← integral_neg]
          exact integral_mono hMi.neg.integrableOn hMi.abs.integrableOn fun ω ↦ neg_le_abs _
    _ ≤ √(P.real Gᶜ * ∫ ω in Gᶜ, M ω ^ 2 ∂P) := by
          simpa using integral_sqrt_le_sqrt_measureReal_mul_integral (μ := P.restrict Gᶜ)
            (.of_forall fun ω ↦ sq_nonneg (M ω)) hM.integrable_sq.integrableOn
    _ ≤ √(P.real Gᶜ * ∫ ω, M ω ^ 2 ∂P) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_le_integral hM.integrable_sq
            (.of_forall fun ω ↦ sq_nonneg (M ω))) measureReal_nonneg)
  calc ∫ ω in G, H ω ∂P ≤ ∫ ω in G, (T ω + M ω - x) ∂P := by
        refine integral_mono_of_nonneg ((ae_restrict_iff' hG).2 hH0)
          ((hT.add hMi).sub (integrable_const x)).integrableOn ((ae_restrict_iff' hG).2 ?_)
        filter_upwards [hle] with ω hω hωG
        linarith [hω hωG]
  _ = ∫ ω in G, T ω ∂P + ∫ ω in G, M ω ∂P - x * (1 - P.real Gᶜ) := by
        rw [integral_sub (f := fun ω ↦ T ω + M ω) (hT.add hMi).integrableOn
          (integrable_const x).integrableOn, integral_add hT.integrableOn hMi.integrableOn,
          setIntegral_const, probReal_compl_eq_one_sub hG]
        simp [mul_comm]
  _ ≤ ∫ ω, T ω ∂P - x + x * P.real Gᶜ + √(P.real Gᶜ * ∫ ω, M ω ^ 2 ∂P) := by
        linarith [setIntegral_le_integral hT hT0 (s := G)]

/-- **The mean excess of a cost over a large threshold** [EVR26, Note 67, proof of Proposition 13].
Along a filter, on probability spaces that may change with the index, let `b i → ∞`, and let the
thresholds `x i` satisfy `(b i - x i) / √(b i) → 0`. Suppose that, eventually, `T i ≥ 0` is
integrable with `𝔼[T i] ≤ b i + c √(b i)`, `M i` is centred and square integrable with
`𝔼[(M i)²] ≤ V b i`, and `H i ≥ 0` and `x i + H i ≤ T i + M i` on the measurable event `G i`. If
`√(b i) P((G i)ᶜ) → 0`, then for every `ε > 0` the integral of `H i` on `G i` is eventually at most
`(c + ε) √(b i)`. -/
theorem eventually_setIntegral_le_mul_sqrt {I : Type*} {l : Filter I} {Ω : I → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {T M H : ∀ i, Ω i → ℝ} {G : ∀ i, Set (Ω i)} {b x : I → ℝ} {c V : ℝ}
    (hb : Tendsto b l atTop) (hx : Tendsto (fun i ↦ (b i - x i) / √(b i)) l (𝓝 0))
    (hG : ∀ᶠ i in l, MeasurableSet (G i))
    (hP : Tendsto (fun i ↦ √(b i) * (P i).real (G i)ᶜ) l (𝓝 0))
    (hT : ∀ᶠ i in l, Integrable (T i) (P i)) (hT0 : ∀ᶠ i in l, 0 ≤ᵐ[P i] T i)
    (hTb : ∀ᶠ i in l, ∫ ω, T i ω ∂P i ≤ b i + c * √(b i))
    (hM : ∀ᶠ i in l, MemLp (M i) 2 (P i)) (hM0 : ∀ᶠ i in l, ∫ ω, M i ω ∂P i = 0)
    (hMV : ∀ᶠ i in l, ∫ ω, M i ω ^ 2 ∂P i ≤ V * b i)
    (hH0 : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ω ∈ G i → 0 ≤ H i ω)
    (hle : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ω ∈ G i → x i + H i ω ≤ T i ω + M i ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ ω in G i, H i ω ∂P i ≤ (c + ε) * √(b i) := by
  have hsb : Tendsto (fun i ↦ √(b i)) l atTop := Real.tendsto_sqrt_atTop.comp hb
  have hP0 : Tendsto (fun i ↦ (P i).real (G i)ᶜ) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hP
    filter_upwards [hsb.eventually_ge_atTop 1] with i hi
    exact le_mul_of_one_le_left measureReal_nonneg hi
  -- the remainder of the bound, divided by `√b`, tends to `0`
  have hrem : Tendsto (fun i ↦ (b i - x i) / √(b i) +
      (√(b i) * (P i).real (G i)ᶜ - (b i - x i) / √(b i) * (P i).real (G i)ᶜ) +
        √((P i).real (G i)ᶜ * V)) l (𝓝 0) := by
    simpa using (hx.add (hP.sub (hx.mul hP0))).add ((hP0.mul_const V).sqrt)
  filter_upwards [hb.eventually_gt_atTop 0, hG, hT, hT0, hTb, hM, hM0, hMV, hH0, hle,
    hrem.eventually_lt_const hε] with i hbi hGi hTi hT0i hTbi hMi hM0i hMVi hH0i hlei hremi
  have hsi : 0 < √(b i) := Real.sqrt_pos.2 hbi
  have h_sqrt : √((P i).real (G i)ᶜ * ∫ ω, M i ω ^ 2 ∂P i) ≤
      √((P i).real (G i)ᶜ * V) * √(b i) := by
    rw [← Real.sqrt_mul' _ hbi.le, mul_assoc]
    gcongr
  have h_mul : ((b i - x i) / √(b i) +
      (√(b i) * (P i).real (G i)ᶜ - (b i - x i) / √(b i) * (P i).real (G i)ᶜ) +
        √((P i).real (G i)ᶜ * V)) * √(b i) =
      b i - x i + x i * (P i).real (G i)ᶜ + √((P i).real (G i)ᶜ * V) * √(b i) := by
    field_simp
    rw [Real.sq_sqrt hbi.le]
    ring
  have h := setIntegral_le_integral_sub_add_sqrt hGi hTi hT0i hMi hM0i hH0i hlei
  nlinarith [mul_lt_mul_of_pos_right hremi hsi]

end ProbabilityTheory
