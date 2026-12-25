/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import LMLExplore.EValues.Numeraire
import LMLExplore.EValues.Numeraire.LogOptimal
import LMLExplore.InformationTheory.KullbackLeibler.Mixture

/-!
# GROW and REGROW e-variables against composite alternatives

A Markov kernel `κ : Kernel Θ 𝓨` is a model of the alternative, and a probability measure `W` on
`Θ` a prior, with Bayes marginal `κ ∘ₘ W`. For a set `𝒲` of priors and a real offset `f : Θ → ℝ`,
the worst-case growth of a statistic `E : 𝓨 → ℝ≥0∞` is
`⨅ W ∈ 𝒲, (∫ᵉ y, log (E y) ∂(κ ∘ₘ W) - ∫ θ, f θ ∂W)`. An e-variable for a null `S` is GROW
(growth-rate optimal in the worst case) when it maximizes this quantity with `f = 0`, and REGROW
(relatively GROW) when `f θ` is the largest e-power at `κ θ`, so that the growth is measured
against the best growth available at each parameter.

The worst-case growth of an e-variable is at most `maxEPower (κ ∘ₘ W) S - ∫ f dW` for each
`W ∈ 𝒲`, hence at most the value of the joint information projection, the infimum of these over
`W ∈ 𝒲`. Let the priors in `𝒲` be probability measures under which `f` is integrable. When the
infimum is attained at a prior `W₁ ∈ 𝒲` with a finite value, `𝒲` is star-convex at `W₁` and every
Bayes marginal `κ ∘ₘ W` with `W ∈ 𝒲` is at finite relative entropy from `κ ∘ₘ W₁`, the numeraire of
`S` under `κ ∘ₘ W₁` attains the bound: it is GROW, or REGROW, among all the e-variables for `S`,
for any null of measures of mass at most one, with no domination and no convexity of the null.
Every other e-variable with that worst-case growth is the numeraire `κ ∘ₘ W₁`-almost surely.

The proof is a minimax step along the segment from `W₁` to `W`, with no saddle-point theorem. Let
`Q₁` and `Q` be probability measures with `klDiv Q Q₁` finite, and `Q_ε = (1 - ε) Q₁ + ε Q`. The
regret of the numeraire `N` of `S` under `Q₁` against the nearby law `Q_ε`
(`ProbabilityTheory.eintegral_log_le_eintegral_log_numeraire_add`) bounds the largest e-power
under `Q_ε` by `(1 - ε) maxEPower Q₁ S + ε ∫ log N dQ + klDiv Q_ε Q₁`, and the last term is `o(ε)`
(`InformationTheory.tendsto_klDiv_mixture_div`). So if `Q₁` minimizes `maxEPower · S - a` along
the segment, for an offset `a` that is affine along it, then
`∫ log N dQ - a(Q) ≥ maxEPower Q₁ S - a(Q₁)`.
The Bayes marginal of `(1 - ε) W₁ + ε W` is `Q_ε` for `Q₁ = κ ∘ₘ W₁` and `Q = κ ∘ₘ W`, and the
offset `∫ f dW` is affine in the prior.

## Main definitions

* `ProbabilityTheory.worstCaseGrowth κ 𝒲 f E`: the worst-case growth of `E` over the Bayes
  marginals of the priors in `𝒲`, with offset `f`.

## Main statements

* `ProbabilityTheory.maxEPower_smul_add_smul_le`: for a null of measures of mass at most one and
  `ε ≤ 1`, the largest e-power under `(1 - ε) • Q₁ + ε • Q` is at most
  `(1 - ε) maxEPower Q₁ S + ε ∫ log N dQ` plus the relative entropy from the mixture to `Q₁`, if
  that relative entropy is finite.
* `ProbabilityTheory.sub_le_eintegral_log_numeraire_sub_of_le_maxEPower_mixture`: if `Q₁` minimizes
  `maxEPower · S` minus an affine offset along the segment towards `Q` for small `ε > 0`, with
  `maxEPower Q₁ S` and `klDiv Q Q₁` finite, then the numeraire under `Q₁` has expected logarithm
  under `Q`, minus the offset at `Q`, at least `maxEPower Q₁ S` minus the offset at `Q₁`.
* `ProbabilityTheory.le_worstCaseGrowth_iff`, `ProbabilityTheory.worstCaseGrowth_le`,
  `ProbabilityTheory.worstCaseGrowth_anti`, `ProbabilityTheory.worstCaseGrowth_mono`: the
  characterization of the infimum, and monotonicity in the priors and in the statistic.
* `ProbabilityTheory.IsEVar.worstCaseGrowth_le_maxEPower_sub`: the worst-case growth of an
  e-variable is at most `maxEPower (κ ∘ₘ W) S - ∫ f dW` for each `W ∈ 𝒲`.
* `ProbabilityTheory.isGreatest_worstCaseGrowth_numeraire`: **GROW and REGROW with an attained
  joint information projection**, a generalization of [GdHK24, Theorem 1]: the numeraire under the
  Bayes marginal of a minimizing prior has the largest worst-case growth among all the e-variables
  for the null, equal to the minimal value.
* `ProbabilityTheory.IsEVar.ae_eq_numeraire_of_le_worstCaseGrowth`: an e-variable whose worst-case
  growth is at least `maxEPower (κ ∘ₘ W₁) S - ∫ f dW₁`, with `W₁ ∈ 𝒲` and that largest e-power
  finite, is `κ ∘ₘ W₁`-almost surely the numeraire under `κ ∘ₘ W₁`.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5, Theorem 1.
-/

public section

open MeasureTheory InformationTheory Set Filter Topology

open scoped ENNReal

namespace ProbabilityTheory

/-! ### The numeraire along a segment of alternatives -/

section Segment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q₁ Q : Measure Ω}

/-- **The largest e-power of a mixture.** For a null `S` of measures of mass at most one,
probability measures `Q₁` and `Q`, and `ε ≤ 1` such that the mixture `(1 - ε) • Q₁ + ε • Q` is at
finite relative entropy from `Q₁`, the largest e-power under the mixture is at most
`(1 - ε) maxEPower Q₁ S + ε ∫ log N dQ` plus that relative entropy, where `N` is the numeraire of
`S` under `Q₁`. -/
theorem maxEPower_smul_add_smul_le [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) {ε : ℝ≥0∞} (hε : ε ≤ 1)
    (hK : klDiv ((1 - ε) • Q₁ + ε • Q) Q₁ ≠ ∞) :
    maxEPower ((1 - ε) • Q₁ + ε • Q) S ≤ ((1 - ε : ℝ≥0∞) : EReal) * maxEPower Q₁ S +
      (ε : EReal) * ∫ᵉ y, ENNReal.log (numeraire Q₁ S y) ∂Q + klDiv ((1 - ε) • Q₁ + ε • Q) Q₁ := by
  have : IsProbabilityMeasure ((1 - ε) • Q₁ + ε • Q) := ⟨by simp [tsub_add_cancel_of_le hε]⟩
  refine maxEPower_le_iff.2 fun Y hY ↦ ?_
  rw [maxEPower_eq_eintegral_numeraire hS, ← eintegral_smul_measure (ENNReal.sub_ne_top
    ENNReal.one_ne_top), ← eintegral_smul_measure (ne_top_of_le_ne_top ENNReal.one_ne_top hε),
    ← eintegral_add_measure]
  simpa using eintegral_log_le_eintegral_log_numeraire_add hS ENNReal.one_ne_top
    (one_smul ℝ≥0∞ Q₁).ge hK hY

/-- **The numeraire along a segment of alternatives.** Let `S` be a null of measures of mass at
most one and `Q₁`, `Q` probability measures with `maxEPower Q₁ S` and `klDiv Q Q₁` finite, and let
`a₁, a` be real numbers. If, for every small enough `ε > 0`, `maxEPower Q₁ S - a₁` is at most the
largest e-power under `(1 - ε) • Q₁ + ε • Q` minus `(1 - ε) a₁ + ε a`, then the numeraire `N` of `S`
under `Q₁` has `maxEPower Q₁ S - a₁ ≤ ∫ log N dQ - a`. -/
theorem sub_le_eintegral_log_numeraire_sub_of_le_maxEPower_mixture [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) (hM : maxEPower Q₁ S ≠ ⊤)
    (hKL : klDiv Q Q₁ ≠ ∞) {a₁ a : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0∞), maxEPower Q₁ S - (a₁ : EReal) ≤
      maxEPower ((1 - ε) • Q₁ + ε • Q) S - (((1 - ε.toReal) * a₁ + ε.toReal * a : ℝ) : EReal)) :
    maxEPower Q₁ S - (a₁ : EReal) ≤ ∫ᵉ y, ENNReal.log (numeraire Q₁ S y) ∂Q - (a : EReal) := by
  set K := fun ε : ℝ≥0∞ ↦ klDiv ((1 - ε) • Q₁ + ε • Q) Q₁
  have hK_lim : Tendsto (fun ε ↦ K ε / ε) (𝓝[>] 0) (𝓝 0) := tendsto_klDiv_mixture_div hKL
  -- Step 1: for small `ε`, with `m` the largest e-power and `G` the expected logarithm of the
  -- numeraire under `Q`, `m - a₁ + (1 - ε) a₁ + ε a ≤ (1 - ε) m + ε G + K ε` and `K ε / ε < ∞`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (m : EReal) = maxEPower Q₁ S :=
    ⟨_, EReal.coe_toReal hM (ne_bot_of_le_ne_bot EReal.zero_ne_bot (maxEPower_nonneg Q₁ hS))⟩
  rw [← hm] at h ⊢
  have hev : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioo 0 1 ∧ K ε / ε < ∞ ∧ K ε ≠ ∞ ∧
      (((m - a₁) + ((1 - ε.toReal) * a₁ + ε.toReal * a) : ℝ) : EReal) ≤
        ((1 - ε : ℝ≥0∞) : EReal) * m + (ε : EReal) * ∫ᵉ y, ENNReal.log (numeraire Q₁ S y) ∂Q +
          K ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ≥0∞),
      hK_lim.eventually (gt_mem_nhds ENNReal.zero_lt_top), h] with ε hε hlt hle
    have hK : K ε ≠ ∞ := fun hK ↦ by simp [hK, ENNReal.top_div_of_ne_top (ne_top_of_lt hε.2)] at hlt
    refine ⟨hε, hlt, hK, ?_⟩
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))] at hle
    have hmix := maxEPower_smul_add_smul_le (S := S) hS hε.2.le hK
    rw [← hm] at hmix
    exact_mod_cast hle.trans hmix
  -- Step 2: the expected logarithm `G` is not `⊥`, and the bound is trivial if `G = ⊤`
  generalize ∫ᵉ y, ENNReal.log (numeraire Q₁ S y) ∂Q = G at hev ⊢
  induction G using EReal.rec with
  | top => simp
  | bot =>
    obtain ⟨ε, hε, _, _, hle⟩ := hev.exists
    rw [EReal.mul_bot_of_pos (EReal.coe_ennreal_pos.2 hε.1), EReal.add_bot, EReal.bot_add,
      le_bot_iff] at hle
    exact absurd hle (EReal.coe_ne_bot _)
  | coe g =>
    -- Step 3: in real numbers, `m - a₁ ≤ g - a + K ε / ε`, and `K ε / ε → 0`
    have hreal : ∀ᶠ ε in 𝓝[>] 0, m - a₁ ≤ g - a + (K ε / ε).toReal := by
      filter_upwards [hev] with ε ⟨hε, _, hK, hle⟩
      have ht : 0 < ε.toReal := ENNReal.toReal_pos hε.1.ne' (ne_top_of_lt hε.2)
      rw [← EReal.coe_ennreal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top),
        ← EReal.coe_ennreal_toReal (ne_top_of_lt hε.2), ← EReal.coe_ennreal_toReal hK,
        ENNReal.toReal_sub_of_le hε.2.le ENNReal.one_ne_top] at hle
      have hle' : m - a₁ + ((1 - ε.toReal) * a₁ + ε.toReal * a) ≤
          (1 - ε.toReal) * m + ε.toReal * g + (K ε).toReal := by
        exact_mod_cast hle
      rw [ENNReal.toReal_div, ← sub_le_iff_le_add', le_div_iff₀ ht]
      linarith
    have hlim : Tendsto (fun ε ↦ g - a + (K ε / ε).toReal) (𝓝[>] 0) (𝓝 (g - a)) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hK_lim).const_add (g - a)
    exact_mod_cast ge_of_tendsto hlim hreal

end Segment

/-! ### The worst-case growth -/

variable {Θ 𝓨 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨} {κ : Kernel Θ 𝓨}
  {𝒲 𝒲' : Set (Measure Θ)} {f : Θ → ℝ} {E E' : 𝓨 → ℝ≥0∞} {W : Measure Θ} {S : Set (Measure 𝓨)}

/-- The worst-case growth of `E : 𝓨 → ℝ≥0∞` over the Bayes marginals `κ ∘ₘ W` of the priors `W` in
`𝒲`, with offset `f : Θ → ℝ`: the infimum over `W ∈ 𝒲` of `∫ᵉ y, log (E y) ∂(κ ∘ₘ W) - ∫ f dW`.
An e-variable maximizing it is GROW for `f = 0`, and REGROW when `f θ` is the largest e-power at
`κ θ`. -/
noncomputable def worstCaseGrowth (κ : Kernel Θ 𝓨) (𝒲 : Set (Measure Θ)) (f : Θ → ℝ)
    (E : 𝓨 → ℝ≥0∞) : EReal :=
  ⨅ W ∈ 𝒲, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal))

theorem worstCaseGrowth_def : worstCaseGrowth κ 𝒲 f E =
    ⨅ W ∈ 𝒲, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) := (rfl)

theorem worstCaseGrowth_le (hW : W ∈ 𝒲) :
    worstCaseGrowth κ 𝒲 f E ≤
      ∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal) :=
  iInf₂_le (f := fun W (_ : W ∈ 𝒲) ↦
    ∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) W hW

theorem le_worstCaseGrowth_iff {c : EReal} : c ≤ worstCaseGrowth κ 𝒲 f E ↔
    ∀ W ∈ 𝒲, c ≤ ∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal) := by
  simp [worstCaseGrowth_def]

@[simp]
theorem worstCaseGrowth_empty : worstCaseGrowth κ ∅ f E = ⊤ := by
  simp [worstCaseGrowth_def]

@[simp]
theorem worstCaseGrowth_singleton : worstCaseGrowth κ {W} f E =
    ∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal) := by
  simp [worstCaseGrowth_def]

/-- With the zero offset, the worst-case growth is the smallest expected logarithm over the Bayes
marginals, the criterion of GROW. -/
@[simp]
theorem worstCaseGrowth_zero :
    worstCaseGrowth κ 𝒲 0 E = ⨅ W ∈ 𝒲, ∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) := by
  simp [worstCaseGrowth_def]

/-- The worst-case growth is antitone in the set of priors. -/
@[gcongr]
theorem worstCaseGrowth_anti (h : 𝒲 ⊆ 𝒲') : worstCaseGrowth κ 𝒲' f E ≤ worstCaseGrowth κ 𝒲 f E :=
  le_worstCaseGrowth_iff.2 fun _ hW ↦ worstCaseGrowth_le (h hW)

/-- The worst-case growth is monotone in the statistic. -/
@[gcongr]
theorem worstCaseGrowth_mono (h : E ≤ E') : worstCaseGrowth κ 𝒲 f E ≤ worstCaseGrowth κ 𝒲 f E' :=
  le_worstCaseGrowth_iff.2 fun _ hW ↦ worstCaseGrowth_le hW |>.trans <|
    EReal.sub_le_sub (eintegral_mono fun y ↦ ENNReal.log_le_log (h y)) le_rfl

/-- The worst-case growth of an e-variable for `S` is at most `maxEPower (κ ∘ₘ W) S - ∫ f dW` for
each prior `W ∈ 𝒲`. -/
theorem IsEVar.worstCaseGrowth_le_maxEPower_sub (hE : IsEVar E S) (hW : W ∈ 𝒲) :
    worstCaseGrowth κ 𝒲 f E ≤ maxEPower (κ ∘ₘ W) S - ((∫ θ, f θ ∂W : ℝ) : EReal) :=
  (worstCaseGrowth_le hW).trans
    (EReal.sub_le_sub (hE.eintegral_log_le_maxEPower _) le_rfl)

/-! ### GROW and REGROW -/

/-- At a prior `W₁` minimizing `maxEPower (κ ∘ₘ ·) S - ∫ f d·` over a set `𝒲₁` star-convex at
`W₁`, the minimality holds against the Bayes marginal of `(1 - ε) • W₁ + ε • W`, for `W ∈ 𝒲₁` and
`ε ≤ 1`, in the form of `sub_le_eintegral_log_numeraire_sub_of_le_maxEPower_mixture`. -/
private theorem sub_le_maxEPower_comp_mixture_sub {𝒲₁ : Set (Measure Θ)}
    {W₁ : Measure Θ} (h𝒲₁ : StarConvex ℝ≥0∞ W₁ 𝒲₁) (hf : ∀ W ∈ 𝒲₁, Integrable f W)
    (hW₁ : W₁ ∈ 𝒲₁)
    (h_min : ∀ W ∈ 𝒲₁, maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ≤
      maxEPower (κ ∘ₘ W) S - ((∫ θ, f θ ∂W : ℝ) : EReal)) (hW : W ∈ 𝒲₁) {ε : ℝ≥0∞}
    (hε : ε ≤ 1) :
    maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ≤
      maxEPower ((1 - ε) • (κ ∘ₘ W₁) + ε • (κ ∘ₘ W)) S -
        (((1 - ε.toReal) * ∫ θ, f θ ∂W₁ + ε.toReal * ∫ θ, f θ ∂W : ℝ) : EReal) := by
  have hε_top : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have h1ε : 1 - ε ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hcomp : κ ∘ₘ ((1 - ε) • W₁ + ε • W) = (1 - ε) • (κ ∘ₘ W₁) + ε • (κ ∘ₘ W) := by
    rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul]
  have hint : ∫ θ, f θ ∂((1 - ε) • W₁ + ε • W) =
      (1 - ε.toReal) * ∫ θ, f θ ∂W₁ + ε.toReal * ∫ θ, f θ ∂W := by
    rw [integral_add_measure ((hf W₁ hW₁).smul_measure h1ε) ((hf W hW).smul_measure hε_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top]
    simp
  simpa [hcomp, hint] using h_min _ (h𝒲₁ hW zero_le zero_le (tsub_add_cancel_of_le hε))

/-- **GROW and REGROW with an attained joint information projection**, a generalization of
[GdHK24, Theorem 1]. Let `κ` be a Markov kernel, `S` a null of measures of mass at most one, `f` an
offset integrable under every prior of a set `𝒲₁` of probability measures, and `W₁ ∈ 𝒲₁` a prior
minimizing `maxEPower (κ ∘ₘ W) S - ∫ f dW` over `W ∈ 𝒲₁`, with a finite value. Assume that `𝒲₁` is
star-convex at `W₁` and that `klDiv (κ ∘ₘ W) (κ ∘ₘ W₁)` is finite for every `W ∈ 𝒲₁`. Then the
largest worst-case growth of an e-variable for `S` is `maxEPower (κ ∘ₘ W₁) S - ∫ f dW₁`, and the
numeraire of `S` under `κ ∘ₘ W₁` attains it. -/
theorem isGreatest_worstCaseGrowth_numeraire (κ : Kernel Θ 𝓨) [IsMarkovKernel κ]
    (hS : ∀ P ∈ S, P univ ≤ 1) {𝒲₁ : Set (Measure Θ)} (h𝒲₁ : ∀ W ∈ 𝒲₁, IsProbabilityMeasure W)
    {W₁ : Measure Θ} (h𝒲₁_star : StarConvex ℝ≥0∞ W₁ 𝒲₁) (hf : ∀ W ∈ 𝒲₁, Integrable f W)
    (hW₁ : W₁ ∈ 𝒲₁)
    (h_min : ∀ W ∈ 𝒲₁, maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ≤
      maxEPower (κ ∘ₘ W) S - ((∫ θ, f θ ∂W : ℝ) : EReal))
    (h_fin : maxEPower (κ ∘ₘ W₁) S ≠ ⊤)
    (h_kl : ∀ W ∈ 𝒲₁, klDiv (κ ∘ₘ W) (κ ∘ₘ W₁) ≠ ∞) :
    IsGreatest (worstCaseGrowth κ 𝒲₁ f '' {E | IsEVar E S})
        (maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal)) ∧
      worstCaseGrowth κ 𝒲₁ f (numeraire (κ ∘ₘ W₁) S) =
        maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) := by
  have := h𝒲₁ W₁ hW₁
  -- Step 1: the numeraire grows at least at the minimal value under every `κ ∘ₘ W`
  have hge : maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ≤
      worstCaseGrowth κ 𝒲₁ f (numeraire (κ ∘ₘ W₁) S) := by
    refine le_worstCaseGrowth_iff.2 fun W hW ↦ ?_
    have := h𝒲₁ W hW
    simpa using sub_le_eintegral_log_numeraire_sub_of_le_maxEPower_mixture hS h_fin (h_kl W hW) (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ≥0∞)] with ε hε using
        sub_le_maxEPower_comp_mixture_sub h𝒲₁_star hf hW₁ h_min hW hε.2.le)
  -- Step 2: no e-variable grows faster, by the value at `W₁`
  have hle : ∀ E, IsEVar E S → worstCaseGrowth κ 𝒲₁ f E ≤
      maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) := fun _ hE ↦
    hE.worstCaseGrowth_le_maxEPower_sub hW₁
  have heq := le_antisymm (hle _ (isEVar_numeraire _ hS)) hge
  exact ⟨⟨⟨_, isEVar_numeraire _ hS, heq⟩, by rintro _ ⟨E, hE, rfl⟩; exact hle E hE⟩, heq⟩

/-- An e-variable whose worst-case growth is at least `maxEPower (κ ∘ₘ W₁) S - ∫ f dW₁` for some
`W₁ ∈ 𝒲` with `κ ∘ₘ W₁` finite and `maxEPower (κ ∘ₘ W₁) S` finite is `κ ∘ₘ W₁`-almost surely the
numeraire of `S` under `κ ∘ₘ W₁`. In the setting of `isGreatest_worstCaseGrowth_numeraire`, the
e-variables of largest worst-case growth are almost surely that numeraire. -/
theorem IsEVar.ae_eq_numeraire_of_le_worstCaseGrowth (hS : ∀ P ∈ S, P univ ≤ 1)
    (hE : IsEVar E S) {W₁ : Measure Θ} [IsFiniteMeasure (κ ∘ₘ W₁)] (hW₁ : W₁ ∈ 𝒲)
    (h_fin : maxEPower (κ ∘ₘ W₁) S ≠ ⊤)
    (h : maxEPower (κ ∘ₘ W₁) S - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ≤ worstCaseGrowth κ 𝒲 f E) :
    E =ᵐ[κ ∘ₘ W₁] numeraire (κ ∘ₘ W₁) S := by
  refine hE.ae_eq_numeraire_of_maxEPower_le hS ?_ h_fin
  have h' := h.trans (worstCaseGrowth_le hW₁)
  rwa [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    EReal.sub_add_cancel] at h'

end ProbabilityTheory
