/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Statlib.EValues.RIPr
import LMLExplore.InformationTheory.KullbackLeibler.WithDensity
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Function.StronglyMeasurable.Completion
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.MeasureTheory.Measure.Typeclasses.SFinite
import Statlib.Divergence.KullbackLeibler.CondKL
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The relative entropy `klIntegral`

Statlib's `klIntegral μ ν` is the integral term `∫ llr μ ν dμ` of the relative entropy, with the
value `⊤` when `μ` is not absolutely continuous with respect to `ν` or the log-likelihood ratio is
not integrable. It is `EReal`-valued: it may be negative on measures of different masses. It is the
divergence of Statlib's duality between e-variables and relative entropies. For finite measures it
differs from Mathlib's `klDiv` by the difference of the masses,
`klDiv μ ν = klIntegral μ ν + ν univ - μ univ`, so that the two agree for measures of equal mass
(Statlib's `klIntegral_eq_klDiv`). This file proves the general properties of `klIntegral` that do
not involve e-variables.

Multiplying the reference measure by a constant `c ∈ (0, ∞)` shifts `klIntegral` by
`-log c * μ univ` (`ProbabilityTheory.klIntegral_smul_right`). Writing finite measures as multiples
of probability measures, this turns Statlib's tensorization of `klDiv` (`klDiv_pi`) into the
tensorization of `klIntegral` for products of probability measures against products of finite
measures (`ProbabilityTheory.klIntegral_pi`), with no correction for the masses.

For σ-finite measures, `klIntegral μ ν` does not change when a measure singular to `μ` is added to
`ν`. In particular, `ν` can be replaced by its part that is absolutely continuous with respect to a
measure that dominates `μ`, and by its restriction to a set that carries `μ`.

The data processing inequality is an equality along a map `g` when the density of `μ` with respect
to `ν` is a function of `g`, and also when `g` generates the σ-algebra up to the null sets of a
measure `ρ` that dominates `μ` and `ν`, that is, when every measurable set is equal, up to a
`ρ`-null set, to the preimage by `g` of a measurable set. With Mathlib's
`eventuallyMeasurableSpace`, the last condition is
`mΩ ≤ eventuallyMeasurableSpace (mΩ'.comap g) (ae ρ)`, for the σ-algebras `mΩ` and `mΩ'` of the
domain and of the codomain of `g`. Such a map need not be injective nor have a measurable range: an
example is the map to `ℕ → Prop` given by a sequence of sets that generates `mΩ`.

## Main statements

Unless stated otherwise, the measures `μ` and `ν` below are finite.

* `ProbabilityTheory.coe_klDiv_eq_klIntegral_add_sub`:
  `klDiv μ ν = klIntegral μ ν + ν univ - μ univ`, with no absolute continuity or integrability
  hypothesis (both sides are then `⊤`).
* `ProbabilityTheory.klIntegral_dirac_left`: for a σ-finite `ν`, the divergence from the point mass
  at `x` to `ν` is `-log (ν {x})`.
* `ProbabilityTheory.klIntegral_nonneg`: `0 ≤ klIntegral μ ν` when `ν univ ≤ μ univ`.
* `ProbabilityTheory.eq_of_klIntegral_eq_zero`: for `ν univ ≤ μ univ`, `klIntegral μ ν = 0`
  implies `μ = ν`.
* `ProbabilityTheory.mul_klIntegral_le_klIntegral_add_of_mul_klDiv_le`: for
  `ξ univ ≤ μ univ ≤ ν univ`, `0 ≤ t ≤ 1` and `0 ≤ δ`, the inequality
  `t * klDiv μ ξ ≤ klDiv ν ξ + δ` implies `t * klIntegral μ ξ ≤ klIntegral ν ξ + δ`.
* `ProbabilityTheory.klIntegral_map_le`: data processing for `klIntegral` along a measurable map,
  and `ProbabilityTheory.klIntegral_map_le_klIntegral_map_of_factorsThrough`: the divergence between
  the images by a function of `g` is at most the one between the images by `g`, for a measurable
  map `g` to a countable space with measurable singletons.
* `ProbabilityTheory.klIntegral_eq_iSup_integral_sub_integral_exp_add`: the variational formula for
  `klIntegral`.
* `ProbabilityTheory.klIntegral_anti_right`: for an s-finite `μ` and a finite `ν'` with `ν ≤ ν'`,
  `klIntegral μ ν' ≤ klIntegral μ ν`.
* `ProbabilityTheory.klIntegral_smul_right`: for a σ-finite `ν` and `c ∈ (0, ∞)`,
  `klIntegral μ (c • ν) = klIntegral μ ν - log c * μ univ`.
* `ProbabilityTheory.klIntegral_smul_right_self_eq_log_inv`: for a probability measure `Q` and
  `c ≠ ∞`, `klIntegral Q (c • Q) = log (1 / c)`.
* `ProbabilityTheory.klIntegral_add_right_of_mutuallySingular`: for an s-finite `μ` and σ-finite
  `ν` and `ν'` with `μ ⟂ₘ ν'`, `klIntegral μ (ν + ν') = klIntegral μ ν`.
* `ProbabilityTheory.klIntegral_withDensity_rnDeriv`: for an s-finite `μ`, a σ-finite `ν` and a
  measure `ρ` with `μ ≪ ρ` and a Lebesgue decomposition of `ν` with respect to `ρ`,
  `klIntegral μ (ρ.withDensity (ν.rnDeriv ρ)) = klIntegral μ ν`.
* `ProbabilityTheory.klIntegral_restrict_right`: for an s-finite `μ`, a σ-finite `ν` and a set `s`
  with `μ sᶜ = 0`, `klIntegral μ (ν.restrict s) = klIntegral μ ν`.
* `ProbabilityTheory.klIntegral_map_of_eq_withDensity_comp`: for measurable `g` and `h` with
  `μ = ν.withDensity (h ∘ g)` and `ν.map g` σ-finite,
  `klIntegral (μ.map g) (ν.map g) = klIntegral μ ν`.
* `ProbabilityTheory.klIntegral_map_of_le_eventuallyMeasurableSpace`: the same equality for an
  s-finite `μ`, a σ-finite `ν` and a measurable map that generates the σ-algebra up to the null sets
  of a measure that dominates `μ` and `ν`, and `ProbabilityTheory.klIntegral_map_of_le_comap`: its
  case of a map that generates the σ-algebra, such as a measurable embedding.
* `ProbabilityTheory.klIntegral_eq_eintegral_log_rnDeriv`: for `μ ≪ ν`, `klIntegral μ ν` is the
  expected logarithm of the likelihood ratio `μ.rnDeriv ν` under `μ`.
* `ProbabilityTheory.eintegral_log_rnDeriv_div_eq_klIntegral_sub`: for finite measures `Q`, `P`
  and `P'` with `Q ≪ P'` and `klIntegral Q P` finite, and densities `p` and `p'` of `P` and `P'`
  with respect to a σ-finite measure, `∫ log (p' / p) dQ = klIntegral Q P - klIntegral Q P'`.
* `ProbabilityTheory.klIntegral_le_add_log_inv_of_smul_le`: for a probability measure `μ`, any
  measure `ν`, `c ≠ ∞` and `c • ν ≤ ν'`, `klIntegral μ ν' ≤ klIntegral μ ν + log (1 / c)`.
* `ProbabilityTheory.klIntegral_le_log_inv_of_smul_le`: for a probability measure `μ` and
  `c • μ ≤ ν`, `klIntegral μ ν ≤ log (1 / c)`.
* `ProbabilityTheory.klIntegral_pi`: the tensorization
  `klIntegral (Measure.pi μ) (Measure.pi ν) = ∑ i, klIntegral (μ i) (ν i)`, for probability
  measures `μ i` and finite measures `ν i` indexed by a finite type, and
  `ProbabilityTheory.klIntegral_pi_const`: its case of identical factors.

## Implementation notes

`ProbabilityTheory.eq_of_klIntegral_eq_zero` is a step of the proof of the example of the weakly
closed null on `ℕ` in `EValuesResearch/Results/Saturation.lean` (commit `83205cb`) in the paper
project `RemyDegenne/evalues_research`, stated for finite measures.
The scaling `ProbabilityTheory.klIntegral_smul_right` and the tensorization
`ProbabilityTheory.klIntegral_pi` are adapted from `EValuesResearch/Results/DesignConstants.lean`
(commit `cb8238f`) of the same project, where the tensorization is proved for the tables of a
design on a countable space.
`ProbabilityTheory.klIntegral_withDensity_rnDeriv`,
`ProbabilityTheory.klIntegral_map_of_eq_withDensity_comp` and
`ProbabilityTheory.klIntegral_map_of_le_eventuallyMeasurableSpace` are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/AbsolutelyContinuousPart.lean` and
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Comap.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the last two are for finite measures.
`ProbabilityTheory.klIntegral_restrict_right` is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Restrict.lean` at the same commit,
where the measures are finite and the set is measurable.
`ProbabilityTheory.eintegral_log_rnDeriv_div_eq_klIntegral_sub` is adapted from the lemma of the
same name in `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` of the
paper project `RemyDegenne/Larsson2025Numeraire` (commit `d4a60a9b6c32`).
-/

public section

open MeasureTheory InformationTheory Set

open scoped ENNReal

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ ν P Q : Measure Ω}

/-- A finite `klIntegral μ ν` gives `μ ≪ ν`. -/
theorem absolutelyContinuous_of_klIntegral_ne_top (h : klIntegral μ ν ≠ ⊤) : μ ≪ ν := by
  by_contra h_ac
  exact h (klIntegral_of_not_ac h_ac)

/-- A finite `klIntegral μ ν` gives the `μ`-integrability of the log-likelihood ratio. -/
theorem integrable_llr_of_klIntegral_ne_top (h : klIntegral μ ν ≠ ⊤) :
    Integrable (llr μ ν) μ := by
  by_contra h_int
  exact h (klIntegral_of_not_integrable h_int)

/-- `klIntegral μ ν` is a real number or `⊤`, never `⊥`. -/
theorem klIntegral_ne_bot (μ ν : Measure Ω) : klIntegral μ ν ≠ ⊥ := by
  by_cases h : μ ≪ ν ∧ Integrable (llr μ ν) μ
  · rw [klIntegral_of_ac_of_integrable h.1 h.2]
    exact EReal.coe_ne_bot _
  · rw [not_and_or] at h
    rcases h with h | h
    · rw [klIntegral_of_not_ac h]
      exact top_ne_bot
    · rw [klIntegral_of_not_integrable h]
      exact top_ne_bot

/-- The divergence from a σ-finite measure to itself is `0`. -/
@[simp]
theorem klIntegral_self (μ : Measure Ω) [SigmaFinite μ] : klIntegral μ μ = 0 := by
  have h := llr_self μ
  rw [klIntegral_of_ac_of_integrable Measure.AbsolutelyContinuous.rfl
    ((integrable_congr h).2 (integrable_zero _ _ _)), integral_congr_ae h]
  simp

/-- The divergence from a nonzero measure to the zero measure is `⊤`. -/
@[simp]
theorem klIntegral_zero_right [NeZero μ] : klIntegral μ 0 = ⊤ :=
  klIntegral_of_not_ac fun h ↦ NeZero.ne μ (Measure.absolutelyContinuous_zero_iff.1 h)

/-- The divergence from the point mass at `x` to a σ-finite measure `ν` is `-log (ν {x})`, infinite
when `ν {x} = 0`. -/
@[simp]
theorem klIntegral_dirac_left [MeasurableSingletonClass Ω] (x : Ω) (ν : Measure Ω)
    [SigmaFinite ν] : klIntegral (Measure.dirac x) ν = -ENNReal.log (ν {x}) := by
  by_cases hx : ν {x} = 0
  · rw [klIntegral_of_not_ac (Measure.dirac_absolutelyContinuous_iff.not_left.2 hx), hx]
    simp
  have hac : Measure.dirac x ≪ ν := Measure.dirac_absolutelyContinuous_iff.2 hx
  have h : (Measure.dirac x).rnDeriv ν x = (ν {x})⁻¹ := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hx measure_singleton_lt_top.ne]
    simp
  rw [klIntegral_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac,
    ENNReal.log_pos_real hx measure_singleton_lt_top.ne]
  simp [llr, h]

section KLIntegral

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- For finite measures with `μ ≪ ν`, `klIntegral μ ν` is the extended integral of the
log-likelihood ratio, also when that ratio is not integrable (both sides are then `⊤`). -/
theorem klIntegral_eq_eintegral_llr (h_ac : μ ≪ ν) :
    klIntegral μ ν = ∫ᵉ x, llr μ ν x ∂μ := by
  -- as in the proof of Statlib's `coe_klDiv_eq_eintegral_llr`
  by_cases h_int : Integrable (llr μ ν) μ
  · rw [klIntegral_of_ac_of_integrable h_ac h_int, eintegral_eq_integral h_int]
  rw [klIntegral_of_not_integrable h_int, eq_comm]
  by_contra h_ne_top
  -- the negative part of `llr μ ν` has finite integral, hence its positive part does not
  refine h_int ?_
  simpa using (integrable_toReal_iff_eintegral_ne_bot_and_ne_top
    (f := fun x ↦ (llr μ ν x : EReal)) (by fun_prop) (ae_of_all _ fun _ ↦ EReal.coe_ne_bot _)
    (ae_of_all _ fun _ ↦ EReal.coe_ne_top _)).mpr ⟨eintegral_llr_ne_bot h_ac, h_ne_top⟩

/-- For finite measures with `μ ≪ ν`, `klIntegral μ ν` is the expected logarithm under `μ` of the
likelihood ratio `μ.rnDeriv ν`. -/
theorem klIntegral_eq_eintegral_log_rnDeriv (h_ac : μ ≪ ν) :
    klIntegral μ ν = ∫ᵉ x, ENNReal.log (μ.rnDeriv ν x) ∂μ := by
  rw [klIntegral_eq_eintegral_llr h_ac]
  exact eintegral_congr_ae (coe_llr_ae_eq_log_rnDeriv h_ac)

/-- `klIntegral` is Mathlib's `klDiv` corrected by the masses:
`klDiv μ ν = klIntegral μ ν + ν univ - μ univ`. No absolute continuity or integrability is needed:
when one fails, both sides are `⊤`. -/
theorem coe_klDiv_eq_klIntegral_add_sub :
    (klDiv μ ν : EReal) = klIntegral μ ν + ν.real univ - μ.real univ := by
  by_cases h_ac : μ ≪ ν
  · rw [coe_klDiv_eq_eintegral_llr h_ac, klIntegral_eq_eintegral_llr h_ac]
  rw [klDiv_of_not_ac h_ac, klIntegral_of_not_ac h_ac, EReal.coe_ennreal_top, EReal.top_add_coe,
    EReal.top_sub_coe]

/-- `klIntegral` is Mathlib's `klDiv` corrected by the masses:
`klIntegral μ ν = klDiv μ ν + μ univ - ν univ`. -/
theorem klIntegral_eq_klDiv_add_sub :
    klIntegral μ ν = klDiv μ ν + μ.real univ - ν.real univ := by
  by_cases h : μ ≪ ν ∧ Integrable (llr μ ν) μ
  · rw [klIntegral_of_ac_of_integrable h.1 h.2, klDiv_of_ac_of_integrable h.1 h.2,
      EReal.coe_ennreal_ofReal, max_eq_left (integral_llr_add_sub_measure_univ_nonneg h.1 h.2)]
    norm_cast
    ring
  have h_top : klIntegral μ ν = ⊤ := by
    by_cases h_ac : μ ≪ ν
    · exact klIntegral_of_not_integrable fun h_int ↦ h ⟨h_ac, h_int⟩
    · exact klIntegral_of_not_ac h_ac
  rw [h_top, klDiv_eq_top_iff.2 fun h₁ h₂ ↦ h ⟨h₁, h₂⟩, EReal.coe_ennreal_top, EReal.top_add_coe,
    EReal.top_sub_coe]

/-- `klIntegral μ ν` is Mathlib's `klDiv μ ν` plus the real number `μ univ - ν univ`. -/
theorem klIntegral_eq_klDiv_add_coe_sub :
    klIntegral μ ν = klDiv μ ν + ((μ.real univ - ν.real univ : ℝ) : EReal) := by
  rw [klIntegral_eq_klDiv_add_sub, add_sub_assoc, ← EReal.coe_sub]

/-- `klIntegral μ ν` is at least the difference of the masses `μ univ - ν univ`. -/
theorem measureReal_univ_sub_le_klIntegral :
    ((μ.real univ - ν.real univ : ℝ) : EReal) ≤ klIntegral μ ν := by
  -- `klDiv μ ν` is nonnegative
  rw [klIntegral_eq_klDiv_add_coe_sub]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- `klIntegral μ ν` is nonnegative when `ν` has mass at most that of `μ`, in particular for a
probability measure `μ` and a measure `ν` of mass at most one. -/
theorem klIntegral_nonneg (h : ν univ ≤ μ univ) : 0 ≤ klIntegral μ ν := by
  refine le_trans ?_ measureReal_univ_sub_le_klIntegral
  rw [EReal.coe_nonneg, sub_nonneg]
  exact ENNReal.toReal_mono (measure_ne_top μ univ) h

/-- For finite measures with `ν univ ≤ μ univ`, a zero divergence `klIntegral μ ν` forces
`μ = ν`. -/
theorem eq_of_klIntegral_eq_zero (h : ν univ ≤ μ univ) (h0 : klIntegral μ ν = 0) : μ = ν := by
  refine klDiv_eq_zero_iff.1 ?_
  -- `klDiv μ ν` is the difference of the masses, which is not positive
  have h1 := coe_klDiv_eq_klIntegral_add_sub (μ := μ) (ν := ν)
  rw [h0, zero_add, ← EReal.coe_sub] at h1
  have h2 : (klDiv μ ν : EReal) ≤ 0 := by
    rw [h1, EReal.coe_nonpos, sub_nonpos]
    exact ENNReal.toReal_mono (measure_ne_top μ univ) h
  exact_mod_cast le_antisymm h2 (EReal.coe_ennreal_nonneg _)

/-- An inequality `t * klDiv μ ξ ≤ klDiv ν ξ + δ` between relative entropies to a finite measure
`ξ`, with `0 ≤ t ≤ 1` and `0 ≤ δ`, implies the same inequality for `klIntegral`, for finite measures
with `ξ univ ≤ μ univ ≤ ν univ`: in particular for probability measures `μ` and `ν` and a measure
`ξ` of mass at most one. -/
theorem mul_klIntegral_le_klIntegral_add_of_mul_klDiv_le {ξ : Measure Ω} [IsFiniteMeasure ξ]
    (hξ : ξ univ ≤ μ univ) (hμν : μ univ ≤ ν univ) {t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hδ : 0 ≤ δ) (h : ENNReal.ofReal t * klDiv μ ξ ≤ klDiv ν ξ + ENNReal.ofReal δ) :
    t * klIntegral μ ξ ≤ klIntegral ν ξ + δ := by
  have hξ' : ξ.real univ ≤ μ.real univ := ENNReal.toReal_mono (measure_ne_top _ _) hξ
  have hμν' : μ.real univ ≤ ν.real univ := ENNReal.toReal_mono (measure_ne_top _ _) hμν
  have h' : (t : EReal) * klDiv μ ξ ≤ klDiv ν ξ + δ := by
    simpa [ht0, hδ] using EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  rw [klIntegral_eq_klDiv_add_coe_sub, klIntegral_eq_klDiv_add_coe_sub,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht0) (EReal.coe_ne_top t),
    add_right_comm]
  -- the differences of the masses satisfy `t (μ univ - ξ univ) ≤ ν univ - ξ univ`
  refine add_le_add h' ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  nlinarith

/-- **Data processing** for `klIntegral` along a measurable map. -/
theorem klIntegral_map_le {g : Ω → Ω'} (hg : Measurable g) :
    klIntegral (μ.map g) (ν.map g) ≤ klIntegral μ ν := by
  have hreal (ρ : Measure Ω) : (ρ.map g).real univ = ρ.real univ := by
    simp [map_measureReal_apply hg .univ]
  rw [klIntegral_eq_klDiv_add_sub, klIntegral_eq_klDiv_add_sub, hreal, hreal]
  exact EReal.sub_le_sub (add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (klDiv_map_le μ ν hg)) _) le_rfl

/-- **Data processing between two functions of an observation.** Let `g` be a measurable map to a
countable space with measurable singletons, and `f` a function of `g`: `f x = f y` whenever
`g x = g y`. For finite measures `μ` and `ν`, the divergence between the images by `f` is at most
the one between the images by `g`. -/
theorem klIntegral_map_le_klIntegral_map_of_factorsThrough {Ω'' : Type*} [MeasurableSpace Ω'']
    [Countable Ω'] [MeasurableSingletonClass Ω'] {f : Ω → Ω''} {g : Ω → Ω'} (hg : Measurable g)
    (hfg : f.FactorsThrough g) :
    klIntegral (μ.map f) (ν.map f) ≤ klIntegral (μ.map g) (ν.map g) := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x⟩⟩
  · simp [μ.eq_zero_of_isEmpty, ν.eq_zero_of_isEmpty, klIntegral_self]
  have : Nonempty Ω'' := ⟨f x⟩
  obtain ⟨h, rfl⟩ := (Function.factorsThrough_iff f).1 hfg
  have hh : Measurable h := measurable_of_countable h
  rw [← Measure.map_map hh hg, ← Measure.map_map hh hg]
  exact klIntegral_map_le hh

/-- **The variational lower bound for `klIntegral`**: for finite measures `μ` and `ν` and a
function `f` integrable under `μ` with `exp ∘ f` integrable under `ν`,
`∫ f dμ - ∫ exp f dν + μ univ ≤ klIntegral μ ν`. It is Tau Ceti's lower bound for `klDiv`
(`TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv`), corrected by the masses. -/
theorem integral_sub_integral_exp_add_le_klIntegral {f : Ω → ℝ} (hf : Integrable f μ)
    (hef : Integrable (fun x ↦ Real.exp (f x)) ν) :
    ((∫ x, f x ∂μ - ∫ x, Real.exp (f x) ∂ν + μ.real univ : ℝ) : EReal) ≤ klIntegral μ ν := by
  have h := TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf hef
  rw [integral_sub hef (integrable_const 1), integral_const, smul_eq_mul, mul_one] at h
  rw [klIntegral_eq_klDiv_add_sub]
  rcases eq_or_ne (klDiv μ ν) ∞ with hK | hK
  · rw [hK, EReal.coe_ennreal_top, EReal.top_add_coe, EReal.top_sub_coe]
    exact le_top
  rw [← ENNReal.ofReal_toReal hK, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
  rw [← ENNReal.ofReal_toReal hK, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

variable (μ ν) in
/-- **The variational formula for `klIntegral`**: for finite measures `μ` and `ν`,
`klIntegral μ ν` is the supremum of `∫ f dμ - ∫ exp f dν + μ univ` over the bounded measurable
functions `f`. It is Tau Ceti's variational formula for `klDiv`
(`TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one`), corrected by the masses. -/
theorem klIntegral_eq_iSup_integral_sub_integral_exp_add :
    klIntegral μ ν = ⨆ (f : Ω → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
      ((∫ x, f x ∂μ - ∫ x, Real.exp (f x) ∂ν + μ.real univ : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦
    integral_sub_integral_exp_add_le_klIntegral (LMLExplore.integrable_of_abs_le hf hC μ)
      (LMLExplore.integrable_exp_of_abs_le hf hC _))
  rw [klIntegral_eq_klDiv_add_sub, TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  set Y := ⨆ (f : Ω → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (Real.exp (f x) - 1) ∂ν) with hY
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hc not_top_lt
  | coe t =>
    obtain ⟨g, hg, N, hgN, htg⟩ : ∃ g : Ω → ℝ, Measurable g ∧ ∃ N, (∀ x, |g x| ≤ N) ∧
        t < ∫ x, g x ∂μ - ∫ x, Real.exp (g x) ∂ν + μ.real univ := by
      by_cases ht : t - μ.real univ + ν.real univ < 0
      · refine ⟨fun _ ↦ 0, measurable_const, 0, fun _ ↦ by simp, ?_⟩
        simp only [integral_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
        linarith
      replace ht := not_lt.1 ht
      have hlt : ENNReal.ofReal (t - μ.real univ + ν.real univ) < Y := by
        rcases eq_or_ne Y ⊤ with hYt | hYt
        · rw [hYt]
          exact ENNReal.ofReal_lt_top
        rw [ENNReal.ofReal_lt_iff_lt_toReal ht hYt]
        rw [← EReal.coe_ennreal_toReal hYt] at hc
        have hc' : ((t : ℝ) : EReal) < ((Y.toReal + μ.real univ - ν.real univ : ℝ) : EReal) := by
          rw [EReal.coe_sub, EReal.coe_add]
          exact hc
        rw [EReal.coe_lt_coe_iff] at hc'
        linarith
      obtain ⟨f, hlt₁⟩ := lt_iSup_iff.1 hlt
      obtain ⟨hf, hlt₂⟩ := lt_iSup_iff.1 hlt₁
      obtain ⟨⟨C, hC⟩, hlt₃⟩ := lt_iSup_iff.1 hlt₂
      refine ⟨f, hf, C, hC, ?_⟩
      have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 hlt₃
      rw [integral_sub (LMLExplore.integrable_exp_of_abs_le hf hC _) (integrable_const 1),
        integral_const, smul_eq_mul, mul_one] at h
      linarith
    exact (EReal.coe_le_coe_iff.2 htg.le).trans
      (le_iSup₂_of_le g hg (le_iSup_of_le ⟨N, hgN⟩ le_rfl))

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- `klIntegral μ ν` is antitone in `ν`: for an s-finite measure `μ`, a larger finite reference
measure gives a smaller divergence. -/
theorem klIntegral_anti_right {ν' : Measure Ω} [SFinite μ] [IsFiniteMeasure ν'] (h : ν ≤ ν') :
    klIntegral μ ν' ≤ klIntegral μ ν := by
  rcases eq_or_ne (klIntegral μ ν) ⊤ with h_top | h_top
  · rw [h_top]
    exact le_top
  have h_ac : μ ≪ ν := absolutelyContinuous_of_klIntegral_ne_top h_top
  have h_ac' : μ ≪ ν' := h_ac.trans h.absolutelyContinuous
  have h_int : Integrable (llr μ ν) μ := integrable_llr_of_klIntegral_ne_top h_top
  have h_le : llr μ ν' ≤ᵐ[μ] llr μ ν := llr_anti_right h_ac h
  have h_int' : Integrable (llr μ ν') μ := integrable_llr_of_ae_le h_ac' h_int h_le
  rw [klIntegral_of_ac_of_integrable h_ac' h_int', klIntegral_of_ac_of_integrable h_ac h_int]
  exact EReal.coe_le_coe_iff.2 (integral_mono_ae h_int' h_int h_le)

omit [IsFiniteMeasure ν] in
/-- Multiplying the reference measure by a constant `c ∈ (0, ∞)` subtracts `log c * μ univ` from
the divergence: `klIntegral μ (c • ν) = klIntegral μ ν - log c * μ univ`. -/
theorem klIntegral_smul_right [SigmaFinite ν] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    klIntegral μ (c • ν) = klIntegral μ ν - ((Real.log c.toReal * μ.real univ : ℝ) : EReal) := by
  have : SigmaFinite (ν.withDensity fun _ ↦ c) := .withDensity_of_ne_top' fun _ ↦ hc
  rw [← withDensity_const, klIntegral_withDensity_right aemeasurable_const
    (ae_of_all _ fun _ ↦ hc0) (integrable_const _)]
  simp [mul_comm]

end KLIntegral

/-- The divergence from `Q` to a multiple `c • Q` of itself: `klIntegral Q (c • Q)` is
`-log c * Q univ`. -/
theorem klIntegral_smul_right_self [IsFiniteMeasure Q] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    klIntegral Q (c • Q) = ((-Real.log c.toReal * Q.real univ : ℝ) : EReal) := by
  rw [klIntegral_smul_right hc0 hc, klIntegral_self, zero_sub]
  rw [← EReal.coe_neg, neg_mul]

/-- The divergence from a probability measure `Q` to a finite multiple `c • Q` of itself is
`log (1 / c)`. It is infinite for `c = 0`. -/
theorem klIntegral_smul_right_self_eq_log_inv [IsProbabilityMeasure Q] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    klIntegral Q (c • Q) = ENNReal.log c⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [klIntegral_smul_right_self hc0 hc, ENNReal.log_inv, ENNReal.log_pos_real hc0 hc]
  simp

/-- **The divergence only sees the part of the reference measure that is not singular.** For an
s-finite measure `μ` and σ-finite measures `ν` and `ν'` with `μ ⟂ₘ ν'`, the divergence to `ν + ν'`
is the divergence to `ν`. -/
theorem klIntegral_add_right_of_mutuallySingular {ν' : Measure Ω} [SFinite μ] [SigmaFinite ν]
    [SigmaFinite ν'] (h : μ ⟂ₘ ν') : klIntegral μ (ν + ν') = klIntegral μ ν := by
  by_cases h_ac : μ ≪ ν
  swap
  · rw [klIntegral_of_not_ac h_ac, klIntegral_of_not_ac fun h' ↦ h_ac
      (Measure.absolutelyContinuous_of_add_of_mutuallySingular h' h)]
  have h_llr : llr μ (ν + ν') =ᵐ[μ] llr μ ν := by
    filter_upwards [Measure.rnDeriv_add_right_of_mutuallySingular_left h_ac h] with x hx
    simp only [llr_def, hx]
  by_cases h_int : Integrable (llr μ ν) μ
  · rw [klIntegral_of_ac_of_integrable h_ac h_int, klIntegral_of_ac_of_integrable
      (h_ac.add_right ν') ((integrable_congr h_llr).2 h_int), integral_congr_ae h_llr]
  · rw [klIntegral_of_not_integrable h_int,
      klIntegral_of_not_integrable ((integrable_congr h_llr).not.2 h_int)]

/-- **The divergence only sees the absolutely continuous part of the reference measure.** For an
s-finite measure `μ`, a σ-finite measure `ν` and a measure `ρ` that dominates `μ` and with respect
to which `ν` has a Lebesgue decomposition (always, for a σ-finite `ρ`), the divergence from `μ` to
the part `ρ.withDensity (ν.rnDeriv ρ)` of `ν` that is absolutely continuous with respect to `ρ` is
the divergence from `μ` to `ν`. -/
theorem klIntegral_withDensity_rnDeriv {ρ : Measure Ω} [SFinite μ] [SigmaFinite ν]
    [ν.HaveLebesgueDecomposition ρ] (hμ : μ ≪ ρ) :
    klIntegral μ (ρ.withDensity (ν.rnDeriv ρ)) = klIntegral μ ν := by
  have h_sing : μ ⟂ₘ ν.singularPart ρ :=
    ((ν.mutuallySingular_singularPart ρ).mono_ac .rfl hμ).symm
  rw [← klIntegral_add_right_of_mutuallySingular h_sing, ν.rnDeriv_add_singularPart ρ]

/-- **The divergence only sees the reference measure on a set that carries `μ`.** For an s-finite
measure `μ`, a σ-finite measure `ν` and a set `s` with `μ sᶜ = 0`, the divergence from `μ` to the
restriction of `ν` to `s` is the divergence from `μ` to `ν`. The set `s` need not be measurable. -/
theorem klIntegral_restrict_right [SFinite μ] [SigmaFinite ν] {s : Set Ω} (hs : μ sᶜ = 0) :
    klIntegral μ (ν.restrict s) = klIntegral μ ν := by
  rw [← Measure.restrict_toMeasurable_of_sfinite s]
  have ht := measurableSet_toMeasurable ν s
  have h_sing : μ ⟂ₘ ν.restrict (toMeasurable ν s)ᶜ :=
    ⟨(toMeasurable ν s)ᶜ, ht.compl,
      measure_mono_null (compl_subset_compl.2 (subset_toMeasurable ν s)) hs, by
      rw [Measure.restrict_apply ht.compl.compl, compl_inter_self, measure_empty]⟩
  rw [← klIntegral_add_right_of_mutuallySingular h_sing, Measure.restrict_add_restrict_compl ht]

/-- **The divergence along a sufficient statistic.** If `μ` has density `h ∘ g` with respect to `ν`,
for measurable functions `g` and `h`, and the image of `ν` by `g` is σ-finite, then the divergence
between the images by `g` is the divergence between `μ` and `ν`. This is the form for `klIntegral`
of `InformationTheory.klDiv_map_of_eq_withDensity_comp`, which is for finite measures. -/
theorem klIntegral_map_of_eq_withDensity_comp {h : Ω' → ℝ≥0∞} (hh : Measurable h) {g : Ω → Ω'}
    (hg : Measurable g) [SigmaFinite (ν.map g)] (hμ : μ = ν.withDensity (h ∘ g)) :
    klIntegral (μ.map g) (ν.map g) = klIntegral μ ν := by
  have : SigmaFinite ν := .of_map ν hg.aemeasurable inferInstance
  have h_ac : μ ≪ ν := by
    rw [hμ]
    exact withDensity_absolutelyContinuous ν (h ∘ g)
  have hd : μ.rnDeriv ν =ᵐ[ν] h ∘ g := by
    rw [hμ]
    exact Measure.rnDeriv_withDensity ν (hh.comp hg)
  have hd_map : (μ.map g).rnDeriv (ν.map g) =ᵐ[ν.map g] h := by
    rw [hμ, Measure.map_withDensity_comp hg.aemeasurable hh.aemeasurable]
    exact Measure.rnDeriv_withDensity (ν.map g) hh
  have h_llr : (fun x ↦ llr (μ.map g) (ν.map g) (g x)) =ᵐ[μ] llr μ ν := by
    filter_upwards [h_ac.ae_le hd, h_ac.ae_le (ae_of_ae_map hg.aemeasurable hd_map)] with x h1 h2
    simp only [llr_def, h1, h2, Function.comp_apply]
  have h_meas : AEStronglyMeasurable (llr (μ.map g) (ν.map g)) (μ.map g) :=
    (measurable_llr _ _).aestronglyMeasurable
  have h_iff : Integrable (llr (μ.map g) (ν.map g)) (μ.map g) ↔ Integrable (llr μ ν) μ :=
    (integrable_map_measure h_meas hg.aemeasurable).trans (integrable_congr h_llr)
  by_cases h_int : Integrable (llr μ ν) μ
  · rw [klIntegral_of_ac_of_integrable h_ac h_int, klIntegral_of_ac_of_integrable (h_ac.map hg)
      (h_iff.2 h_int), integral_map hg.aemeasurable h_meas, integral_congr_ae h_llr]
  · rw [klIntegral_of_not_integrable h_int, klIntegral_of_not_integrable (h_iff.not.2 h_int)]

/-- **The divergence along a map that generates the σ-algebra up to null sets.** Let `g` be a
measurable map and `ρ` a measure such that every measurable set is equal, up to a `ρ`-null set, to
the preimage by `g` of a measurable set. Then the divergence from an s-finite measure `μ ≪ ρ` to a
σ-finite measure `ν ≪ ρ` is the divergence between their images by `g`: there is equality in the
data processing inequality `ProbabilityTheory.klIntegral_map_le`. -/
theorem klIntegral_map_of_le_eventuallyMeasurableSpace {ρ : Measure Ω} [SFinite μ] [SigmaFinite ν]
    {g : Ω → Ω'} (hg : Measurable g) (hgen : mΩ ≤ eventuallyMeasurableSpace (mΩ'.comap g) (ae ρ))
    (hμ : μ ≪ ρ) (hν : ν ≪ ρ) : klIntegral (μ.map g) (ν.map g) = klIntegral μ ν := by
  by_cases h_ac : μ ≪ ν
  · -- the density of `μ` with respect to `ν` is almost everywhere a function of `g`
    have hgenν : mΩ ≤ eventuallyMeasurableSpace (mΩ'.comap g) (ae ν) :=
      hgen.trans (eventuallyMeasurableSpace_anti_right hν.ae_le)
    have := hg.sigmaFinite_map_of_le_eventuallyMeasurableSpace hgenν
    obtain ⟨h, hh, hdh⟩ := (μ.measurable_rnDeriv ν).aestronglyMeasurable
      |>.exists_ae_eq_comp_of_le_eventuallyMeasurableSpace hgenν
    refine klIntegral_map_of_eq_withDensity_comp hh.measurable hg ?_
    rw [← withDensity_congr_ae hdh, Measure.withDensity_rnDeriv_eq μ ν h_ac]
  · -- a `ν`-null set that `μ` charges is, up to a null set, the preimage of such a set
    rw [klIntegral_of_not_ac h_ac, klIntegral_of_not_ac]
    refine fun h_map ↦ h_ac (.mk fun A hA hνA ↦ ?_)
    obtain ⟨B, hB, hAB⟩ := measurableSet_eventuallyMeasurableSpace_comap_iff.1 (hgen A hA)
    rw [measure_congr (hμ.ae_le hAB), ← Measure.map_apply hg hB]
    exact h_map (by rw [Measure.map_apply hg hB, ← measure_congr (hν.ae_le hAB), hνA])

/-- **The divergence along a map that generates the σ-algebra**: if every measurable set is the
preimage by the measurable map `g` of a measurable set, then the divergence from an s-finite measure
`μ` to a σ-finite measure `ν` is the divergence between their images by `g`. This is the case of a
measurable embedding, by `MeasurableEmbedding.comap_eq`. -/
theorem klIntegral_map_of_le_comap [SFinite μ] [SigmaFinite ν] {g : Ω → Ω'} (hg : Measurable g)
    (hgen : mΩ ≤ mΩ'.comap g) : klIntegral (μ.map g) (ν.map g) = klIntegral μ ν :=
  klIntegral_map_of_le_eventuallyMeasurableSpace (ρ := μ + ν) hg
    (hgen.trans le_eventuallyMeasurableSpace) (Measure.AbsolutelyContinuous.rfl.add_right ν)
    (add_comm ν μ ▸ Measure.AbsolutelyContinuous.rfl.add_right μ)

/-- **Differences of relative entropies.** For finite measures `Q`, `P` and `P'` with `Q ≪ P'`
and `klIntegral Q P` finite, and densities `p` and `p'` of `P` and `P'` with respect to a
σ-finite measure `μ` that dominates them, the expected logarithm of `p' / p` under `Q` is
`klIntegral Q P - klIntegral Q P'`. -/
theorem eintegral_log_rnDeriv_div_eq_klIntegral_sub {P' : Measure Ω} [IsFiniteMeasure Q]
    [IsFiniteMeasure P] [IsFiniteMeasure P'] [SigmaFinite μ] (hPμ : P ≪ μ) (hP'μ : P' ≪ μ)
    (hQP' : Q ≪ P') (hKL : klIntegral Q P ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / P.rnDeriv μ ω) ∂Q = klIntegral Q P - klIntegral Q P' := by
  have hQP : Q ≪ P := absolutelyContinuous_of_klIntegral_ne_top hKL
  have hQμ : Q ≪ μ := hQP.trans hPμ
  have h_bot : ∫ᵉ ω, ENNReal.log (Q.rnDeriv P' ω) ∂Q ≠ ⊥ := by
    rw [← klIntegral_eq_eintegral_log_rnDeriv hQP']
    exact klIntegral_ne_bot Q P'
  rw [klIntegral_eq_eintegral_log_rnDeriv hQP] at hKL ⊢
  rw [klIntegral_eq_eintegral_log_rnDeriv hQP', ← eintegral_sub (by fun_prop) (by fun_prop)
    (eintegrable_of_eintegral_ne_bot h_bot) (.inl hKL) (.inr h_bot)]
  -- `Q`-almost surely, `dQ/dP = q / p` and `dQ/dP' = q / p'` with `q`, `p` and `p'` positive and
  -- finite, so that both sides are `log p' - log p`
  refine eintegral_congr_ae ?_
  filter_upwards [hQP.ae_le (Measure.rnDeriv_eq_div hQμ hPμ),
    hQP'.ae_le (Measure.rnDeriv_eq_div hQμ hP'μ), Measure.rnDeriv_pos hQμ,
    hQμ.ae_le (Measure.rnDeriv_ne_top Q μ), hQP.ae_le (Measure.rnDeriv_pos hPμ),
    hQμ.ae_le (Measure.rnDeriv_ne_top P μ), hQP'.ae_le (Measure.rnDeriv_pos hP'μ),
    hQμ.ae_le (Measure.rnDeriv_ne_top P' μ)] with ω h1 h2 hq0 hq hp0 hp hp'0 hp'
  rw [h1, h2, ENNReal.log_div, ENNReal.log_div, ENNReal.log_div,
    ENNReal.log_pos_real hq0.ne' hq, ENNReal.log_pos_real hp0.ne' hp,
    ENNReal.log_pos_real hp'0.ne' hp']
  norm_cast
  ring

/-- If a finite measure `ν'` is at least `c • ν` for a measure `ν` and a finite `c`, the divergence
from a probability measure `μ` to `ν'` is at most the divergence to `ν` plus `log (1 / c)`. The
bound is infinite for `c = 0`. -/
theorem klIntegral_le_add_log_inv_of_smul_le {ν' : Measure Ω} [IsProbabilityMeasure μ]
    [IsFiniteMeasure ν'] {c : ℝ≥0∞} (hc : c ≠ ∞) (h : c • ν ≤ ν') :
    klIntegral μ ν' ≤ klIntegral μ ν + ENNReal.log c⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [EReal.add_top_of_ne_bot (klIntegral_ne_bot μ ν)]
  have : IsFiniteMeasure ν := ⟨ENNReal.lt_top_of_mul_ne_top_right
    (ne_top_of_le_ne_top (measure_ne_top ν' univ) (by simpa using h univ)) hc0⟩
  refine (klIntegral_anti_right h).trans_eq ?_
  rw [klIntegral_smul_right hc0 hc, ENNReal.log_inv, ENNReal.log_pos_real hc0 hc]
  simp [sub_eq_add_neg]

/-- The divergence from a probability measure `μ` to a finite measure that is at least `c • μ` is at
most `log (1 / c)`. The bound is infinite for `c = 0`. -/
theorem klIntegral_le_log_inv_of_smul_le [IsProbabilityMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0∞}
    (h : c • μ ≤ ν) : klIntegral μ ν ≤ ENNReal.log c⁻¹ := by
  have hc : c ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top ν univ) (by simpa using h univ)
  simpa using klIntegral_le_add_log_inv_of_smul_le (μ := μ) hc h

/-- **Tensorization of `klIntegral`.** For probability measures `μ i` and finite measures `ν i`
indexed by a finite type, the divergence between the products is the sum of the divergences,
`klIntegral (Measure.pi μ) (Measure.pi ν) = ∑ i, klIntegral (μ i) (ν i)`. -/
theorem klIntegral_pi {ι : Type*} [Fintype ι] {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    klIntegral (Measure.pi μ) (Measure.pi ν) = ∑ i, klIntegral (μ i) (ν i) := by
  classical
  by_cases h0 : ∃ i, ν i = 0
  · -- a factor `ν i` is zero, and both sides are `⊤`
    obtain ⟨i, hi⟩ := h0
    rw [Measure.pi_eq_zero_of_eq_zero hi, klIntegral_zero_right,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, klIntegral_zero_right,
      EReal.top_add_of_ne_bot]
    exact EReal.sum_ne_bot.2 fun j _ ↦ klIntegral_ne_bot _ _
  simp only [not_exists] at h0
  -- write `ν i = c i • P i` with a probability measure `P i`
  set c : ι → ℝ≥0∞ := fun i ↦ ν i univ
  have hc0 (i : ι) : c i ≠ 0 := by simpa [c] using h0 i
  have hc (i : ι) : c i ≠ ∞ := measure_ne_top _ _
  set P : ∀ i, Measure (X i) := fun i ↦ (c i)⁻¹ • ν i
  have hP (i : ι) : IsProbabilityMeasure (P i) :=
    ⟨by simp [P, c, ENNReal.inv_mul_cancel (hc0 i) (hc i)]⟩
  have hνP (i : ι) : ν i = c i • P i := by
    simp only [P, smul_smul, ENNReal.mul_inv_cancel (hc0 i) (hc i), one_smul]
  have hpi : Measure.pi ν = (∏ i, c i) • Measure.pi P := by
    rw [← Measure.pi_smul_of_ne_top hc]
    exact congrArg Measure.pi (funext hνP)
  -- `klIntegral (μ i) (c i • P i) = klDiv (μ i) (P i) - log (c i)`, also for the products
  have hlog : -Real.log (∏ i, c i).toReal = ∑ i, -Real.log (c i).toReal := by
    rw [ENNReal.toReal_prod, Real.log_prod fun i _ ↦ ENNReal.toReal_ne_zero.2 ⟨hc0 i, hc i⟩,
      Finset.sum_neg_distrib]
  calc klIntegral (Measure.pi μ) (Measure.pi ν)
  _ = klIntegral (Measure.pi μ) (Measure.pi P) - ((Real.log (∏ i, c i).toReal : ℝ) : EReal) := by
    rw [hpi, klIntegral_smul_right (Finset.prod_ne_zero_iff.2 fun i _ ↦ hc0 i)
      (ENNReal.prod_ne_top fun i _ ↦ hc i), probReal_univ, mul_one]
  _ = ((klDiv (Measure.pi μ) (Measure.pi P) : ℝ≥0∞) : EReal) +
      ((∑ i, -Real.log (c i).toReal : ℝ) : EReal) := by
    rw [klIntegral_eq_klDiv (by simp), sub_eq_add_neg, ← EReal.coe_neg, hlog]
  _ = ∑ i, (((klDiv (μ i) (P i) : ℝ≥0∞) : EReal) + ((-Real.log (c i).toReal : ℝ) : EReal)) := by
    rw [klDiv_pi, Finset.sum_add_distrib, EReal.coe_finsetSum, EReal.coe_ennreal_finsetSum]
  _ = ∑ i, klIntegral (μ i) (ν i) := Finset.sum_congr rfl fun i _ ↦ by
    rw [hνP i, klIntegral_smul_right (hc0 i) (hc i), klIntegral_eq_klDiv (by simp), sub_eq_add_neg]
    simp

/-- **Tensorization of `klIntegral` for identical factors.** For a probability measure `μ` and a
finite measure `ν`, the divergence between their products indexed by a finite type `ι` is
`Fintype.card ι` times `klIntegral μ ν`. -/
theorem klIntegral_pi_const {ι : Type*} [Fintype ι] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsFiniteMeasure ν] :
    klIntegral (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ ν) =
      Fintype.card ι * klIntegral μ ν := by
  simp [klIntegral_pi, EReal.nsmul_eq_mul]

end ProbabilityTheory
