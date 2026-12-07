/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Basic
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Statlib.EValues.Product
public import Statlib.EValues.RIPr
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.EValues.DPI
import LMLExplore.EValues.EVariable
import LMLExplore.InformationTheory.KullbackLeibler.Domination
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Statlib.Divergence.KullbackLeibler.CondKL
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Kernel
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.EIntegral
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The smallest relative entropy to a null and the largest e-power

For a measure `Q` and a null `S : Set (Measure Ω)`, this file defines the two sides of Statlib's
duality between e-variables and relative entropies:

* `klInf Q S := ⨅ P ∈ S, klIntegral Q P`, the smallest relative entropy from `Q` to the null;
* `maxEPower Q S := maxUtility Q S logUtility`, the largest expected logarithm under `Q` of an
  e-variable for `S`.

Both are `EReal`-valued. The divergence is Statlib's `klIntegral Q P = ∫ log (dQ/dP) dQ`, not
Mathlib's `klDiv`. The two agree for measures of equal mass. On measures of different masses,
`klDiv Q P = klIntegral Q P + P univ - Q univ`, and only `klIntegral` is the divergence that the
duality produces. An effective null has sub-probability members, so the duality needs it there.
For `S = {c • Q}` with `0 < c < 1`, the largest e-power is `-log c`, while `klDiv Q (c • Q)` is
`-log c + c - 1`, which is smaller (`coe_klDiv_smul_right_self_lt_maxEPower`). So the weak duality
`maxEPower Q S ≤ klInf Q S` fails when `klDiv` replaces `klIntegral`.

Both definitions are prototyped in `notes/book/Suggested.lean` of the paper project
`RemyDegenne/evalues_research` (commit `88fb487`), where `klInf` is `ℝ≥0∞`-valued and uses `klDiv`.
The tensorization `ProbabilityTheory.klInf_pi_sampleNull` is adapted from the proof of
`bipolarRate_le_seqTauEnvelope` in `EValuesResearch/Results/Envelopes.lean` (commit `83205cb`) of
the same project.
The partition formula `ProbabilityTheory.maxEPower_eq_iSup_maxEPower_map`, the upper bound in the
partition formula for the bipolar rate (`ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map`)
[DS26, Theorem 4.16], is adapted from `eintegral_log_le_iSup_iInf_klDiv_map` of
`EValuesResearch/Results/PartitionRate.lean` (commit `83205cb`) of the same project, rewritten on
the API of LMLExplore: the source bounds the expected logarithm of one e-variable for a null of
probability measures by the supremum of the smallest relative entropies to the images, and the
statement here is the equality for the largest e-powers of the images, for a null of measures of
mass at most one.

A finite `klIntegral Q P` transfers logarithmic integrability from `P` to `Q`
[EVR26, Note 20, Corollary]. For a probability measure `Q` and a measure `P` of mass at most one,
the function `(1 + |f|) / (1 + ∫ |f| ∂P)` is an e-variable for `{P}`, so its expected logarithm
under `Q`, which is at least `∫ log⁺ |f| ∂Q - log (1 + ∫ |f| ∂P)`, is at most
`maxEPower Q {P} = klIntegral Q P`. Finite measures are first normalized into probability
measures, with Mathlib's `llr_smul_left` and `llr_smul_right`. The function `f` need not be
measurable: it is almost everywhere equal under `P`, hence under `Q`, to a measurable function.
The statement and its proof are adapted from the Lean library `EValuesResearch` of the paper
project `RemyDegenne/evalues_research`, which formalizes the corollary of [EVR26, Note 20].

Multiplying the reference measure by a constant `c ∈ (0, ∞)` shifts `klIntegral` by
`-log c * μ univ` (`ProbabilityTheory.klIntegral_smul_right`). Writing finite measures as multiples
of probability measures, this turns Statlib's tensorization of `klDiv` (`klDiv_pi`) into the
tensorization of `klIntegral` for products of probability measures against products of finite
measures (`ProbabilityTheory.klIntegral_pi`), with no correction for the masses. The scaling is
adapted from `EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) of the same project,
where the tensorization is proved for the tables of a design on a countable space.

## Main definitions

* `ProbabilityTheory.klInf Q S`: the smallest relative entropy `klIntegral Q P` over `P ∈ S`.
* `ProbabilityTheory.maxEPower Q S`: the largest expected logarithm of an e-variable for `S`
  under `Q`.

## Main statements

* `ProbabilityTheory.coe_klDiv_eq_klIntegral_add_sub`: for finite measures,
  `klDiv μ ν = klIntegral μ ν + ν univ - μ univ`, with no absolute continuity or integrability
  hypothesis (both sides are then `⊤`).
* `ProbabilityTheory.klIntegral_nonneg`, `ProbabilityTheory.klInf_nonneg` and
  `ProbabilityTheory.maxEPower_nonneg`: nonnegativity when the members of the null have mass at
  most that of `Q` (at most one, for `maxEPower`).
* `ProbabilityTheory.eq_of_klIntegral_eq_zero`: for finite measures with `ν univ ≤ μ univ`,
  `klIntegral μ ν = 0` implies `μ = ν`.
* `ProbabilityTheory.klIntegral_map_le`: data processing for `klIntegral` along a measurable map.
* `ProbabilityTheory.klIntegral_smul_right`: for `c ∈ (0, ∞)`,
  `klIntegral μ (c • ν) = klIntegral μ ν - log c * μ univ`.
* `ProbabilityTheory.klIntegral_pi`: the tensorization
  `klIntegral (Measure.pi μ) (Measure.pi ν) = ∑ i, klIntegral (μ i) (ν i)`, for probability
  measures `μ i` and finite measures `ν i`.
* `ProbabilityTheory.klIntegral_eq_iSup_integral_sub_integral_exp_add`: the variational formula for
  `klIntegral`, on finite measures, and `ProbabilityTheory.klIntegral_anti_right`: the
  antitonicity of `klIntegral` in its second argument.
* `ProbabilityTheory.klIntegral_eq_eintegral_log_rnDeriv`: for finite measures with `μ ≪ ν`,
  `klIntegral μ ν` is the expected logarithm of the likelihood ratio `μ.rnDeriv ν` under `μ`.
* `ProbabilityTheory.eintegral_log_rnDeriv_div_eq_klIntegral_sub`: with densities `p` and `p'`
  with respect to a reference measure, `∫ log (p' / p) dQ = klIntegral Q P - klIntegral Q P'`
  when `klIntegral Q P` is finite.
* `ProbabilityTheory.absolutelyContinuousSet_of_klInf_ne_top`: a finite `klInf Q S` gives
  `Q.AbsolutelyContinuousSet S`, and so does a finite `maxEPower Q S`, for a null of measures of
  mass at most one (`ProbabilityTheory.absolutelyContinuousSet_of_maxEPower_ne_top`).
* `ProbabilityTheory.klInf_eq_iInf_klDiv`: for a null whose members have the mass of `Q`, `klInf`
  is the smallest `klDiv`.
* `ProbabilityTheory.klInf_pi_sampleNull`: the smallest relative entropy from `n ≠ 0`
  observations to the `n`-sample null is `n` times the smallest relative entropy to the null.
* `ProbabilityTheory.maxEPower_effectiveSet`: a null and its effective null have the same largest
  e-power.
* `ProbabilityTheory.maxEPower_eq_klInf_effectiveSet`: Statlib's duality,
  `maxEPower Q S = klInf Q (effectiveSet S)`, and `ProbabilityTheory.maxEPower_le_klInf`.
* `ProbabilityTheory.maxEPower_singleton`: the simple null, `maxEPower Q {P} = klIntegral Q P` for
  `P` of mass at most one, and `ProbabilityTheory.maxEPower_singleton_eq_klDiv`, its value
  `klDiv Q P` for a probability measure `P`.
* `ProbabilityTheory.IsEVar.eintegral_eintegral_log_le_klDiv_bind`: the mixture method, the
  expected logarithm of an e-variable for the null `Set.range P` under the alternatives `Q t`,
  averaged over a prior `ρ`, is at most `klDiv (ρ.bind Q) (ρ.bind P)`.
* `ProbabilityTheory.maxEPower_singleton_le_add_eintegral_log_inv`: if `ν.withDensity c ≤ m` for
  a measurable `c ≤ 1`, positive under `Q`, and the expected value of `log c⁻¹` under `Q` is
  finite, then the largest e-power of `{m}` exceeds that of `{ν}` by at most that expected value.
* `ProbabilityTheory.maxEPower_eq_eintegral_numeraire`: the numeraire attains the largest e-power.
* `ProbabilityTheory.maxEPower_prod_eq_add`: additivity of `maxEPower` on products of nulls.
* `ProbabilityTheory.maxEPower_map_le`, `MeasurableEmbedding.maxEPower_map_eq` and
  `MeasurableEquiv.maxEPower_map_eq`: data processing for `maxEPower` along a measurable map, with
  equality along a measurable embedding or a measurable equivalence.
* `ProbabilityTheory.maxEPower_eq_iSup_maxEPower_map`: the largest e-power is the supremum, over the
  finite measurable partitions `f : Ω → Fin m`, of the largest e-powers of the images.
* `ProbabilityTheory.integrable_posLog_of_klIntegral_ne_top`: for finite measures `Q` and `P`, if
  `P` integrates `f` and `klIntegral Q P` is finite, then `log⁺ |f|` is `Q`-integrable.
* `ProbabilityTheory.coe_klDiv_smul_right_self_lt_maxEPower`: `klDiv` cannot replace `klIntegral` in
  the duality.

## Implementation notes

`ProbabilityTheory.eq_of_klIntegral_eq_zero` is a step of the proof of the example of the weakly
closed null on `ℕ` in `EValuesResearch/Results/Saturation.lean` (commit `83205cb`) in the paper
project `RemyDegenne/evalues_research`, stated for finite measures.
`ProbabilityTheory.eintegral_log_rnDeriv_div_eq_klIntegral_sub` is adapted from the lemma of the
same name in `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` of the
paper project `RemyDegenne/Larsson2025Numeraire` (commit `d4a60a9b6c32`).

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 20 and Note 43, *Is the bipolar rate `KL_inf` to the i.i.d.
  saturation?*.
* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, §6.
-/

public section

open MeasureTheory InformationTheory Set

open scoped ENNReal

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ ν P Q : Measure Ω} {S T : Set (Measure Ω)}

/-! ### The divergence `klIntegral` -/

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

section KLIntegral

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- For finite measures with `μ ≪ ν`, `klIntegral μ ν` is the extended integral of the
log-likelihood ratio, also when that ratio is not integrable (both sides are then `⊤`). The proof
follows that of Statlib's `coe_klDiv_eq_eintegral_llr`. -/
theorem klIntegral_eq_eintegral_llr (h_ac : μ ≪ ν) :
    klIntegral μ ν = ∫ᵉ x, llr μ ν x ∂μ := by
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

/-- `klIntegral μ ν` is at least the difference of the masses `μ univ - ν univ`, by the
nonnegativity of `klDiv`. -/
theorem measureReal_univ_sub_le_klIntegral :
    ((μ.real univ - ν.real univ : ℝ) : EReal) ≤ klIntegral μ ν := by
  rw [klIntegral_eq_klDiv_add_sub, EReal.coe_sub]
  exact EReal.sub_le_sub (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)) le_rfl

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

/-- **Data processing** for `klIntegral` along a measurable map. -/
theorem klIntegral_map_le {g : Ω → Ω'} (hg : Measurable g) :
    klIntegral (μ.map g) (ν.map g) ≤ klIntegral μ ν := by
  have hreal (ρ : Measure Ω) : (ρ.map g).real univ = ρ.real univ := by
    simp [map_measureReal_apply hg .univ]
  rw [klIntegral_eq_klDiv_add_sub, klIntegral_eq_klDiv_add_sub, hreal, hreal]
  exact EReal.sub_le_sub (add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (klDiv_map_le μ ν hg)) _) le_rfl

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

omit [IsFiniteMeasure ν] in
/-- `klIntegral μ ν` is antitone in `ν`, on finite measures: a larger reference measure gives a
smaller divergence. -/
theorem klIntegral_anti_right {ν' : Measure Ω} [IsFiniteMeasure ν'] (h : ν ≤ ν') :
    klIntegral μ ν' ≤ klIntegral μ ν := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le ν' h
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add,
    klIntegral_eq_iSup_integral_sub_integral_exp_add]
  refine iSup₂_mono fun f hf ↦ iSup_mono fun ⟨C, hC⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  have := integral_mono_measure h (ae_of_all _ fun x ↦ (Real.exp_pos (f x)).le)
    (LMLExplore.integrable_exp_of_abs_le hf hC _)
  linarith

omit [IsFiniteMeasure ν] in
/-- Multiplying the reference measure by a constant `c ∈ (0, ∞)` subtracts `log c * μ univ` from
the divergence: `klIntegral μ (c • ν) = klIntegral μ ν - log c * μ univ`. -/
theorem klIntegral_smul_right [SigmaFinite ν] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    klIntegral μ (c • ν) = klIntegral μ ν - ((Real.log c.toReal * μ.real univ : ℝ) : EReal) := by
  by_cases h_ac : μ ≪ ν
  swap
  · rw [klIntegral_of_not_ac h_ac, klIntegral_of_not_ac fun h ↦ h_ac
      (h.trans Measure.smul_absolutelyContinuous), EReal.top_sub_coe]
  have h_eq := llr_smul_right h_ac c hc0 hc
  by_cases h_int : Integrable (llr μ ν) μ
  · have h_int' : Integrable (llr μ (c • ν)) μ :=
      (integrable_congr h_eq).2 (h_int.sub (integrable_const _))
    rw [klIntegral_of_ac_of_integrable (h_ac.trans (Measure.absolutelyContinuous_smul hc0)) h_int',
      klIntegral_of_ac_of_integrable h_ac h_int, integral_congr_ae h_eq,
      integral_sub h_int (integrable_const _)]
    simp [mul_comm]
  · -- the log-likelihood ratios differ by a constant, so neither is integrable
    have h_int' : ¬ Integrable (llr μ (c • ν)) μ := fun h ↦ h_int <|
      (((integrable_congr h_eq).1 h).add (integrable_const (Real.log c.toReal))).congr
        (ae_of_all _ fun x ↦ sub_add_cancel _ _)
    rw [klIntegral_of_not_integrable h_int', klIntegral_of_not_integrable h_int,
      EReal.top_sub_coe]

end KLIntegral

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
    have hpi : Measure.pi ν = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hpi, klIntegral_zero_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi,
      klIntegral_zero_right, EReal.top_add_of_ne_bot]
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
  have (i : ι) : IsFiniteMeasure (c i • P i) := by rw [← hνP i]; infer_instance
  have hpi : Measure.pi ν = (∏ i, c i) • Measure.pi P := by
    rw [← Measure.pi_smul]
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

/-! ### The smallest relative entropy to a null -/

/-- The smallest relative entropy from `Q` to the null `S`, `⨅ P ∈ S, klIntegral Q P`, written
$\mathrm{KL}_{\inf}(Q, S)$. It is valued in `EReal`: Statlib's `klIntegral` may be negative on
measures of mass larger than that of `Q`. -/
noncomputable def klInf (Q : Measure Ω) (S : Set (Measure Ω)) : EReal :=
  ⨅ P ∈ S, klIntegral Q P

theorem klInf_def : klInf Q S = ⨅ P ∈ S, klIntegral Q P := (rfl)

theorem klInf_le_klIntegral (hP : P ∈ S) : klInf Q S ≤ klIntegral Q P :=
  iInf₂_le P hP

theorem le_klInf_iff {c : EReal} : c ≤ klInf Q S ↔ ∀ P ∈ S, c ≤ klIntegral Q P :=
  le_iInf₂_iff

/-- `klInf` is antitone in the null. -/
@[gcongr]
theorem klInf_anti (hST : S ⊆ T) : klInf Q T ≤ klInf Q S :=
  biInf_mono hST

@[simp]
theorem klInf_empty : klInf Q ∅ = ⊤ := by
  simp [klInf_def]

@[simp]
theorem klInf_singleton : klInf Q {P} = klIntegral Q P := by
  simp [klInf_def]

theorem klInf_union : klInf Q (S ∪ T) = min (klInf Q S) (klInf Q T) :=
  iInf_union

/-- The smallest relative entropy to `S` is finite exactly when some member of `S` is at finite
relative entropy. -/
theorem klInf_lt_top_iff : klInf Q S < ⊤ ↔ ∃ P ∈ S, klIntegral Q P < ⊤ := by
  simp only [klInf_def, iInf_lt_iff, exists_prop]

/-- If the smallest relative entropy from `Q` to a null `S` is finite, then `Q` is absolutely
continuous with respect to `S`: every measurable set that is null under every member of `S` is
`Q`-null. -/
theorem absolutelyContinuousSet_of_klInf_ne_top (hQ : klInf Q S ≠ ⊤) :
    Q.AbsolutelyContinuousSet S := by
  obtain ⟨P, hP, hQP⟩ := klInf_lt_top_iff.1 hQ.lt_top
  exact (absolutelyContinuous_of_klIntegral_ne_top hQP.ne).absolutelyContinuousSet hP

/-- For a null whose members have the mass of `Q`, in particular for probability measures, `klInf`
is the smallest relative entropy `klDiv`. -/
theorem klInf_eq_iInf_klDiv [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ = Q univ) :
    klInf Q S = ⨅ P ∈ S, (klDiv Q P : EReal) := by
  refine iInf_congr fun P ↦ iInf_congr fun hP ↦ ?_
  have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt (measure_lt_top Q univ)⟩
  exact klIntegral_eq_klDiv (hS P hP).symm

/-- For a null whose members have the mass of `Q`, `klInf` is the coercion to `EReal` of the
smallest relative entropy `klDiv`, an infimum in `ℝ≥0∞`. -/
theorem klInf_eq_coe_iInf_klDiv [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ = Q univ) :
    klInf Q S = ((⨅ P ∈ S, klDiv Q P : ℝ≥0∞) : EReal) := by
  simp only [klInf_eq_iInf_klDiv hS, EReal.coe_ennreal_iInf]

/-- `klInf Q S` is nonnegative when every member of `S` has mass at most that of `Q`, in
particular for a probability measure `Q` and a null of measures of mass at most one. -/
theorem klInf_nonneg [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ Q univ) : 0 ≤ klInf Q S :=
  le_klInf_iff.2 fun P hP ↦
    have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt (measure_lt_top Q univ)⟩
    klIntegral_nonneg (hS P hP)

/-- The smallest relative entropy from `n ≠ 0` observations of law `Q` to the `n`-sample null of a
null of probability measures is `n` times the smallest relative entropy from `Q` to the null, by
the tensorization of the relative entropy. -/
theorem klInf_pi_sampleNull (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {n : ℕ} (hn : n ≠ 0) :
    klInf (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) = n * klInf Q S := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [klInf_eq_coe_iInf_klDiv fun μ hμ ↦ by
      have := isProbabilityMeasure_of_mem_sampleNull hS n μ hμ
      simp [measure_univ],
    klInf_eq_coe_iInf_klDiv fun P hP ↦ by have := hS P hP; simp [measure_univ],
    ← ENNReal.toEReal_natCast, ← EReal.coe_ennreal_mul, sampleNull_def, iInf_image,
    ENNReal.mul_iInf_of_ne hn' (ENNReal.natCast_ne_top _)]
  congr 1
  refine iInf_congr fun P ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hn' (ENNReal.natCast_ne_top _)]
  refine iInf_congr fun hP ↦ ?_
  have := hS P hP
  rw [klDiv_pi_const, Fintype.card_fin]

/-! ### The largest e-power -/

/-- The largest e-power of the null `S` under `Q`: the largest expected logarithm
`∫ᵉ ω, log (X ω) ∂Q` of an e-variable `X` for `S`, Statlib's `maxUtility Q S logUtility`. -/
noncomputable def maxEPower (Q : Measure Ω) (S : Set (Measure Ω)) : EReal :=
  maxUtility Q S logUtility

theorem maxEPower_def : maxEPower Q S = maxUtility Q S logUtility := (rfl)

/-- The expected logarithm of an e-variable is at most the largest e-power. -/
theorem IsEVar.eintegral_log_le_maxEPower {X : Ω → ℝ≥0∞}
    (hX : IsEVar X S) (Q : Measure Ω) : ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≤ maxEPower Q S := by
  simpa [maxEPower_def, logUtility_apply] using hX.eintegral_le_maxUtility Q logUtility

theorem maxEPower_le_iff {c : EReal} :
    maxEPower Q S ≤ c ↔ ∀ X, IsEVar X S → ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≤ c := by
  simp only [maxEPower_def, maxUtility_eq_sSup, sSup_le_iff, mem_ofPred_eq, Function.comp_apply,
    logUtility_apply]
  exact ⟨fun h X hX ↦ h _ ⟨X, hX, rfl⟩, fun h _ ⟨X, hX, hb⟩ ↦ hb ▸ h X hX⟩

/-- The largest e-power exceeds `c` exactly when some e-variable has expected logarithm above
`c`. -/
theorem lt_maxEPower_iff {c : EReal} :
    c < maxEPower Q S ↔ ∃ X, IsEVar X S ∧ c < ∫ᵉ ω, ENNReal.log (X ω) ∂Q := by
  simpa using (maxEPower_le_iff (Q := Q) (S := S) (c := c)).not

/-- The numeraire of a null of measures of mass at most one attains the largest e-power under a
finite measure. This is Statlib's `maxUtility_eq_eintegral_numeraire`. -/
theorem maxEPower_eq_eintegral_numeraire [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) :
    maxEPower Q S = ∫ᵉ ω, ENNReal.log (numeraire Q S ω) ∂Q :=
  maxUtility_eq_eintegral_numeraire Q hS

/-- The empty null has infinite largest e-power under a nonzero measure: every measurable function,
`∞` included, is an e-variable for it. -/
@[simp]
theorem maxEPower_empty [NeZero Q] : maxEPower Q ∅ = ⊤ := by
  rw [maxEPower_def, maxUtility_empty, logUtility_apply, ENNReal.log_top]
  exact EReal.top_mul_of_pos (by simpa using NeZero.ne (Q univ))

/-- The largest e-power under the zero measure vanishes. This is `maxUtility_zero_measure`. -/
@[simp]
theorem maxEPower_zero_measure (S : Set (Measure Ω)) : maxEPower 0 S = 0 :=
  maxUtility_zero_measure S logUtility

/-- `maxEPower` is antitone in the null. -/
@[gcongr]
theorem maxEPower_anti (hST : S ⊆ T) : maxEPower Q T ≤ maxEPower Q S :=
  maxUtility_anti hST

/-- The largest e-power is nonnegative for a null of measures of mass at most one, for which the
constant `1` is an e-variable. -/
theorem maxEPower_nonneg (Q : Measure Ω) (hS : ∀ P ∈ S, P univ ≤ 1) : 0 ≤ maxEPower Q S :=
  maxUtility_nonneg Q hS

/-- A null and its effective null have the same e-variables, hence the same largest e-power. -/
@[simp]
theorem maxEPower_effectiveSet (Q : Measure Ω) (S : Set (Measure Ω)) :
    maxEPower Q (effectiveSet S) = maxEPower Q S := by
  simp only [maxEPower_def, maxUtility_eq_sSup, isEVar_effectiveSet_iff]

/-- **Duality** [LRR25]: the largest e-power of `S` is the smallest relative entropy to its
effective null. This is Statlib's `maxUtility_eq_iInf_klIntegral_effectiveSet`. -/
theorem maxEPower_eq_klInf_effectiveSet [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) :
    maxEPower Q S = klInf Q (effectiveSet S) :=
  maxUtility_eq_iInf_klIntegral_effectiveSet hS

/-- **Weak duality**: the largest e-power of `S` is at most the smallest relative entropy to `S`. -/
theorem maxEPower_le_klInf [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) :
    maxEPower Q S ≤ klInf Q S :=
  (maxEPower_eq_klInf_effectiveSet hS).trans_le (klInf_anti subset_effectiveSet)

/-- If the largest e-power of a null `S` of measures of mass at most one under `Q` is finite, then
`Q` is absolutely continuous with respect to `S`: every measurable set that is null for every
member of `S` is `Q`-null. -/
theorem absolutelyContinuousSet_of_maxEPower_ne_top (hS : ∀ P ∈ S, P univ ≤ 1)
    (h : maxEPower Q S ≠ ⊤) : Q.AbsolutelyContinuousSet S := by
  refine Measure.absolutelyContinuousSet_iff.mpr fun s hs hSs ↦ ?_
  by_contra hQs
  -- an e-variable equal to `∞` on `s` and to `1` elsewhere has an infinite expected logarithm
  classical
  have hX : IsEVar (s.piecewise (fun _ ↦ ∞) 1) S :=
    (isEVar_one hS).congr (measurable_const.piecewise hs measurable_const) fun P hP ↦ by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hSs P hP)] with x hx
      simp [hx]
  refine h (top_le_iff.mp (le_of_eq_of_le ?_ (hX.eintegral_log_le_maxEPower Q)))
  rw [eintegral_eq_lintegral_of_nonneg fun x ↦ by by_cases hx : x ∈ s <;> simp [hx],
    lintegral_congr (g := s.indicator fun _ ↦ ∞) fun x ↦ by by_cases hx : x ∈ s <;> simp [hx],
    lintegral_indicator_const hs]
  simp [ENNReal.top_mul hQs]

/-- **The simple null**: the largest e-power of `{P}` is `klIntegral Q P`, for a measure `P` of
mass at most one. If `Q ≪ P`, the likelihood ratio `dQ/dP` is an e-variable that attains it;
otherwise an e-variable equal to `∞` on a `P`-null set charged by `Q` has infinite expected
logarithm. Statlib's `maxUtility_singleton_eq_klDiv` is the case of a probability measure `P`, and
the proof follows its proof. -/
theorem maxEPower_singleton [IsProbabilityMeasure Q] (hP : P univ ≤ 1) :
    maxEPower Q {P} = klIntegral Q P := by
  refine le_antisymm ((maxEPower_le_klInf (by simpa using hP)).trans_eq klInf_singleton) ?_
  have : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  by_cases h_ac : Q ≪ P
  · exact le_of_eq_of_le (klIntegral_eq_eintegral_log_rnDeriv h_ac)
      ((isEVar_rnDeriv prob_le_one).eintegral_log_le_maxEPower Q)
  rw [klIntegral_of_not_ac h_ac, top_le_iff]
  by_contra h_top
  exact h_ac (Measure.absolutelyContinuousSet_singleton_iff.mp
    (absolutelyContinuousSet_of_maxEPower_ne_top (by simpa using hP) h_top))

/-- **The simple null**, for probability measures: the largest e-power of `{P}` is the relative
entropy `klDiv Q P`. This is Statlib's `maxUtility_singleton_eq_klDiv`. -/
@[simp]
theorem maxEPower_singleton_eq_klDiv (Q P : Measure Ω) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] : maxEPower Q {P} = klDiv Q P :=
  maxUtility_singleton_eq_klDiv Q P

/-- **The mixture method.** Let `P` and `Q` be families of probability measures indexed by `T`,
almost everywhere measurable for a probability measure `ρ` on `T`. For every e-variable `X` for the
null `Set.range P`, the expected logarithm of `X` under the alternatives `Q t`, averaged over `ρ`,
is at most the relative entropy between the `ρ`-mixtures `ρ.bind Q` of the alternatives and
`ρ.bind P` of the null. -/
theorem IsEVar.eintegral_eintegral_log_le_klDiv_bind {T : Type*} {mT : MeasurableSpace T}
    {P Q : T → Measure Ω} [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Q t)]
    {X : Ω → ℝ≥0∞} (hX : IsEVar X (Set.range P)) {ρ : Measure T} [IsProbabilityMeasure ρ]
    (hP : AEMeasurable P ρ) (hQ : AEMeasurable Q ρ) :
    ∫ᵉ t, ∫ᵉ x, ENNReal.log (X x) ∂(Q t) ∂ρ ≤ (klDiv (ρ.bind Q) (ρ.bind P) : EReal) := by
  have := isProbabilityMeasure_bind hQ (ae_of_all _ fun t ↦ inferInstance)
  have := isProbabilityMeasure_bind hP (ae_of_all _ fun t ↦ inferInstance)
  by_cases hKL : klDiv (ρ.bind Q) (ρ.bind P) = ∞
  · rw [hKL, EReal.coe_ennreal_top]
    exact le_top
  -- `X` is an e-variable for the mixture of the null
  have hX1 : ∫⁻ x, X x ∂(ρ.bind P) ≤ 1 := by
    rw [Measure.lintegral_bind hP hX.measurable.aemeasurable]
    calc ∫⁻ t, ∫⁻ x, X x ∂(P t) ∂ρ ≤ ∫⁻ _, 1 ∂ρ :=
          lintegral_mono fun t ↦ hX.lintegral_le_one ⟨t, rfl⟩
    _ = 1 := by simp
  -- the iterated integral is the expected logarithm under the mixture of the alternatives
  rw [← eintegral_bind hQ hX.measurable.ennreal_log.aemeasurable
    (Or.inl (lintegral_toENNReal_log_ne_top_of_klDiv_ne_top hKL hX.measurable hX1))]
  calc ∫ᵉ x, ENNReal.log (X x) ∂(ρ.bind Q) ≤ maxEPower (ρ.bind Q) {ρ.bind P} :=
        IsEVar.eintegral_log_le_maxEPower ⟨hX.measurable, by rintro μ rfl; exact hX1⟩ _
  _ = klDiv (ρ.bind Q) (ρ.bind P) := maxEPower_singleton_eq_klDiv _ _

/-- **Transfer of e-variables along a domination.** Let `c ≤ 1` be measurable, `Q`-almost
everywhere positive, with `ν.withDensity c ≤ m`. For every e-variable `E` for `{m}`, `c * E` is an
e-variable for `{ν}`; so, provided the expected value of `log c⁻¹` under `Q` is finite, the
largest e-power of `{m}` under `Q` exceeds that of `{ν}` by at most that expected value. -/
theorem maxEPower_singleton_le_add_eintegral_log_inv {m : Measure Ω} {c : Ω → ℝ≥0∞}
    (hc : Measurable c) (hc_le : ∀ ω, c ω ≤ 1) (hc_ne : ∀ᵐ ω ∂Q, c ω ≠ 0)
    (hle : ν.withDensity c ≤ m) (h_top : ∫ᵉ ω, ENNReal.log (c ω)⁻¹ ∂Q ≠ ⊤) :
    maxEPower Q {m} ≤ maxEPower Q {ν} + ∫ᵉ ω, ENNReal.log (c ω)⁻¹ ∂Q := by
  have hlog_nonneg (ω : Ω) : 0 ≤ ENNReal.log (c ω)⁻¹ :=
    ENNReal.zero_le_log_iff.2 (ENNReal.one_le_inv.2 (hc_le ω))
  refine maxEPower_le_iff.2 fun E hE ↦ ?_
  have hE_meas := hE.measurable
  -- `c * E` is an e-variable for `ν`
  have hcE : IsEVar (c * E) {ν} := by
    refine ⟨hc.mul hE_meas, fun ν' hν' ↦ ?_⟩
    rw [mem_singleton_iff] at hν'
    subst hν'
    rw [← lintegral_withDensity_eq_lintegral_mul _ hc hE_meas]
    exact (lintegral_mono' hle le_rfl).trans (hE.lintegral_le_one (mem_singleton m))
  -- `log E = log (c * E) + log c⁻¹` where `c` is positive
  have h_eq : ∀ᵐ ω ∂Q, ENNReal.log (E ω) =
      ENNReal.log ((c * E) ω) + ENNReal.log (c ω)⁻¹ := by
    filter_upwards [hc_ne] with ω hω
    rw [← ENNReal.log_mul_add, Pi.mul_apply, mul_comm (c ω), mul_assoc,
      ENNReal.mul_inv_cancel hω ((hc_le ω).trans_lt ENNReal.one_lt_top).ne, mul_one]
  calc ∫ᵉ ω, ENNReal.log (E ω) ∂Q
      = ∫ᵉ ω, ENNReal.log ((c * E) ω) + ENNReal.log (c ω)⁻¹ ∂Q := eintegral_congr_ae h_eq
    _ = ∫ᵉ ω, ENNReal.log ((c * E) ω) ∂Q + ∫ᵉ ω, ENNReal.log (c ω)⁻¹ ∂Q :=
        eintegral_add (by fun_prop) (by fun_prop) (eintegrable_of_nonneg hlog_nonneg)
          (.inr h_top) (.inr (EReal.ne_bot_of_nonneg (eintegral_nonneg hlog_nonneg)))
    _ ≤ maxEPower Q {ν} + ∫ᵉ ω, ENNReal.log (c ω)⁻¹ ∂Q :=
        add_le_add_left (hcE.eintegral_log_le_maxEPower Q) _

/-- **Additivity on products of nulls**: the largest e-power of the products of the members of
two nulls, under a product of probability measures, is the sum of the largest e-powers. This is
Statlib's `maxUtility_prod_eq_add`. -/
theorem maxEPower_prod_eq_add {Q₁ : Measure Ω} {Q₂ : Measure Ω'} [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] {S₁ : Set (Measure Ω)} {S₂ : Set (Measure Ω')}
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hS₂ : ∀ P ∈ S₂, P univ ≤ 1) :
    maxEPower (Q₁.prod Q₂) (image2 Measure.prod S₁ S₂) = maxEPower Q₁ S₁ + maxEPower Q₂ S₂ :=
  maxUtility_prod_eq_add Q₁ Q₂ hS₁ hS₂

/-- **Data processing** along a measurable map: pushing the measure and the null forward along `φ`
does not increase the largest e-power. This is Statlib's `maxUtility_map_le`. -/
theorem maxEPower_map_le (Q : Measure Ω) {φ : Ω → Ω'} (hφ : Measurable φ) :
    maxEPower (Q.map φ) (mapNull φ S) ≤ maxEPower Q S :=
  mapNull_def φ S ▸ maxUtility_map_le Q hφ

/-- **The largest e-power through finite partitions.** For a probability measure `Q` and a null of
measures of mass at most one, the largest e-power is the supremum, over the finite measurable
partitions of `Ω` (measurable maps `f : Ω → Fin m`), of the largest e-power of the image of `Q`
against the image of the null: e-variables that are functions of a finite partition approach the
largest e-power. -/
theorem maxEPower_eq_iSup_maxEPower_map (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P Set.univ ≤ 1) :
    maxEPower Q S =
      ⨆ (m : ℕ) (f : Ω → Fin m) (_ : Measurable f), maxEPower (Q.map f) (mapNull f S) := by
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
    (iSup₂_le fun m f ↦ iSup_le fun hf ↦ maxEPower_map_le Q hf)
  obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨X, hX, hrX⟩ := lt_maxEPower_iff.1 hr
  -- a bounded `g` with `exp g` an e-variable and mean above `r`
  obtain ⟨N, g, hgm, hgN, hgS, hrg⟩ := hX.exists_bounded_lt_integral_of_lt_eintegral_log Q hS hrX
  -- a step function `h ∘ π` below `g`, at distance at most `(∫ g ∂Q - r) / 2`
  obtain ⟨m, π, h, hπ, hgh, hhN⟩ := LMLExplore.exists_measurable_fin_step_le hgm hgN
    (half_pos (sub_pos.2 hrg))
  -- `exp h` is an e-variable for the image of the null on the cells
  have hY : IsEVar (fun j ↦ ENNReal.ofReal (Real.exp (h j))) (mapNull π S) := by
    refine ⟨measurable_of_finite _, fun ν hν ↦ ?_⟩
    obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hν
    rw [lintegral_map (measurable_of_finite _) hπ]
    exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (hgh x).2)).trans (hgS P hP)
  refine hcr.le.trans (le_trans ?_ (le_iSup_of_le m (le_iSup_of_le π (le_iSup_of_le hπ
    (hY.eintegral_log_le_maxEPower _)))))
  -- its expected logarithm is the mean of `h ∘ π`, at least `∫ g ∂Q - (∫ g ∂Q - r) / 2`
  have hgint := LMLExplore.integrable_of_abs_le hgm hgN Q
  have hint : Integrable (fun x ↦ h (π x)) Q :=
    LMLExplore.integrable_of_abs_le ((measurable_of_finite h).comp hπ) (fun x ↦ hhN (π x)) Q
  rw [eintegral_map (f := fun j ↦ ENNReal.log (ENNReal.ofReal (Real.exp (h j))))
    (measurable_of_finite _) hπ]
  simp_rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  rw [eintegral_eq_integral hint, EReal.coe_le_coe_iff]
  have hle : ∫ x, (g x - (∫ y, g y ∂Q - r) / 2) ∂Q ≤ ∫ x, h (π x) ∂Q :=
    integral_mono (hgint.sub (integrable_const _)) hint fun x ↦ (hgh x).1
  rw [integral_sub hgint (integrable_const _), integral_const, probReal_univ, one_smul] at hle
  linarith

/-- Pushing the measure and the null forward along a measurable embedding preserves the largest
e-power. This is Statlib's `MeasurableEmbedding.maxUtility_map_eq`. -/
theorem _root_.MeasurableEmbedding.maxEPower_map_eq [Nonempty Ω] {φ : Ω → Ω'}
    (hφ : MeasurableEmbedding φ) (Q : Measure Ω) (S : Set (Measure Ω)) :
    maxEPower (Q.map φ) (mapNull φ S) = maxEPower Q S :=
  mapNull_def φ S ▸ MeasurableEmbedding.maxUtility_map_eq φ hφ Q S

/-- Pushing the measure and the null forward along a measurable equivalence preserves the largest
e-power. Unlike `MeasurableEmbedding.maxEPower_map_eq`, no point of `Ω` is needed: the inverse
carries the e-variables back. -/
theorem _root_.MeasurableEquiv.maxEPower_map_eq (e : Ω ≃ᵐ Ω') (Q : Measure Ω)
    (S : Set (Measure Ω)) :
    maxEPower (Q.map e) (mapNull e S) = maxEPower Q S := by
  refine le_antisymm (maxEPower_map_le Q e.measurable) ?_
  have h := maxEPower_map_le (Q.map e) (S := mapNull e S) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, mapNull_mapNull e.symm.measurable
    e.measurable, e.symm_comp_self, Measure.map_id, mapNull_id] at h

/-! ### A finite relative entropy transfers logarithmic integrability -/

/-- For a measure `P` of mass at most one that integrates a measurable `f`, the function
`(1 + |f|) / (1 + ∫ |f| ∂P)` is an e-variable for `{P}`. -/
private lemma isEVar_singleton_ofReal_one_add_abs_div {f : Ω → ℝ} (hf : Measurable f)
    (hP : P univ ≤ 1) (hfP : Integrable f P) :
    IsEVar (fun x ↦ ENNReal.ofReal ((1 + |f x|) / (1 + ∫ y, |f y| ∂P))) {P} := by
  have : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  refine ⟨by fun_prop, fun μ hμ ↦ ?_⟩
  obtain rfl : μ = P := hμ
  have hc : 0 < 1 + ∫ y, |f y| ∂μ := by positivity
  have hint : Integrable (fun x ↦ (1 + |f x|) / (1 + ∫ y, |f y| ∂μ)) μ :=
    ((integrable_const 1).add hfP.abs).div_const _
  have hμ1 : μ.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ div_nonneg (by positivity) hc.le), integral_div,
    integral_add (integrable_const 1) hfP.abs, ENNReal.ofReal_le_one, div_le_one hc]
  simpa using hμ1

/-- The case of `integrable_posLog_of_klIntegral_ne_top` where `Q` is a probability measure and
`P` has mass at most one, for which the largest e-power of `{P}` under `Q` is `klIntegral Q P`. -/
private lemma integrable_posLog_of_klIntegral_ne_top_of_le_one {f : Ω → ℝ}
    [IsProbabilityMeasure Q] (hP : P univ ≤ 1) (hf : Integrable f P) (hQP : klIntegral Q P ≠ ⊤) :
    Integrable (fun x ↦ Real.posLog (f x)) Q := by
  have hac : Q ≪ P := absolutelyContinuous_of_klIntegral_ne_top hQP
  -- replace `f` by a measurable function equal to it `P`-almost everywhere, hence `Q`-a.e.
  set g := hf.1.mk f
  have hg : Measurable g := hf.1.stronglyMeasurable_mk.measurable
  have hgP : Integrable g P := hf.congr hf.1.ae_eq_mk
  suffices Integrable (fun x ↦ Real.posLog (g x)) Q from
    this.congr (by filter_upwards [hac.ae_le hf.1.ae_eq_mk] with x hx; rw [hx])
  set c := 1 + ∫ y, |g y| ∂P
  have hc : 0 < c := by positivity
  -- the expected logarithm of the e-variable is finite
  have hlog : ∫ᵉ x, ENNReal.log (ENNReal.ofReal ((1 + |g x|) / c)) ∂Q ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      ((isEVar_singleton_ofReal_one_add_abs_div hg hP hgP).eintegral_log_le_maxEPower Q)
    rwa [maxEPower_singleton hP]
  -- and it is at least `∫ log⁺ |g| ∂Q - log c`, since `log⁺ |y| ≤ log (1 + |y|)`
  have hle (x : Ω) : ((ENNReal.ofReal (Real.posLog (g x)) : ℝ≥0∞) : EReal) +
      ((-Real.log c : ℝ) : EReal) ≤ ENNReal.log (ENNReal.ofReal ((1 + |g x|) / c)) := by
    have hreal : Real.posLog (g x) - Real.log c ≤ Real.log ((1 + |g x|) / c) := by
      rw [Real.log_div (by positivity) hc.ne', ← Real.posLog_abs]
      gcongr
      exact Real.posLog_le_log_one_add (abs_nonneg _)
    rw [ENNReal.log_ofReal_of_pos (div_pos (by positivity) hc), EReal.coe_ennreal_ofReal,
      max_eq_left Real.posLog_nonneg, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  refine ⟨(by fun_prop : Measurable fun x ↦ Real.posLog (g x)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.posLog_nonneg)]
  refine lt_top_iff_ne_top.2 fun h ↦ hlog (top_le_iff.1 ?_)
  refine le_trans ?_ (eintegral_mono hle)
  rw [eintegral_add' (by fun_prop) (by fun_prop) (by simp) (by simp), eintegral_coe_ennreal, h]
  simp

/-- **A finite relative entropy transfers logarithmic integrability**: for finite measures `Q` and
`P`, if `P` integrates `f` and `klIntegral Q P` is finite, then `log⁺ |f|` is `Q`-integrable
[EVR26, Note 20, Corollary]. -/
theorem integrable_posLog_of_klIntegral_ne_top {f : Ω → ℝ} [IsFiniteMeasure Q]
    [IsFiniteMeasure P] (hf : Integrable f P) (hQP : klIntegral Q P ≠ ⊤) :
    Integrable (fun x ↦ Real.posLog (f x)) Q := by
  rcases eq_zero_or_neZero Q with rfl | _
  · exact integrable_zero_measure
  have hac : Q ≪ P := absolutelyContinuous_of_klIntegral_ne_top hQP
  have hint : Integrable (llr Q P) Q := integrable_llr_of_klIntegral_ne_top hQP
  have : NeZero P :=
    ⟨by rintro rfl; exact NeZero.ne Q (Measure.absolutelyContinuous_zero_iff.1 hac)⟩
  -- the normalizations `(Q univ)⁻¹ • Q` and `(P univ)⁻¹ • P` are probability measures
  have ha0 : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top Q univ)
  have hatop : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (NeZero.ne (Q univ))
  have hb0 : (P univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P univ)
  have hbtop : (P univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (NeZero.ne (P univ))
  have hint' : Integrable (llr ((Q univ)⁻¹ • Q) ((P univ)⁻¹ • P)) ((Q univ)⁻¹ • Q) := by
    refine (integrable_smul_measure ha0 hatop).2 (((hint.sub (integrable_const
      (Real.log (P univ)⁻¹.toReal))).add (integrable_const (Real.log (Q univ)⁻¹.toReal))).congr ?_)
    filter_upwards [llr_smul_left (hac.smul_right hb0) _ ha0 hatop,
      llr_smul_right hac _ hb0 hbtop] with x h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
  have hQP' : klIntegral ((Q univ)⁻¹ • Q) ((P univ)⁻¹ • P) ≠ ⊤ := by
    rw [klIntegral_of_ac_of_integrable ((hac.smul_right hb0).smul_left _) hint']
    exact EReal.coe_ne_top _
  exact (integrable_smul_measure ha0 hatop).1
    (integrable_posLog_of_klIntegral_ne_top_of_le_one prob_le_one (hf.smul_measure hbtop) hQP')

/-! ### `klDiv` cannot replace `klIntegral` -/

/-- The divergence from `Q` to a multiple `c • Q` of itself: `klIntegral Q (c • Q)` is
`-log c * Q univ`. -/
theorem klIntegral_smul_right_self [IsFiniteMeasure Q] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    klIntegral Q (c • Q) = ((-Real.log c.toReal * Q.real univ : ℝ) : EReal) := by
  rw [klIntegral_smul_right hc0 hc, klIntegral_self, zero_sub]
  rw [← EReal.coe_neg, neg_mul]

/-- With `klDiv` in place of `klIntegral`, weak duality fails on measures of mass less than one:
for a probability measure `Q` and `0 < c < 1`, `klDiv Q (c • Q) = -log c + c - 1` is smaller than
the largest e-power `-log c` of the simple null `{c • Q}`. For `Q` a Dirac mass and `c = 1 / 2`,
these are `log 2 - 1 / 2` and `log 2`. -/
theorem coe_klDiv_smul_right_self_lt_maxEPower [IsProbabilityMeasure Q] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc1 : c < 1) : (klDiv Q (c • Q) : EReal) < maxEPower Q {c • Q} := by
  have hc : c ≠ ∞ := hc1.ne_top
  have hcQ : (c • Q) univ = c := by simp
  have : IsFiniteMeasure (c • Q) := ⟨by simpa [hcQ] using hc.lt_top⟩
  rw [maxEPower_singleton (hcQ.trans_le hc1.le), coe_klDiv_eq_klIntegral_add_sub,
    klIntegral_smul_right_self hc0 hc]
  simp only [measureReal_def, hcQ, measure_univ, ENNReal.toReal_one, mul_one]
  have : c.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hc ENNReal.one_ne_top).2 hc1
  norm_cast
  linarith

end ProbabilityTheory
