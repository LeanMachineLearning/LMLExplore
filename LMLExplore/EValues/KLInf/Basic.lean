/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Basic
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import LMLExplore.Order.Filter.CompleteClass
public import Statlib.EValues.Product
public import Statlib.EValues.RIPr
import LMLExplore.EValues.Utility.Basic
import LMLExplore.EValues.DPI
import LMLExplore.EValues.EVariable
import LMLExplore.EValues.Utility.Log
import LMLExplore.InformationTheory.KullbackLeibler.Domination
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Mixture
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.EReal
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Kernel
import Statlib.ForMathlib.MeasureTheory.Measure.Trim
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
`klDiv Q P = klIntegral Q P + P univ - Q univ` (`ProbabilityTheory.coe_klDiv_eq_klIntegral_add_sub`,
which `LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic` proves with the other general
properties of `klIntegral`), and only `klIntegral` is the divergence that the duality produces. An
effective null has sub-probability members, so the duality needs it there.
For `S = {c • Q}` with `0 < c < 1`, the largest e-power is `-log c`, while `klDiv Q (c • Q)` is
`-log c + c - 1`, which is smaller (`coe_klDiv_smul_right_self_lt_maxEPower`). So the weak duality
`maxEPower Q S ≤ klInf Q S` fails when `klDiv` replaces `klIntegral`.

Both definitions are prototyped in `notes/book/Suggested.lean` of the paper project
`RemyDegenne/evalues_research` (commit `88fb487`), where `klInf` is `ℝ≥0∞`-valued and uses `klDiv`.
The tensorization `ProbabilityTheory.klInf_pi_sampleNull` is adapted from the proof of
`bipolarRate_le_seqTauEnvelope` in `EValuesResearch/Results/Envelopes.lean` (commit `83205cb`) of
the same project.
The attainment of `klInf` on a null compact in total variation,
`MeasureTheory.IsTVCompact.exists_klIntegral_eq_klInf`, is adapted from the theorem of the same
name in `EValuesResearch/ForLMLExplore/EValues/KLInf/Compact.lean` (commit `6db2ef6`) of the same
project.
The partition formula `ProbabilityTheory.maxEPower_eq_iSup_maxEPower_map`, the upper bound in the
partition formula for the bipolar rate (`ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map`)
[DS26, Theorem 4.16], is adapted from `eintegral_log_le_iSup_iInf_klDiv_map` of
`EValuesResearch/Results/PartitionRate.lean` (commit `83205cb`) of the same project, rewritten on
the API of LMLExplore: the source bounds the expected logarithm of one e-variable for a null of
probability measures by the supremum of the smallest relative entropies to the images, and the
statement here is the equality for the largest e-powers of the images, for a null of measures of
mass at most one.
The four bounds from masses, from `ProbabilityTheory.log_le_maxEPower_of_forall_measure_le` to
`ProbabilityTheory.klInf_le_log_of_smul_le`, are adapted from
`EValuesResearch/ForLMLExplore/EValues/KLInf/Bounds.lean` (commit `6db2ef6`) of the same project,
where `c` is a positive real number, the sets that carry `Q` are measurable, the members of the null
in the lower bound of `klInf` have mass at most one, and the upper bound of `maxEPower` assumes that
every set charged by `Q` contains a point of mass at least `1 / c`.
`ProbabilityTheory.klInf_le_klIntegral_add_eintegral_log_inv` is adapted from
`klInf_le_maxEPower_add_lintegral` of `EValuesResearch/ForLMLExplore/EValues/KLInf/Truncation.lean`
(commit `6db2ef6`) of the same project, stated there for the reverse information projection.

A finite `klIntegral Q P` transfers logarithmic integrability from `P` to `Q`
[EVR26, Note 20, Corollary]. For a probability measure `Q` and a measure `P` of mass at most one,
the function `(1 + |f|) / (1 + ∫ |f| ∂P)` is an e-variable for `{P}`, so its expected logarithm
under `Q`, which is at least `∫ log⁺ |f| ∂Q - log (1 + ∫ |f| ∂P)`, is at most
`maxEPower Q {P} = klIntegral Q P`. Finite measures are first normalized into probability
measures, with Mathlib's `llr_smul_left` and `llr_smul_right`. The function `f` need not be
measurable: it is almost everywhere equal under `P`, hence under `Q`, to a measurable function.
The statement and its proof are adapted from the Lean library `EValuesResearch` of the paper
project `RemyDegenne/evalues_research`, which formalizes the corollary of [EVR26, Note 20].

The bound `ProbabilityTheory.maxEPower_le_eintegral_add` is adapted from
`maxEPower_le_integral_add` in `EValuesResearch/ForLMLExplore/EValues/KLInf/Bounds.lean` (commit
`6db2ef6`) of the same project, without its assumptions that `f` is integrable and that the members
of the null have mass at most one. The bound `ProbabilityTheory.maxEPower_le_of_restrict_le` is
adapted from `maxLogGrowth_le_of_avgProd` in `EValuesResearch/Results/SecondOrderRate/General.lean`
(commit `5f516c4`) of the same project, where the member of the effective null is an average of
products.

## Main definitions

* `ProbabilityTheory.klInf Q S`: the smallest relative entropy `klIntegral Q P` over `P ∈ S`.
* `ProbabilityTheory.maxEPower Q S`: the largest expected logarithm of an e-variable for `S`
  under `Q`.

## Main statements

* `ProbabilityTheory.klInf_nonneg` and `ProbabilityTheory.maxEPower_nonneg`: nonnegativity when
  the members of the null have mass at most that of `Q` (at most one, for `maxEPower`).
* `ProbabilityTheory.klInf_ne_bot`: `klInf Q S` is not `⊥` for a finite measure `Q` and a null whose
  members have bounded masses.
* `ProbabilityTheory.absolutelyContinuousSet_of_klInf_ne_top`: a finite `klInf Q S` gives
  `Q.AbsolutelyContinuousSet S`, and so does a finite `maxEPower Q S`, for a null of measures of
  mass at most one (`ProbabilityTheory.absolutelyContinuousSet_of_maxEPower_ne_top`).
* `MeasureTheory.IsTVCompact.exists_klIntegral_eq_klInf`: for a finite measure `Q`, the smallest
  relative entropy to a nonempty null compact in total variation is attained.
* `ProbabilityTheory.klInf_eq_iInf_klDiv`: for a null whose members have the mass of `Q`, `klInf`
  is the smallest `klDiv`.
* `ProbabilityTheory.klInf_dirac`: the smallest relative entropy from the point mass at `x` to a
  null of σ-finite measures is `-log (⨆ P ∈ S, P {x})`.
* `ProbabilityTheory.klInf_pi_sampleNull`: the smallest relative entropy from `n ≠ 0`
  observations to the `n`-sample null is `n` times the smallest relative entropy to the null, for a
  null of finite measures.
* `ProbabilityTheory.klInf_mixture_of_mutuallySingular`: for `ε ≤ 1`, the smallest relative
  entropy from a probability measure `Q` to a nonempty set of mixtures `(1 - ε) ν + ε Q`, each with
  a probability measure `ν` singular to `Q`, is `log (1 / ε)`.
* `ProbabilityTheory.eintegral_log_le_log_add_maxEPower`: under a probability measure `Q`, a
  measurable function with means at most `D` under the members of the null, with `D ≠ 0, ∞`, has
  expected logarithm at most `log D + maxEPower Q S`.
* `ProbabilityTheory.maxEPower_effectiveSet`: a null and its effective null have the same largest
  e-power.
* `ProbabilityTheory.maxEPower_eq_klInf_effectiveSet`: Statlib's duality,
  `maxEPower Q S = klInf Q (effectiveSet S)`, and `ProbabilityTheory.maxEPower_le_klInf`: weak
  duality, `maxEPower Q S ≤ klInf Q S` for a null of finite measures.
* `ProbabilityTheory.maxEPower_singleton`: the simple null, `maxEPower Q {P} = klIntegral Q P` for
  `P` of mass at most one, and `ProbabilityTheory.maxEPower_singleton_eq_klDiv`, its value
  `klDiv Q P` for a probability measure `P`.
* `ProbabilityTheory.maxEPower_dirac`: at the point mass at `x`, on a space with measurable
  singletons, the largest e-power is `log (1 / ⨆ P ∈ S, P {x})`, for every null.
* `ProbabilityTheory.IsEVar.eintegral_eintegral_log_le_klDiv_bind`: the mixture method, the
  expected logarithm of an e-variable for the null `Set.range P` under the alternatives `Q t`,
  averaged over a prior `ρ`, is at most `klDiv (ρ.bind Q) (ρ.bind P)`.
* `ProbabilityTheory.eintegral_log_le_klDiv_trim`: the expected logarithm under `Q` of a function
  measurable for a sub-σ-algebra, with integral at most `1` under `P`, is at most the relative
  entropy between the restrictions of `Q` and `P` to this σ-algebra.
* `ProbabilityTheory.maxEPower_singleton_le_add_eintegral_log_inv`: if `ν.withDensity c ≤ m` for
  a measurable `c ≤ 1`, positive under `Q`, and the expected value of `log c⁻¹` under `Q` is
  finite, then the largest e-power of `{m}` exceeds that of `{ν}` by at most that expected value.
* `ProbabilityTheory.maxEPower_le_eintegral_add`: if `∫⁻ X * exp (-f) ∂Q ≤ exp c` for every
  e-variable `X`, for a real function `f`, then the largest e-power is at most `∫ f ∂Q + c`.
* `ProbabilityTheory.maxEPower_le_of_restrict_le`: for a probability measure `Q`, if the restriction
  of `Q` to a measurable set `A` is at most `exp a • R` and its restriction to `Aᶜ` is at most
  `exp b • R'`, for two members `R` and `R'` of the effective null, then
  `maxEPower Q S ≤ a * Q A + b * Q Aᶜ + log 2`.
* `ProbabilityTheory.klInf_le_klIntegral_add_eintegral_log_inv`: for a probability measure `Q` and
  a measure `ν` of mass at most one, if `ν.withDensity c`, for a measurable density `c ≤ 1`, is at
  most a member of `S` of mass at most one, then `klInf Q S ≤ klIntegral Q ν + ∫ᵉ log c⁻¹ ∂Q`.
* `ProbabilityTheory.maxEPower_eq_eintegral_numeraire`: the numeraire attains the largest e-power.
* `ProbabilityTheory.isGreatest_maxEPower_of_isCompleteClass`: for a null of measures of mass at
  most one and a finite measure `Q`, if every e-variable is, `Q`-almost surely, at most a member of
  a class of e-variables, then some member of the class has the largest e-power.
* `ProbabilityTheory.maxEPower_prod_eq_add`: additivity of `maxEPower` on products of nulls.
* `ProbabilityTheory.maxEPower_prod_left`: for a probability measure `Q` and a null of measures of
  mass at most one, an independent variable of a known law does not change `maxEPower`.
* `ProbabilityTheory.maxEPower_map_le`: data processing for `maxEPower` along a measurable map.
  Cases of equality are in `LMLExplore.EValues.KLInf.Map`.
* `MeasurableEmbedding.maxEPower_map_left`: for a measurable embedding `φ`, the largest e-power of
  `Q.map φ` against `S` is that of `Q` against the restrictions `P.comap φ`, `P ∈ S`; adapted from
  `EValuesResearch/ForLMLExplore/EValues/BipolarRate/MeasurableEmbedding.lean` in
  `RemyDegenne/evalues_research` at commit `6db2ef6`.
* `ProbabilityTheory.maxEPower_eq_iSup_maxEPower_map`: the largest e-power is the supremum, over the
  finite measurable partitions `f : Ω → Fin m`, of the largest e-powers of the images.
* `ProbabilityTheory.log_le_maxEPower_of_forall_measure_le`: for a probability measure `Q`, if a set
  carries `Q` and has mass at most `1 / c` under every member of the null, then
  `log c ≤ maxEPower Q S`; and `ProbabilityTheory.maxEPower_le_log_of_forall_inv_le_iSup_measure`:
  if every measurable set charged by `Q` has mass at least `1 / c` under the members of the null, in
  supremum, then `maxEPower Q S ≤ log c`.
* `ProbabilityTheory.log_le_klInf_of_forall_exists_measure_le`: for a probability measure `Q` and a
  null of finite measures, if for every member `P` some set carries `Q` and has mass at most `1 / c`
  under `P`, then `log c ≤ klInf Q S`; and `ProbabilityTheory.klInf_le_log_of_smul_le`: if a finite
  measure of the null is at least `c⁻¹ • Q`, then `klInf Q S ≤ log c`.
* `ProbabilityTheory.integrable_posLog_of_klIntegral_ne_top`: for finite measures `Q` and `P`, if
  `P` integrates `f` and `klIntegral Q P` is finite, then `log⁺ |f|` is `Q`-integrable.
* `ProbabilityTheory.coe_klDiv_smul_right_self_lt_maxEPower`: `klDiv` cannot replace `klIntegral` in
  the duality.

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

/-- The members of the null that do not dominate `Q` are at infinite relative entropy: they do not
contribute to `klInf`. -/
@[simp]
theorem klInf_dominatingLaws : klInf Q (Measure.dominatingLaws Q S) = klInf Q S := by
  refine le_antisymm (le_klInf_iff.2 fun P hP ↦ ?_) (klInf_anti Measure.dominatingLaws_subset)
  by_cases h : klIntegral Q P = ⊤
  · exact h ▸ le_top
  · exact klInf_le_klIntegral
      (Measure.mem_dominatingLaws_iff.2 ⟨hP, absolutelyContinuous_of_klIntegral_ne_top h⟩)

@[simp]
theorem klInf_empty : klInf Q ∅ = ⊤ := by
  simp [klInf_def]

@[simp]
theorem klInf_singleton : klInf Q {P} = klIntegral Q P := by
  simp [klInf_def]

theorem klInf_union : klInf Q (S ∪ T) = min (klInf Q S) (klInf Q T) :=
  iInf_union

/-- The smallest relative entropy from the point mass at `x` to a null of σ-finite measures is
`-log c`, where `c` is the supremum of the masses that the members of the null give to `x`. -/
theorem klInf_dirac [MeasurableSingletonClass Ω] (hS : ∀ P ∈ S, SigmaFinite P) (x : Ω) :
    klInf (Measure.dirac x) S = -ENNReal.log (⨆ P ∈ S, P {x}) := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, c = -ENNReal.log m := ⟨(-c).exp, by simp⟩
  rw [le_klInf_iff, EReal.neg_le_neg_iff, ENNReal.log_le_log_iff, iSup₂_le_iff]
  refine forall₂_congr fun P hP ↦ ?_
  have := hS P hP
  rw [klIntegral_dirac_left, EReal.neg_le_neg_iff, ENNReal.log_le_log_iff]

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

/-- **The smallest relative entropy to a null compact in total variation is attained**: for a finite
measure `Q` and a nonempty null `S` compact in total variation, some member `P` of `S` has
`klIntegral Q P = klInf Q S`. The value may be `⊤`. The measurable space is arbitrary, and the
members of `S`, which are finite measures, may have any masses. -/
theorem _root_.MeasureTheory.IsTVCompact.exists_klIntegral_eq_klInf [IsFiniteMeasure Q]
    (hS : IsTVCompact S) (hne : S.Nonempty) : ∃ P ∈ S, klIntegral Q P = klInf Q S := by
  -- `S` is the range of an isometry `κ` of a compact space, and `k ↦ klIntegral Q (κ k)` is lower
  -- semicontinuous
  obtain ⟨K, _, _, κ, rfl, hκ⟩ := hS.exists_compactSpace
  have : Nonempty K := range_nonempty_iff_nonempty.1 hne
  have hlsc : LowerSemicontinuous fun k ↦ klIntegral Q (κ k) := fun k ↦
    lowerSemicontinuousAt_iff_le_liminf.2 <| klIntegral_le_liminf_of_tendsto_etvDist (by simp)
      (by simpa only [hκ, id] using tendsto_iff_edist_tendsto_0.1 (continuous_id.tendsto k))
  obtain ⟨k, -, hk⟩ := (hlsc.lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty isCompact_univ
  refine ⟨κ k, mem_range_self k, le_antisymm (le_klInf_iff.2 ?_) (klInf_le_klIntegral ⟨k, rfl⟩)⟩
  rintro _ ⟨k', rfl⟩
  exact hk (mem_univ k')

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

/-- The smallest relative entropy from a finite measure to a null whose members have bounded masses
is not `⊥`. -/
theorem klInf_ne_bot [IsFiniteMeasure Q] {C : ℝ≥0∞} (hC : C ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ C) :
    klInf Q S ≠ ⊥ := by
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (Q.real univ - C.toReal))
    (le_klInf_iff.2 fun P hP ↦ ?_)
  have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt hC.lt_top⟩
  refine le_trans ?_ measureReal_univ_sub_le_klIntegral
  exact EReal.coe_le_coe_iff.2 (sub_le_sub_left (ENNReal.toReal_mono hC (hS P hP)) _)

/-- The smallest relative entropy from `n ≠ 0` observations of law `Q`, a probability measure, to
the `n`-sample null of a null of finite measures is `n` times the smallest relative entropy from
`Q` to the null. -/
theorem klInf_pi_sampleNull (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsFiniteMeasure P) {n : ℕ} (hn : n ≠ 0) :
    klInf (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) = n * klInf Q S := by
  have hpi (P : Measure Ω) (hP : P ∈ S) :
      klIntegral (Measure.pi fun _ : Fin n ↦ Q) (Measure.pi fun _ : Fin n ↦ P) =
        n * klIntegral Q P := by
    have := hS P hP
    rw [klIntegral_pi_const, Fintype.card_fin]
  refine le_antisymm ?_ (le_klInf_iff.2 (forall_mem_sampleNull.2 fun P hP ↦ ?_))
  · -- divide by `n`, to compare with each `klIntegral Q P`
    have hn0 : (0 : EReal) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine (EReal.div_le_iff_le_mul hn0 (EReal.natCast_ne_top n)).1
      (le_klInf_iff.2 fun P hP ↦ (EReal.div_le_iff_le_mul hn0 (EReal.natCast_ne_top n)).2 ?_)
    exact (klInf_le_klIntegral (pi_mem_sampleNull hP)).trans_eq (hpi P hP)
  · rw [hpi P hP]
    exact mul_le_mul_of_nonneg_left (klInf_le_klIntegral hP) (by positivity)

/-- The smallest relative entropy from a probability measure `Q` to a nonempty set of mixtures
`(1 - ε) ν + ε Q`, each with a probability measure `ν` singular to `Q`, is `log (1 / ε)`, for
`ε ≤ 1`. -/
theorem klInf_mixture_of_mutuallySingular [IsProbabilityMeasure Q] {ε : ℝ≥0∞} (hS : S.Nonempty)
    (h : ∀ P ∈ S, ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ ν ⟂ₘ Q ∧ P = (1 - ε) • ν + ε • Q)
    (hε : ε ≤ 1) :
    klInf Q S = ENNReal.log ε⁻¹ := by
  have hkl (P : Measure Ω) (hP : P ∈ S) : klIntegral Q P = ENNReal.log ε⁻¹ := by
    obtain ⟨ν, hν, hνQ, rfl⟩ := h P hP
    have : IsProbabilityMeasure ((1 - ε) • ν + ε • Q) := ⟨by simp [tsub_add_cancel_of_le hε]⟩
    rw [klIntegral_eq_klDiv (measure_univ.trans measure_univ.symm),
      klDiv_mixture_of_mutuallySingular hνQ hε]
  rw [klInf_def, biInf_congr hkl, biInf_const hS]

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

/-- **A complete class of e-variables contains one with the largest e-power**: if every e-variable
for a null `S` of measures of mass at most one is at most a member of the class `𝓒` of e-variables,
almost surely under the finite measure `Q`, then some member of `𝓒` attains the largest e-power
under `Q`. No integrability is assumed, and the value may be `⊤`. -/
theorem isGreatest_maxEPower_of_isCompleteClass [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    {𝓒 : Set (Ω → ℝ≥0∞)} (h𝓒 : (ae Q).IsCompleteClass {X | IsEVar X S} 𝓒) :
    IsGreatest ((fun X : Ω → ℝ≥0∞ ↦ ∫ᵉ ω, ENNReal.log (X ω) ∂Q) '' 𝓒) (maxEPower Q S) := by
  refine (h𝓒.isGreatest_image_iff fun X Y hXY ↦
    eintegral_mono_ae (hXY.mono fun _ h ↦ ENNReal.log_le_log h)).2
      ⟨⟨numeraire Q S, (isNumeraire_numeraire Q hS).isEVar,
        (maxEPower_eq_eintegral_numeraire hS).symm⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact hX.eintegral_log_le_maxEPower Q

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

/-- **A function whose means on the null are at most `D`**, with `D ≠ 0, ∞`, has expected logarithm
at most `log D` plus the largest e-power, under a probability measure `Q`. -/
theorem eintegral_log_le_log_add_maxEPower [IsProbabilityMeasure Q] {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {D : ℝ≥0∞} (hD : D ≠ 0) (hD' : D ≠ ∞) (h : ∀ P ∈ S, ∫⁻ ω, X ω ∂P ≤ D) :
    ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≤ ENNReal.log D + maxEPower Q S := by
  -- `X / D` is an e-variable
  have hE : IsEVar (fun ω ↦ D⁻¹ * X ω) S := by
    refine ⟨hX.const_mul _, fun P hP ↦ ?_⟩
    rw [lintegral_const_mul _ hX]
    exact (mul_le_mul_right (h P hP) _).trans (ENNReal.inv_mul_le_one D)
  have h1 := hE.eintegral_log_le_maxEPower Q
  rw [eintegral_log_const_mul (by simpa) (by simpa) hX.aemeasurable, ENNReal.log_inv] at h1
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (.inl (by simpa)) (.inl (by simpa))).1 h1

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

/-- **Weak duality**: for a probability measure `Q` and a null `S` of finite measures, the largest
e-power of `S` is at most the smallest relative entropy to `S`. -/
theorem maxEPower_le_klInf [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    maxEPower Q S ≤ klInf Q S := by
  refine maxEPower_le_iff.2 fun X hX ↦ le_klInf_iff.2 fun P hP ↦ ?_
  have := hS P hP
  by_cases h_ac : Q ≪ P
  swap
  · simp [klIntegral_of_not_ac h_ac]
  by_cases h_int : Integrable (llr Q P) Q
  swap
  · simp [klIntegral_of_not_integrable h_int]
  rw [klIntegral_eq_eintegral_log_inv_rnDeriv h_ac h_int]
  exact eintegral_log_isEVar_le_eintegral_rnDeriv (subset_effectiveSet hP) h_ac hX

/-- If the largest e-power of a null `S` of measures of mass at most one under `Q` is finite, then
`Q` is absolutely continuous with respect to `S`: every measurable set that is null for every
member of `S` is `Q`-null. -/
theorem absolutelyContinuousSet_of_maxEPower_ne_top (hS : ∀ P ∈ S, P univ ≤ 1)
    (h : maxEPower Q S ≠ ⊤) : Q.AbsolutelyContinuousSet S := by
  refine Measure.absolutelyContinuousSet_iff.mpr fun s hs hSs ↦ ?_
  by_contra hQs
  -- an e-variable equal to `∞` on `s` and to `1` elsewhere has an infinite expected logarithm
  classical
  have hX : IsEVar (s.piecewise (fun _ ↦ ∞) 1) S := (isEVar_one hS).piecewise_top hs hSs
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
  have : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  refine le_antisymm ((maxEPower_le_klInf (by simpa)).trans_eq klInf_singleton) ?_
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

/-- **Observing less.** Let `Q` and `P` be probability measures and `X ≥ 0` a function that is
measurable for a sub-σ-algebra `m`, with integral at most `1` under `P`. Then the expected logarithm
of `X` under `Q` is at most the relative entropy between the restrictions of `Q` and `P` to `m`. -/
theorem eintegral_log_le_klDiv_trim {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable[m] X) (hX1 : ∫⁻ ω, X ω ∂P ≤ 1) :
    ∫ᵉ ω, ENNReal.log (X ω) ∂Q ≤ klDiv (Q.trim hm) (P.trim hm) := by
  have hE : IsEVar (m𝓧 := m) X {P.trim hm} := by
    refine ⟨hX, ?_⟩
    rintro μ rfl
    rwa [lintegral_trim hm hX]
  rw [← eintegral_trim hm hX.ennreal_log, ← maxEPower_singleton_eq_klDiv]
  exact hE.eintegral_log_le_maxEPower (Q.trim hm)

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
    (Or.inl (lintegral_toENNReal_log_ne_top_of_klDiv_ne_top hKL hX.measurable.aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top hX1)))]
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

/-- **One function bounds all the e-variables.** Let `Q` be a probability measure and `f` a real
function such that the mean under `Q` of every e-variable for `S`, weighted by `exp (-f)`, is at
most `exp c`. Then the largest e-power, hence the expected logarithm of every e-variable for `S`, is
at most `∫ f ∂Q + c`. The integral of `f` is taken in `EReal`; for an integrable `f` it is the
Bochner integral (Statlib's `eintegral_eq_integral`). -/
theorem maxEPower_le_eintegral_add [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : AEMeasurable f Q)
    {c : ℝ} (h : ∀ X, IsEVar X S →
      ∫⁻ ω, X ω * ENNReal.ofReal (Real.exp (-f ω)) ∂Q ≤ ENNReal.ofReal (Real.exp c)) :
    maxEPower Q S ≤ ∫ᵉ ω, (f ω : EReal) ∂Q + c :=
  maxEPower_le_iff.2 fun X hX ↦ eintegral_log_le_eintegral_add_of_lintegral_mul_exp_neg_le
    hX.measurable.aemeasurable hf (h X hX)

/-- **Two members of the effective null dominate `Q`, each on one side of an event.** Let `Q` be a
probability measure, `A` a measurable set and `R`, `R'` two members of the effective null of `S`. If
the restriction of `Q` to `A` is at most `exp a • R` and the restriction of `Q` to `Aᶜ` is at most
`exp b • R'`, then the largest e-power is at most `a * Q A + b * Q Aᶜ + log 2`. -/
theorem maxEPower_le_of_restrict_le [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    {R R' : Measure Ω} (hR : R ∈ effectiveSet S) (hR' : R' ∈ effectiveSet S) {a b : ℝ}
    (h : Q.restrict A ≤ ENNReal.ofReal (Real.exp a) • R)
    (h' : Q.restrict Aᶜ ≤ ENNReal.ofReal (Real.exp b) • R') :
    maxEPower Q S ≤ ((a * Q.real A + b * Q.real Aᶜ + Real.log 2 : ℝ) : EReal) := by
  classical
  have hf : Measurable (A.piecewise (fun _ ↦ a) fun _ ↦ b) := by fun_prop (disch := exact hA)
  have hfi : Integrable (A.piecewise (fun _ ↦ a) fun _ ↦ b) Q :=
    Integrable.piecewise hA.nullMeasurableSet integrableOn_const integrableOn_const
  -- on each side, the mean of an e-variable weighted by `exp (-a)` or `exp (-b)` is at most `1`
  have key {B : Set Ω} {T : Measure Ω} {t : ℝ} (hT : T ∈ effectiveSet S)
      (hB : Q.restrict B ≤ ENNReal.ofReal (Real.exp t) • T) {X : Ω → ℝ≥0∞} (hX : IsEVar X S) :
      ∫⁻ ω in B, X ω * ENNReal.ofReal (Real.exp (-t)) ∂Q ≤ 1 := by
    calc ∫⁻ ω in B, X ω * ENNReal.ofReal (Real.exp (-t)) ∂Q
    _ ≤ ∫⁻ ω, X ω * ENNReal.ofReal (Real.exp (-t)) ∂ENNReal.ofReal (Real.exp t) • T :=
      lintegral_mono' hB le_rfl
    _ = ∫⁻ ω, X ω ∂T := by
      rw [lintegral_smul_measure, lintegral_mul_const _ hX.measurable, smul_eq_mul, mul_left_comm,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp
    _ ≤ 1 := hT X hX
  refine (maxEPower_le_eintegral_add (c := Real.log 2) hf.aemeasurable fun X hX ↦ ?_).trans ?_
  · rw [Real.exp_log two_pos, ENNReal.ofReal_ofNat, ← lintegral_add_compl _ hA,
      ← one_add_one_eq_two]
    refine add_le_add ((setLIntegral_congr_fun hA fun ω hω ↦ ?_).trans_le (key hR h hX))
      ((setLIntegral_congr_fun hA.compl fun ω hω ↦ ?_).trans_le (key hR' h' hX))
    · simp only [piecewise_eq_of_mem _ _ _ hω]
    · simp only [piecewise_eq_of_notMem _ _ _ hω]
  · rw [eintegral_eq_integral hfi, ← EReal.coe_add, integral_piecewise hA integrableOn_const
      integrableOn_const]
    simp [mul_comm]

/-- If the measure of density `c ≤ 1` with respect to `ν` is at most a member of `S`, the smallest
relative entropy from a probability measure `Q` to `S` is at most the relative entropy to `ν` plus
the expectation of `log c⁻¹`. The measures `ν` and `P` have mass at most one. -/
theorem klInf_le_klIntegral_add_eintegral_log_inv [IsProbabilityMeasure Q] (hν : ν univ ≤ 1)
    {c : Ω → ℝ≥0∞} (hc : Measurable c) (hc1 : ∀ ω, c ω ≤ 1) (hP : P ∈ S)
    (hP1 : P univ ≤ 1) (hle : ν.withDensity c ≤ P) :
    klInf Q S ≤ klIntegral Q ν + ∫ᵉ ω, ENNReal.log (c ω)⁻¹ ∂Q := by
  have h0 (ω : Ω) : 0 ≤ ENNReal.log (c ω)⁻¹ :=
    ENNReal.zero_le_log_iff.2 (ENNReal.one_le_inv.2 (hc1 ω))
  rcases eq_or_ne (∫ᵉ ω, ENNReal.log (c ω)⁻¹ ∂Q) ⊤ with htop | htop
  · rw [htop, EReal.add_top_of_ne_bot (klIntegral_ne_bot Q ν)]
    exact le_top
  have hc0 : ∀ᵐ ω ∂Q, c ω ≠ 0 := by
    filter_upwards [ae_ne_top_of_eintegral_ne_top (by fun_prop) (eintegrable_of_nonneg h0) htop]
      with ω hω h
    simp [h] at hω
  rw [← maxEPower_singleton hν]
  calc klInf Q S ≤ klIntegral Q P := klInf_le_klIntegral hP
    _ = maxEPower Q {P} := (maxEPower_singleton hP1).symm
    _ ≤ _ := maxEPower_singleton_le_add_eintegral_log_inv hc hc1 hc0 hle htop

/-- **Additivity on products of nulls**: the largest e-power of the products of the members of
two nulls, under a product of probability measures, is the sum of the largest e-powers. This is
Statlib's `maxUtility_prod_eq_add`. -/
theorem maxEPower_prod_eq_add {Q₁ : Measure Ω} {Q₂ : Measure Ω'} [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] {S₁ : Set (Measure Ω)} {S₂ : Set (Measure Ω')}
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hS₂ : ∀ P ∈ S₂, P univ ≤ 1) :
    maxEPower (Q₁.prod Q₂) (image2 Measure.prod S₁ S₂) = maxEPower Q₁ S₁ + maxEPower Q₂ S₂ :=
  maxUtility_prod_eq_add Q₁ Q₂ hS₁ hS₂

/-- **An independent variable of a known law does not change the largest e-power.** For probability
measures `π` and `Q` and a null `S` of measures of mass at most one, the largest e-power of
`π.prod Q` against the products `π.prod P`, `P ∈ S`, is that of `Q` against `S`. -/
theorem maxEPower_prod_left (π : Measure Ω') [IsProbabilityMeasure π] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) :
    maxEPower (π.prod Q) (image2 Measure.prod {π} S) = maxEPower Q S := by
  rw [maxEPower_prod_eq_add (by simp) hS, maxEPower_singleton_eq_klDiv, klDiv_self,
    EReal.coe_ennreal_zero, zero_add]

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

/-- **The largest e-power of a measure carried by the range of a measurable embedding** `φ` is that
against the restrictions `P.comap φ` of the members `P` of the null to this range. -/
theorem _root_.MeasurableEmbedding.maxEPower_map_left {φ : Ω → Ω'} (hφ : MeasurableEmbedding φ)
    (Q : Measure Ω) (S : Set (Measure Ω')) :
    maxEPower (Q.map φ) S = maxEPower Q (Measure.comap φ '' S) := by
  refine le_antisymm (maxEPower_le_iff.2 fun Y hY ↦ ?_) (maxEPower_le_iff.2 fun X hX ↦ ?_)
  · rw [eintegral_map hY.measurable.ennreal_log hφ.measurable]
    exact (hY.comp_measurableEmbedding hφ).eintegral_log_le_maxEPower Q
  · have hX' := hX.extend_zero hφ
    refine le_of_eq_of_le ?_ (hX'.eintegral_log_le_maxEPower _)
    rw [eintegral_map hX'.measurable.ennreal_log hφ.measurable]
    simp_rw [hφ.injective.extend_apply]

/-! ### Bounds from masses -/

/-- Let `Q` be a probability measure. If a set `N` carries `Q` and has mass at most `1 / c` under
every member of the null, then the largest e-power is at least `log c`. The set `N` need not be
measurable. -/
theorem log_le_maxEPower_of_forall_measure_le [IsProbabilityMeasure Q] {N : Set Ω} (hN : Q Nᶜ = 0)
    {c : ℝ≥0∞} (h : ∀ P ∈ S, P N ≤ c⁻¹) : ENNReal.log c ≤ maxEPower Q S := by
  -- `c` times the indicator of a measurable subset of `N` that carries `Q` is an e-variable
  set N' := (toMeasurable Q Nᶜ)ᶜ
  have hN' : MeasurableSet N' := (measurableSet_toMeasurable Q Nᶜ).compl
  have hQN' : Q N'ᶜ = 0 := by rwa [compl_compl, measure_toMeasurable]
  have hE : IsEVar (N'.indicator fun _ ↦ c) S := (isEVar_indicator_const_iff hN').2 fun P hP ↦
    (measure_mono (compl_subset_comm.1 (subset_toMeasurable Q Nᶜ))).trans (h P hP)
  rw [maxEPower_def, ← logUtility_apply, ← logUtility.eintegral_comp_indicator_const hQN']
  exact hE.eintegral_le_maxUtility Q logUtility

/-- Let `Q` be a probability measure. If every measurable set charged by `Q` has mass at least
`1 / c` under the members of the null, in supremum, then the largest e-power is at most `log c`. The
hypothesis holds in particular when every such set contains a point of mass at least `1 / c` under
some member of the null. -/
theorem maxEPower_le_log_of_forall_inv_le_iSup_measure [IsProbabilityMeasure Q] {c : ℝ≥0∞}
    (h : ∀ B, MeasurableSet B → Q B ≠ 0 → c⁻¹ ≤ ⨆ P ∈ S, P B) :
    maxEPower Q S ≤ ENNReal.log c := by
  refine maxEPower_le_iff.2 fun E hE ↦ ?_
  calc ∫ᵉ ω, ENNReal.log (E ω) ∂Q
  _ ≤ ∫ᵉ _, ENNReal.log c ∂Q := eintegral_mono_ae <|
    (hE.ae_le_of_forall_inv_le_iSup_measure h).mono fun _ ↦ ENNReal.log_le_log
  _ = ENNReal.log c := by simp

/-- The largest e-power at the point mass at `x`, on a space with measurable singletons, is
`log (1 / c)`, where `c` is the supremum of the masses that the members of the null give to `x`. -/
theorem maxEPower_dirac [MeasurableSingletonClass Ω] (x : Ω) (S : Set (Measure Ω)) :
    maxEPower (Measure.dirac x) S = ENNReal.log (⨆ P ∈ S, P {x})⁻¹ := by
  refine le_antisymm (maxEPower_le_log_of_forall_inv_le_iSup_measure fun B hB hxB ↦ ?_)
    (log_le_maxEPower_of_forall_measure_le (N := {x}) (by simp) fun P hP ↦ ?_)
  · have hx : x ∈ B := by simpa [Measure.dirac_apply' x hB] using hxB
    rw [inv_inv]
    exact iSup₂_mono fun P _ ↦ measure_mono (Set.singleton_subset_iff.2 hx)
  · rw [inv_inv]
    exact le_iSup₂ (f := fun P _ ↦ P {x}) P hP

/-- Let `Q` be a probability measure and `S` a null of finite measures. If for every member `P` of
`S` some set carries `Q` and has mass at most `1 / c` under `P`, then the smallest relative entropy
to `S` is at least `log c`. The sets need not be measurable. -/
theorem log_le_klInf_of_forall_exists_measure_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsFiniteMeasure P) {c : ℝ≥0∞} (h : ∀ P ∈ S, ∃ N, Q Nᶜ = 0 ∧ P N ≤ c⁻¹) :
    ENNReal.log c ≤ klInf Q S := by
  refine le_klInf_iff.2 fun P hP ↦ ?_
  obtain ⟨N, hN, hPN⟩ := h P hP
  rw [← klInf_singleton]
  exact (log_le_maxEPower_of_forall_measure_le hN (by simpa using hPN)).trans
    (maxEPower_le_klInf (by simpa using hS P hP))

/-- Let `Q` be a probability measure. If a finite measure of the null is at least `c⁻¹ • Q`, then
the smallest relative entropy to the null is at most `log c`. -/
theorem klInf_le_log_of_smul_le [IsProbabilityMeasure Q] [IsFiniteMeasure P] (hP : P ∈ S)
    {c : ℝ≥0∞} (h : c⁻¹ • Q ≤ P) : klInf Q S ≤ ENNReal.log c :=
  (klInf_le_klIntegral hP).trans (by simpa using klIntegral_le_log_inv_of_smul_le h)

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
  rw [eintegral_add_const (by fun_prop) (by simp) (by simp), eintegral_coe_ennreal, h]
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
