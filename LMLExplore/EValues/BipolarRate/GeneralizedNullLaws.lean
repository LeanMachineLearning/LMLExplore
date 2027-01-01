/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.Null.GeneralizedNullLaws
import LMLExplore.EValues.BipolarRate.RateFormula
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic

/-!
# The bipolar rate through the generalized null laws

Let `S₁` be a set of probability measures on a measurable space `𝓧` (the null) and `Q₁` a
probability measure on `𝓧` (the alternative), with bipolar rate `d = bipolarRate Q₁ S₁`. The
generalized null laws of `S₁` (`ProbabilityTheory.generalizedNullLaws`) are the limits, for the
convergence on every set of every block, of the laws of the blocks `k ↦ P ^ (k + 1)` of the
members `P` of `S₁`. For such a `ν`, write `H(Q₁ ^ (k + 1) | ν k)` for the divergence over finite
measurable partitions from the law of `k + 1` observations of `Q₁` to the block `ν k`
(`ProbabilityTheory.partitionDivergence`). On every measurable space,

  `d = ⨅ ν, ⨆ k, H(Q₁ ^ (k + 1) | ν k) / (k + 1)`

over the generalized null laws, and the infimum is attained when `S₁` is nonempty: the rate is
the smallest divergence rate from `Q₁` to a generalized null law [DS26, Theorem 4.16]. The
partition formula `ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map` is the other expression
of the same theorem.

Write `(ν k)_c` for the countably additive part of the block `ν k`
(`MeasureTheory.countablyAdditivePart`), with `(ν 0)_c` read on `𝓧` through `x ↦ x 0`. The
infimum over the generalized null laws of `klIntegral Q₁ (ν 0)_c` is at most `d`, and for a
nonempty null some generalized null law has `klIntegral Q₁ (ν 0)_c ≤ d`. If, for every
generalized null law `ν` and every `k`, `(ν k)_c` is the `(k + 1)`-th power of `(ν 0)_c`, then

  `d = ⨅ ν, klIntegral Q₁ (ν 0)_c`,

and the `(ν 0)_c` are in the i.i.d. saturation `ProbabilityTheory.iidSaturation` of the null
[EVR26, Note 43, Corollary 5]. This hypothesis holds on a countable space with measurable
singletons (`ProbabilityTheory.countablyAdditivePart_eq_pi_of_mem_generalizedNullLaws`). The rate is
the smallest divergence to the i.i.d. saturation without this hypothesis
(`LMLExplore.EValues.BipolarRate.RateFormula`).

## Main statements

* `ProbabilityTheory.maxLogGrowth_le_partitionDivergence_of_mem_generalizedNullLaws`,
  `ProbabilityTheory.bipolarRate_le_iSup_partitionDivergence_div_of_mem_generalizedNullLaws`: for a
  null of measures of mass at most one, the growth of `k + 1` observations, and the bipolar rate,
  are at most the divergence, and the divergence rate, to a generalized null law.
* `ProbabilityTheory.mem_iidSaturation_of_pi_le_of_mem_generalizedNullLaws`: a finite measure whose
  powers are below the blocks of a generalized null law is in the i.i.d. saturation.
* `ProbabilityTheory.exists_mem_generalizedNullLaws_pi_le_and_klIntegral_eq_bipolarRate`: for a
  nonempty null of probability measures, some member `R` of the i.i.d. saturation with
  `klIntegral Q₁ R = d` has its powers below the blocks of a generalized null law.
* `ProbabilityTheory.exists_mem_generalizedNullLaws_forall_partitionDivergence_le`,
  `ProbabilityTheory.exists_mem_generalizedNullLaws_bipolarRate_eq`: for a nonempty null of
  probability measures, there is a generalized null law at the bipolar rate.
* `ProbabilityTheory.bipolarRate_eq_iInf_generalizedNullLaws`: the bipolar rate is the smallest
  divergence rate to a generalized null law [DS26, Theorem 4.16].
* `exists_mem_generalizedNullLaws_klIntegral_countablyAdditivePart_le_bipolarRate` (in
  `ProbabilityTheory`), `ProbabilityTheory.iInf_klIntegral_countablyAdditivePart_le_bipolarRate`:
  for a nonempty null of probability measures, some generalized null law `ν` has
  `klIntegral Q₁ (ν 0)_c ≤ d`; for every null of probability measures, the infimum over the
  generalized null laws `ν` of `klIntegral Q₁ (ν 0)_c` is at most `d`.
* `ProbabilityTheory.map_countablyAdditivePart_mem_iidSaturation`: for a null of measures of mass
  at most one and a generalized null law `ν`, if `(ν k)_c` is the `(k + 1)`-th power of `(ν 0)_c`
  for every `k`, then `(ν 0)_c` is in the i.i.d. saturation.
* `ProbabilityTheory.bipolarRate_eq_iInf_klIntegral_countablyAdditivePart`: for a null of
  probability measures, if `(ν k)_c` is the `(k + 1)`-th power of `(ν 0)_c` for every generalized
  null law `ν` and every `k`, then `d = ⨅ ν, klIntegral Q₁ (ν 0)_c` [EVR26, Note 43, Corollary 5].

## Implementation notes

* **`d` is at most the divergence rate to every generalized null law.** The countably additive
  part of `ν k` is in the effective null of the `(k + 1)`-sample null
  (`ProbabilityTheory.countablyAdditivePart_mem_effectiveSet_sampleNull`), so by duality
  (`ProbabilityTheory.maxEPower_eq_klInf_effectiveSet`) the growth
  `maxLogGrowth Q₁ S₁ (k + 1)` of `k + 1` observations is at most the divergence `klIntegral` to
  it, which is `H(Q₁ ^ (k + 1) | ν k)`.
* **A minimizer.** The smallest divergence `klIntegral Q₁ R = d` to the i.i.d. saturation is
  attained at a measure `R` whose powers are all below limits of the powers of the members of the
  null along one ultrafilter
  (`ProbabilityTheory.exists_ultrafilter_pi_le_and_klIntegral_le_bipolarRate`). On all the sets of
  all the blocks, these limits are a generalized null law `ν`. Since `R ^ (k + 1)` is below `ν k`,
  data processing (`ProbabilityTheory.partitionDivergence_le_klIntegral`) and the tensorization of
  `klIntegral` give `H(Q₁ ^ (k + 1) | ν k) ≤ klIntegral (Q₁ ^ (k + 1)) (R ^ (k + 1)) = (k + 1) d`
  for every `k`. In [DS26, proof of Theorem 4.16], the minimizer comes instead from the compactness
  of the generalized null laws and the finite partitions of the blocks.
* **When the countably additive parts are powers** [EVR26, Note 43, Corollary 5]. If `(ν k)_c`
  is the `(k + 1)`-th power of `(ν 0)_c` for every `k`, then the powers of `(ν 0)_c` are below the
  blocks of `ν`, so `(ν 0)_c` is in the i.i.d. saturation, and the bipolar rate is at most the
  divergence to every member of the saturation
  (`ProbabilityTheory.bipolarRate_le_klIntegral_of_mem_iidSaturation`). Conversely, the measure `R`
  of the previous point is below `ν 0`, read on `𝓧`, hence below `(ν 0)_c`, the largest measure
  below it, so that `klIntegral Q₁ (ν 0)_c ≤ klIntegral Q₁ R = d`.

The blocks are indexed by `k` with `k + 1` observations, as in `ProbabilityTheory.bipolarRate_def`.
A finite measurable partition into `m` cells, some possibly empty, is a measurable map to `Fin m`,
as in `ProbabilityTheory.partitionDivergence`. The statements and proofs are adapted from
`EValuesResearch/Results/Saturation.lean` and `EValuesResearch/Results/SaturationAux.lean`
(commit `83205cb`) in the paper project `RemyDegenne/evalues_research`, which formalize
[DS26, Theorem 4.16; EVR26, Note 43, Corollary 5], rewritten on the API of LMLExplore; the bound
`maxLogGrowth Q₁ S₁ (k + 1) ≤ H(Q₁ ^ (k + 1) | ν k)` now goes through the countably additive part,
and the minimizer through the formula for the rate [EVR26, Note 58].

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*, and
  Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable space*.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}
  {ν : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞}

/-! ### The bipolar rate is at most the divergence rate to a generalized null law -/

/-- **The growth of `k + 1` observations is at most the divergence to a block of a generalized null
law** [DS26, proof of Theorem 4.16]: for a probability measure `Q₁`, a null of measures of
mass at most one and a generalized null law `ν`,
`maxLogGrowth Q₁ S₁ (k + 1) ≤ H(Q₁ ^ (k + 1) | ν k)`. -/
theorem maxLogGrowth_le_partitionDivergence_of_mem_generalizedNullLaws (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hν : ν ∈ generalizedNullLaws S₁)
    (k : ℕ) :
    maxLogGrowth Q₁ S₁ (k + 1) ≤
      partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) := by
  rw [partitionDivergence_eq_klIntegral_countablyAdditivePart_of_mem_generalizedNullLaws _ hS₁ hν,
    maxLogGrowth_def, maxEPower_eq_klInf_effectiveSet (measure_univ_le_one_of_mem_sampleNull hS₁ _)]
  exact klInf_le_klIntegral (countablyAdditivePart_mem_effectiveSet_sampleNull hν k)

/-- **The bipolar rate is at most the divergence rate to every generalized null law**
[DS26, proof of Theorem 4.16]: for a probability measure `Q₁` and a null of measures of mass
at most one, `d ≤ ⨆ k, H(Q₁ ^ (k + 1) | ν k) / (k + 1)` for every generalized null law `ν`. -/
theorem bipolarRate_le_iSup_partitionDivergence_div_of_mem_generalizedNullLaws (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hν : ν ∈ generalizedNullLaws S₁) :
    bipolarRate Q₁ S₁ ≤ ⨆ k : ℕ, partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) /
      ((k + 1 : ℕ) : EReal) := by
  rw [bipolarRate_def]
  exact iSup_mono fun k ↦ EReal.div_le_div_right_of_nonneg (by positivity)
    (maxLogGrowth_le_partitionDivergence_of_mem_generalizedNullLaws Q₁ hS₁ hν k)

/-! ### A generalized null law at the bipolar rate -/

/-- **A measure whose powers are below a generalized null law is in the saturation**: if the power
`R ^ (k + 1)` of a finite measure `R` is at most the block `ν k` of a generalized null law of `S₁`
on the measurable sets, for every `k`, then `R` is in the i.i.d. saturation of `S₁`. -/
theorem mem_iidSaturation_of_pi_le_of_mem_generalizedNullLaws {R : Measure 𝓧} [IsFiniteMeasure R]
    (hν : ν ∈ generalizedNullLaws S₁)
    (hR : ∀ k s, MeasurableSet s → Measure.pi (fun _ : Fin (k + 1) ↦ R) s ≤ ν k s) :
    R ∈ iidSaturation S₁ := by
  refine mem_iidSaturation_iff.2 ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  exact mem_effectiveSet_sampleNull_of_le_of_mem_generalizedNullLaws hν (hR k)

/-- **The minimizer of the formula for the rate is below a generalized null law.** For a probability
measure `Q₁` and a nonempty null `S₁` of probability measures, there are a generalized null law `ν`
and a member `R` of the i.i.d. saturation with `klIntegral Q₁ R` equal to the bipolar rate, such
that `R ^ (k + 1)` is at most the block `ν k` on the measurable sets, for every `k`. -/
theorem exists_mem_generalizedNullLaws_pi_le_and_klIntegral_eq_bipolarRate (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁_ne : S₁.Nonempty) :
    ∃ ν ∈ generalizedNullLaws S₁, ∃ R ∈ iidSaturation S₁,
      (∀ k s, MeasurableSet s → Measure.pi (fun _ : Fin (k + 1) ↦ R) s ≤ ν k s) ∧
      klIntegral Q₁ R = bipolarRate Q₁ S₁ := by
  obtain ⟨𝓥, R, h𝓥, hR1, hRn, hR⟩ :=
    exists_ultrafilter_pi_le_and_klIntegral_le_bipolarRate Q₁ hS₁ hS₁_ne
  have : IsFiniteMeasure R := ⟨hR1.trans_lt ENNReal.one_lt_top⟩
  have hν : (fun k s ↦ ultrafilterContent 𝓥 (fun P ↦ Measure.pi fun _ : Fin (k + 1) ↦ P) s) ∈
      generalizedNullLaws S₁ := by
    rw [generalizedNullLaws_def]
    refine mem_closure_of_tendsto (f := blockLaws) (b := (𝓥 : Filter (Measure 𝓧))) ?_
      (mem_of_superset h𝓥 fun P hP ↦ mem_image_of_mem _ hP)
    simp only [tendsto_pi_nhds, blockLaws_apply]
    exact fun k s ↦ tendsto_ultrafilterContent 𝓥 _ s
  have hRS := mem_iidSaturation_of_pi_le_of_mem_generalizedNullLaws hν fun k ↦ hRn (k + 1)
  exact ⟨_, hν, R, hRS, fun k ↦ hRn (k + 1), hR.antisymm
    (bipolarRate_le_klIntegral_of_mem_iidSaturation Q₁ (fun P hP ↦ (hS₁ P hP).measure_univ.le) hRS)⟩

/-- **A generalized null law at the bipolar rate** [DS26, proof of Theorem 4.16]: for a
probability measure `Q₁` and a nonempty null `S₁` of probability measures, there is a generalized
null law `ν` with `H(Q₁ ^ (k + 1) | ν k) ≤ (k + 1) d` for every `k`, with `d` the bipolar rate. -/
theorem exists_mem_generalizedNullLaws_forall_partitionDivergence_le (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁_ne : S₁.Nonempty) :
    ∃ ν ∈ generalizedNullLaws S₁, ∀ k : ℕ,
      partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) ≤
        ((k + 1 : ℕ) : EReal) * bipolarRate Q₁ S₁ := by
  obtain ⟨ν, hν, R, hRS, hRν, hR⟩ :=
    exists_mem_generalizedNullLaws_pi_le_and_klIntegral_eq_bipolarRate Q₁ hS₁ hS₁_ne
  have := (mem_iidSaturation_iff.1 hRS).1
  refine ⟨ν, hν, fun k ↦ (partitionDivergence_le_klIntegral _ (hRν k) fun s _ ↦
    apply_ne_top_of_mem_generalizedNullLaws (fun P hP ↦ (hS₁ P hP).measure_univ.le) hν k s).trans_eq
      ?_⟩
  simp [klIntegral_pi, hR]

/-- **The infimum over the generalized null laws is attained** [DS26, Theorem 4.16]: for a
probability measure `Q₁` and a nonempty null `S₁` of probability measures, there is a generalized
null law `ν` with `d = ⨆ k, H(Q₁ ^ (k + 1) | ν k) / (k + 1)`. -/
theorem exists_mem_generalizedNullLaws_bipolarRate_eq (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁_ne : S₁.Nonempty) :
    ∃ ν ∈ generalizedNullLaws S₁, bipolarRate Q₁ S₁ = ⨆ k : ℕ,
      partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) / ((k + 1 : ℕ) : EReal) := by
  obtain ⟨ν, hν, hle⟩ := exists_mem_generalizedNullLaws_forall_partitionDivergence_le Q₁ hS₁ hS₁_ne
  refine ⟨ν, hν, le_antisymm (bipolarRate_le_iSup_partitionDivergence_div_of_mem_generalizedNullLaws
    Q₁ (fun P hP ↦ (hS₁ P hP).measure_univ.le) hν) (iSup_le fun k ↦ ?_)⟩
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast k.succ_pos) (EReal.natCast_ne_top _)]
  exact hle k

/-- **The bipolar rate through the generalized null laws** [DS26, Theorem 4.16]: on every
measurable space, for a probability measure `Q₁` and a null `S₁` of probability measures, the
bipolar rate is the smallest divergence rate from `Q₁` to a generalized null law,
`d = ⨅ ν, ⨆ k, H(Q₁ ^ (k + 1) | ν k) / (k + 1)`. -/
theorem bipolarRate_eq_iInf_generalizedNullLaws (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    bipolarRate Q₁ S₁ = ⨅ ν ∈ generalizedNullLaws S₁, ⨆ k : ℕ,
      partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) / ((k + 1 : ℕ) : EReal) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁_ne
  · simp [bipolarRate_empty]
  obtain ⟨ν, hν, hνeq⟩ := exists_mem_generalizedNullLaws_bipolarRate_eq Q₁ hS₁ hS₁_ne
  refine le_antisymm (le_iInf₂ fun ν' hν' ↦
    bipolarRate_le_iSup_partitionDivergence_div_of_mem_generalizedNullLaws Q₁
      (fun P hP ↦ (hS₁ P hP).measure_univ.le) hν') ?_
  rw [hνeq]
  exact iInf₂_le ν hν

/-! ### When the countably additive parts are powers -/

/-- **A generalized null law at which the divergence to the countably additive part of the first
block is at most the bipolar rate** [EVR26, Note 43, proof of Corollary 5]: for a probability
measure `Q₁` and a nonempty null of probability measures, there is a generalized null law `ν` such
that the divergence `klIntegral` from `Q₁` to the countably additive part of `ν 0`, read on `𝓧`, is
at most the bipolar rate. -/
theorem exists_mem_generalizedNullLaws_klIntegral_countablyAdditivePart_le_bipolarRate
    (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hS₁_ne : S₁.Nonempty) :
    ∃ ν ∈ generalizedNullLaws S₁,
      klIntegral Q₁ ((countablyAdditivePart (ν 0)).map fun x ↦ x 0) ≤ bipolarRate Q₁ S₁ := by
  obtain ⟨ν, hν, R, -, hRν, hR⟩ :=
    exists_mem_generalizedNullLaws_pi_le_and_klIntegral_eq_bipolarRate Q₁ hS₁ hS₁_ne
  have := isFiniteMeasure_countablyAdditivePart_of_mem_generalizedNullLaws
    (fun P hP ↦ (hS₁ P hP).measure_univ.le) hν 0
  refine ⟨ν, hν, (klIntegral_anti_right ?_).trans_eq hR⟩
  -- `MeasurableEquiv.piUnique` is the evaluation at `default`, which is `0` by definition
  calc R = (Measure.pi fun _ : Fin (0 + 1) ↦ R).map fun x ↦ x 0 :=
        (measurePreserving_piUnique fun _ : Fin 1 ↦ R).map_eq.symm
    -- `R ^ 1` is below the block `ν 0`, hence below its countably additive part
    _ ≤ _ := Measure.map_mono (le_countablyAdditivePart (hRν 0)) (measurable_pi_apply 0)

/-- **The divergence to the countably additive part of the first block of a generalized null law
can be as small as the bipolar rate** [EVR26, Note 43, proof of Corollary 5]: for a probability
measure `Q₁` and a null of probability measures, the infimum over the generalized null laws `ν` of
the divergence `klIntegral` from `Q₁` to the countably additive part of `ν 0`, read on `𝓧`, is at
most the bipolar rate. -/
theorem iInf_klIntegral_countablyAdditivePart_le_bipolarRate (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    ⨅ ν ∈ generalizedNullLaws S₁,
      klIntegral Q₁ ((countablyAdditivePart (ν 0)).map fun x ↦ x 0) ≤ bipolarRate Q₁ S₁ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁_ne
  · simp [bipolarRate_empty]
  obtain ⟨ν, hν, hle⟩ :=
    exists_mem_generalizedNullLaws_klIntegral_countablyAdditivePart_le_bipolarRate Q₁ hS₁ hS₁_ne
  exact (iInf₂_le ν hν).trans hle

/-- **Under the product hypothesis, the countably additive part of the first block is in the
saturation** [EVR26, Note 43, proof of Corollary 5]: for a null of measures of mass at most one,
if the countably additive part of every block `ν k` of a generalized null law is the `(k + 1)`-th
power of that of `ν 0`, read on `𝓧`, then the latter is in the i.i.d. saturation. -/
theorem map_countablyAdditivePart_mem_iidSaturation (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hν : ν ∈ generalizedNullLaws S₁)
    (hνc : ∀ k : ℕ, countablyAdditivePart (ν k) =
      Measure.pi fun _ : Fin (k + 1) ↦ (countablyAdditivePart (ν 0)).map fun x ↦ x 0) :
    (countablyAdditivePart (ν 0)).map (fun x ↦ x 0) ∈ iidSaturation S₁ := by
  have := isFiniteMeasure_countablyAdditivePart_of_mem_generalizedNullLaws hS₁ hν 0
  refine mem_iidSaturation_of_pi_le_of_mem_generalizedNullLaws hν fun k s hs ↦ ?_
  rw [← hνc k]
  simpa using countablyAdditivePart_apply_le (blockContent hν k) hs

/-- **When the countably additive parts are powers, the rate has one letter**
[EVR26, Note 43, Corollary 5]: for a probability measure `Q₁` and a null `S₁` of probability
measures, if the countably additive part of every block `ν k` of every generalized null law `ν` is
the `(k + 1)`-th power of the countably additive part of `ν 0`, read on `𝓧`, then the bipolar rate
is the smallest divergence `klIntegral` from `Q₁` to the countably additive part of the first block
of a generalized null law. -/
theorem bipolarRate_eq_iInf_klIntegral_countablyAdditivePart (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h : ∀ ν ∈ generalizedNullLaws S₁, ∀ k : ℕ, countablyAdditivePart (ν k) =
      Measure.pi fun _ : Fin (k + 1) ↦ (countablyAdditivePart (ν 0)).map fun x ↦ x 0) :
    bipolarRate Q₁ S₁ = ⨅ ν ∈ generalizedNullLaws S₁,
      klIntegral Q₁ ((countablyAdditivePart (ν 0)).map fun x ↦ x 0) := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  refine le_antisymm (le_iInf₂ fun ν hν ↦ ?_)
    (iInf_klIntegral_countablyAdditivePart_le_bipolarRate Q₁ hS₁)
  exact bipolarRate_le_klIntegral_of_mem_iidSaturation Q₁ hS₁'
    (map_countablyAdditivePart_mem_iidSaturation hS₁' hν (h ν hν))

end ProbabilityTheory
