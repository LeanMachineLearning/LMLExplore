/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.EValues.EProcess.Quantized.Blocks
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.EProcess.Closure

/-!
# Mixtures of quantized e-processes

Let `S₁` be a set of laws on a measurable space `𝓧` (the null), `w k` weights of sum at most one,
and, for every `k` in a countable type, a finite measurable partition of `𝓧`, written as a map
`f k : 𝓧 → ι k` to its cells, or a finite measurable partition of the blocks of `m k` observations,
written as a map `g k : (Fin (m k) → 𝓧) → ι k`. The numbers of cells and the block lengths can
depend on `k`. This file studies the mixtures

  `∑' k, w k * quantizedEProcess S₁ (f k) n` and `∑' k, w k * blockQuantizedEProcess S₁ (g k) n`

of the quantized e-processes of these partitions [EVR26, Note 71].

* **Validity.** They are e-processes for the filtration of the observations, for every null.
* **Cost.** On every path, the logarithm of the mixture is at least that of the e-process of each
  partition plus the logarithm of its weight.
* **Rate.** For nonzero weights and independent observations with any law `Q`, almost surely the
  mixture grows at least at the supremum of the rates of the partitions, `⨆ k, cellRate Q S₁ (f k)`
  or `⨆ k, blockCellRate Q S₁ (g k)`. No e-process for the i.i.d. null of probability measures grows
  faster than the bipolar rate, so the mixture attains the bipolar rate wherever this supremum is
  the bipolar rate.

## Main definitions

* `ProbabilityTheory.quantizedMixture w S₁ f`: the mixture with weights `w` of the quantized
  e-processes of the partitions `f k` of the observation space.
* `ProbabilityTheory.blockQuantizedMixture w S₁ g`: the mixture with weights `w` of the block
  quantized e-processes of the partitions `g k` of the blocks of `m k` observations.

## Main statements

* `ProbabilityTheory.isEProcess_quantizedMixture`,
  `ProbabilityTheory.isEProcess_blockQuantizedMixture`: the mixtures are e-processes for the i.i.d.
  laws of the members of `S₁`. With the suffix `_sequentialNull`, for any filtration `ℱ` and
  observations `X t` that are `ℱ (t + 1)`-measurable, they are e-processes for the laws under which,
  for some `P ∈ S₁`, the conditional law of every `X t` given `ℱ t` is `P`.
* `ProbabilityTheory.log_add_log_le_log_quantizedMixture`,
  `ProbabilityTheory.log_add_log_le_log_blockQuantizedMixture`: on every path a mixture loses at
  most the logarithm of the weight of each partition.
* `ProbabilityTheory.ae_iSup_cellRate_le_liminf_log_quantizedMixture_div`,
  `ProbabilityTheory.ae_iSup_blockCellRate_le_liminf_log_blockQuantizedMixture_div`: almost surely,
  the mixture grows at least at the supremum of the rates of the partitions.
* `ProbabilityTheory.attainsBipolarRate_quantizedMixture`,
  `ProbabilityTheory.attainsBipolarRate_blockQuantizedMixture`: the mixture attains the bipolar rate
  on every class on which the bipolar rate is at most the supremum of the rates of the partitions.

## Implementation notes

The weights are any elements of `ℝ≥0∞` of sum at most one, and they are asked to be nonzero only for
the statements on the rate. The partitions are indexed by a countable type, which can be finite.

This file is adapted from `EValuesResearch/Results/ExplicitEProcesses/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the partitions are indexed by `ℕ`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 κ : Type*} {m𝓧 : MeasurableSpace 𝓧} {ι : κ → Type*} [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] [∀ k, MeasurableSpace (ι k)] {w : κ → ℝ≥0∞}
  {S₁ T₁ 𝒬 : Set (Measure 𝓧)} {n : ℕ} {y : ℕ → 𝓧}

/-! ### Mixtures over partitions of the observation space -/

section Quantized

variable {f : ∀ k, 𝓧 → ι k}

/-- The **mixture of the quantized e-processes** of the partitions `f k` of the observation space,
with weights `w k` [EVR26, Note 71]. -/
noncomputable def quantizedMixture (w : κ → ℝ≥0∞) (S₁ : Set (Measure 𝓧)) (f : ∀ k, 𝓧 → ι k) (n : ℕ)
    (y : ℕ → 𝓧) : ℝ≥0∞ :=
  ∑' k, w k * quantizedEProcess S₁ (f k) n y

lemma quantizedMixture_def (w : κ → ℝ≥0∞) (S₁ : Set (Measure 𝓧)) (f : ∀ k, 𝓧 → ι k) (n : ℕ)
    (y : ℕ → 𝓧) :
    quantizedMixture w S₁ f n y = ∑' k, w k * quantizedEProcess S₁ (f k) n y := (rfl)

/-- For a nonempty null, the mixture of quantized e-processes starts at the sum of the weights. -/
@[simp]
lemma quantizedMixture_zero (w : κ → ℝ≥0∞) (hS₁ : S₁.Nonempty) (f : ∀ k, 𝓧 → ι k) (y : ℕ → 𝓧) :
    quantizedMixture w S₁ f 0 y = ∑' k, w k := by
  simp [quantizedMixture_def, hS₁]

/-- The mixture of quantized e-processes is antitone in the null. -/
@[gcongr]
lemma quantizedMixture_anti (hST : S₁ ⊆ T₁) :
    quantizedMixture w T₁ f n y ≤ quantizedMixture w S₁ f n y :=
  tsum_le_tsum fun k ↦ mul_le_mul_right (quantizedEProcess_anti hST) (w k)

/-- **The mixture loses at most the logarithm of the weight of each partition** [EVR26, Note 71],
on every path. -/
lemma log_add_log_le_log_quantizedMixture (w : κ → ℝ≥0∞) (S₁ : Set (Measure 𝓧))
    (f : ∀ k, 𝓧 → ι k) (n : ℕ) (y : ℕ → 𝓧) (k : κ) :
    ENNReal.log (w k) + ENNReal.log (quantizedEProcess S₁ (f k) n y) ≤
      ENNReal.log (quantizedMixture w S₁ f n y) :=
  ENNReal.log_add_log_le_log_tsum_mul w (fun k ↦ quantizedEProcess S₁ (f k) n y) k

variable [∀ k, MeasurableSingletonClass (ι k)]

/-- **A mixture of quantized e-processes is an e-process for the sequential nulls of the members of
the null** [EVR26, Note 71]. Let `X t` be `ℱ (t + 1)`-measurable observations, `f k`, for `k` in a
countable type, measurable maps to finite sets of cells, and `w k` weights of sum at most one. For
every set `S₁` of measures, `quantizedMixture w S₁ f` of the observations is an e-process for the
probability measures under which, for some `P ∈ S₁`, the conditional law of every `X t` given `ℱ t`
is `P`. -/
theorem isEProcess_quantizedMixture_sequentialNull [Countable κ] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} (S₁ : Set (Measure 𝓧))
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) (hf : ∀ k, Measurable (f k)) (hw : ∑' k, w k ≤ 1) :
    IsEProcess (fun n ω ↦ quantizedMixture w S₁ f n fun t ↦ X t ω) ℱ
      (⋃ P ∈ S₁, sequentialNull (fun _ _ ↦ {P}) X ℱ) :=
  isEProcess_tsum_mul (fun k ↦ isEProcess_quantizedEProcess_sequentialNull S₁ hX (hf k)) hw

/-- **A mixture of quantized e-processes is an e-process** [EVR26, Note 71], for the i.i.d. laws of
the members of any set `S₁` of measures, countably many measurable maps `f k` to finite sets of
cells, and weights `w k` of sum at most one. -/
theorem isEProcess_quantizedMixture [Countable κ] (S₁ : Set (Measure 𝓧))
    (hf : ∀ k, Measurable (f k)) (hw : ∑' k, w k ≤ 1) :
    IsEProcess (quantizedMixture w S₁ f) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) :=
  isEProcess_tsum_mul (fun k ↦ isEProcess_quantizedEProcess S₁ (hf k)) hw

/-- **A mixture of quantized e-processes grows at least at the supremum of their rates** [EVR26,
Note 71]: for nonzero weights over countably many partitions, and almost every sequence `y` of
independent observations with law `Q`, the lower limit of `(1/n) log (E n y)` is at least
`⨆ k, cellRate Q S₁ (f k)`. The null `S₁` is any set of measures of mass at most one. -/
theorem ae_iSup_cellRate_le_liminf_log_quantizedMixture_div [Countable κ] (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hf : ∀ k, Measurable (f k))
    (hw0 : ∀ k, w k ≠ 0) :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ⨆ k, cellRate Q S₁ (f k) ≤
      liminf (fun n : ℕ ↦ ENNReal.log (quantizedMixture w S₁ f n y) / n) atTop := by
  filter_upwards [ae_all_iff.2 fun k ↦
    ae_tendsto_log_quantizedEProcess_div_infinitePi Q hS₁ (hf k)] with y hy
  exact (iSup_mono fun k ↦ (hy k).liminf_eq.ge).trans
    (ExpGrowth.iSup_expGrowthInf_le_expGrowthInf_tsum_mul hw0 fun k n ↦
      quantizedEProcess S₁ (f k) n y)

/-- **A mixture of quantized e-processes attains the bipolar rate** [EVR26, Note 71, Theorem 7 (3)]
on a class `𝒬`, for a null `S₁` of probability measures and nonzero weights of sum at most one, if
the bipolar rate of every probability measure `Q ∈ 𝒬` is at most the supremum
`⨆ k, cellRate Q S₁ (f k)` of the rates of the partitions. -/
theorem attainsBipolarRate_quantizedMixture [Countable κ]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hf : ∀ k, Measurable (f k)) (hw0 : ∀ k, w k ≠ 0)
    (hw : ∑' k, w k ≤ 1) (h𝒬 : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      bipolarRate Q S₁ ≤ ⨆ k, cellRate Q S₁ (f k)) :
    AttainsBipolarRate (quantizedMixture w S₁ f) S₁ 𝒬 :=
  attainsBipolarRate_tsum_mul (r := fun k Q ↦ cellRate Q S₁ (f k)) hS₁
    (fun k ↦ isEProcess_quantizedEProcess S₁ (hf k)) hw0 hw
    (fun Q _ _ k ↦ (ae_tendsto_log_quantizedEProcess_div_infinitePi Q
      (fun P hP ↦ (hS₁ P hP).measure_univ.le) (hf k)).mono fun _ hy ↦ hy.liminf_eq.ge) h𝒬

end Quantized

/-! ### Mixtures over partitions of blocks -/

section Blocks

variable {m : κ → ℕ} {g : ∀ k, (Fin (m k) → 𝓧) → ι k}

/-- The **mixture of the block quantized e-processes** of the partitions `g k` of the blocks of
`m k` observations, with weights `w k` [EVR26, Note 71]. -/
noncomputable def blockQuantizedMixture (w : κ → ℝ≥0∞) (S₁ : Set (Measure 𝓧))
    (g : ∀ k, (Fin (m k) → 𝓧) → ι k) (n : ℕ) (y : ℕ → 𝓧) : ℝ≥0∞ :=
  ∑' k, w k * blockQuantizedEProcess S₁ (g k) n y

lemma blockQuantizedMixture_def (w : κ → ℝ≥0∞) (S₁ : Set (Measure 𝓧))
    (g : ∀ k, (Fin (m k) → 𝓧) → ι k) (n : ℕ) (y : ℕ → 𝓧) :
    blockQuantizedMixture w S₁ g n y = ∑' k, w k * blockQuantizedEProcess S₁ (g k) n y := (rfl)

/-- For a nonempty null, the mixture of block quantized e-processes starts at half the sum of the
weights. -/
@[simp]
lemma blockQuantizedMixture_zero (w : κ → ℝ≥0∞) (hS₁ : S₁.Nonempty)
    (g : ∀ k, (Fin (m k) → 𝓧) → ι k) (y : ℕ → 𝓧) :
    blockQuantizedMixture w S₁ g 0 y = (∑' k, w k) * 2⁻¹ := by
  simp [blockQuantizedMixture_def, hS₁, ENNReal.tsum_mul_right]

/-- The mixture of block quantized e-processes is nondecreasing. -/
lemma monotone_blockQuantizedMixture (w : κ → ℝ≥0∞) (S₁ : Set (Measure 𝓧))
    (g : ∀ k, (Fin (m k) → 𝓧) → ι k) (y : ℕ → 𝓧) :
    Monotone fun n ↦ blockQuantizedMixture w S₁ g n y := fun _ _ h ↦
  tsum_le_tsum fun k ↦
    mul_le_mul_right (monotone_blockQuantizedEProcess S₁ (g k) y h) (w k)

/-- The mixture of block quantized e-processes is antitone in the null. -/
@[gcongr]
lemma blockQuantizedMixture_anti (hST : S₁ ⊆ T₁) :
    blockQuantizedMixture w T₁ g n y ≤ blockQuantizedMixture w S₁ g n y :=
  tsum_le_tsum fun k ↦ mul_le_mul_right (blockQuantizedEProcess_anti hST) (w k)

/-- **The mixture loses at most the logarithm of the weight of each partition of blocks** [EVR26,
Note 71, Theorem 3], on every path. -/
lemma log_add_log_le_log_blockQuantizedMixture (w : κ → ℝ≥0∞) (S₁ : Set (Measure 𝓧))
    (g : ∀ k, (Fin (m k) → 𝓧) → ι k) (n : ℕ) (y : ℕ → 𝓧) (k : κ) :
    ENNReal.log (w k) + ENNReal.log (blockQuantizedEProcess S₁ (g k) n y) ≤
      ENNReal.log (blockQuantizedMixture w S₁ g n y) :=
  ENNReal.log_add_log_le_log_tsum_mul w (fun k ↦ blockQuantizedEProcess S₁ (g k) n y) k

variable [∀ k, MeasurableSingletonClass (ι k)]

/-- **A mixture of block quantized e-processes is an e-process for the sequential nulls of the
members of the null** [EVR26, Note 71]. Let `X t` be `ℱ (t + 1)`-measurable observations, `g k`, for
`k` in a countable type, measurable maps from the blocks of `m k` observations to finite sets of
cells, and `w k` weights of sum at most one. For every set `S₁` of measures,
`blockQuantizedMixture w S₁ g` of the observations is an e-process for the probability measures
under which, for some `P ∈ S₁`, the conditional law of every `X t` given `ℱ t` is `P`. -/
theorem isEProcess_blockQuantizedMixture_sequentialNull [Countable κ] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} (S₁ : Set (Measure 𝓧))
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) (hg : ∀ k, Measurable (g k)) (hw : ∑' k, w k ≤ 1) :
    IsEProcess (fun n ω ↦ blockQuantizedMixture w S₁ g n fun t ↦ X t ω) ℱ
      (⋃ P ∈ S₁, sequentialNull (fun _ _ ↦ {P}) X ℱ) :=
  isEProcess_tsum_mul (fun k ↦ isEProcess_blockQuantizedEProcess_sequentialNull S₁ hX (hg k)) hw

/-- **A mixture of block quantized e-processes is an e-process** [EVR26, Note 71, Theorem 3], for
the filtration of the observations and the i.i.d. laws of the members of any set `S₁` of measures,
countably many measurable maps `g k` from the blocks of `m k` observations to finite sets of cells,
and weights `w k` of sum at most one. -/
theorem isEProcess_blockQuantizedMixture [Countable κ] (S₁ : Set (Measure 𝓧))
    (hg : ∀ k, Measurable (g k)) (hw : ∑' k, w k ≤ 1) :
    IsEProcess (blockQuantizedMixture w S₁ g) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull S₁) :=
  isEProcess_tsum_mul (fun k ↦ isEProcess_blockQuantizedEProcess S₁ (hg k)) hw

/-- **A mixture of block quantized e-processes grows at least at the supremum of their rates**
[EVR26, Note 71, Theorem 3]: for nonzero weights over countably many partitions of blocks, and
almost every sequence `y` of independent observations with law `Q`, the lower limit of
`(1/n) log (E n y)` is at least `⨆ k, blockCellRate Q S₁ (g k)`. The null `S₁` is any set of
measures of mass at most one. -/
theorem ae_iSup_blockCellRate_le_liminf_log_blockQuantizedMixture_div [Countable κ]
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hg : ∀ k, Measurable (g k)) (hw0 : ∀ k, w k ≠ 0) :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ⨆ k, blockCellRate Q S₁ (g k) ≤
      liminf (fun n : ℕ ↦ ENNReal.log (blockQuantizedMixture w S₁ g n y) / n) atTop := by
  filter_upwards [ae_all_iff.2 fun k ↦
    ae_blockCellRate_le_liminf_log_blockQuantizedEProcess_div Q hS₁ (hg k)] with y hy
  exact (iSup_mono hy).trans (ExpGrowth.iSup_expGrowthInf_le_expGrowthInf_tsum_mul hw0 fun k n ↦
    blockQuantizedEProcess S₁ (g k) n y)

/-- **A mixture of block quantized e-processes attains the bipolar rate** [EVR26, Note 71,
Theorem 3] on a class `𝒬`, for a null `S₁` of probability measures and nonzero weights of sum at
most one, if the bipolar rate of every probability measure `Q ∈ 𝒬` is at most the supremum
`⨆ k, blockCellRate Q S₁ (g k)` of the rates of the partitions. -/
theorem attainsBipolarRate_blockQuantizedMixture [Countable κ]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hg : ∀ k, Measurable (g k)) (hw0 : ∀ k, w k ≠ 0)
    (hw : ∑' k, w k ≤ 1) (h𝒬 : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      bipolarRate Q S₁ ≤ ⨆ k, blockCellRate Q S₁ (g k)) :
    AttainsBipolarRate (blockQuantizedMixture w S₁ g) S₁ 𝒬 :=
  attainsBipolarRate_tsum_mul (r := fun k Q ↦ blockCellRate Q S₁ (g k)) hS₁
    (fun k ↦ isEProcess_blockQuantizedEProcess S₁ (hg k)) hw0 hw
    (fun Q _ _ k ↦ ae_blockCellRate_le_liminf_log_blockQuantizedEProcess_div Q
      (fun P hP ↦ (hS₁ P hP).measure_univ.le) (hg k)) h𝒬

end Blocks

end ProbabilityTheory
