/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LogSqAdjuster
public import LMLExplore.EValues.EProcess.Quantized.Basic
public import LMLExplore.Probability.ProductMeasure.Blocks
import LMLExplore.EValues.TestSupermartingale.IID

/-!
# The quantized e-process of the blocks

Let `S₁` be a set of laws on a measurable space `𝓧` (the null), and `g : (Fin m → 𝓧) → ι` a
measurable map from the blocks of `m` observations to a finite set of cells: a finite measurable
partition of the space of the blocks. The quantized e-process of the partition `g`, for the null
`sampleNull S₁ m` of the `m`-fold products, read along the sequence of the blocks, is an e-process
for the filtration at the ends of the blocks. In general it is not valid at the stopping times of
the filtration of the observations: a bettor who sees the beginning of a block could stop when this
beginning is unfavourable. The *block quantized e-process* [EVR26, Note 71] is the running maximum
of this process over the complete blocks, passed through the adjuster `x ↦ 2 x / (2 + log x) ^ 2`.

* **Validity.** It is an e-process for the filtration of the observations, by the lifting of
  e-processes with a change of time
  (`ProbabilityTheory.IsEProcess.isEProcess_comp_max_partialSups_comp`): at the time `n` of the
  observations, the first `n / m` blocks are complete.
* **Rate.** For independent observations with any law `Q`, its logarithm divided by `n` tends almost
  surely to `blockCellRate Q S₁ g`, `1 / m` times the smallest relative entropy between the laws of
  the cell of a block, infinite values included. The adjuster costs a logarithm of the logarithm, so
  it does not change the rate. The bipolar rate is at least this rate
  (`ProbabilityTheory.blockCellRate_le_bipolarRate`), and it is the supremum of these rates over
  the partitions (`ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map`).

## Main definitions

* `ProbabilityTheory.blockQuantizedEProcess S₁ g`: the block quantized e-process of the null `S₁`
  and of the partition `g` of the blocks.

## Main statements

* `ProbabilityTheory.monotone_blockQuantizedEProcess`,
  `ProbabilityTheory.inv_two_le_blockQuantizedEProcess`: on every path it is nondecreasing, and at
  least `1 / 2`.
* `ProbabilityTheory.isEProcess_blockQuantizedEProcess`: it is an e-process for the i.i.d. laws of
  the members of `S₁`. `ProbabilityTheory.isEProcess_blockQuantizedEProcess_sequentialNull` is the
  same, for any filtration `ℱ` and observations `X t` that are `ℱ (t + 1)`-measurable, for the laws
  under which, for some `P ∈ S₁`, the conditional law of every `X t` given `ℱ t` is `P`.
* `ProbabilityTheory.ae_tendsto_log_blockQuantizedEProcess_div`,
  `ProbabilityTheory.ae_tendsto_log_blockQuantizedEProcess_div_infinitePi`: for independent
  observations with the law `Q`, its rate is almost surely `blockCellRate Q S₁ g`, for `m ≠ 0`.

## Implementation notes

For `m = 0` there is one block, the empty tuple, and the process is constant. Its rate is then `0`,
as `blockCellRate`, unless the null is empty: the process is then infinite.

This file is adapted from `EValuesResearch/Results/ExplicitEProcesses/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the null is a set of probability measures
and the validity is proved for the i.i.d. laws.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 ι : Type*} {m𝓧 : MeasurableSpace 𝓧} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  {S₁ T₁ : Set (Measure 𝓧)} {m : ℕ} {g : (Fin m → 𝓧) → ι} {n : ℕ} {y : ℕ → 𝓧}

/-! ### Definition -/

/-- The **block quantized e-process** of a null `S₁` and a partition `g` of the blocks of `m`
observations [EVR26, Note 71]: at time `n`, the adjuster `x ↦ 2 x / (2 + log x) ^ 2` applied to the
running maximum, over the `n / m` complete blocks, of the quantized e-process of the partition `g`
and of the null of the `m`-fold products, read along the blocks. -/
noncomputable def blockQuantizedEProcess (S₁ : Set (Measure 𝓧)) (g : (Fin m → 𝓧) → ι) (n : ℕ)
    (y : ℕ → 𝓧) : ℝ≥0∞ :=
  logSqAdjuster (max 1 (partialSups
    (fun k ↦ quantizedEProcess (sampleNull S₁ m) g k fun j ↦ seqBlock m j y) (n / m)))

lemma blockQuantizedEProcess_def (S₁ : Set (Measure 𝓧)) (g : (Fin m → 𝓧) → ι) (n : ℕ)
    (y : ℕ → 𝓧) :
    blockQuantizedEProcess S₁ g n y = logSqAdjuster (max 1 (partialSups
      (fun k ↦ quantizedEProcess (sampleNull S₁ m) g k fun j ↦ seqBlock m j y) (n / m))) :=
  (rfl)

/-- The block quantized e-process of a nonempty null starts at `1 / 2`. -/
@[simp]
lemma blockQuantizedEProcess_zero (hS₁ : S₁.Nonempty) (g : (Fin m → 𝓧) → ι) (y : ℕ → 𝓧) :
    blockQuantizedEProcess S₁ g 0 y = 2⁻¹ := by
  simp [blockQuantizedEProcess_def, sampleNull_nonempty_iff.2 hS₁]

/-- The block quantized e-process is at least `1 / 2`. -/
lemma inv_two_le_blockQuantizedEProcess (S₁ : Set (Measure 𝓧)) (g : (Fin m → 𝓧) → ι) (n : ℕ)
    (y : ℕ → 𝓧) : 2⁻¹ ≤ blockQuantizedEProcess S₁ g n y :=
  inv_two_le_logSqAdjuster (le_max_left _ _)

/-- The block quantized e-process is nondecreasing. -/
lemma monotone_blockQuantizedEProcess (S₁ : Set (Measure 𝓧)) (g : (Fin m → 𝓧) → ι) (y : ℕ → 𝓧) :
    Monotone fun n ↦ blockQuantizedEProcess S₁ g n y := fun _ _ h ↦
  isAdmissibleAdjuster_logSqAdjuster.monotoneOn (mem_Ici.2 (le_max_left _ _))
    (mem_Ici.2 (le_max_left _ _))
    (max_le_max le_rfl (partialSups_monotone _ (Nat.div_le_div_right h)))

/-- The block quantized e-process is antitone in the null. -/
@[gcongr]
lemma blockQuantizedEProcess_anti (hST : S₁ ⊆ T₁) :
    blockQuantizedEProcess T₁ g n y ≤ blockQuantizedEProcess S₁ g n y :=
  isAdmissibleAdjuster_logSqAdjuster.monotoneOn (mem_Ici.2 (le_max_left _ _))
    (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl (partialSups_mono
      (fun _ ↦ quantizedEProcess_anti (sampleNull_mono hST m)) _))

variable [MeasurableSingletonClass ι]

/-! ### Validity -/

/-- **The block quantized e-process is an e-process for the sequential nulls of the members of the
null** [EVR26, Note 71]. Let `X t` be `ℱ (t + 1)`-measurable observations and `g` a measurable map
from the blocks of `m` observations to a finite set of cells. For every set `S₁` of measures,
`blockQuantizedEProcess S₁ g` of the observations is an e-process for the probability measures under
which, for some `P ∈ S₁`, the conditional law of every `X t` given `ℱ t` is `P`. -/
theorem isEProcess_blockQuantizedEProcess_sequentialNull {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} (S₁ : Set (Measure 𝓧))
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) (hg : Measurable g) :
    IsEProcess (fun n ω ↦ blockQuantizedEProcess S₁ g n fun t ↦ X t ω) ℱ
      (⋃ P ∈ S₁, sequentialNull (fun _ _ ↦ {P}) X ℱ) := by
  have hY (j : ℕ) : Measurable[ℱ.comp (mul_left_mono (a := m)) (j + 1)]
      fun ω ↦ seqBlock m j fun t ↦ X t ω :=
    (Filtration.measurable_comp_iff ..).2 (measurable_seqBlock_comp hX m j)
  -- along the blocks, an e-process for the filtration at the ends of the blocks
  have h := (isEProcess_quantizedEProcess_sequentialNull (sampleNull S₁ m) hY hg).anti_set
    (iUnion_sequentialNull_subset_iUnion_sequentialNull_seqBlock S₁ hX m)
  convert h.isEProcess_comp_max_partialSups_comp isAdmissibleAdjuster_logSqAdjuster.toIsAdjuster
    (ℱ := ℱ) (s := (· / m)) (fun μ hμ ↦ ?_) (fun n ↦ ?_) using 3 with n ω
  · rw [blockQuantizedEProcess_def, Pi.partialSups_apply]
  · obtain ⟨P, _, hμ⟩ := mem_iUnion₂.1 hμ
    exact (isProbabilityMeasure_of_mem_sequentialNull hμ).measure_univ.le
  · rw [Filtration.comp_apply]
    exact ℱ.mono (Nat.div_mul_le_self n m)

/-- **The block quantized e-process is an e-process** [EVR26, Note 71, Proposition 2 (1)], for the
filtration of the observations and the i.i.d. laws of the members of any set `S₁` of measures, and
for any measurable map `g` from the blocks of `m` observations to a finite set of cells. -/
theorem isEProcess_blockQuantizedEProcess (S₁ : Set (Measure 𝓧)) (hg : Measurable g) :
    IsEProcess (blockQuantizedEProcess S₁ g) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull S₁) :=
  (isEProcess_blockQuantizedEProcess_sequentialNull S₁
    (fun t ↦ Filtration.measurable_piLT_apply t.lt_succ_self) hg).iidNull

/-! ### The rate -/

/-- **The rate of the block quantized e-process under an i.i.d. law** [EVR26, Note 71,
Proposition 2 (3)]: for almost every sequence `y` of independent observations with law `Q`,
`(1/n) log (E n y)` tends to `blockCellRate Q S₁ g`, `1 / m` times the smallest relative entropy
from the law of the cell of a block of `m ≠ 0` observations under `Q` to its laws under the null,
also when it is infinite. The null `S₁` is any set of measures of mass at most one. -/
theorem ae_tendsto_log_blockQuantizedEProcess_div_infinitePi (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hm : m ≠ 0) (hg : Measurable g) :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ENNReal.log (blockQuantizedEProcess S₁ g n y) / n) atTop
        (𝓝 (blockCellRate Q S₁ g)) := by
  have hS₁m := measure_univ_le_one_of_mem_sampleNull hS₁ m
  -- the blocks are independent, with law the `m`-fold product of `Q`
  filter_upwards [(measurePreserving_seqBlock_infinitePi (fun _ ↦ Q) m).quasiMeasurePreserving.ae
    (ae_tendsto_log_quantizedEProcess_div_infinitePi (Measure.pi fun _ : Fin m ↦ Q) hS₁m hg)]
    with y hy
  simp only [blockQuantizedEProcess_def, blockCellRate_def]
  refine tendsto_log_logSqAdjuster_max_one_partialSups_div (fun k hk ↦ ?_) (cellRate_nonneg hS₁m)
    hy hm
  -- an infinite value is absorbing, so the rate is infinite
  refine tendsto_nhds_unique hy (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n hkn hn
  rw [quantizedEProcess_eq_top_of_le hS₁m hkn hk, ENNReal.log_top,
    EReal.top_div_of_pos_ne_top (by exact_mod_cast hn) (EReal.natCast_ne_top n)]

/-- For almost every sequence `y` of independent observations with law `Q`, the lower limit of
`(1/n) log (E n y)` is at least `blockCellRate Q S₁ g`, for every block length `m`: for `m = 0` the
latter is `0`. The null `S₁` is any set of measures of mass at most one. -/
lemma ae_blockCellRate_le_liminf_log_blockQuantizedEProcess_div (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hg : Measurable g) :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ Q), blockCellRate Q S₁ g ≤
      liminf (fun n : ℕ ↦ ENNReal.log (blockQuantizedEProcess S₁ g n y) / n) atTop := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine .of_forall fun y ↦ ?_
    rw [blockCellRate_zero, ← ExpGrowth.expGrowthInf_const (b := 2⁻¹) (by simp) (by simp)]
    exact ExpGrowth.expGrowthInf_monotone fun n ↦ inv_two_le_blockQuantizedEProcess S₁ g n y
  · filter_upwards [ae_tendsto_log_blockQuantizedEProcess_div_infinitePi Q hS₁ hm hg] with y hy
    exact hy.liminf_eq.ge

/-- **The rate of the block quantized e-process** [EVR26, Note 71, Proposition 2 (3)]. Let `S₁` be a
null of measures of mass at most one, `g` a measurable map from the blocks of `m ≠ 0` observations
to a finite set of cells, and `X 0, X 1, …` independent observations with law `Q`. Almost surely,
`(1/n) log (E n)` tends to `blockCellRate Q S₁ g`, also when it is infinite. -/
theorem ae_tendsto_log_blockQuantizedEProcess_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Q : Measure 𝓧} {X : ℕ → Ω → 𝓧} (hX : iIndepFun X μ)
    (hXQ : ∀ i, HasLaw (X i) Q μ) (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hm : m ≠ 0) (hg : Measurable g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ENNReal.log (blockQuantizedEProcess S₁ g n fun i ↦ X i ω) / n) atTop
        (𝓝 (blockCellRate Q S₁ g)) := by
  have := hX.isProbabilityMeasure
  have : IsProbabilityMeasure Q := (hXQ 0).isProbabilityMeasure_iff.1 this
  have h := hX.hasLaw_infinitePi hXQ (.of_eval fun i ↦ (hXQ i).aemeasurable)
  exact ae_of_ae_map h.aemeasurable
    (h.map_eq ▸ ae_tendsto_log_blockQuantizedEProcess_div_infinitePi Q hS₁ hm hg)

end ProbabilityTheory
