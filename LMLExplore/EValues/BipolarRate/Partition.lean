/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
import LMLExplore.EValues.BipolarRate.Finite
import LMLExplore.EValues.KLInf.Partition

/-!
# The bipolar rate through finite partitions of blocks

Let `S₁` be a set of probability measures on a measurable space `𝓧` (the null) and `Q₁` a
probability measure on `𝓧` (the alternative). For a block length `k ≥ 1`, a finite measurable
partition `π` of `Fin k → 𝓧` is written as a measurable map `f : (Fin k → 𝓧) → Fin m`, whose
fibers are the cells (some of them possibly empty), and the relative entropy of the restrictions
to `π` of the `k`-fold products `Q₁ ^ k` and `P ^ k` is the relative entropy `klDiv` of their
images under `f`, `H_π(Q₁ ^ k | P ^ k) = ∑_{A ∈ π} Q₁ ^ k (A) log (Q₁ ^ k (A) / P ^ k (A))`. On
every measurable space, the bipolar rate `d = bipolarRate Q₁ S₁` is

  `d = ⨆ k, ⨆ π, (1 / k) * ⨅ P ∈ S₁, H_π(Q₁ ^ k | P ^ k)`

[EVR26, Note 43, Theorem 4]. Nothing else is asked of `S₁`, and both sides may be infinite. Each
term involves only finitely many masses of cells. The smallest relative entropy `klInf Q₁ S₁` is
also an upper bound on `d` (`ProbabilityTheory.bipolarRate_le_klInf`), but it can be larger, even
for a weakly closed null on `ℕ` (`LMLExplore.EValues.Examples.BipolarRate.ClosedNull`).

* `d` is at most the supremum. An e-variable is approximated, in expected logarithm, by
  e-variables that are functions of a finite measurable partition
  (`ProbabilityTheory.maxEPower_eq_iSup_maxEPower_map`), and on the cells of a partition of the
  blocks of `k` observations the largest e-power is at most the smallest relative entropy
  (`ProbabilityTheory.maxEPower_le_klInf`).
* `d` is at least the supremum. Take the blocks of `k` observations as observations and collapse
  each block to its cell of `π`. The rate of the blocks is `k d`
  (`ProbabilityTheory.bipolarRate_pi_sampleNull`), collapsing does not increase it
  (`ProbabilityTheory.bipolarRate_map_le`), and on the finite set of the cells the rate is the
  smallest relative entropy (`ProbabilityTheory.bipolarRate_eq_klInf_of_finite`).

## Main statements

* `ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map`: the bipolar rate as a supremum over the
  finite measurable partitions of the blocks [EVR26, Note 43, Theorem 4].

## Implementation notes

The finite measurable partitions are measurable maps to `Fin m`, as in
`ProbabilityTheory.partitionDivergence`, and the relative entropy of the restrictions to a
partition is the relative entropy `klDiv` of the images. The statement is written with
`/ (k + 1)`, as `ProbabilityTheory.bipolarRate_def` is. The statements and proofs are adapted
from `EValuesResearch/Results/PartitionRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*.
-/

public section

open MeasureTheory InformationTheory

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- On the cells of a finite partition `f` of the blocks of `n` observations, the smallest
relative entropy from the image of `Q₁ ^ n` to the image of the `n`-sample null of a null of
probability measures is the smallest relative entropy from the images of the `n`-fold products. -/
private lemma klInf_map_sampleNull (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n m : ℕ} (f : (Fin n → 𝓧) → Fin m) :
    klInf ((Measure.pi fun _ ↦ Q₁).map f) (mapNull f (sampleNull S₁ n)) =
      ⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ ↦ Q₁).map f) ((Measure.pi fun _ ↦ P).map f) : EReal) := by
  have h_null : mapNull f (sampleNull S₁ n) =
      (fun P ↦ (Measure.pi fun _ : Fin n ↦ P).map f) '' S₁ := by
    ext
    simp [mem_mapNull]
  rw [klInf_eq_iInf_klDiv fun μ hμ ↦ by
      have := isProbabilityMeasure_of_mem_mapNull
        (isProbabilityMeasure_of_mem_sampleNull hS₁ n) μ hμ
      simp, h_null, iInf_image]

/-- **The bipolar rate through finite partitions of blocks** [EVR26, Note 43, Theorem 4]. On every
measurable space, the bipolar rate of a probability measure `Q₁` against the i.i.d. null of a set
`S₁` of probability measures is the supremum, over the block lengths `k + 1` and the finite
measurable partitions of the blocks `Fin (k + 1) → 𝓧`, written as measurable maps `f` to `Fin m`,
of `1 / (k + 1)` times the smallest relative entropy from the image of `Q₁ ^ (k + 1)` to the image
of `P ^ (k + 1)`, `P ∈ S₁`. Nothing else is asked of `S₁`, and both sides may be infinite. -/
theorem bipolarRate_eq_iSup_iInf_klDiv_map (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    bipolarRate Q₁ S₁ = ⨆ (k : ℕ) (m : ℕ) (f : (Fin (k + 1) → 𝓧) → Fin m) (_ : Measurable f),
      (⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ ↦ Q₁).map f) ((Measure.pi fun _ ↦ P).map f) : EReal)) /
        ((k + 1 : ℕ) : EReal) := by
  have hk0 (k : ℕ) : (0 : EReal) < ((k + 1 : ℕ) : EReal) := by exact_mod_cast k.succ_pos
  have hktop (k : ℕ) : ((k + 1 : ℕ) : EReal) ≠ ⊤ := EReal.natCast_ne_top _
  have hS₁' : ∀ P ∈ S₁, P Set.univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  refine le_antisymm ?_ (iSup_le fun k ↦ iSup₂_le fun m f ↦ iSup_le fun hf ↦ ?_)
  · -- the e-variables of `k + 1` observations through finite partitions of the blocks
    rw [bipolarRate_def]
    refine iSup_le fun k ↦ ?_
    rw [EReal.div_le_iff_le_mul (hk0 k) (hktop k), maxLogGrowth_def,
      maxEPower_eq_iSup_maxEPower_map _ (measure_univ_le_one_of_mem_sampleNull hS₁' _)]
    refine iSup₂_le fun m f ↦ iSup_le fun hf ↦ ?_
    rw [← EReal.div_le_iff_le_mul (hk0 k) (hktop k)]
    refine le_iSup_of_le k (le_iSup_of_le m (le_iSup_of_le f (le_iSup_of_le hf ?_)))
    refine EReal.div_le_div_right_of_nonneg (hk0 k).le ?_
    rw [← klInf_map_sampleNull Q₁ hS₁ f]
    exact maxEPower_le_klInf (measure_univ_le_one_of_mem_mapNull
      (measure_univ_le_one_of_mem_sampleNull hS₁' _))
  · -- collapse the blocks of `k + 1` observations to the cells of the partition
    have hcells := bipolarRate_eq_klInf_of_finite ((Measure.pi fun _ ↦ Q₁).map f)
      (mapNull f (sampleNull S₁ (k + 1))) (isProbabilityMeasure_of_mem_mapNull
        (isProbabilityMeasure_of_mem_sampleNull hS₁ _))
    have hle := bipolarRate_map_le (Measure.pi fun _ ↦ Q₁) (fun μ hμ ↦
      have := isProbabilityMeasure_of_mem_sampleNull hS₁ _ μ hμ
      inferInstance) hf
    rw [hcells, klInf_map_sampleNull Q₁ hS₁ f,
      bipolarRate_pi_sampleNull Q₁ hS₁' k.succ_ne_zero] at hle
    exact (EReal.div_le_iff_le_mul (hk0 k) (hktop k)).2 hle

end ProbabilityTheory
