/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.EValues.BipolarRate.Finite
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Mixture
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.TauEnvelope
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Probability.ProductMeasure
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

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

[DS26, Theorem 4.16]. Nothing else is asked of `S₁`, and both sides may be infinite. Each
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
  smallest relative entropy (`ProbabilityTheory.bipolarRate_eq_klInf_of_finite`). So the rate
  `cellRate Q S₁ f` of one finite partition is at most the bipolar rate.

For a fixed block length `n`, `blockPartitionDivergence Q₁ S₁ n` is the supremum over `π` alone,
`⨆ π, ⨅ P ∈ S₁, H_π(Q₁ ^ n | P ^ n)`. Divided by `n`, it is the best rate of the partitions of the
blocks of `n` observations, and the bipolar rate is the supremum of these rates. As the function
`maxLogGrowth` of the e-variables, the sequence `blockPartitionDivergence Q₁ S₁` is superadditive.
The file `LMLExplore.EValues.Examples.BipolarRate.BlockLength` has a null for which every one of
these rates is less than the bipolar rate.

## Main definitions

* `ProbabilityTheory.cellRate Q S₁ f`: the rate of a partition of the observation space, written as
  a map `f` to its set of cells: the smallest relative entropy from the law of the cell under `Q` to
  its laws under the members of `S₁`.
* `ProbabilityTheory.blockCellRate Q S₁ g`: the rate of a partition `g` of the blocks of `m`
  observations, `1 / m` times the smallest relative entropy from the law of the cell of a block
  under the `m`-fold product of `Q` to its laws under those of the members of `S₁`.
* `ProbabilityTheory.blockPartitionDivergence Q₁ S₁ n`: the supremum, over the finite measurable
  partitions of the blocks of `n` observations, of the smallest relative entropy, on the cells, from
  the `n`-fold product of `Q₁` to the `n`-fold products of the laws in `S₁`.

## Main statements

* `ProbabilityTheory.cellRate_le_of_factorsThrough`: for finite measures, the rate of a partition is
  at most that of a finer one, in countably many measurable cells.
* `ProbabilityTheory.cellRate_le_bipolarRate`, `ProbabilityTheory.blockCellRate_le_bipolarRate`: the
  rate of a finite measurable partition, of the observation space or of the blocks of `m`
  observations, is at most the bipolar rate, for a null of measures of mass at most one.
* `ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map`: the bipolar rate as a supremum over the
  finite measurable partitions of the blocks [DS26, Theorem 4.16].
* `ProbabilityTheory.blockPartitionDivergence_div_le_bipolarRate`,
  `ProbabilityTheory.bipolarRate_eq_iSup_blockPartitionDivergence_div`: the bipolar rate is the
  supremum over `n` of `blockPartitionDivergence Q₁ S₁ n / n`.
* `ProbabilityTheory.iInf_klDiv_map_le_blockPartitionDivergence`: the cells of a partition can be
  indexed by any finite type with measurable singletons.
* `ProbabilityTheory.blockPartitionDivergence_add_le`,
  `ProbabilityTheory.monotone_blockPartitionDivergence`: for a null of probability measures,
  `blockPartitionDivergence Q₁ S₁` is superadditive and monotone.
* `ProbabilityTheory.log_inv_le_blockPartitionDivergence_of_forall_measure_le`: a set of tuples that
  carries `Q₁ ^ n`, and has mass at most `c` under every `P ^ n`, gives the lower bound
  `log (1 / c)`.
* `ProbabilityTheory.blockPartitionDivergence_le_log_inv_of_forall_exists_mixture`: for a null that
  contains the mixtures `(1 - ε) U + ε Q₁` for probability measures `U` that meet every basic
  neighbourhood of `Q₁`, the upper bound `log (1 / (ε ^ n + n ε ^ (n - 1) (1 - ε)))`.

## Implementation notes

The finite measurable partitions are measurable maps to `Fin m`, as in
`ProbabilityTheory.partitionDivergence`, and the relative entropy of the restrictions to a
partition is the relative entropy `klDiv` of the images. The statement is written with
`/ (k + 1)`, as `ProbabilityTheory.bipolarRate_def` is. The statements and proofs are adapted
from `EValuesResearch/Results/PartitionRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

The rates `ProbabilityTheory.cellRate` and `ProbabilityTheory.blockCellRate` are adapted from
`EValuesResearch/Results/ExplicitEProcesses/Basic.lean` (commit `6db2ef6`) in the same project.

The function `ProbabilityTheory.blockPartitionDivergence` is not divided by `n`, as `maxLogGrowth`
is not. It is adapted from `EValuesResearch/Results/ExplicitEProcesses/Blocks.lean` (commit
`6db2ef6`) in the same project, which defines the quotient by `n`. The lower bound by a set of
tuples and the upper bound for a null of mixtures generalize steps of the proofs of that file, and
of `EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` (same commit), for a null on the
circle.

For this upper bound, the `n`-fold product of `(1 - ε) U + ε Q₁` is at least the sum of the terms of
its expansion with at most one factor `U`
(`MeasureTheory.Measure.smul_pi_add_sum_smul_pi_update_le`). The mass of a set `A` of tuples under
the product with one factor `U` is the integral under `U` of a bounded measurable function, the mass
of a slice of `A`, whose integral under `Q₁` is `Q₁ ^ n A`
(`MeasureTheory.Measure.pi_update_apply`). A finite partition has finitely many unions of cells, so
for `c < 1` some `U` gives to all these integrals at least `c` times their value under `Q₁`
(`MeasureTheory.exists_forall_mul_lintegral_le_lintegral`). The law of the cell under the null is
then at least `c (ε ^ n + n ε ^ (n - 1) (1 - ε))` times that under `Q₁ ^ n`, and `c` tends to `1`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ T₁ : Set (Measure 𝓧)} {n : ℕ}

/-! ### The rate of one partition -/

section CellRate

variable {ι : Type*} [MeasurableSpace ι] {Q : Measure 𝓧} {f : 𝓧 → ι}

/-- The **rate of a partition** of the observation space, written as a map `f` to the set `ι` of its
cells: the smallest relative entropy `klInf (Q.map f) (mapNull f S₁)` from the law of the cell of an
observation under `Q` to its laws under the members of `S₁`. -/
noncomputable def cellRate (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (f : 𝓧 → ι) : EReal :=
  klInf (Q.map f) (mapNull f S₁)

lemma cellRate_def (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (f : 𝓧 → ι) :
    cellRate Q S₁ f = klInf (Q.map f) (mapNull f S₁) := (rfl)

/-- The rate of a partition is antitone in the null. -/
@[gcongr]
lemma cellRate_anti (hST : S₁ ⊆ T₁) : cellRate Q T₁ f ≤ cellRate Q S₁ f :=
  klInf_anti (mapNull_mono hST)

/-- The rate of a partition is nonnegative, for a probability measure `Q` and a null of measures of
mass at most one. -/
lemma cellRate_nonneg [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) :
    0 ≤ cellRate Q S₁ f :=
  klInf_nonneg fun μ hμ ↦ by simpa using measure_univ_le_one_of_mem_mapNull hS₁ μ hμ

/-- For probability measures, the rate of a partition is the smallest relative entropy `klDiv`
between the laws of the cells. -/
theorem cellRate_eq_iInf_klDiv [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    cellRate Q S₁ f = ⨅ P ∈ S₁, (klDiv (Q.map f) (P.map f) : EReal) := by
  rw [cellRate_def, klInf_eq_iInf_klDiv fun μ hμ ↦ by
    have := isProbabilityMeasure_of_mem_mapNull hS₁ μ hμ
    simp, mapNull_def]
  exact iInf_image

/-- **The rate of a partition is at most that of a finer one**: for a finite measure `Q`, a null of
finite measures and a partition `g` in countably many measurable cells, each contained in a cell of
`f`. -/
theorem cellRate_le_of_factorsThrough {κ : Type*} [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [IsFiniteMeasure Q] (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P)
    {g : 𝓧 → κ} (hg : Measurable g) (hfg : f.FactorsThrough g) :
    cellRate Q S₁ f ≤ cellRate Q S₁ g := by
  rw [cellRate_def, cellRate_def, le_klInf_iff]
  intro μ hμ
  obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hμ
  have := hS₁ P hP
  exact (klInf_le_klIntegral (map_mem_mapNull hP)).trans
    (klIntegral_map_le_klIntegral_map_of_factorsThrough hg hfg)

/-- **The rate of a finite measurable partition is at most the bipolar rate** [DS26, Theorem 4.16;
EVR26, Note 71]: for a probability measure `Q`, a null `S₁` of measures of mass at most one and a
measurable map `f` to a finite set of cells. Both sides may be infinite. -/
theorem cellRate_le_bipolarRate [Finite ι] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (hf : Measurable f) :
    cellRate Q S₁ f ≤ bipolarRate Q S₁ := by
  rw [cellRate_def,
    ← bipolarRate_eq_klInf_of_finite _ _ (measure_univ_le_one_of_mem_mapNull hS₁)]
  exact bipolarRate_map_le Q (fun P hP ↦ ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩) hf

/-! ### The rate of one partition of blocks -/

variable {m : ℕ} {g : (Fin m → 𝓧) → ι}

/-- The **rate of a partition of the blocks** of `m` observations, written as a map `g` from the
blocks to the set `ι` of its cells: `1 / m` times the smallest relative entropy from the law of the
cell of a block under the `m`-fold product of `Q` to its laws under the `m`-fold products of the
members of `S₁`. For `m = 0`, the quotient is `0`. -/
noncomputable def blockCellRate (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (g : (Fin m → 𝓧) → ι) :
    EReal :=
  cellRate (Measure.pi fun _ ↦ Q) (sampleNull S₁ m) g / m

lemma blockCellRate_def (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (g : (Fin m → 𝓧) → ι) :
    blockCellRate Q S₁ g = cellRate (Measure.pi fun _ ↦ Q) (sampleNull S₁ m) g / m := (rfl)

/-- With no observation in the blocks, the rate is the quotient by zero, `0`. -/
@[simp]
lemma blockCellRate_zero (Q : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (g : (Fin 0 → 𝓧) → ι) :
    blockCellRate Q S₁ g = 0 := by
  rw [blockCellRate_def, Nat.cast_zero, EReal.div_zero]

/-- The rate of a partition of the blocks is antitone in the null. -/
@[gcongr]
lemma blockCellRate_anti (hST : S₁ ⊆ T₁) : blockCellRate Q T₁ g ≤ blockCellRate Q S₁ g :=
  EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m) (cellRate_anti (sampleNull_mono hST m))

/-- The rate of a partition of the blocks is nonnegative, for a probability measure `Q` and a null
of measures of mass at most one. -/
lemma blockCellRate_nonneg [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) :
    0 ≤ blockCellRate Q S₁ g :=
  EReal.div_nonneg (cellRate_nonneg (measure_univ_le_one_of_mem_sampleNull hS₁ m))
    (Nat.cast_nonneg' m)

/-- For probability measures, the rate of a partition of the blocks of `m` observations is `1 / m`
times the smallest relative entropy `klDiv` between the laws of the cell of a block. -/
theorem blockCellRate_eq_iInf_klDiv [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    blockCellRate Q S₁ g =
      (⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ ↦ Q).map g) ((Measure.pi fun _ ↦ P).map g) : EReal)) /
        m := by
  rw [blockCellRate_def, cellRate_eq_iInf_klDiv (isProbabilityMeasure_of_mem_sampleNull hS₁ m),
    sampleNull_def, iInf_image]

/-- **The rate of a finite measurable partition of the blocks is at most the bipolar rate** [DS26,
Theorem 4.16; EVR26, Note 71]: for a probability measure `Q`, a null `S₁` of measures of mass
at most one and a measurable map `g` from the blocks of `m` observations to a finite set of cells.
Both sides may be infinite. -/
theorem blockCellRate_le_bipolarRate [Finite ι] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (hg : Measurable g) :
    blockCellRate Q S₁ g ≤ bipolarRate Q S₁ := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [blockCellRate_zero]
    exact bipolarRate_nonneg Q hS₁
  -- the bipolar rate of the blocks of `m` observations is `m` times that of the observations
  rw [blockCellRate_def, EReal.div_le_iff_le_mul (by exact_mod_cast hm.bot_lt)
    (EReal.natCast_ne_top m), ← bipolarRate_pi_sampleNull Q hS₁ hm]
  exact cellRate_le_bipolarRate (measure_univ_le_one_of_mem_sampleNull hS₁ m) hg

end CellRate

/-! ### The bipolar rate as a supremum over partitions -/

/-- **The bipolar rate through finite partitions of blocks** [DS26, Theorem 4.16]. On every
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
    rw [← blockCellRate_eq_iInf_klDiv hS₁, blockCellRate_def, cellRate_def]
    refine EReal.div_le_div_right_of_nonneg (hk0 k).le ?_
    exact maxEPower_le_klInf fun μ hμ ↦ ⟨(measure_univ_le_one_of_mem_mapNull
      (measure_univ_le_one_of_mem_sampleNull hS₁' _) μ hμ).trans_lt ENNReal.one_lt_top⟩
  · rw [← blockCellRate_eq_iInf_klDiv hS₁]
    exact blockCellRate_le_bipolarRate hS₁' hf

/-! ### The best partitions of the blocks of a fixed length -/

/-- The largest divergence on the cells of a partition of the blocks of `n` observations: the
supremum, over the finite measurable partitions of `Fin n → 𝓧`, written as measurable maps `f` to
`Fin m`, of the smallest relative entropy from the image by `f` of `Q₁ ^ n` to the image of `P ^ n`,
`P ∈ S₁`. Divided by `n`, it is the best rate of the partitions of the blocks of `n` observations,
and the supremum of these rates is the bipolar rate
(`ProbabilityTheory.bipolarRate_eq_iSup_blockPartitionDivergence_div`). -/
noncomputable def blockPartitionDivergence (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    EReal :=
  ⨆ (m : ℕ) (f : (Fin n → 𝓧) → Fin m) (_ : Measurable f),
    ⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ ↦ Q₁).map f) ((Measure.pi fun _ ↦ P).map f) : EReal)

lemma blockPartitionDivergence_def (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    blockPartitionDivergence Q₁ S₁ n =
      ⨆ (m : ℕ) (f : (Fin n → 𝓧) → Fin m) (_ : Measurable f),
        ⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ ↦ Q₁).map f) ((Measure.pi fun _ ↦ P).map f) : EReal) :=
  (rfl)

/-- `blockPartitionDivergence Q₁ S₁ n` is at most `c` if and only if, on the cells of every finite
measurable partition of the blocks of `n` observations, the smallest relative entropy is at most
`c`. -/
lemma blockPartitionDivergence_le_iff {Q₁ : Measure 𝓧} {c : EReal} :
    blockPartitionDivergence Q₁ S₁ n ≤ c ↔
      ∀ (m : ℕ) (f : (Fin n → 𝓧) → Fin m), Measurable f →
        ⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ ↦ Q₁).map f) ((Measure.pi fun _ ↦ P).map f) : EReal)
          ≤ c := by
  simp only [blockPartitionDivergence, iSup_le_iff]

/-- For finite measures, the cells of a partition of the blocks of `n` observations can be indexed
by any finite type `ι` with measurable singletons: the smallest relative entropy on the cells of a
measurable map to `ι` is at most `blockPartitionDivergence Q₁ S₁ n`. -/
lemma iInf_klDiv_map_le_blockPartitionDivergence (Q₁ : Measure 𝓧) [IsFiniteMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : (Fin n → 𝓧) → ι} (hf : Measurable f) :
    ⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ ↦ Q₁).map f) ((Measure.pi fun _ ↦ P).map f) : EReal) ≤
      blockPartitionDivergence Q₁ S₁ n := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let e' : ι ≃ᵐ Fin m := ⟨e, measurable_of_finite _, measurable_of_finite _⟩
  refine le_trans (iInf₂_mono fun P hP ↦ ?_)
    (blockPartitionDivergence_le_iff.1 le_rfl m (e' ∘ f) (e'.measurable.comp hf))
  have := hS₁ P hP
  rw [← Measure.map_map e'.measurable hf, ← Measure.map_map e'.measurable hf,
    klDiv_map_measurableEquiv]

/-- The largest divergence on the cells of a partition of the blocks is nonnegative. -/
lemma blockPartitionDivergence_nonneg (Q₁ : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    0 ≤ blockPartitionDivergence Q₁ S₁ n :=
  (le_iInf₂ fun _ _ ↦ EReal.coe_ennreal_nonneg _).trans
    (blockPartitionDivergence_le_iff.1 le_rfl 1 (fun _ ↦ 0) measurable_const)

/-- The largest divergence on the cells of a partition of the blocks is antitone in the null. -/
@[gcongr]
lemma blockPartitionDivergence_anti {Q₁ : Measure 𝓧} (h : S₁ ⊆ T₁) :
    blockPartitionDivergence Q₁ T₁ n ≤ blockPartitionDivergence Q₁ S₁ n :=
  iSup_mono fun _ ↦ iSup₂_mono fun _ _ ↦ biInf_mono h

/-- For a nonempty null, with no observation, the largest divergence on the cells of a partition of
the blocks vanishes. -/
@[simp]
lemma blockPartitionDivergence_zero (Q₁ : Measure 𝓧) (hS₁ : S₁.Nonempty) :
    blockPartitionDivergence Q₁ S₁ 0 = 0 := by
  refine le_antisymm (blockPartitionDivergence_le_iff.2 fun m f _ ↦ ?_)
    (blockPartitionDivergence_nonneg Q₁ S₁ 0)
  obtain ⟨P, hP⟩ := hS₁
  refine (iInf₂_le P hP).trans_eq ?_
  rw [Measure.pi_of_empty (fun _ ↦ Q₁), Measure.pi_of_empty (fun _ ↦ P), klDiv_self,
    EReal.coe_ennreal_zero]

/-- **Superadditivity in the block length.** For a probability measure `Q₁` and a null of
probability measures, the largest divergence on the cells of a partition of the blocks of `m + n`
observations is at least the sum of those for the blocks of `m` and of `n` observations. -/
theorem blockPartitionDivergence_add_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (m n : ℕ) :
    blockPartitionDivergence Q₁ S₁ m + blockPartitionDivergence Q₁ S₁ n ≤
      blockPartitionDivergence Q₁ S₁ (m + n) := by
  refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
  simp only [blockPartitionDivergence_def, lt_iSup_iff] at ha hb
  obtain ⟨r, f, hf, ha⟩ := ha
  obtain ⟨s, g, hg, hb⟩ := hb
  -- the pairs of the cell of the first `m` observations and of the cell of the last `n`
  let e := MeasurableEquiv.piFinAppend 𝓧 m n
  have hfg : Measurable (Prod.map f g ∘ e.symm) := (hf.prodMap hg).comp e.symm.measurable
  have h (P : Measure 𝓧) [IsProbabilityMeasure P] :
      (Measure.pi fun _ : Fin (m + n) ↦ P).map (Prod.map f g ∘ e.symm) =
        ((Measure.pi fun _ ↦ P).map f).prod ((Measure.pi fun _ ↦ P).map g) := by
    rw [← Measure.map_map (hf.prodMap hg) e.symm.measurable,
      ((measurePreserving_piFinAppend P m n).symm _).map_eq, Measure.map_prod_map _ _ hf hg]
  refine le_trans (le_iInf₂ fun P hP ↦ ?_) (iInf_klDiv_map_le_blockPartitionDivergence Q₁
    (fun P hP ↦ have := hS₁ P hP; inferInstance) hfg)
  have := hS₁ P hP
  rw [h Q₁, h P, TauCeti.klDiv_prod_prod, EReal.coe_ennreal_add]
  exact add_le_add (ha.le.trans (iInf₂_le P hP)) (hb.le.trans (iInf₂_le P hP))

/-- For a probability measure `Q₁` and a null of probability measures, the largest divergence on the
cells of a partition of the blocks is monotone in the block length. -/
theorem monotone_blockPartitionDivergence (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) : Monotone (blockPartitionDivergence Q₁ S₁) :=
  monotone_nat_of_le_succ fun n ↦ (le_add_of_nonneg_right
    (blockPartitionDivergence_nonneg Q₁ S₁ 1)).trans (blockPartitionDivergence_add_le Q₁ hS₁ n 1)

/-- **The best rate of the partitions of blocks of a fixed length is at most the bipolar rate**, for
a probability measure `Q₁` and a null of probability measures. For `n = 0`, the quotient is `0`. -/
theorem blockPartitionDivergence_div_le_bipolarRate (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (n : ℕ) :
    blockPartitionDivergence Q₁ S₁ n / n ≤ bipolarRate Q₁ S₁ := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, EReal.div_zero]
    exact bipolarRate_nonneg Q₁ fun P hP ↦ (hS₁ P hP).measure_univ.le
  | succ k =>
    have hk0 : (0 : EReal) < ((k + 1 : ℕ) : EReal) := by exact_mod_cast k.succ_pos
    rw [EReal.div_le_iff_le_mul hk0 (EReal.natCast_ne_top _), blockPartitionDivergence_le_iff]
    intro m f hf
    rw [← EReal.div_le_iff_le_mul hk0 (EReal.natCast_ne_top _),
      bipolarRate_eq_iSup_iInf_klDiv_map Q₁ hS₁]
    exact le_iSup₂_of_le k m (le_iSup₂_of_le f hf le_rfl)

/-- **The bipolar rate is the supremum over the block lengths** of the best rates of the partitions
of the blocks [DS26, Theorem 4.16], for a probability measure `Q₁` and a null of probability
measures. -/
theorem bipolarRate_eq_iSup_blockPartitionDivergence_div (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    bipolarRate Q₁ S₁ = ⨆ n : ℕ, blockPartitionDivergence Q₁ S₁ n / n := by
  refine le_antisymm ?_ (iSup_le (blockPartitionDivergence_div_le_bipolarRate Q₁ hS₁))
  rw [bipolarRate_eq_iSup_iInf_klDiv_map Q₁ hS₁]
  refine iSup_le fun k ↦ iSup₂_le fun m f ↦ iSup_le fun hf ↦ le_iSup_of_le (k + 1) ?_
  exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _)
    (blockPartitionDivergence_le_iff.1 le_rfl m f hf)

/-- **A set of tuples that carries `Q₁ ^ n`.** Let `Q₁` be a probability measure and `S₁` a null of
probability measures. If the complement of a set `A` of `n`-tuples is null for `Q₁ ^ n`, and `A` has
mass at most `c` under `P ^ n` for every `P ∈ S₁`, then the largest divergence on the cells of a
partition of the blocks of `n` observations is at least `log (1 / c)`. The set `A` need not be
measurable. -/
theorem log_inv_le_blockPartitionDivergence_of_forall_measure_le {Q₁ : Measure 𝓧}
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {A : Set (Fin n → 𝓧)}
    (hQA : Measure.pi (fun _ ↦ Q₁) Aᶜ = 0) {c : ℝ≥0∞}
    (hA : ∀ P ∈ S₁, Measure.pi (fun _ ↦ P) A ≤ c) :
    ENNReal.log c⁻¹ ≤ blockPartitionDivergence Q₁ S₁ n := by
  -- a measurable subset `Bᶜ` of `A` that also carries `Q₁ ^ n`
  obtain ⟨B, hAB, hB, hQB⟩ := exists_measurable_superset_of_null hQA
  have hf : Measurable fun x ↦ x ∈ B := measurableSet_setOfPred.1 hB
  refine le_trans (le_iInf₂ fun P hP ↦ ?_) (iInf_klDiv_map_le_blockPartitionDivergence Q₁
    (fun P hP ↦ have := hS₁ P hP; inferInstance) hf)
  have := hS₁ P hP
  refine le_trans (ENNReal.log_monotone (ENNReal.inv_le_inv.2 ?_))
    (log_inv_measure_le_klDiv_of_measure_compl_eq_zero (s := {False}) ?_)
  · rw [Measure.map_apply hf (measurableSet_singleton _)]
    refine (measure_mono fun x hx ↦ ?_).trans (hA P hP)
    by_contra hxA
    exact (by simpa using hx : x ∉ B) (hAB hxA)
  · rw [Measure.map_apply hf (measurableSet_singleton _).compl]
    refine measure_mono_null (fun x hx ↦ ?_) hQB
    simpa using hx

/-- **An upper bound for a null of mixtures with laws that approach `Q₁`.** Let `Q₁` be a
probability measure, `ε ≤ 1` and `𝓤` a set of probability measures that meets every basic
neighbourhood of `Q₁`: for finitely many bounded measurable functions `g i` and `δ > 0`, some
`U ∈ 𝓤` has `|∫ g i ∂U - ∫ g i ∂Q₁| ≤ δ` for every `i`. If the null `S₁` contains the mixtures
`(1 - ε) U + ε Q₁`, `U ∈ 𝓤`, then the largest divergence on the cells of a partition of the blocks
of `n` observations is at most `log (1 / (ε ^ n + n ε ^ (n - 1) (1 - ε)))`. -/
theorem blockPartitionDivergence_le_log_inv_of_forall_exists_mixture {Q₁ : Measure 𝓧}
    [IsProbabilityMeasure Q₁] {ε : ℝ≥0∞} (hε : ε ≤ 1) {𝓤 : Set (Measure 𝓧)}
    (h𝓤 : ∀ U ∈ 𝓤, IsProbabilityMeasure U) (hS₁ : ∀ U ∈ 𝓤, (1 - ε) • U + ε • Q₁ ∈ S₁)
    (h : ∀ (k : ℕ) (g : Fin k → 𝓧 → ℝ), (∀ i, Measurable (g i)) → (∀ i, ∃ C, ∀ x, |g i x| ≤ C) →
      ∀ δ, 0 < δ → ∃ U ∈ 𝓤, ∀ i, |∫ x, g i x ∂U - ∫ x, g i x ∂Q₁| ≤ δ) (n : ℕ) :
    blockPartitionDivergence Q₁ S₁ n ≤
      ENNReal.log (ε ^ n + n * ε ^ (n - 1) * (1 - ε))⁻¹ := by
  refine blockPartitionDivergence_le_iff.2 fun r f hf ↦ ?_
  -- it is enough to prove the bound with a factor `c < 1` in the logarithm
  set b := ε ^ n + n * ε ^ (n - 1) * (1 - ε) with hb
  have hlim : Tendsto (fun c ↦ ENNReal.log (c * b)⁻¹) (𝓝[<] 1) (𝓝 (ENNReal.log b⁻¹)) := by
    have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
    have hbt : b ≠ ∞ := by finiteness
    have : Continuous fun c ↦ ENNReal.log (c * b)⁻¹ :=
      ENNReal.continuous_log.comp (continuous_inv.comp (ENNReal.continuous_mul_const hbt))
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun c (hc : c < 1) ↦ ?_)
  -- a law `U ∈ 𝓤` that gives to the slices of the unions of cells almost their mean masses
  have hs (s : Set (Fin r)) : MeasurableSet (f ⁻¹' s) := hf .of_discrete
  obtain ⟨U, hU, hUc⟩ := exists_forall_mul_lintegral_le_lintegral h
    (g := fun (q : Set (Fin r) × Fin n) y ↦
      Measure.pi (fun _ ↦ Q₁) ((Function.update · q.2 y) ⁻¹' (f ⁻¹' q.1)))
    (fun q ↦ measurable_measure_prodMk_right (measurable_update' (hs q.1)))
    (fun q ↦ ⟨1, ENNReal.one_ne_top, fun y ↦ prob_le_one⟩) hc
  have := h𝓤 U hU
  have hP : IsProbabilityMeasure ((1 - ε) • U + ε • Q₁) := ⟨by simp [tsub_add_cancel_of_le hε]⟩
  -- the law of the cells under the mixture is at least `c * b` times that under `Q₁ ^ n`
  refine (iInf₂_le _ (hS₁ U hU)).trans (coe_klDiv_le_log_inv_of_smul_le (Measure.le_iff.2
    fun s _ ↦ ?_))
  rw [smul_apply, smul_eq_mul, Measure.map_apply hf .of_discrete, Measure.map_apply hf .of_discrete]
  have hsum : b = ∏ _i : Fin n, ε + ∑ i : Fin n, (1 - ε) * ∏ _j ∈ Finset.univ.erase i, ε := by
    simp [hb, mul_comm, mul_left_comm]
  rw [hsum, add_comm ((1 - ε) • U)]
  refine Measure.mul_pi_le_pi_smul_add_smul _ _ hc.le fun i ↦ ?_
  -- both masses are integrals of the masses of the slices, under `Q₁` and under `U`
  have hQ := Measure.pi_update_apply (fun _ ↦ Q₁) i Q₁ (hs s)
  rw [Function.update_eq_self] at hQ
  rw [hQ, Measure.pi_update_apply _ i U (hs s)]
  exact hUc (s, i)

end ProbabilityTheory
