/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.Null.GeneralizedNullLaws
import LMLExplore.EValues.BipolarRate.Partition
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Pi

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

  `d = ⨅ ν, klIntegral Q₁ (ν 0)_c = klInf Q₁ (iidSaturation S₁)`,

with `ProbabilityTheory.iidSaturation` the i.i.d. saturation of the null
[EVR26, Note 43, Corollary 5]. This hypothesis holds on a countable space with measurable
singletons (`ProbabilityTheory.countablyAdditivePart_eq_pi_of_mem_generalizedNullLaws`), which
gives the bipolar rate on a countable alphabet (`LMLExplore.EValues.BipolarRate.Countable`).

## Main statements

* `ProbabilityTheory.maxLogGrowth_le_partitionDivergence_of_mem_generalizedNullLaws`,
  `ProbabilityTheory.bipolarRate_le_iSup_partitionDivergence_div_of_mem_generalizedNullLaws`: for a
  null of measures of mass at most one, the growth of `k + 1` observations, and the bipolar rate,
  are at most the divergence, and the divergence rate, to a generalized null law.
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
* `ProbabilityTheory.bipolarRate_eq_iInf_klIntegral_countablyAdditivePart`,
  `ProbabilityTheory.bipolarRate_eq_klInf_iidSaturation_of_countablyAdditivePart_eq_pi`: for a
  null of probability measures, if `(ν k)_c` is the `(k + 1)`-th power of `(ν 0)_c` for every
  generalized null law `ν` and every `k`, then
  `d = ⨅ ν, klIntegral Q₁ (ν 0)_c = klInf Q₁ (iidSaturation S₁)` [EVR26, Note 43, Corollary 5].

## Implementation notes

* **`d` is at most the divergence rate to every generalized null law.** The countably additive
  part of `ν k` is in the effective null of the `(k + 1)`-sample null
  (`ProbabilityTheory.countablyAdditivePart_mem_effectiveSet_sampleNull`), so by duality
  (`ProbabilityTheory.maxEPower_eq_klInf_effectiveSet`) the growth
  `maxLogGrowth Q₁ S₁ (k + 1)` of `k + 1` observations is at most the divergence `klIntegral` to
  it, which is `H(Q₁ ^ (k + 1) | ν k)`.
* **A minimizer.** For a finite measurable partition of a block of `k + 1` observations and a
  tolerance `ε > 0`, the generalized null laws `ν` whose divergence on the partition is at most
  `(k + 1) (d + ε)` form a closed set, since that divergence is lower semicontinuous on the
  generalized null laws. Finitely many such conditions are met by the laws of the blocks of one
  member of `S₁`: take a common multiple `K + 1` of the block lengths and the common refinement
  of the products of the partitions over the blocks of `K + 1` observations, on which the
  partition formula gives a member at `(K + 1) (d + ε)`, and the relative entropy on a product
  over `L` blocks is `L` times the relative entropy on one block
  (`InformationTheory.mul_klDiv_map_le_klDiv_map`). By the compactness of the
  generalized null laws, one `ν` meets all the conditions, so that
  `H(Q₁ ^ (k + 1) | ν k) ≤ (k + 1) d` for every `k`.
* **When the countably additive parts are powers** [EVR26, Note 43, Corollary 5]. If `(ν k)_c`
  is the `(k + 1)`-th power of `(ν 0)_c` for every `k`, then `(ν 0)_c` is in the i.i.d.
  saturation, since the countably additive parts of the blocks are in the effective nulls of the
  sample nulls, and the bipolar rate is at most the divergence to every member of the saturation
  (`ProbabilityTheory.bipolarRate_le_klIntegral_of_mem_iidSaturation`). Conversely, at a
  generalized null law `ν` at the bipolar rate, data processing along `x ↦ x 0`
  (`ProbabilityTheory.klIntegral_map_le`) bounds `klIntegral Q₁ (ν 0)_c` by the divergence from
  `Q₁ ^ 1` to the countably additive part of `ν 0`, which is `H(Q₁ ^ 1 | ν 0) ≤ d`.

The blocks are indexed by `k` with `k + 1` observations, as in `ProbabilityTheory.bipolarRate_def`.
A finite measurable partition into `m` cells, some possibly empty, is a measurable map to `Fin m`,
as in `ProbabilityTheory.partitionDivergence`. The statements and proofs are adapted from
`EValuesResearch/Results/Saturation.lean` and `EValuesResearch/Results/SaturationAux.lean`
(commit `83205cb`) in the paper project `RemyDegenne/evalues_research`, which formalize
[DS26, Theorem 4.16; EVR26, Note 43, Corollary 5], rewritten on the API of LMLExplore; the bound
`maxLogGrowth Q₁ S₁ (k + 1) ≤ H(Q₁ ^ (k + 1) | ν k)` now goes through the countably additive part,
and the closedness of the conditions through lower semicontinuity.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory InformationTheory Filter Set Topology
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

/-- **One member of the null for finitely many partitions** [DS26, proof of Theorem 4.16].
For a probability measure `Q₁`, a null of probability measures with a finite bipolar rate `d`,
finitely many measurable maps `f i` of the blocks of `k i + 1` observations to finite sets and
`δ ≠ 0`, there is a member `P` of the null whose relative entropy on the partition `f i` is at most
`(k i + 1) (d + δ)` for every `i`. -/
private lemma exists_forall_klDiv_map_le (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hd : bipolarRate Q₁ S₁ ≠ ⊤)
    {ι : Type*} (u : Finset ι) (k m : ι → ℕ) (f : (i : ι) → (Fin (k i + 1) → 𝓧) → Fin (m i))
    (hf : ∀ i, Measurable (f i)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ P ∈ S₁, ∀ i ∈ u, klDiv ((Measure.pi fun _ : Fin (k i + 1) ↦ Q₁).map (f i))
        ((Measure.pi fun _ : Fin (k i + 1) ↦ P).map (f i)) ≤
      ((k i + 1 : ℕ) : ℝ≥0∞) * ((bipolarRate Q₁ S₁).toENNReal + δ) := by
  classical
  set D := (bipolarRate Q₁ S₁).toENNReal with hD
  have hDtop : D ≠ ⊤ := by rwa [hD, Ne, EReal.toENNReal_eq_top_iff]
  have hDd : (D : EReal) = bipolarRate Q₁ S₁ :=
    EReal.coe_toENNReal (bipolarRate_nonneg Q₁ fun P hP ↦ (hS₁ P hP).measure_univ.le)
  -- Step 1: a common multiple `K + 1` of the block lengths, and the common refinement `G` of the
  -- products of the partitions `f i` over the blocks of `K + 1` observations
  obtain ⟨K, hK⟩ : ∃ K, ∏ i ∈ u, (k i + 1) = K + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.succ_ne_zero _)
  have hdvd (i : ι) (hi : i ∈ u) : k i + 1 ∣ K + 1 := by
    rw [← hK]
    exact Finset.dvd_prod_of_mem _ hi
  have hL (i : ι) (hi : i ∈ u) : (K + 1) / (k i + 1) * (k i + 1) = K + 1 :=
    Nat.div_mul_cancel (hdvd i hi)
  let β := (i : u) → Fin ((K + 1) / (k i.val + 1)) → Fin (m i.val)
  let g : (Fin (K + 1) → 𝓧) → β := fun x i l ↦
    f i.val (fun r ↦ x (Fin.cast (hL i.val i.property) (finProdFinEquiv (l, r))))
  let e := Fintype.equivFin β
  let G : (Fin (K + 1) → 𝓧) → Fin (Fintype.card β) := fun x ↦ e (g x)
  have hG : Measurable G := (measurable_of_countable e).comp (measurable_pi_iff.2 fun i ↦
    measurable_pi_iff.2 fun l ↦ (hf i.val).comp (measurable_pi_iff.2 fun r ↦ measurable_pi_apply _))
  -- Step 2: by the partition formula, some member of the null has a relative entropy on `G` below
  -- `(K + 1) (D + δ)`
  have hinf : (⨅ P ∈ S₁, (klDiv ((Measure.pi fun _ : Fin (K + 1) ↦ Q₁).map G)
      ((Measure.pi fun _ ↦ P).map G) : EReal)) ≤ (((K + 1 : ℕ) : ℝ≥0∞) * D : ℝ≥0∞) := by
    have h := (le_iSup₂_of_le K (Fintype.card β) (le_iSup₂_of_le G hG le_rfl)).trans_eq
      (bipolarRate_eq_iSup_iInf_klDiv_map Q₁ hS₁).symm
    rwa [EReal.div_le_iff_le_mul (by exact_mod_cast K.succ_pos) (EReal.natCast_ne_top _), ← hDd,
      ← ENNReal.toEReal_natCast, ← EReal.coe_ennreal_mul] at h
  have hlt : ((K + 1 : ℕ) : ℝ≥0∞) * D < ((K + 1 : ℕ) : ℝ≥0∞) * (D + δ) :=
    (ENNReal.mul_lt_mul_iff_right (Nat.cast_ne_zero.2 K.succ_ne_zero)
      (ENNReal.natCast_ne_top _)).2 (ENNReal.lt_add_right hDtop hδ)
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 (hinf.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hlt))
  obtain ⟨hPS, hPlt⟩ := iInf_lt_iff.1 hP
  rw [EReal.coe_ennreal_lt_coe_ennreal_iff] at hPlt
  have := hS₁ P hPS
  -- Step 3: on each partition `f i`, `L` times the relative entropy is at most that on `G`
  refine ⟨P, hPS, fun i hi ↦ ?_⟩
  have hL0 : (K + 1) / (k i + 1) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd K.succ_pos (hdvd i hi)) (k i).succ_pos).ne'
  have hle := mul_klDiv_map_le_klDiv_map Q₁ P (hL i hi) (hf i) hG
    (c := fun b ↦ (e.symm b) ⟨i, hi⟩) (measurable_of_countable _) fun x ↦ by simp [G, g]
  refine (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hL0) (by simp)).1
    (hle.trans (hPlt.le.trans_eq ?_))
  rw [← mul_assoc, ← Nat.cast_mul, hL i hi]

/-- **A generalized null law at the bipolar rate** [DS26, proof of Theorem 4.16]: for a
probability measure `Q₁` and a nonempty null `S₁` of probability measures, there is a generalized
null law `ν` with `H(Q₁ ^ (k + 1) | ν k) ≤ (k + 1) d` for every `k`, with `d` the bipolar rate. -/
theorem exists_mem_generalizedNullLaws_forall_partitionDivergence_le (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁_ne : S₁.Nonempty) :
    ∃ ν ∈ generalizedNullLaws S₁, ∀ k : ℕ,
      partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) ≤
        ((k + 1 : ℕ) : EReal) * bipolarRate Q₁ S₁ := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  -- Step 1: an infinite rate, which every generalized null law attains
  rcases eq_or_ne (bipolarRate Q₁ S₁) ⊤ with hd | hd
  · obtain ⟨P, hP⟩ := hS₁_ne
    refine ⟨blockLaws P, blockLaws_mem_generalizedNullLaws hP, fun k ↦ ?_⟩
    rw [hd, EReal.mul_top_of_pos (by exact_mod_cast k.succ_pos)]
    exact le_top
  set D := (bipolarRate Q₁ S₁).toENNReal
  have hDd : (D : EReal) = bipolarRate Q₁ S₁ := EReal.coe_toENNReal (bipolarRate_nonneg Q₁ hS₁')
  -- Step 2: the conditions, indexed by a finite measurable partition of a block and a tolerance
  -- `1 / (n + 1)`, define closed sets of generalized null laws
  let ι := (Σ k : ℕ, Σ m : ℕ, {f : (Fin (k + 1) → 𝓧) → Fin m // Measurable f}) × ℕ
  let F : ι → ((k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞) → EReal := fun i ν ↦
    klIntegral ((Measure.pi fun _ : Fin (i.1.1 + 1) ↦ Q₁).map i.1.2.2.val)
      (cellMeasure (ν i.1.1) i.1.2.2.val)
  let c : ι → EReal := fun i ↦
    (((i.1.1 + 1 : ℕ) : ℝ≥0∞) * (D + ((i.2 + 1 : ℕ) : ℝ≥0∞)⁻¹) : ℝ≥0∞)
  let Z : ι → Set ((k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞) := fun i ↦
    generalizedNullLaws S₁ ∩ F i ⁻¹' Iic (c i)
  have hZ (i : ι) : IsClosed (Z i) :=
    ((lowerSemicontinuousOn_klIntegral_cellMeasure_generalizedNullLaws hS₁' _
      _).isCompact_inter_preimage_Iic (isCompact_generalizedNullLaws S₁) (c i)).isClosed
  -- Step 3: finitely many conditions are met by the laws of the blocks of one member of the null
  have hfin (u : Finset ι) : (generalizedNullLaws S₁ ∩ ⋂ i ∈ u, Z i).Nonempty := by
    obtain ⟨P, hP, hPle⟩ := exists_forall_klDiv_map_le Q₁ hS₁ hd u (fun i ↦ i.1.1)
      (fun i ↦ i.1.2.1) (fun i ↦ i.1.2.2.val) (fun i ↦ i.1.2.2.property)
      (δ := ((∑ i ∈ u, i.2 + 1 : ℕ) : ℝ≥0∞)⁻¹) (by simp)
    have := hS₁ P hP
    refine ⟨blockLaws P, blockLaws_mem_generalizedNullLaws hP, mem_iInter₂.2 fun i hi ↦
      ⟨blockLaws_mem_generalizedNullLaws hP, ?_⟩⟩
    simp only [mem_preimage, mem_Iic, F, c]
    rw [cellMeasure_blockLaws P _ i.1.2.2.property.aemeasurable, klIntegral_eq_klDiv (by simp),
      EReal.coe_ennreal_le_coe_ennreal_iff]
    refine (hPle i hi).trans (mul_le_mul_right (add_le_add_right (ENNReal.inv_le_inv.2 ?_) _) _)
    exact_mod_cast Nat.succ_le_succ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
  -- Step 4: by compactness, one generalized null law meets all the conditions
  obtain ⟨ν, hν, hνZ⟩ := (isCompact_generalizedNullLaws S₁).inter_iInter_nonempty Z hZ hfin
  refine ⟨ν, hν, fun k ↦ ?_⟩
  rw [partitionDivergence_def, ← hDd, ← ENNReal.toEReal_natCast, ← EReal.coe_ennreal_mul]
  refine iSup₂_le fun m f ↦ iSup_le fun hf ↦ ?_
  have := isProbabilityMeasure_cellMeasure_of_mem_generalizedNullLaws hS₁ hν k hf
  rw [klIntegral_eq_klDiv (by simp), EReal.coe_ennreal_le_coe_ennreal_iff]
  -- let the tolerance tend to zero
  have htend : Tendsto (fun n : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞) * (D + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop
      (𝓝 (((k + 1 : ℕ) : ℝ≥0∞) * D)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (.inr (by simp))
  refine ge_of_tendsto' htend fun n ↦ ?_
  have h := (mem_iInter.1 hνZ ⟨⟨k, m, f, hf⟩, n⟩).2
  simp only [mem_preimage, mem_Iic, F, c] at h
  rwa [klIntegral_eq_klDiv (by simp), EReal.coe_ennreal_le_coe_ennreal_iff] at h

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
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  -- at a generalized null law at the bipolar rate, by data processing along `x ↦ x 0`
  obtain ⟨ν, hν, hle⟩ := exists_mem_generalizedNullLaws_forall_partitionDivergence_le Q₁ hS₁ hS₁_ne
  have := isFiniteMeasure_countablyAdditivePart_of_mem_generalizedNullLaws hS₁' hν 0
  have hQ : (Measure.pi fun _ : Fin (0 + 1) ↦ Q₁).map (fun x ↦ x 0) = Q₁ :=
    (measurePreserving_eval (fun _ : Fin (0 + 1) ↦ Q₁) 0).map_eq
  refine ⟨ν, hν, ?_⟩
  calc klIntegral Q₁ ((countablyAdditivePart (ν 0)).map fun x ↦ x 0)
      = klIntegral ((Measure.pi fun _ : Fin (0 + 1) ↦ Q₁).map fun x ↦ x 0)
          ((countablyAdditivePart (ν 0)).map fun x ↦ x 0) := by rw [hQ]
    _ ≤ klIntegral (Measure.pi fun _ : Fin (0 + 1) ↦ Q₁) (countablyAdditivePart (ν 0)) :=
        klIntegral_map_le (measurable_pi_apply 0)
    _ = partitionDivergence (Measure.pi fun _ : Fin (0 + 1) ↦ Q₁) (ν 0) :=
        (partitionDivergence_eq_klIntegral_countablyAdditivePart_of_mem_generalizedNullLaws _ hS₁'
          hν).symm
    _ ≤ bipolarRate Q₁ S₁ := by simpa using hle 0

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
  refine mem_iidSaturation_iff.2 ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [← hνc k]
  exact countablyAdditivePart_mem_effectiveSet_sampleNull hν k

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

/-- **When the countably additive parts are powers, the rate is `KL_inf` to the saturation**
[EVR26, Note 43, Corollary 5]: for a probability measure `Q₁` and a null `S₁` of probability
measures, if the countably additive part of every block `ν k` of every generalized null law `ν` is
the `(k + 1)`-th power of the countably additive part of `ν 0`, read on `𝓧`, then the bipolar rate
is `klInf Q₁ (iidSaturation S₁)`, the smallest divergence from `Q₁` to the i.i.d. saturation. -/
theorem bipolarRate_eq_klInf_iidSaturation_of_countablyAdditivePart_eq_pi (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h : ∀ ν ∈ generalizedNullLaws S₁, ∀ k : ℕ, countablyAdditivePart (ν k) =
      Measure.pi fun _ : Fin (k + 1) ↦ (countablyAdditivePart (ν 0)).map fun x ↦ x 0) :
    bipolarRate Q₁ S₁ = klInf Q₁ (iidSaturation S₁) := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  refine le_antisymm (bipolarRate_le_klInf_iidSaturation Q₁ hS₁') ?_
  rw [bipolarRate_eq_iInf_klIntegral_countablyAdditivePart Q₁ hS₁ h]
  exact le_iInf₂ fun ν hν ↦ klInf_le_klIntegral
    (map_countablyAdditivePart_mem_iidSaturation hS₁' hν (h ν hν))

end ProbabilityTheory
