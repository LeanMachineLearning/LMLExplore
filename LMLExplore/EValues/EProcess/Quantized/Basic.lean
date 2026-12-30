/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Partition
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.InformationTheory.KrichevskyTrofimov
public import LMLExplore.InformationTheory.MaxLikelihood
public import Mathlib.Probability.HasLaw
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.EProcess.UniversalInference
import LMLExplore.EValues.KLInf.Finite
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.Probability.HasLaw
import LMLExplore.Topology.Instances.EReal.Lemmas
import Mathlib.Probability.Independence.InfinitePi
import Statlib.ForMathlib.ENNReal

/-!
# The quantized e-process

Let `S₁` be a set of laws on a measurable space `𝓧` (the null), and `f : 𝓧 → ι` a measurable map to
a finite set of `r` letters: a finite measurable partition of `𝓧`, whose cells are the fibers of
`f`. The observations `y 0, y 1, …` are read only through their cells `f (y i)`. The *quantized
e-process* divides the Krichevsky–Trofimov probability [KT81] of the word of the cells of the first
`n` observations by the largest likelihood of this word under the null,

  `M n = KT(c) / ⨆ P ∈ S₁, ∏ a, (P.map f {a}) ^ c a`,

where `c a` is the number of these observations in the cell `a`. Nothing is asked of the null: no
common dominating measure, no compactness, no convexity [EVR26, Note 71].

* **Validity.** The Krichevsky–Trofimov probability is the likelihood of a sequential predictor,
  so `M` is an e-process by universal inference on a finite alphabet
  (`ProbabilityTheory.isEProcess_prod_div_maxRpowLikelihood`).
* **Every path.** Let `û` be the empirical law of the cells of the first `n` observations. Then
  `log (M n)` is `n * klInf û (mapNull f S₁)`, the logarithm of the likelihood ratio statistic, up
  to the regret of the Krichevsky–Trofimov mixture
  (`LMLExplore.log_prod_div_krichevskyTrofimovMixture_mem_Icc`), which is at most
  `((r - 1) / 2) log (n + r / 2) + log 2`.
* **Rate.** For independent observations with any law `Q`, `log (M n) / n` tends almost surely to
  the smallest relative entropy `cellRate Q S₁ f` from the law of the cell under `Q` to its laws
  under the null, infinite values included. The bipolar rate is at least this rate
  (`ProbabilityTheory.cellRate_le_bipolarRate`).

## Main definitions

* `ProbabilityTheory.quantizedEProcess S₁ f`: the quantized e-process of the null `S₁` and the
  partition `f`.

## Main statements

* `ProbabilityTheory.quantizedEProcess_eq_top_of_le`: once infinite, it stays infinite.
* `ProbabilityTheory.isEProcess_quantizedEProcess`: it is an e-process for the i.i.d. laws of the
  members of `S₁`. `ProbabilityTheory.isEProcess_quantizedEProcess_sequentialNull` is the same, for
  any filtration `ℱ` and observations `X t` that are `ℱ (t + 1)`-measurable, for the laws under
  which, for some `P ∈ S₁`, the conditional law of every `X t` given `ℱ t` is `P`, and
  `ProbabilityTheory.isEProcess_quantizedEProcess_sequentialNull_map` for those under which the
  conditional law of every cell is `P.map f`.
* `ProbabilityTheory.log_quantizedEProcess_mem_Icc`: for `n ≥ 1`, on every path, its logarithm is
  between `n * klInf û (mapNull f S₁) - krichevskyTrofimovRegret r n` and
  `n * klInf û (mapNull f S₁)`.
* `ProbabilityTheory.tendsto_log_quantizedEProcess_div`: its rate is `klInf U (mapNull f S₁)` along
  a path on which the frequencies of the cells converge to their masses under a finite measure `U`
  that charges the cell of every observation.
* `ProbabilityTheory.ae_tendsto_log_quantizedEProcess_div`,
  `ProbabilityTheory.ae_tendsto_log_quantizedEProcess_div_infinitePi`: for observations with the
  law `Q`, pairwise independent, its rate is almost surely `cellRate Q S₁ f`.

## Implementation notes

A finite measurable partition is a measurable map to a finite type with measurable singletons, as in
`ProbabilityTheory.partitionDivergence`; some of the cells may be empty. The counts of the cells are
`LMLExplore.typeCount`, and the largest likelihood is `LMLExplore.maxRpowLikelihood` of the images
of the members of the null.

`ProbabilityTheory.isEProcess_rnDeriv_trim_div`, universal inference for a null dominated by a
reference measure, defines the numerator as a density, up to null sets. Here the value of the
process on every path matters, so the proof goes through predictors on a finite alphabet.

This file is adapted from `EValuesResearch/Results/ExplicitEProcesses/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the null is a set of probability measures
and the observations are i.i.d.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
* [KT81] R. Krichevsky and V. Trofimov, *The performance of universal encoding*, IEEE Trans.
  Inform. Theory 27 (1981).
-/

public section

open MeasureTheory Filter Set LMLExplore TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 ι : Type*} {m𝓧 : MeasurableSpace 𝓧} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  {S₁ T₁ : Set (Measure 𝓧)} {f : 𝓧 → ι} {n : ℕ} {y : ℕ → 𝓧}

/-! ### Definition -/

/-- The **quantized e-process** of a null `S₁` and a partition `f` [EVR26, Note 71]: after `n`
observations `y 0, …, y (n - 1)`, the Krichevsky–Trofimov probability of the word of their cells
`f (y i)` divided by the largest likelihood `⨆ P ∈ S₁, ∏ a, (P.map f {a}) ^ c a` of the counts `c`
of these cells. -/
noncomputable def quantizedEProcess (S₁ : Set (Measure 𝓧)) (f : 𝓧 → ι) (n : ℕ) (y : ℕ → 𝓧) :
    ℝ≥0∞ :=
  ENNReal.ofReal (krichevskyTrofimovMixture (typeCount fun i : Fin n ↦ f (y i))) /
    maxRpowLikelihood (mapNull f S₁) fun a ↦ (typeCount (fun i : Fin n ↦ f (y i)) a : ℝ)

lemma quantizedEProcess_def (S₁ : Set (Measure 𝓧)) (f : 𝓧 → ι) (n : ℕ) (y : ℕ → 𝓧) :
    quantizedEProcess S₁ f n y =
      ENNReal.ofReal (krichevskyTrofimovMixture (typeCount fun i : Fin n ↦ f (y i))) /
        maxRpowLikelihood (mapNull f S₁) fun a ↦ (typeCount (fun i : Fin n ↦ f (y i)) a : ℝ) :=
  (rfl)

/-- The quantized e-process with the largest likelihood written over the members of the null. -/
lemma quantizedEProcess_eq_div_iSup (S₁ : Set (Measure 𝓧)) (f : 𝓧 → ι) (n : ℕ) (y : ℕ → 𝓧) :
    quantizedEProcess S₁ f n y =
      ENNReal.ofReal (krichevskyTrofimovMixture (typeCount fun i : Fin n ↦ f (y i))) /
        ⨆ P ∈ S₁, ∏ a, P.map f {a} ^ typeCount (fun i : Fin n ↦ f (y i)) a := by
  rw [quantizedEProcess_def, maxRpowLikelihood_natCast, mapNull_def]
  exact congrArg _ iSup_image

/-- The quantized e-process of a nonempty null starts at `1`. -/
@[simp]
lemma quantizedEProcess_zero (hS₁ : S₁.Nonempty) (f : 𝓧 → ι) (y : ℕ → 𝓧) :
    quantizedEProcess S₁ f 0 y = 1 := by
  have : Nonempty ι := ⟨f (y 0)⟩
  have hc : (typeCount fun i : Fin 0 ↦ f (y i)) = 0 := by
    ext a
    simp
  obtain ⟨P, hP⟩ := hS₁
  have hne : (mapNull f S₁).Nonempty := ⟨_, map_mem_mapNull hP⟩
  simp [quantizedEProcess_def, hc, maxRpowLikelihood_fun_zero hne]

/-- The quantized e-process is antitone in the null. -/
@[gcongr]
lemma quantizedEProcess_anti (hST : S₁ ⊆ T₁) :
    quantizedEProcess T₁ f n y ≤ quantizedEProcess S₁ f n y :=
  ENNReal.div_le_div_left (maxRpowLikelihood_mono (mapNull_mono hST)) _

/-- **The value `∞` is absorbing**, for a null of measures of mass at most one: if the quantized
e-process is infinite at time `m`, then it is infinite at every later time `n`. -/
lemma quantizedEProcess_eq_top_of_le (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) {m : ℕ} (hmn : m ≤ n)
    (h : quantizedEProcess S₁ f m y = ∞) : quantizedEProcess S₁ f n y = ∞ := by
  have : Nonempty ι := ⟨f (y 0)⟩
  simp only [quantizedEProcess_def, ENNReal.div_eq_top, ENNReal.ofReal_ne_top, false_and, or_false,
    ne_eq, ENNReal.ofReal_eq_zero, not_le, krichevskyTrofimovMixture_pos, true_and] at h ⊢
  -- no law of the null gives a positive likelihood to the cells already seen, and the largest
  -- likelihood is antitone in the counts
  refine le_antisymm (h ▸ maxRpowLikelihood_anti (measure_univ_le_one_of_mem_mapNull hS₁)
    fun a ↦ ?_) zero_le
  exact Nat.cast_le.2 (typeCount_comp_le (fun i : Fin n ↦ f (y i)) (Fin.castLE_injective hmn) a)

/-- The logarithm of the quantized e-process is the difference of the logarithms of the
Krichevsky–Trofimov probability and of the largest likelihood. -/
lemma log_quantizedEProcess (S₁ : Set (Measure 𝓧)) (f : 𝓧 → ι) (n : ℕ) (y : ℕ → 𝓧) :
    ENNReal.log (quantizedEProcess S₁ f n y) =
      (Real.log (krichevskyTrofimovMixture (typeCount fun i : Fin n ↦ f (y i))) : EReal) -
        ENNReal.log (maxRpowLikelihood (mapNull f S₁) fun a ↦
          (typeCount (fun i : Fin n ↦ f (y i)) a : ℝ)) := by
  have : Nonempty ι := ⟨f (y 0)⟩
  rw [quantizedEProcess_def, ENNReal.log_div,
    ENNReal.log_ofReal_of_pos (krichevskyTrofimovMixture_pos _)]

variable [MeasurableSingletonClass ι]

/-! ### Validity -/

section Validity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧}

/-- **The quantized e-process is an e-process for the conditional laws of the cells** [EVR26,
Note 71]. Let the cell `f (X t)` of the observation `X t` be `ℱ (t + 1)`-measurable for every `t`.
For every set `S₁` of measures, `quantizedEProcess S₁ f` of the observations is an e-process for the
probability measures under which, for some `P ∈ S₁`, the conditional law of every cell `f (X t)`
given `ℱ t` is `P.map f`. -/
theorem isEProcess_quantizedEProcess_sequentialNull_map (S₁ : Set (Measure 𝓧))
    (hX : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ f (X t ω)) :
    IsEProcess (fun n ω ↦ quantizedEProcess S₁ f n fun t ↦ X t ω) ℱ
      (⋃ P ∈ S₁, sequentialNull (fun _ _ ↦ {P.map f}) (fun t ω ↦ f (X t ω)) ℱ) := by
  -- the Krichevsky–Trofimov predictor of the next cell
  set q : ℕ → Ω → ι → ℝ := fun t ω a ↦
    ((typeCount (fun i : Fin t ↦ f (X i ω)) a : ℝ) + 1 / 2) / (t + Fintype.card ι / 2) with hq
  have hq0 (t : ℕ) (ω : Ω) (a : ι) : 0 ≤ q t ω a := by positivity
  have hqm (t : ℕ) (a : ι) : Measurable[ℱ t] fun ω ↦ ENNReal.ofReal (q t ω a) := by
    have h := measurable_typeCount (m := ℱ t) (X := fun (i : Fin t) ω ↦ f (X i ω)) fun i ↦
      (hX i).mono (ℱ.mono i.isLt) le_rfl
    exact ((Measurable.of_discrete (f := fun k : ι → ℕ ↦
      ((k a : ℝ) + 1 / 2) / (t + Fintype.card ι / 2))).comp h).ennreal_ofReal
  have hq1 (t : ℕ) (ω : Ω) : ∑ a, ENNReal.ofReal (q t ω a) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hq0 t ω a, hq, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Nat.cast_sum, sum_typeCount]
    refine ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ (le_of_eq ?_) (by positivity))
    simp [div_eq_mul_inv]
  convert (isEProcess_prod_div_maxRpowLikelihood (mapNull f S₁) hX hqm hq1).anti_set
    (iUnion₂_subset fun P hP ↦ subset_iUnion₂_of_subset _ (map_mem_mapNull hP) subset_rfl)
    using 3 with n ω
  rw [quantizedEProcess_def, ← prod_range_typeCount_add_half_div fun t ↦ f (X t ω),
    ENNReal.ofReal_prod_of_nonneg fun t _ ↦ hq0 t ω _]

/-- **The quantized e-process is an e-process for the sequential nulls of the members of the null**
[EVR26, Note 71]. Let `X t` be `ℱ (t + 1)`-measurable observations and `f` a measurable map to a
finite set of cells. For every set `S₁` of measures, `quantizedEProcess S₁ f` of the observations is
an e-process for the probability measures under which, for some `P ∈ S₁`, the conditional law of
every `X t` given `ℱ t` is `P`. -/
theorem isEProcess_quantizedEProcess_sequentialNull (S₁ : Set (Measure 𝓧))
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) (hf : Measurable f) :
    IsEProcess (fun n ω ↦ quantizedEProcess S₁ f n fun t ↦ X t ω) ℱ
      (⋃ P ∈ S₁, sequentialNull (fun _ _ ↦ {P}) X ℱ) := by
  have hcell (t : ℕ) : Measurable[ℱ (t + 1)] fun ω ↦ f (X t ω) := hf.comp (hX t)
  refine (isEProcess_quantizedEProcess_sequentialNull_map S₁ hcell).anti_set
    (iUnion₂_mono fun P _ μ hμ ↦ ?_)
  exact (mem_sequentialNull_singleton_iff (G := fun _ _ ↦ P.map f) hcell).2
    (((mem_sequentialNull_singleton_iff (G := fun _ _ ↦ P) hX).1 hμ).map fun _ ↦
      hf.comp measurable_snd)

/-- **The quantized e-process is an e-process** [EVR26, Note 71, Proposition 2 (1)], for the i.i.d.
laws of the members of any set `S₁` of measures and any measurable map `f` to a finite set of
cells. -/
theorem isEProcess_quantizedEProcess (S₁ : Set (Measure 𝓧)) (hf : Measurable f) :
    IsEProcess (quantizedEProcess S₁ f) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) :=
  (isEProcess_quantizedEProcess_sequentialNull S₁
    (fun t ↦ Filtration.measurable_piLT_apply t.lt_succ_self) hf).iidNull

end Validity

/-! ### The logarithm on every path, and the rate -/

/-- **The quantized e-process on every path** [EVR26, Note 71, Proposition 2 (2)]. Let `S₁` be a
null of finite measures, `n ≥ 1`, and `û` the empirical law of the cells `f (y i)` of the first `n`
observations. The logarithm of the quantized e-process at time `n` is between
`n * klInf û (mapNull f S₁) - ρ` and `n * klInf û (mapNull f S₁)`, where `ρ` is the regret
`krichevskyTrofimovRegret r n` of the Krichevsky–Trofimov mixture on the `r` cells. -/
theorem log_quantizedEProcess_mem_Icc (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) (hn : n ≠ 0)
    (f : 𝓧 → ι) (y : ℕ → 𝓧) :
    ENNReal.log (quantizedEProcess S₁ f n y) ∈ Icc
      (n * klInf (empiricalFiniteMeasure fun i : Fin n ↦ f (y i) : Measure ι) (mapNull f S₁) -
        krichevskyTrofimovRegret (Fintype.card ι) n)
      (n * klInf (empiricalFiniteMeasure fun i : Fin n ↦ f (y i) : Measure ι) (mapNull f S₁)) := by
  have : Nonempty ι := ⟨f (y 0)⟩
  have hT : ∀ μ ∈ mapNull f S₁, IsFiniteMeasure μ := by
    intro μ hμ
    obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hμ
    have := hS₁ P hP
    infer_instance
  set c := typeCount fun i : Fin n ↦ f (y i) with hc
  have hsum : ∑ a, c a = n := by simp [hc]
  have hKT := krichevskyTrofimovMixture_pos c
  have hregret := log_prod_div_krichevskyTrofimovMixture_mem_Icc c
  have hmax := hKT.trans_le (krichevskyTrofimovMixture_le c)
  rw [Real.log_div hmax.ne' hKT.ne', hsum] at hregret
  rw [natCast_mul_klInf_empiricalFiniteMeasure hn _ hT, log_quantizedEProcess, ← hc]
  refine ⟨?_, EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (sub_nonneg.1 hregret.1)) le_rfl⟩
  rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← EReal.coe_sub]
  exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (sub_le_comm.1 hregret.2)) le_rfl

/-- **The rate of the quantized e-process along a path** [EVR26, Note 71]: let `S₁` be a null of
measures of mass at most one. If the frequencies of the cells tend to their masses under a finite
measure `U`, and `U` charges the cell of every observation, then `log (M n) / n` tends to
`klInf U (mapNull f S₁)`, which may be infinite. -/
theorem tendsto_log_quantizedEProcess_div (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) {U : Measure ι}
    [IsFiniteMeasure U] (hy : ∀ a, Tendsto (fun n : ℕ ↦
      (typeCount (fun i : Fin n ↦ f (y i)) a : ℝ) / n) atTop (𝓝 (U.real {a})))
    (h0 : ∀ i, U {f (y i)} ≠ 0) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (quantizedEProcess S₁ f n y) / n) atTop
      (𝓝 (klInf U (mapNull f S₁))) := by
  have hS₁' : ∀ P ∈ S₁, IsFiniteMeasure P := fun P hP ↦ ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  set V : ℕ → Measure ι := fun n ↦ (empiricalFiniteMeasure fun i : Fin n ↦ f (y i) : Measure ι)
    with hV
  have hVU : Tendsto (fun n ↦ klInf (V n) (mapNull f S₁)) atTop (𝓝 (klInf U (mapNull f S₁))) := by
    refine tendsto_klInf_of_tendsto_measure_singleton (measure_univ_le_one_of_mem_mapNull hS₁)
      (fun a ↦ (ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)).1 ?_)
      fun a ha ↦ .of_forall fun n ↦ ?_
    · simpa only [← measureReal_def, hV, measureReal_empiricalFiniteMeasure_singleton] using hy a
    · have hc : typeCount (fun i : Fin n ↦ f (y i)) a = 0 :=
        typeCount_eq_zero_iff.2 fun i h ↦ h0 i (by rw [h, ha])
      rw [← measureReal_eq_zero_iff, hV, measureReal_empiricalFiniteMeasure_singleton, hc,
        Nat.cast_zero, zero_div]
  have hregret := tendsto_krichevskyTrofimovRegret_div (Fintype.card ι) (s := fun n ↦ n) (x := 1)
    (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
      (div_self (Nat.cast_ne_zero.2 hn)).symm))
  have hlow := EReal.Tendsto.add hVU (EReal.tendsto_coe.2 hregret.neg)
    (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  rw [neg_zero, EReal.coe_zero, add_zero] at hlow
  -- the bracket of the logarithm, divided by `n`
  have hdiv {n : ℕ} (hn : n ≠ 0) (x : EReal) : n * x / n = x := by
    rw [← EReal.mul_div, EReal.mul_div_cancel (EReal.natCast_ne_bot n) (EReal.natCast_ne_top n)
      (Nat.cast_ne_zero.2 hn)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hVU ?_ ?_ <;>
    filter_upwards [eventually_ne_atTop 0] with n hn
  · have h := EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
      (log_quantizedEProcess_mem_Icc hS₁' hn f y).1
    rwa [EReal.sub_div_of_nonneg_right (Nat.cast_nonneg' n), hdiv hn, sub_eq_add_neg,
      ← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_neg, EReal.coe_natCast] at h
  · have h := EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
      (log_quantizedEProcess_mem_Icc hS₁' hn f y).2
    rwa [hdiv hn] at h

/-- **The rate of the quantized e-process** [EVR26, Note 71, Proposition 2 (3)]. Let `S₁` be a null
of measures of mass at most one, `f` a measurable map to a finite set of cells, and `X 0, X 1, …`
pairwise independent observations with law `Q`. Almost surely, `log (M n) / n` tends to
`cellRate Q S₁ f`, the smallest relative entropy from the law of the cell under `Q` to its laws
under the null, also when it is infinite. -/
theorem ae_tendsto_log_quantizedEProcess_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Q : Measure 𝓧} [IsFiniteMeasure Q] {X : ℕ → Ω → 𝓧}
    (hX : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) (hXQ : ∀ i, HasLaw (X i) Q μ)
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ENNReal.log (quantizedEProcess S₁ f n fun i ↦ X i ω) / n) atTop
      (𝓝 (cellRate Q S₁ f)) := by
  have hcell (i : ℕ) : HasLaw (fun ω ↦ f (X i ω)) (Q.map f) μ :=
    (hasLaw_map hf.aemeasurable).fun_comp (hXQ i)
  filter_upwards [ae_all_iff.2 fun i ↦ (hcell i).ae_apply_singleton_ne_zero,
    ae_tendsto_typeCount_div (fun i j hij ↦ (hX hij).comp hf hf) hcell] with ω h0ω hω
  rw [cellRate_def]
  exact tendsto_log_quantizedEProcess_div hS₁ hω h0ω

/-- **The rate of the quantized e-process under an i.i.d. law** [EVR26, Note 71, Proposition 2 (3)]:
for almost every sequence `y` of independent observations with law `Q`, `log (M n) / n` tends to
`cellRate Q S₁ f`, also when it is infinite. The null `S₁` is any set of measures of mass at most
one. -/
theorem ae_tendsto_log_quantizedEProcess_div_infinitePi (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hf : Measurable f) :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ENNReal.log (quantizedEProcess S₁ f n y) / n) atTop
        (𝓝 (cellRate Q S₁ f)) :=
  ae_tendsto_log_quantizedEProcess_div
    (fun _ _ h ↦ (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun h)
    (hasLaw_eval_infinitePi fun _ ↦ Q) hS₁ hf

end ProbabilityTheory
