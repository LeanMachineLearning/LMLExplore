/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.Sequence
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.InformationTheory.MaxLikelihood
public import LMLExplore.InformationTheory.MethodOfTypes
public import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
public import LMLExplore.Probability.Martingale.LikelihoodRatio.Basic
public import LMLExplore.Probability.Martingale.LikelihoodRatio.Predictor
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.MeasureTheory.Measure.Decomposition.RNDeriv.Prod
import LMLExplore.Probability.ProductMeasure

/-!
# Universal inference

Universal inference [WRB20] tests a composite null `S` with no regularity conditions: it divides
the likelihood of an alternative fitted *out of sample* by the maximal likelihood of the null
*in sample*. Let every member `P` of the null be locally dominated by a reference measure `μ`,
`P.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)` for every `n`, let `Q` be a probability measure, for instance
the law of a sequential predictor (Mathlib's `ProbabilityTheory.Kernel.trajMeasure` of its
prediction kernels), with density `q n` with respect to `μ` on `ℱ n`, and let `ℓ n` be
`ℱ n`-measurable and `μ`-almost everywhere at least the density of every member of the null on
`ℱ n`, for instance a null maximum likelihood. Then `q n / ℓ n` is an e-process for `S`
[WRB20, Theorem 9; RW, Proposition 7.18]: under each member `P` it is dominated by the likelihood
ratio process of `Q` against `P`, a test supermartingale for `P`.

No i.i.d. assumption, no parametrization of the null and no absolute continuity of `Q` are
needed; `ℓ n` need not be a maximum, only an upper envelope of the densities of the null. For
i.i.d. nulls on `ℕ → 𝓧`, the density of every member on the first `n` observations is the product
of its `n` one-observation densities (`MeasureTheory.Measure.rnDeriv_trim_piLT_infinitePi`), and
an envelope of these products suffices. For a countable i.i.d. null and a simple alternative `Q₁`,
no reference measure is needed: the smallest over the null of the products of the likelihood ratios
`Q₁.rnDeriv P` of the observations is an e-process.

On a finite alphabet no reference measure is needed either, and the numerator is defined on every
path: the likelihood `∏ t < n, q t (ξ t)` of a sequential predictor `q` of the letters `ξ t`,
divided by the largest likelihood `⨆ P ∈ T, ∏ a, P {a} ^ N a` of the counts `N` of the first `n`
letters under any set `T` of measures, is an e-process for the laws under which, for some `P ∈ T`,
the conditional law of every letter given the past is `P`.

The e-process gives the anytime-valid p-value of [WRB20, Theorem 10] and, inverted over
parameters, the universal confidence sequence of [WRB20, Theorem 11]. Its fixed-time ancestor is
the split likelihood ratio e-variable [RW, Theorem 5.1; WRB20, Theorem 1]: an alternative density
fitted on one block of data, independent of a second block, evaluated on the second block and
divided by an envelope of the null densities of the second block.

## Main statements

* `ProbabilityTheory.isEProcess_rnDeriv_trim_div`: **universal inference**, the ratio `q n / ℓ n`
  is an e-process [WRB20, Theorem 9; RW, Proposition 7.18].
* `ProbabilityTheory.isEProcess_rnDeriv_trim_div_infinitePi`: the same for an i.i.d. null, with an
  envelope of the products of the densities of the first `n` observations at time `n`.
* `ProbabilityTheory.isEProcess_biInf_prod_rnDeriv`: for a countable i.i.d. null of probability
  measures and a simple alternative of mass at most `1`, the smallest likelihood ratio against the
  null laws is an e-process.
* `ProbabilityTheory.isEProcess_prod_div_maxRpowLikelihood`: on a finite alphabet, the likelihood of
  a sequential predictor divided by the largest likelihood `LMLExplore.maxRpowLikelihood` of a set
  of measures is an e-process [RRLK22, Section 2.7; WRB20, Theorem 9].
* `ProbabilityTheory.IsEProcess.iidNull`: on sequences, an e-process for the laws under which, for
  some `P ∈ S₁`, the conditional law of every observation given the strict past is `P`, is an
  e-process for the i.i.d. laws of the members of `S₁`.
* `ProbabilityTheory.isPProcess_inv_partialSups_rnDeriv_trim_div`: the anytime-valid p-value
  [WRB20, Theorem 10].
* `ProbabilityTheory.isConfSeq_rnDeriv_trim_div`: the universal confidence sequence
  [WRB20, Theorem 11].
* `ProbabilityTheory.isEVar_div_comp_of_indepFun`: the split likelihood ratio is an e-variable
  [RW, Theorem 5.1; WRB20, Theorem 1].

## Implementation notes

The split likelihood ratio is one round of a sequential predictor (`ProbabilityTheory.HasCondLaw`):
given the first block, the conditional law of the second block is its law, by independence, and
the fitted alternative divided by the envelope is a sub-probability density against it.

`ProbabilityTheory.isEProcess_biInf_prod_rnDeriv` is adapted from
`EValuesResearch/Results/Atlas/FiniteNull.lean` in the paper project
`RemyDegenne/evalues_research`, and `ProbabilityTheory.isEProcess_prod_div_maxRpowLikelihood`
generalizes steps of `EValuesResearch/Results/ExplicitEProcesses/Basic.lean` in the same project at
commit `6db2ef6`.

## References

* [WRB20] L. Wasserman, A. Ramdas and S. Balakrishnan, *Universal inference*, PNAS 117 (2020),
  arXiv:1912.11436.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6.
* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set Filtration LMLExplore
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ Q : Measure Ω}

/-! ### The universal inference e-process -/

section EProcess

variable {S : Set (Measure Ω)} {ℓ : ℕ → Ω → ℝ≥0∞}

/-- **Universal inference** [WRB20, Theorem 9; RW, Proposition 7.18]. Let every member `P` of a
null of finite measures be locally dominated by `μ`, let `Q` be a measure with `Q univ ≤ 1`
(the law of the alternative, for instance of a sequential predictor), and let `ℓ n` be
`ℱ n`-measurable and `μ`-almost everywhere at least the density of every member of the null on
`ℱ n` (for instance a null maximum likelihood). Then the ratio of the density of `Q` with respect
to `μ` on `ℱ n` to `ℓ n` is an e-process for the null. -/
theorem isEProcess_rnDeriv_trim_div (hS : ∀ P ∈ S, IsFiniteMeasure P)
    [SigmaFiniteFiltration μ ℱ] (hSμ : ∀ P ∈ S, ∀ n, P.trim (ℱ.le n) ≪ μ.trim (ℱ.le n))
    (hQ : Q univ ≤ 1) (hℓ : Adapted ℱ ℓ)
    (hle : ∀ P ∈ S, ∀ n, (P.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ≤ᵐ[μ] ℓ n) :
    IsEProcess (fun n ω ↦ (Q.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω / ℓ n ω) ℱ S := by
  have : IsFiniteMeasure Q := ⟨hQ.trans_lt ENNReal.one_lt_top⟩
  have hE : Adapted ℱ fun n ω ↦ (Q.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω / ℓ n ω :=
    fun n ↦ (Measure.measurable_rnDeriv _ _).div (hℓ n)
  refine .of_forall_exists_isTestSupermartingale hE fun P hP ↦ ?_
  have := hS P hP
  -- under `P`, the ratio is dominated by the likelihood ratio process of `Q` against `P`
  refine ⟨_, isTestSupermartingale_rnDeriv_trim (P := P) (ℱ := ℱ) hQ, fun n ↦ ?_⟩
  refine ae_le_of_ae_le_trim (hm := ℱ.le n) (Measure.rnDeriv_div_ae_le_rnDeriv (hSμ P hP n) ?_)
  -- the envelope holds almost surely for `μ` on `ℱ n`
  exact (StronglyMeasurable.ae_le_trim_iff (ℱ.le n)
    (Measure.measurable_rnDeriv _ _).stronglyMeasurable (hℓ n).stronglyMeasurable).2 (hle P hP n)

/-- **The anytime-valid p-value of universal inference** [WRB20, Theorem 10]. Under the
hypotheses of `ProbabilityTheory.isEProcess_rnDeriv_trim_div`, the inverse of the running maximum
of the universal inference e-process is a p-process: under every member of the null, the
probability that it is ever at most `α` is at most `α`. -/
theorem isPProcess_inv_partialSups_rnDeriv_trim_div (hS : ∀ P ∈ S, IsFiniteMeasure P)
    [SigmaFiniteFiltration μ ℱ] (hSμ : ∀ P ∈ S, ∀ n, P.trim (ℱ.le n) ≪ μ.trim (ℱ.le n))
    (hQ : Q univ ≤ 1) (hℓ : Adapted ℱ ℓ)
    (hle : ∀ P ∈ S, ∀ n, (P.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ≤ᵐ[μ] ℓ n) :
    IsPProcess (fun n ω ↦ (partialSups
      (fun k ω ↦ (Q.trim (ℱ.le k)).rnDeriv (μ.trim (ℱ.le k)) ω / ℓ k ω) n ω)⁻¹) ℱ S :=
  (isEProcess_rnDeriv_trim_div hS hSμ hQ hℓ hle).isPProcess_inv_partialSups

end EProcess

/-- **The universal confidence sequence** [WRB20, Theorem 11]. For a family of nulls `S θ` of
finite measures locally dominated by `μ`, a measure `Q` with `Q univ ≤ 1` and, for each
parameter `θ`, an adapted envelope `ℓ θ n` of the densities of the members of `S θ` on `ℱ n`, the
parameters whose universal inference e-value is below `α⁻¹` form a confidence sequence at level
`α`. For a parametric model `S θ = {P θ}`, `ℓ θ n` may be the density of `P θ` itself. -/
theorem isConfSeq_rnDeriv_trim_div {Θ : Type*} {S : Θ → Set (Measure Ω)}
    (hS : ∀ θ, ∀ P ∈ S θ, IsFiniteMeasure P) [SigmaFiniteFiltration μ ℱ]
    (hSμ : ∀ θ, ∀ P ∈ S θ, ∀ n, P.trim (ℱ.le n) ≪ μ.trim (ℱ.le n)) (hQ : Q univ ≤ 1)
    {ℓ : Θ → ℕ → Ω → ℝ≥0∞} (hℓ : ∀ θ, Adapted ℱ (ℓ θ))
    (hle : ∀ θ, ∀ P ∈ S θ, ∀ n, (P.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ≤ᵐ[μ] ℓ θ n)
    (α : ℝ≥0∞) :
    IsConfSeq
      (fun n ω ↦ {θ | (Q.trim (ℱ.le n)).rnDeriv (μ.trim (ℱ.le n)) ω / ℓ θ n ω < α⁻¹}) ℱ S α :=
  isConfSeq_of_isEProcess
    (fun θ ↦ isEProcess_rnDeriv_trim_div (hS θ) (hSμ θ) hQ (hℓ θ) (hle θ)) α

/-! ### I.i.d. nulls -/

section IID

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {ν : Measure 𝓧}
  {Q : Measure (ℕ → 𝓧)} {ℓ : ℕ → (ℕ → 𝓧) → ℝ≥0∞}

/-- **Universal inference for an i.i.d. null** [WRB20, Theorem 9; RW, Proposition 7.18]. On
`ℕ → 𝓧` with the filtration `Filtration.piLT`, whose time `n` has seen `n` observations, let `S₁`
be a set of probability measures on `𝓧` absolutely continuous with respect to a probability measure
`ν`, and let `ℓ n` be adapted and, `ν^ℕ`-almost surely, at least the likelihood
`∏ i < n, (P.rnDeriv ν) (ω i)` of every `P ∈ S₁` (for instance the likelihood at a null maximum
likelihood estimate). Then, for every measure `Q` with `Q univ ≤ 1`, the ratio of the density of
`Q` with respect to `ν^ℕ` on the first `n` observations to `ℓ n` is an e-process for the i.i.d.
null `{P^ℕ | P ∈ S₁}`. -/
theorem isEProcess_rnDeriv_trim_div_infinitePi [IsProbabilityMeasure ν]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ν : ∀ P ∈ S₁, P ≪ ν) (hQ : Q univ ≤ 1)
    (hℓ : Adapted piLT ℓ)
    (hle : ∀ P ∈ S₁, ∀ n, (fun ω ↦ ∏ i ∈ Finset.range n, P.rnDeriv ν (ω i))
      ≤ᵐ[Measure.infinitePi fun _ : ℕ ↦ ν] ℓ n) :
    IsEProcess (fun n ω ↦ (Q.trim (piLT.le n)).rnDeriv
        ((Measure.infinitePi fun _ : ℕ ↦ ν).trim (piLT.le n)) ω / ℓ n ω)
      piLT (iidNull S₁) := by
  refine isEProcess_rnDeriv_trim_div
    (fun _ hP ↦ have := isProbabilityMeasure_of_mem_iidNull hS₁ _ hP; inferInstance)
    (forall_mem_iidNull.2 fun P hP n ↦ ?_) hQ hℓ (forall_mem_iidNull.2 fun P hP n ↦ ?_)
  · have := hS₁ P hP
    exact Measure.absolutelyContinuous_trim_piLT_infinitePi fun _ _ ↦ hS₁ν P hP
  · have := hS₁ P hP
    -- the density of `P^ℕ` on the first `n` observations is the product of the densities of `P`
    filter_upwards [ae_of_ae_trim _ (Measure.rnDeriv_trim_piLT_infinitePi (fun _ ↦ P)
      (fun _ ↦ ν) n), hle P hP n] with ω h1 h2
    exact h1.le.trans h2

/-- **Universal inference for a countable null** with a simple alternative, a special case of
[WRB20, Theorem 9]: for a countable set `S₁` of probability measures and an alternative `Q₁` of mass
at most `1`, the smallest likelihood ratio of the observations against the laws in `S₁` is an
e-process for their i.i.d. laws. -/
theorem isEProcess_biInf_prod_rnDeriv {Q₁ : Measure 𝓧} (hQ₁ : Q₁ univ ≤ 1)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁_count : S₁.Countable) :
    IsEProcess (fun n ω ↦ ⨅ P ∈ S₁, ∏ i : Fin n, Q₁.rnDeriv P (ω i))
      (piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) := by
  have hE : Adapted (piLT (X := fun _ : ℕ ↦ 𝓧))
      fun n ω ↦ ⨅ P ∈ S₁, ∏ i : Fin n, Q₁.rnDeriv P (ω i) := fun n ↦
    .biInf S₁ hS₁_count fun P _ ↦ by
      simpa only [Function.comp_def, initSeg_apply] using
        (Measure.measurable_prod_rnDeriv (fun _ : Fin n ↦ Q₁) fun _ ↦ P).comp
          (measurable_piLT_initSeg le_rfl)
  refine isEProcess_iff_forall_singleton.2 ⟨hE, forall_mem_iidNull.2 fun P hP ↦ ?_⟩
  have h := (isEVar_rnDeriv (P := P) hQ₁).isEProcess_prod_piLT (by simpa using hS₁ P hP)
  rw [iidNull_singleton] at h
  exact h.mono hE fun n ω ↦ iInf₂_le P hP

/-- **From the sequential nulls to the i.i.d. null.** Let `E` be an e-process for the probability
measures on `ℕ → 𝓧` under which, for some `P ∈ S₁`, the conditional law of every observation given
the strict past is `P`. Then `E` is an e-process for the i.i.d. laws of the members of `S₁`, for
every set `S₁` of measures: the i.i.d. law of a measure that is not a probability measure is `0`. -/
theorem IsEProcess.iidNull {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsEProcess E piLT (⋃ P ∈ S₁, sequentialNull (fun _ _ ↦ {P}) (fun k ω ↦ ω k) piLT)) :
    IsEProcess E piLT (iidNull S₁) := by
  refine isEProcess_iff_forall_singleton.2 ⟨hE.adapted, forall_mem_iidNull.2 fun P hP ↦ ?_⟩
  by_cases hPp : IsProbabilityMeasure P
  · exact hE.anti_set (singleton_subset_iff.2 (mem_iUnion₂.2
      ⟨P, hP, infinitePi_mem_sequentialNull fun _ ↦ .of_forall fun _ ↦ rfl⟩))
  · rw [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ P) (i := 0) hPp]
    exact .of_lintegral_le_one hE.adapted fun τ _ N _ μ hμ ↦ by simp [mem_singleton_iff.1 hμ]

end IID

/-! ### The split likelihood ratio -/

section Split

variable {𝓨 𝓩 : Type*} {m𝓨 : MeasurableSpace 𝓨} {m𝓩 : MeasurableSpace 𝓩} {S : Set (Measure Ω)}
  {D₀ : Ω → 𝓨} {D₁ : Ω → 𝓩} {ν : Measure 𝓨}

/-- **The split likelihood ratio is an e-variable** [RW, Theorem 5.1; WRB20, Theorem 1].
Let the data be split into two blocks `D₀` and `D₁`, independent under every member of a null of
probability measures, with the law of `D₀` absolutely continuous with respect to a σ-finite
measure `ν`. Let `q z` be a sub-probability density with respect to `ν`, the alternative fitted on
the value `z` of `D₁`, and let `ℓ` be `ν`-almost everywhere at least the density of the law of
`D₀` under every member of the null (for instance the likelihood at a null maximum likelihood
estimate computed on `D₀`). Then `q D₁ D₀ / ℓ D₀` is an e-variable for the null. -/
theorem isEVar_div_comp_of_indepFun [SigmaFinite ν] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hD₀ : Measurable D₀) (hD₁ : Measurable D₁) (hind : ∀ P ∈ S, IndepFun D₀ D₁ P)
    (hSν : ∀ P ∈ S, P.map D₀ ≪ ν) {ℓ : 𝓨 → ℝ≥0∞} (hℓ : Measurable ℓ)
    (hle : ∀ P ∈ S, (P.map D₀).rnDeriv ν ≤ᵐ[ν] ℓ) {q : 𝓩 → 𝓨 → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (hq1 : ∀ z, ∫⁻ y, q z y ∂ν ≤ 1) :
    IsEVar (fun ω ↦ q (D₁ ω) (D₀ ω) / ℓ (D₀ ω)) S := by
  refine ⟨(hq.comp (hD₁.prodMk hD₀)).div (hℓ.comp hD₀), fun P hP ↦ ?_⟩
  have := hS P hP
  -- the prediction fitted on `D₁`, a function of `D₁` and of the value of `D₀`
  let r : Ω → 𝓨 → ℝ≥0∞ := fun ω y ↦ q (D₁ ω) y / ℓ y
  have hr : Measurable[(m𝓩.comap D₁).prod m𝓨] (Function.uncurry r) := by
    let : MeasurableSpace Ω := m𝓩.comap D₁
    exact (hq.comp (((comap_measurable D₁).comp measurable_fst).prodMk measurable_snd)).div
      (hℓ.comp measurable_snd)
  -- given `D₁`, the conditional law of `D₀` is its law
  have hlaw : HasCondLaw D₀ (fun _ ↦ P.map D₀) (m𝓩.comap D₁) P :=
    hasCondLaw_of_indep hD₁.comap_le ((IndepFun_iff_Indep _ _ _).1 (hind P hP))
      ⟨hD₀.aemeasurable, rfl⟩
  -- and the prediction is a sub-probability density against this law
  have hr1 (ω : Ω) : ∫⁻ y, r ω y ∂(P.map D₀) ≤ 1 := by
    rw [← lintegral_rnDeriv_mul (hSν P hP) (f := r ω) (hq.of_uncurry_left.div hℓ).aemeasurable]
    refine (lintegral_mono_ae ?_).trans (hq1 (D₁ ω))
    filter_upwards [hle P hP] with y hy
    calc (P.map D₀).rnDeriv ν y * (q (D₁ ω) y / ℓ y)
        ≤ ℓ y * (q (D₁ ω) y / ℓ y) := by gcongr
      _ ≤ q (D₁ ω) y := ENNReal.mul_div_le
  exact ((hlaw.isCondEVar_comp hD₁.comap_le hD₀ hr (ae_of_all _ hr1)).isEVar
    (by simp)).lintegral_le_one (mem_singleton P)

end Split

/-! ### Predictors on a finite alphabet -/

section FiniteAlphabet

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {ξ : ℕ → Ω → α} {q : ℕ → Ω → α → ℝ≥0∞}

/-- **Sequential predictors against the largest likelihood of a set of laws on a finite alphabet**
[RRLK22, Section 2.7; WRB20, Theorem 9]. Let `ξ t` be `ℱ (t + 1)`-measurable letters, and let `q t`
be a prediction of `ξ t` which is `ℱ t`-measurable, of total mass at most `1`. For every set `T` of
measures on the alphabet, the likelihood `∏ t < n, q t (ξ t)` of the predictor divided by the
largest likelihood `⨆ P ∈ T, ∏ a, P {a} ^ N a` of the counts `N` of the first `n` letters is an
e-process for the probability measures under which, for some `P ∈ T`, the conditional law of every
`ξ t` given `ℱ t` is `P`. -/
theorem isEProcess_prod_div_maxRpowLikelihood (T : Set (Measure α))
    (hξ : ∀ t, Measurable[ℱ (t + 1)] (ξ t)) (hq : ∀ t a, Measurable[ℱ t] fun ω ↦ q t ω a)
    (hq1 : ∀ t ω, ∑ a, q t ω a ≤ 1) :
    IsEProcess (fun n ω ↦ (∏ t ∈ Finset.range n, q t ω (ξ t ω)) /
        maxRpowLikelihood T fun a ↦ (typeCount (fun i : Fin n ↦ ξ i ω) a : ℝ))
      ℱ (⋃ P ∈ T, sequentialNull (fun _ _ ↦ {P}) ξ ℱ) := by
  have hξn {t n : ℕ} (ht : t < n) : Measurable[ℱ n] (ξ t) := (hξ t).mono (ℱ.mono ht) le_rfl
  have hr (r : α → ℝ≥0∞) (t : ℕ) :
      Measurable[(ℱ t).prod _] (Function.uncurry fun ω a ↦ q t ω a / r a) :=
    @measurable_from_prod_countable_left _ _ _ (ℱ t) _ _ _ _ _ fun a ↦ (hq t a).div_const (r a)
  refine .of_forall_exists_isTestSupermartingale (fun n ↦ ?_) fun μ hμ ↦ ?_
  · refine Measurable.div (m := ℱ n) (Finset.measurable_prod (m := ℱ n) _ fun t ht ↦ ?_)
      ((Measurable.of_discrete (f := fun k : α → ℕ ↦ maxRpowLikelihood T fun a ↦ (k a : ℝ))).comp
        (measurable_typeCount (m := ℱ n) fun i : Fin n ↦ hξn i.isLt))
    have ht := Finset.mem_range.1 ht
    simpa using (hr 1 t).comp_prodMk_of_le (ℱ.mono ht.le) (hξn ht)
  · -- under a member `P` of `T`, the process is dominated by the likelihood ratio against `P`
    obtain ⟨P, hP, hμP⟩ := mem_iUnion₂.1 hμ
    have hlaw := (mem_sequentialNull_singleton_iff (G := fun _ _ ↦ P) hξ).1 hμP
    have := hlaw.isProbabilityMeasure
    have : IsProbabilityMeasure P := (hlaw.ae_isProbabilityMeasure 0).exists.choose_spec
    have hr1 (t : ℕ) (ω : Ω) : IsEVar (fun a ↦ q t ω a / P {a}) {P} := by
      refine ⟨.of_discrete, fun _ h ↦ ?_⟩
      rw [mem_singleton_iff.1 h, lintegral_fintype]
      exact (Finset.sum_le_sum fun a _ ↦ ENNReal.mul_le_of_le_div le_rfl).trans (hq1 t ω)
    refine ⟨_, (isTestSupermartingale_prod_sequentialNull hξ (hr fun a ↦ P {a}) hr1).anti_set
      (singleton_subset_iff.2 hμP), fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
    have hle : ∏ t ∈ Finset.range n, P {ξ t ω} ≤
        maxRpowLikelihood T fun a ↦ (typeCount (fun i : Fin n ↦ ξ i ω) a : ℝ) := by
      refine le_trans (le_of_eq ?_) (prod_rpow_le_maxRpowLikelihood hP _)
      rw [← Fin.prod_univ_eq_prod_range (fun t ↦ P {ξ t ω}),
        prod_comp_eq_prod_pow_typeCount (fun a ↦ P {a})]
      simp only [ENNReal.rpow_natCast]
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
    gcongr
    rw [← ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ .inr (measure_ne_top _ _)]
    exact ENNReal.inv_le_inv.2 hle

end FiniteAlphabet

end ProbabilityTheory
