/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.EProcess.GeneralizedLikelihoodRatio
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.Numeraire.Basic
import LMLExplore.EValues.Numeraire.LikelihoodRatio
import LMLExplore.EValues.Utility.Log
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Function.LpSeminorm.Log
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.ProductMeasure
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# The price of validity at every stopping time

Let `S` be a set of probability measures on `𝓧` (the null) and `Q` a probability measure (the
alternative). For `n` i.i.d. observations, the best e-variable against `Q ^ n` is the numeraire
`E* n` of the `n`-sample null (`ProbabilityTheory.seqNumeraire`), with the expected logarithm
`a n = maxLogGrowth Q S n`. Each `E* n` is valid at the time `n` only: the sequence of the `E* n`
is in general not an e-process, and an e-process, valid at every stopping time, has at each time an
expected logarithm at most `a n`. The *loss* of a process `M` at the time `t` is
`E_Q[log (E* t / M t)]` (`ProbabilityTheory.numeraireLoss`), and the *price* of the validity at
every stopping time, at the horizon `T`, is the infimum over the e-processes of their largest loss
at the times `t ≤ T` (`ProbabilityTheory.anytimePrice`) [EVR26, e-values atlas].

When `a t` is finite, for instance when the bipolar rate `bipolarRate Q S` is finite, the loss of an
e-process `M` at the time `t` is `a t - E_Q[log (M t)]`, and it is nonnegative. This uses only that
`M t` is an e-variable and a function of the first `t` observations. For a nonempty null,
`a 0 = 0`, so the price is nonnegative, and it is `0` at every horizon when versions of the
numeraires form an e-process. For a finite null of `k` laws, the price is at most `log k` at every
horizon: this bounds the loss of universal inference [WRB20], the smallest of the `k` likelihood
ratios (`ProbabilityTheory.glrProcess`). For `k ≥ 1`, the expected logarithm of this smallest
likelihood ratio at the time `n` is then between `a n - log k` and `a n`. The logarithms of this
likelihood ratio and of `E* n` are also close as random variables: their difference is bounded in
`ℒᵖ` for every `p < ∞`, independently of `n`.

If `𝓧` has measurable singletons and `Q` is carried by a finite set of `k` points, for instance the
letters charged by `Q` in a finite alphabet, the same comparison holds for every null, finite or
not: the expected logarithm of the smallest likelihood ratio at the time `n` is at most `a n`, and
at least `a n - log ((k + n - 1).choose n)`, hence at least `a n - (k - 1) * log (n + 1)`. The
binomial coefficient is the number of types of sequences of `n` letters.

## Main definitions

* `ProbabilityTheory.seqNumeraire Q S n`: the numeraire `E* n` of the first `n` observations, as a
  function of the sequence of the observations.
* `ProbabilityTheory.numeraireLoss Q S M t`: the loss `E_Q[log (E* t / M t)]` of a process `M`.
* `ProbabilityTheory.anytimePrice Q S T`: the price of the validity at every stopping time.

## Main statements

* `ProbabilityTheory.seqNumeraire_one_ae_eq`: `E* 1` is almost surely the numeraire of `S` against
  `Q`, read at the first observation.
* `ProbabilityTheory.eintegral_log_seqNumeraire`: the expected logarithm of `E* n` is
  `maxLogGrowth Q S n`.
* `ProbabilityTheory.IsEVar.lintegral_div_seqNumeraire_le_one`: the numeraire property of `E* n`
  against the functions of the first `n` observations.
* `ProbabilityTheory.IsEVar.numeraireLoss_eq`, `ProbabilityTheory.IsEVar.numeraireLoss_nonneg`: the
  loss at the time `t` of a process whose value at the time `t` is an e-variable and a function of
  the first `t` observations, when `maxLogGrowth Q S t` is finite.
* `ProbabilityTheory.IsEProcess.numeraireLoss_eq`,
  `ProbabilityTheory.IsEProcess.numeraireLoss_nonneg`: the same for the loss of an e-process.
* `ProbabilityTheory.anytimePrice_nonneg`, `ProbabilityTheory.anytimePrice_eq_zero`: for a nonempty
  null, the price is nonnegative, and `0` when versions of the numeraires form an e-process.
* `ProbabilityTheory.lintegral_seqNumeraire_div_glrProcess_le`,
  `ProbabilityTheory.lintegral_glrProcess_div_seqNumeraire_le_one`: for a null of measures of mass
  at most one, the numeraire of `n` observations divided by their smallest likelihood ratio has a
  mean at most the number of null laws, and the inverse quotient has a mean at most one if the
  smallest likelihood ratio is almost everywhere measurable.
* `ProbabilityTheory.eLpNorm_toReal_log_seqNumeraire_sub_toReal_log_glrProcess_le`: for a finite
  null of `k` measures of mass at most one and `0 < p < ∞`, the logarithms of the numeraire and of
  the smallest likelihood ratio of `n` observations differ by at most `p (k + 1) ^ (1 / p)` in `ℒᵖ`.
* `ProbabilityTheory.numeraireLoss_glrProcess_le`,
  `ProbabilityTheory.anytimePrice_le_log_encard`: for `k` null laws of mass at most one, the bound
  `log k` on the loss of universal inference and on the price.
* `ProbabilityTheory.eintegral_log_glrProcess_le_maxLogGrowth`: for every null of measures of mass
  at most one, the expected logarithm of the smallest likelihood ratio of `n` observations is at
  most `maxLogGrowth Q S n` if this statistic is almost everywhere measurable, for instance for a
  countable null, or for an alternative carried by a countable set on a space with measurable
  singletons.
* `ProbabilityTheory.maxLogGrowth_le_eintegral_log_glrProcess_add`: for a finite nonempty null of
  `k` measures of mass at most one, this expected logarithm is at least
  `maxLogGrowth Q S n - log k`.
* `ProbabilityTheory.maxLogGrowth_le_eintegral_log_glrProcess_add_log_choose`,
  `ProbabilityTheory.maxLogGrowth_le_eintegral_log_glrProcess_add_mul_log`: on a space with
  measurable singletons, for every null of measures of mass at most one, if `Q` is carried by a
  finite set of `k` points, `maxLogGrowth Q S n` is at most this expected logarithm plus
  `log ((k + n - 1).choose n)`, and plus `(k - 1) * log (n + 1)`.

## Implementation notes

The numeraire is unique up to a null set of `Q ^ n`, and Statlib's `numeraire` is one version of it.
The loss and the price do not depend on the version
(`ProbabilityTheory.numeraireLoss_eq_eintegral_of_ae_eq`).

The statements and proofs are adapted from `EValuesResearch/Results/Atlas/Basic.lean`, `Loss.lean`
and `FiniteNull.lean` in the paper project `RemyDegenne/evalues_research`, with the hypothesis
`klInf Q S ≠ ⊤` replaced by the weaker `maxLogGrowth Q S t ≠ ⊤` at the time `t`. The comparison of
`maxLogGrowth Q S n` with the smallest likelihood ratio is adapted from
`EValuesResearch/Results/SecondOrderRate/Lemmas.lean` in the same project at commit `6db2ef6`. For
an alternative with finite support, it is adapted from
`EValuesResearch/Results/SecondOrderRate/Alphabet.lean` at commit `d64e10e`, stated there for a
finite alphabet, a null of probability measures with `klInf Q S ≠ ⊤`, and the bound
`(k - 1) * log (n + 1)`. The bound in `ℒᵖ` on the difference of the logarithms is adapted from
`eLpNorm_logSampleNumeraire_sub_le` in `EValuesResearch/Results/SecondOrderRate/FiniteLimit.lean` at
commit `5f516c4`, stated there for `p = 2` and the minimum of the walks of truncated log-likelihood
ratios.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
* [WRB20] L. Wasserman, A. Ramdas and S. Balakrishnan, *Universal inference*, PNAS 117 (2020),
  arXiv:1912.11436.
-/

public section

open MeasureTheory Set
open scoped ENNReal Finset NNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {S : Set (Measure 𝓧)} {n : ℕ}

/-! ### The numeraires of the first observations -/

/-- The numeraire `E* n` of the first `n` observations, for the i.i.d. laws of the members of `S`
and the alternative `Q`, as a function of the whole sequence of the observations. -/
noncomputable def seqNumeraire (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) (initSeg n ω)

/-- The numeraire of the first `n` observations is that of the `n`-sample null at the initial
segment of the sequence. -/
lemma seqNumeraire_apply (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) :
    seqNumeraire Q S n ω =
      numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) (initSeg n ω) :=
  (rfl)

/-- The numeraires of the first observations form an adapted process. -/
lemma adapted_seqNumeraire (Q : Measure 𝓧) (S : Set (Measure 𝓧)) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (seqNumeraire Q S) :=
  Filtration.adapted_piLT_comp_initSeg fun _ ↦ measurable_numeraire _ _

@[fun_prop]
lemma measurable_seqNumeraire (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) :
    Measurable (seqNumeraire Q S n) :=
  (measurable_numeraire _ _).comp (measurable_initSeg n)

/-- The numeraire of the first `n` observations is an e-variable for the i.i.d. laws of the members
of `S`. -/
lemma isEVar_seqNumeraire (Q : Measure 𝓧) (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    IsEVar (seqNumeraire Q S n) (iidNull S) :=
  (isEVar_numeraire_sampleNull Q hS n).comp_initSeg

/-- The numeraire `E* 1` of the first observation is almost surely the numeraire of `S` against `Q`,
read at the first observation, for a null of measures of mass at most one. -/
lemma seqNumeraire_one_ae_eq [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) :
    seqNumeraire Q S 1 =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] fun ω ↦ numeraire Q S (ω 0) := by
  have h := isNumeraire_pi_numeraire (P := fun _ : Fin 1 ↦ Q) fun _ ↦ hS
  rw [← piNull_def, ← sampleNull_one_eq_piNull] at h
  filter_upwards [(measurePreserving_initSeg (fun _ ↦ Q) 1).quasiMeasurePreserving.ae
    (h.ae_eq_numeraire (measure_univ_le_one_of_mem_sampleNull hS 1))] with ω hω
  simpa [seqNumeraire_apply] using hω.symm

/-- The numeraires of the first observations are almost surely positive. -/
lemma ae_seqNumeraire_ne_zero [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Q, seqNumeraire Q S n ω ≠ 0 :=
  (measurePreserving_initSeg (fun _ ↦ Q) n).quasiMeasurePreserving.ae
    ((isNumeraire_numeraire _ (measure_univ_le_one_of_mem_sampleNull hS n)).ae_ne_zero
      (measure_univ_le_one_of_mem_sampleNull hS n))

/-- **The expected logarithm of the numeraire** of the first `n` observations is the largest one,
`maxLogGrowth Q S n`. -/
theorem eintegral_log_seqNumeraire [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (seqNumeraire Q S n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      maxLogGrowth Q S n := by
  rw [maxLogGrowth_def,
    maxEPower_eq_eintegral_numeraire (measure_univ_le_one_of_mem_sampleNull hS n)]
  exact (measurePreserving_initSeg (fun _ ↦ Q) n).hasLaw.eintegral_comp
    (measurable_numeraire _ _).ennreal_log.aemeasurable

/-- The numeraire of the first `n` observations is almost surely finite when its expected logarithm
is. -/
lemma ae_seqNumeraire_ne_top [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (h : maxLogGrowth Q S n ≠ ⊤) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Q, seqNumeraire Q S n ω ≠ ∞ := by
  have hE := eintegral_log_seqNumeraire (Q := Q) hS n
  have h_bot : ∫ᵉ ω, ENNReal.log (seqNumeraire Q S n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊥ :=
    hE ▸ ne_bot_of_le_ne_bot EReal.zero_ne_bot (maxLogGrowth_nonneg Q hS n)
  exact (ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top
    (measurable_seqNumeraire Q S n).aemeasurable h_bot (hE ▸ h)).mono fun _ h ↦ h.2

/-- **The numeraire property against the functions of the first observations**: a function `Y` of
the first `n` observations that is an e-variable for the i.i.d. laws of the members of `S` has
`E_Q[Y / E* n] ≤ 1`. -/
theorem IsEVar.lintegral_div_seqNumeraire_le_one [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {Y : (ℕ → 𝓧) → ℝ≥0∞} (hY : IsEVar Y (iidNull S))
    (hYn : Measurable[Filtration.piLT n] Y) :
    ∫⁻ ω, Y ω / seqNumeraire Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ 1 := by
  obtain ⟨G, hG, rfl⟩ := exists_isEVar_eq_comp_initSeg hS hYn hY
  exact ((measurePreserving_initSeg (fun _ ↦ Q) n).lintegral_comp
    (hG.measurable.div (measurable_numeraire _ _))).trans_le (lintegral_div_numeraire_le_one _
      (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hS P hP).measure_univ.le) n) hG)

/-! ### The loss of a process -/

variable {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞} {t T : ℕ}

/-- **The loss** `E_Q[log (E* t / M t)]` of a process `M` at the time `t`, with `E* t` the numeraire
of the first `t` observations, under the i.i.d. law of `Q`. -/
noncomputable def numeraireLoss (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (M : ℕ → (ℕ → 𝓧) → ℝ≥0∞)
    (t : ℕ) : EReal :=
  ∫ᵉ ω, ENNReal.log (seqNumeraire Q S t ω / M t ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q

lemma numeraireLoss_def (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (M : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (t : ℕ) :
    numeraireLoss Q S M t =
      ∫ᵉ ω, ENNReal.log (seqNumeraire Q S t ω / M t ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  (rfl)

/-- The loss can be computed with any version `E` of the numeraire. -/
lemma numeraireLoss_eq_eintegral_of_ae_eq {E : (ℕ → 𝓧) → ℝ≥0∞}
    (hE : E =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S t) :
    numeraireLoss Q S M t =
      ∫ᵉ ω, ENNReal.log (E ω / M t ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  eintegral_congr_ae (hE.mono fun ω hω ↦ by rw [hω])

/-- A process that is almost surely larger at the time `t` has a smaller loss at the time `t`. -/
lemma numeraireLoss_anti {N : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (h : M t ≤ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] N t) :
    numeraireLoss Q S N t ≤ numeraireLoss Q S M t :=
  eintegral_mono_ae (h.mono fun _ hω ↦ ENNReal.log_le_log (ENNReal.div_le_div_left hω _))

/-- Processes that are almost surely equal at the time `t` have the same loss at the time `t`. -/
lemma numeraireLoss_congr_ae {N : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (h : M t =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] N t) :
    numeraireLoss Q S M t = numeraireLoss Q S N t :=
  (numeraireLoss_anti h.symm.le).antisymm (numeraireLoss_anti h.le)

/-- A version of the numeraire of the first `t` observations has a nonpositive loss, also when its
expected logarithm is infinite. -/
lemma numeraireLoss_nonpos (hM : M t =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S t) :
    numeraireLoss Q S M t ≤ 0 := by
  rw [numeraireLoss_eq_eintegral_of_ae_eq hM]
  exact eintegral_nonpos fun ω ↦ ENNReal.log_le_zero_iff.2 ENNReal.div_self_le_one

/-- A version of the numeraire of the first `t` observations has loss `0`. -/
lemma numeraireLoss_eq_zero [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (h : maxLogGrowth Q S t ≠ ⊤)
    (hM : M t =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S t) :
    numeraireLoss Q S M t = 0 := by
  rw [numeraireLoss_def, ← eintegral_zero (Measure.infinitePi fun _ : ℕ ↦ Q)]
  refine eintegral_congr_ae ?_
  filter_upwards [hM, ae_seqNumeraire_ne_zero hS t, ae_seqNumeraire_ne_top hS h] with ω hω h0 ht
  rw [hω, ENNReal.div_self h0 ht, ENNReal.log_one]

/-- **The loss at a fixed time**: when `M t` is a function of the first `t` observations and an
e-variable for the i.i.d. laws of the members of `S`, the loss of `M` at the time `t` is
`a t - E_Q[log (M t)]`, with `a t = maxLogGrowth Q S t`, when `a t` is finite. -/
theorem IsEVar.numeraireLoss_eq [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsEVar (M t) (iidNull S)) (hMt : Measurable[Filtration.piLT t] (M t))
    (h : maxLogGrowth Q S t ≠ ⊤) :
    numeraireLoss Q S M t = maxLogGrowth Q S t -
      ∫ᵉ ω, ENNReal.log (M t ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hE := eintegral_log_seqNumeraire (Q := Q) hS1 t
  have h_bot : maxLogGrowth Q S t ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (maxLogGrowth_nonneg Q hS1 t)
  -- `log (M t / E* t)` has an expectation, since `M t / E* t` has mean at most `1`
  have hint : EIntegrable (fun ω ↦ ENNReal.log (M t ω / seqNumeraire Q S t ω))
      (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    eintegrable_log_of_lintegral_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hM.lintegral_div_seqNumeraire_le_one hS hMt))
  have h1 : numeraireLoss Q S M t = ∫ᵉ ω, -ENNReal.log (M t ω / seqNumeraire Q S t ω)
      ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
    refine eintegral_congr_ae ?_
    filter_upwards [ae_seqNumeraire_ne_zero hS1 t, ae_seqNumeraire_ne_top hS1 h] with ω h0 ht
    rw [← ENNReal.log_inv, ENNReal.inv_div (.inl ht) (.inl h0)]
  have h2 : ∫ᵉ ω, ENNReal.log (M t ω / seqNumeraire Q S t ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      ∫ᵉ ω, ENNReal.log (M t ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) - maxLogGrowth Q S t := by
    simp_rw [ENNReal.log_div]
    rw [eintegral_sub' hM.measurable.ennreal_log.aemeasurable
      (measurable_seqNumeraire Q S t).ennreal_log.aemeasurable (hE ▸ h) (hE ▸ h_bot), hE]
  rw [h1, eintegral_neg hint, h2, EReal.neg_sub (.inr h_bot) (.inr h), add_comm, ← sub_eq_add_neg]

/-- **The loss at a fixed time is nonnegative**, when `M t` is a function of the first `t`
observations and an e-variable for the i.i.d. laws of the members of `S`, and `maxLogGrowth Q S t`
is finite. -/
theorem IsEVar.numeraireLoss_nonneg [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsEVar (M t) (iidNull S)) (hMt : Measurable[Filtration.piLT t] (M t))
    (h : maxLogGrowth Q S t ≠ ⊤) : 0 ≤ numeraireLoss Q S M t := by
  rw [hM.numeraireLoss_eq hS hMt h, EReal.sub_nonneg (.inl h) (.inl (ne_bot_of_le_ne_bot
    EReal.zero_ne_bot (maxLogGrowth_nonneg Q (fun P hP ↦ (hS P hP).measure_univ.le) t)))]
  exact hM.eintegral_log_le_maxLogGrowth Q hS hMt

/-- **The loss of an e-process** at the time `t` is `a t - E_Q[log (M t)]`, with
`a t = maxLogGrowth Q S t`, when this is finite. -/
theorem IsEProcess.numeraireLoss_eq [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsEProcess M (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S))
    (h : maxLogGrowth Q S t ≠ ⊤) :
    numeraireLoss Q S M t = maxLogGrowth Q S t -
      ∫ᵉ ω, ENNReal.log (M t ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q :=
  (hM.isEVar t).numeraireLoss_eq hS (hM.adapted t) h

/-- **The loss of an e-process is nonnegative**, at the times `t` at which `maxLogGrowth Q S t` is
finite. -/
theorem IsEProcess.numeraireLoss_nonneg [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsEProcess M (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S))
    (h : maxLogGrowth Q S t ≠ ⊤) : 0 ≤ numeraireLoss Q S M t :=
  (hM.isEVar t).numeraireLoss_nonneg hS (hM.adapted t) h

/-! ### The price of the validity at every stopping time -/

/-- **The price of the validity at every stopping time**, at the horizon `T`: the infimum over the
e-processes, for the i.i.d. laws of the members of `S` and the filtration of the observations, of
their largest loss at the times `t ≤ T`. -/
noncomputable def anytimePrice (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (T : ℕ) : EReal :=
  ⨅ (M : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (_ : IsEProcess M Filtration.piLT (iidNull S)),
    ⨆ t ≤ T, numeraireLoss Q S M t

lemma anytimePrice_def (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (T : ℕ) :
    anytimePrice Q S T =
      ⨅ (M : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (_ : IsEProcess M Filtration.piLT (iidNull S)),
        ⨆ t ≤ T, numeraireLoss Q S M t :=
  (rfl)

/-- The price increases with the horizon. -/
lemma monotone_anytimePrice (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Monotone (anytimePrice Q S) :=
  fun _ _ h ↦ iInf₂_mono fun _ _ ↦ biSup_mono fun _ ht ↦ ht.trans h

/-- The losses of one e-process bound the price from above. -/
lemma IsEProcess.anytimePrice_le
    (hM : IsEProcess M (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S)) {c : EReal}
    (hc : ∀ t ≤ T, numeraireLoss Q S M t ≤ c) : anytimePrice Q S T ≤ c :=
  (iInf₂_le M hM).trans (iSup₂_le hc)

/-- If every e-process has a loss at least `c` at some time `t ≤ T`, the price at the horizon `T` is
at least `c`. -/
lemma le_anytimePrice {c : EReal} (hc : ∀ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
    IsEProcess M Filtration.piLT (iidNull S) → ∃ t ≤ T, c ≤ numeraireLoss Q S M t) :
    c ≤ anytimePrice Q S T :=
  le_iInf₂ fun M hM ↦
    let ⟨t, ht, hct⟩ := hc M hM
    hct.trans (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ numeraireLoss Q S M t) t ht)

/-- **The price is nonnegative** for a nonempty null. -/
theorem anytimePrice_nonneg [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hne : S.Nonempty) (T : ℕ) : 0 ≤ anytimePrice Q S T :=
  le_anytimePrice fun _ hM ↦
    ⟨0, T.zero_le, hM.numeraireLoss_nonneg hS (by simp [maxLogGrowth_zero Q hne])⟩

/-- **The price is `0` when versions of the numeraires form an e-process**, for a nonempty null. -/
theorem anytimePrice_eq_zero [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hne : S.Nonempty)
    (hM : IsEProcess M (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S))
    (hMn : ∀ t ≤ T, M t =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S t) :
    anytimePrice Q S T = 0 :=
  (hM.anytimePrice_le fun t ht ↦ numeraireLoss_nonpos (hMn t ht)).antisymm
    (anytimePrice_nonneg hS hne T)

/-! ### Finite nulls -/

/-- For a null of measures of mass at most one, the numeraire of `n` observations divided by their
generalized likelihood ratio has a mean at most the number of null laws, under the i.i.d. law of
`Q`. The statement is trivial for an infinite null. -/
theorem lintegral_seqNumeraire_div_glrProcess_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    ∫⁻ ω, seqNumeraire Q S n ω / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      S.encard := by
  obtain hfin | hinf := S.finite_or_infinite
  swap
  · simp [hinf.encard_eq]
  have hE := isEVar_numeraire_sampleNull Q hS n
  simpa [seqNumeraire_apply] using lintegral_comp_initSeg_div_glrProcess_le_encard_mul (c := 1)
    (Q := Q) hfin.countable (fun P hP ↦ ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩) hE.measurable
    (forall_mem_sampleNull.1 hE.lintegral_le_one)

/-- For a null of measures of mass at most one, if the generalized likelihood ratio of `n`
observations is almost everywhere measurable under the i.i.d. law of `Q`, it is almost surely equal
to an e-variable for the `n`-sample null. -/
lemma exists_isEVar_sampleNull_ae_glrProcess_eq [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hG : AEMeasurable (glrProcess Q S n) (Measure.infinitePi fun _ : ℕ ↦ Q)) :
    ∃ Y : (Fin n → 𝓧) → ℝ≥0∞, IsEVar Y (sampleNull S n) ∧
      ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Q, glrProcess Q S n ω = Y (initSeg n ω) := by
  -- the statistic as a function of `n` observations
  set F : (Fin n → 𝓧) → ℝ≥0∞ := fun x ↦ ⨅ P ∈ S, ∏ i, likelihoodRatio Q P (x i)
  have hGF (ω : ℕ → 𝓧) : glrProcess Q S n ω = F (initSeg n ω) :=
    glrProcess_eq_iInf_prod_initSeg Q S n ω
  simp_rw [funext hGF] at hG
  have hFm := (aemeasurable_comp_initSeg_infinitePi_iff fun _ ↦ Q).1 hG
  -- a measurable minorant of `F` that is almost everywhere equal to `F`: this is the lemma for
  -- majorants, in the order dual of `ℝ≥0∞`
  obtain ⟨Y, hYm, hYF, hFY⟩ : ∃ Y : (Fin n → 𝓧) → ℝ≥0∞, Measurable Y ∧ Y ≤ F ∧
      F =ᵐ[Measure.pi fun _ ↦ Q] Y :=
    hFm.exists_measurable_ge_ae_eq_of_ae_le (β := ℝ≥0∞ᵒᵈ) .rfl (measurable_const (a := ⊤))
      fun _ ↦ le_top
  refine ⟨Y, ⟨hYm, forall_mem_sampleNull.2 fun P hP ↦ ?_⟩, ?_⟩
  · have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
    have hE := (isEVar_likelihoodRatio (P := P) (Q := Q) prob_le_one).prod_sampleNull
      (by simpa using inferInstanceAs (SigmaFinite P)) n
    exact (lintegral_mono fun x ↦ (hYF x).trans (iInf₂_le P hP)).trans
      (hE.lintegral_le_one (by simp))
  · simp_rw [hGF]
    exact (measurePreserving_initSeg (fun _ ↦ Q) n).quasiMeasurePreserving.ae hFY

/-- For a null of measures of mass at most one, if the generalized likelihood ratio of `n`
observations is almost everywhere measurable under the i.i.d. law of `Q`, its quotient by the
numeraire of these observations has a mean at most one. -/
theorem lintegral_glrProcess_div_seqNumeraire_le_one [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1)
    (hG : AEMeasurable (glrProcess Q S n) (Measure.infinitePi fun _ : ℕ ↦ Q)) :
    ∫⁻ ω, glrProcess Q S n ω / seqNumeraire Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ 1 := by
  obtain ⟨Y, hY, hYG⟩ := exists_isEVar_sampleNull_ae_glrProcess_eq hS hG
  calc ∫⁻ ω, glrProcess Q S n ω / seqNumeraire Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ = ∫⁻ ω, Y (initSeg n ω) / seqNumeraire Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
    lintegral_congr_ae (hYG.mono fun ω hω ↦ by dsimp only; rw [hω])
  _ = ∫⁻ x, Y x / numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) x
      ∂Measure.pi fun _ : Fin n ↦ Q :=
    (measurePreserving_initSeg (fun _ ↦ Q) n).lintegral_comp
      (hY.measurable.div (measurable_numeraire _ _))
  _ ≤ 1 := lintegral_div_numeraire_le_one _ (measure_univ_le_one_of_mem_sampleNull hS n) hY

/-- **The numeraire and the generalized likelihood ratio of a finite null are close in every `ℒᵖ`**
[EVR26, Note 60]. For a finite null of `m` measures of mass at most one and `0 < p < ∞`, the
logarithms of the numeraire and of the generalized likelihood ratio of `n` observations differ by at
most `p (m + 1) ^ (1 / p)` in `ℒᵖ` under the i.i.d. law of `Q`. The bound does not depend on `n`. -/
theorem eLpNorm_toReal_log_seqNumeraire_sub_toReal_log_glrProcess_le [IsProbabilityMeasure Q]
    (hfin : S.Finite) (hS : ∀ P ∈ S, P univ ≤ 1) {p : ℝ≥0} (hp : p ≠ 0) (n : ℕ) :
    eLpNorm (fun ω ↦ (ENNReal.log (seqNumeraire Q S n ω)).toReal -
      (ENNReal.log (glrProcess Q S n ω)).toReal) p (Measure.infinitePi fun _ : ℕ ↦ Q) ≤
      p * (S.encard + 1) ^ (1 / (p : ℝ)) := by
  have hG := (measurable_glrProcess Q hfin.countable n).aemeasurable
    (μ := Measure.infinitePi fun _ : ℕ ↦ Q)
  refine (eLpNorm_toReal_log_sub_toReal_log_le (measurable_seqNumeraire Q S n).aemeasurable hG
    hp).trans ?_
  gcongr
  exacts [lintegral_seqNumeraire_div_glrProcess_le hS n,
    lintegral_glrProcess_div_seqNumeraire_le_one hS hG]

/-- **The loss of universal inference** [WRB20]: for a null of `k` measures of mass at most one, the
loss of the generalized likelihood ratio, the smallest likelihood ratio of the observations against
the null laws, is at most `log k` at every time. The statement is trivial for an infinite null. -/
theorem numeraireLoss_glrProcess_le [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    numeraireLoss Q S (glrProcess Q S) n ≤ ENNReal.log S.encard := by
  obtain hfin | hinf := S.finite_or_infinite
  swap
  · simp [hinf.encard_eq]
  -- by Jensen's inequality, it is enough to bound the mean of the ratio
  have hJ := InformationTheory.eintegral_log_le_log_lintegral_add_klDiv
    (μ := Measure.infinitePi fun _ : ℕ ↦ Q) (ν := Measure.infinitePi fun _ : ℕ ↦ Q) .rfl
    ((measurable_seqNumeraire Q S n).div (measurable_glrProcess Q hfin.countable n)).aemeasurable
  rw [InformationTheory.klDiv_self, EReal.coe_ennreal_zero, add_zero] at hJ
  exact hJ.trans (ENNReal.log_le_log (lintegral_seqNumeraire_div_glrProcess_le hS n))

/-- **The growth of the e-variables and the generalized likelihood ratio** [EVR26, Note 60]: for a
finite nonempty null of `k` measures of mass at most one, the largest expected logarithm of an
e-variable of `n` observations is at most the expected logarithm of the generalized likelihood ratio
plus `log k`. -/
theorem maxLogGrowth_le_eintegral_log_glrProcess_add [IsProbabilityMeasure Q] (hfin : S.Finite)
    (hne : S.Nonempty) (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    maxLogGrowth Q S n ≤ ∫ᵉ ω, ENNReal.log (glrProcess Q S n ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) + ENNReal.log S.encard := by
  rw [← eintegral_log_seqNumeraire hS n]
  exact eintegral_log_le_eintegral_log_add_log_of_lintegral_div_le
    (measurable_seqNumeraire Q S n).aemeasurable
    (measurable_glrProcess Q hfin.countable n).aemeasurable (by simpa using hne.ne_empty)
    (by simpa using hfin) (lintegral_seqNumeraire_div_glrProcess_le hS n)

/-- For every null of measures of mass at most one, the expected logarithm of the generalized
likelihood ratio of `n` observations is at most `maxLogGrowth Q S n`, if the generalized likelihood
ratio is almost everywhere measurable under the i.i.d. law of `Q`. It is so for a countable null
(`measurable_glrProcess`), and for every null if `𝓧` has measurable singletons and `Q` is carried by
a countable set (`aemeasurable_glrProcess_of_countable_of_ae_mem`). -/
theorem eintegral_log_glrProcess_le_maxLogGrowth [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hG : AEMeasurable (glrProcess Q S n) (Measure.infinitePi fun _ : ℕ ↦ Q)) :
    ∫ᵉ ω, ENNReal.log (glrProcess Q S n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      maxLogGrowth Q S n := by
  obtain ⟨Y, hY, hYG⟩ := exists_isEVar_sampleNull_ae_glrProcess_eq hS hG
  calc ∫ᵉ ω, ENNReal.log (glrProcess Q S n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ = ∫ᵉ ω, ENNReal.log (Y (initSeg n ω)) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
    eintegral_congr_ae (hYG.mono fun ω hω ↦ by rw [hω])
  _ = ∫ᵉ x, ENNReal.log (Y x) ∂Measure.pi fun _ : Fin n ↦ Q :=
    (measurePreserving_initSeg (fun _ ↦ Q) n).hasLaw.eintegral_comp
      (f := fun x ↦ ENNReal.log (Y x)) hY.measurable.ennreal_log.aemeasurable
  _ ≤ maxLogGrowth Q S n := (hY.eintegral_log_le_maxEPower _).trans_eq (maxLogGrowth_def ..).symm

/-- **The price for a finite null** of `k` measures of mass at most one is at most `log k`, at every
horizon. The statement is trivial for an infinite null. -/
theorem anytimePrice_le_log_encard [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) (T : ℕ) :
    anytimePrice Q S T ≤ ENNReal.log S.encard := by
  obtain hfin | hinf := S.finite_or_infinite
  · exact (isEProcess_glrProcess prob_le_one (adapted_glrProcess Q hfin.countable)).anytimePrice_le
      fun t _ ↦ numeraireLoss_glrProcess_le hS t
  · simp [hinf.encard_eq]

/-! ### Alternatives with finite support -/

/-- **The growth of the e-variables and the generalized likelihood ratio, for an alternative with
finite support** [EVR26, Note 60, proof of Theorem 8]. Let `𝓧` have measurable singletons, let the
probability measure `Q` be carried by a finite set `A` of `k` points, for instance the set of the
letters charged by `Q` in a finite alphabet, and let `S` be any null of measures of mass at most
one. The largest expected logarithm of an e-variable of `n` observations is at most the expected
logarithm of the generalized likelihood ratio plus `log ((k + n - 1).choose n)`, the logarithm of
the number of types of sequences of length `n` with letters in `A`. -/
theorem maxLogGrowth_le_eintegral_log_glrProcess_add_log_choose [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure Q] {A : Finset 𝓧} (hA : ∀ᵐ x ∂Q, x ∈ A) (hS : ∀ P ∈ S, P univ ≤ 1)
    (n : ℕ) :
    maxLogGrowth Q S n ≤ ∫ᵉ ω, ENNReal.log (glrProcess Q S n ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) + ENNReal.log ((#A + n - 1).choose n) := by
  rw [← eintegral_log_seqNumeraire hS n]
  refine eintegral_log_le_eintegral_log_add_log_of_lintegral_div_le
    (measurable_seqNumeraire Q S n).aemeasurable
    (aemeasurable_glrProcess_of_countable_of_ae_mem A.countable_toSet hA S n) ?_
    (ENNReal.natCast_ne_top _) ?_
  · have hA0 : 0 < #A := Finset.card_pos.2 hA.exists
    exact_mod_cast (Nat.choose_pos (by lia)).ne'
  · have h := lintegral_comp_initSeg_div_glrProcess_le hA
      (fun P hP ↦ have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
        inferInstance)
      (forall_mem_sampleNull.1 (isEVar_numeraire_sampleNull Q hS n).lintegral_le_one)
    simpa [seqNumeraire_apply] using h

/-- **The logarithmic bound for an alternative with finite support** [EVR26, Note 60, Theorem 8].
Let `𝓧` have measurable singletons, let the probability measure `Q` be carried by a finite set `A`
of `k` points, and let `S` be any null of measures of mass at most one. The largest expected
logarithm of an e-variable of `n` observations is at most the expected logarithm of the generalized
likelihood ratio plus `(k - 1) * log (n + 1)`. -/
theorem maxLogGrowth_le_eintegral_log_glrProcess_add_mul_log [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure Q] {A : Finset 𝓧} (hA : ∀ᵐ x ∂Q, x ∈ A) (hS : ∀ P ∈ S, P univ ≤ 1)
    (n : ℕ) :
    maxLogGrowth Q S n ≤ ∫ᵉ ω, ENNReal.log (glrProcess Q S n ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) + ((#A - 1 : ℕ) * Real.log (n + 1) : ℝ) := by
  refine (maxLogGrowth_le_eintegral_log_glrProcess_add_log_choose hA hS n).trans ?_
  gcongr
  calc ENNReal.log ((#A + n - 1).choose n)
  _ ≤ ENNReal.log (ENNReal.ofReal ((n + 1) ^ (#A - 1))) := by
    refine ENNReal.log_le_log ?_
    rw [← Nat.multichoose_eq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (mod_cast Nat.multichoose_le_add_one_pow _ _)
  _ = ((#A - 1 : ℕ) * Real.log (n + 1) : ℝ) := by
    rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_pow]

end ProbabilityTheory
