/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.Numeraire.Basic
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.ProductMeasure
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd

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
e-process `M` at the time `t` is `a t - E_Q[log (M t)]`, and it is nonnegative. So the price is
nonnegative, and it is `0` at every horizon when versions of the numeraires form an e-process. For a
finite null of `k` laws that dominate `Q`, the price is at most `log k` at every horizon: this
bounds the loss of universal inference, the smallest of the `k` likelihood ratios.

## Main definitions

* `ProbabilityTheory.seqNumeraire Q S n`: the numeraire `E* n` of the first `n` observations, as a
  function of the sequence of the observations.
* `ProbabilityTheory.numeraireLoss Q S M t`: the loss `E_Q[log (E* t / M t)]` of a process `M`.
* `ProbabilityTheory.anytimePrice Q S T`: the price of the validity at every stopping time.

## Main statements

* `ProbabilityTheory.eintegral_log_seqNumeraire`: the expected logarithm of `E* n` is
  `maxLogGrowth Q S n`.
* `ProbabilityTheory.IsEVar.lintegral_div_seqNumeraire_le_one`: the numeraire property of `E* n`
  against the functions of the first `n` observations.
* `ProbabilityTheory.IsEProcess.numeraireLoss_eq`,
  `ProbabilityTheory.IsEProcess.numeraireLoss_nonneg`: the loss of an e-process.
* `ProbabilityTheory.anytimePrice_nonneg`, `ProbabilityTheory.anytimePrice_eq_zero`: the price is
  nonnegative, and `0` when versions of the numeraires form an e-process.
* `ProbabilityTheory.isEProcess_biInf_prod_rnDeriv`,
  `ProbabilityTheory.numeraireLoss_biInf_prod_rnDeriv_le`,
  `ProbabilityTheory.anytimePrice_le_log_encard`: universal inference for a countable null, its loss
  and the bound `log k` on the price for `k` null laws.

## Implementation notes

The numeraire is unique up to a null set of `Q ^ n`, and Statlib's `numeraire` is one version of it.
The loss and the price do not depend on the version.

The statements and proofs are adapted from `EValuesResearch/Results/Atlas/Basic.lean`, `Loss.lean`
and `FiniteNull.lean` in the paper project `RemyDegenne/evalues_research`, with the hypothesis
`klInf Q S ≠ ⊤` replaced by the weaker `maxLogGrowth Q S t ≠ ⊤` at the time `t`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Set
open scoped ENNReal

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
  fun _ ↦ (measurable_numeraire _ _).comp (Filtration.measurable_piLT_initSeg le_rfl)

@[fun_prop]
lemma measurable_seqNumeraire (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) :
    Measurable (seqNumeraire Q S n) :=
  (measurable_numeraire _ _).comp (measurable_initSeg n)

/-- The numeraire of the first `n` observations is an e-variable for the i.i.d. laws of the members
of `S`. -/
lemma isEVar_seqNumeraire (Q : Measure 𝓧) (hS : ∀ P ∈ S, IsProbabilityMeasure P) (n : ℕ) :
    IsEVar (seqNumeraire Q S n) (iidNull S) := by
  refine (isEVar_mapNull_iff (measurable_initSeg n) (measurable_numeraire _ _)).1 ?_
  rw [mapNull_initSeg_iidNull hS n]
  exact isEVar_numeraire_sampleNull Q (fun P hP ↦ (hS P hP).measure_univ.le) n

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

/-- The maximal expected logarithm of `n`-sample e-variables is finite when the bipolar rate is. -/
lemma maxLogGrowth_ne_top_of_bipolarRate_ne_top [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (h : bipolarRate Q S ≠ ⊤) (n : ℕ) : maxLogGrowth Q S n ≠ ⊤ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [maxLogGrowth_zero Q (nonempty_of_bipolarRate_ne_top h)]
  refine ne_top_of_le_ne_top ?_ (maxLogGrowth_le_mul_bipolarRate Q S hn)
  rw [← coe_toReal_bipolarRate hS h]
  exact_mod_cast EReal.coe_ne_top (n * (bipolarRate Q S).toReal)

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

/-- A larger process has a smaller loss. -/
lemma numeraireLoss_anti {N : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (h : ∀ ω, M t ω ≤ N t ω) :
    numeraireLoss Q S N t ≤ numeraireLoss Q S M t :=
  eintegral_mono fun ω ↦ ENNReal.log_le_log (ENNReal.div_le_div_left (h ω) _)

/-- A version of the numeraire of the first `t` observations has loss `0`. -/
lemma numeraireLoss_eq_zero [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (h : maxLogGrowth Q S t ≠ ⊤)
    (hM : M t =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S t) :
    numeraireLoss Q S M t = 0 := by
  rw [numeraireLoss_def, ← eintegral_zero (Measure.infinitePi fun _ : ℕ ↦ Q)]
  refine eintegral_congr_ae ?_
  filter_upwards [hM, ae_seqNumeraire_ne_zero hS t, ae_seqNumeraire_ne_top hS h] with ω hω h0 ht
  rw [hω, ENNReal.div_self h0 ht, ENNReal.log_one]

/-- **The loss of an e-process** at the time `t` is `a t - E_Q[log (M t)]`, with
`a t = maxLogGrowth Q S t`, when this is finite. -/
theorem IsEProcess.numeraireLoss_eq [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsEProcess M (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S))
    (h : maxLogGrowth Q S t ≠ ⊤) :
    numeraireLoss Q S M t = maxLogGrowth Q S t -
      ∫ᵉ ω, ENNReal.log (M t ω) ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hE := eintegral_log_seqNumeraire (Q := Q) hS1 t
  have h_bot : maxLogGrowth Q S t ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (maxLogGrowth_nonneg Q hS1 t)
  -- `log (M t / E* t)` has an expectation, since `M t / E* t` has mean at most `1`
  have hint : EIntegrable (fun ω ↦ ENNReal.log (M t ω / seqNumeraire Q S t ω))
      (Measure.infinitePi fun _ : ℕ ↦ Q) := by
    refine .inl (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω ↦ ?_).trans
      ((hM.isEVar t).lintegral_div_seqNumeraire_le_one hS (hM.adapted t))))
    refine (EReal.toENNReal_le_toENNReal ?_).trans_eq
      (EReal.toENNReal_coe (x := M t ω / seqNumeraire Q S t ω))
    refine (ENNReal.log_le_sub_one _).trans ?_
    simpa using EReal.sub_le_sub (le_refl _) (zero_le_one' EReal)
  have h1 : numeraireLoss Q S M t = ∫ᵉ ω, -ENNReal.log (M t ω / seqNumeraire Q S t ω)
      ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
    refine eintegral_congr_ae ?_
    filter_upwards [ae_seqNumeraire_ne_zero hS1 t, ae_seqNumeraire_ne_top hS1 h] with ω h0 ht
    rw [← ENNReal.log_inv, ENNReal.inv_div (.inl ht) (.inl h0)]
  have h2 : ∫ᵉ ω, ENNReal.log (M t ω / seqNumeraire Q S t ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      ∫ᵉ ω, ENNReal.log (M t ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) - maxLogGrowth Q S t := by
    rw [← hE, ← eintegral_sub' (hM.measurable t).ennreal_log.aemeasurable
      (measurable_seqNumeraire Q S t).ennreal_log.aemeasurable (hE ▸ h) (hE ▸ h_bot)]
    refine eintegral_congr_ae ?_
    filter_upwards [ae_seqNumeraire_ne_zero hS1 t, ae_seqNumeraire_ne_top hS1 h] with ω h0 ht
    rw [div_eq_mul_inv, ENNReal.log_mul_add, ENNReal.log_inv, sub_eq_add_neg]
  rw [h1, eintegral_neg hint, h2, EReal.neg_sub (.inr h_bot) (.inr h), add_comm, ← sub_eq_add_neg]

/-- **The loss of an e-process is nonnegative**, at the times `t` at which `maxLogGrowth Q S t` is
finite. -/
theorem IsEProcess.numeraireLoss_nonneg [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsEProcess M (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S))
    (h : maxLogGrowth Q S t ≠ ⊤) : 0 ≤ numeraireLoss Q S M t := by
  rw [hM.numeraireLoss_eq hS h, EReal.sub_nonneg (.inl h) (.inl (ne_bot_of_le_ne_bot
    EReal.zero_ne_bot (maxLogGrowth_nonneg Q (fun P hP ↦ (hS P hP).measure_univ.le) t)))]
  exact hM.eintegral_log_le_maxLogGrowth Q hS t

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

/-- **The price is `0` when versions of the numeraires form an e-process**, at the horizons before
which the numeraires have a finite expected logarithm. -/
theorem anytimePrice_eq_zero [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (h : ∀ t ≤ T, maxLogGrowth Q S t ≠ ⊤)
    (hM : IsEProcess M (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S))
    (hMn : ∀ t ≤ T, M t =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S t) :
    anytimePrice Q S T = 0 := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  refine le_antisymm (hM.anytimePrice_le fun t ht ↦
    (numeraireLoss_eq_zero hS1 (h t ht) (hMn t ht)).le) (le_anytimePrice fun N hN ↦ ?_)
  exact ⟨T, le_rfl, hN.numeraireLoss_nonneg hS (h T le_rfl)⟩

/-! ### Finite nulls -/

/-- **Universal inference for a countable null** with a simple alternative: the smallest likelihood
ratio against the null laws is an e-process for their i.i.d. laws. -/
theorem isEProcess_biInf_prod_rnDeriv (hQ : Q univ ≤ 1) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hS_count : S.Countable) :
    IsEProcess (fun n ω ↦ ⨅ P ∈ S, ∏ i : Fin n, Q.rnDeriv P (ω i))
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S) := by
  have hE : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      fun n ω ↦ ⨅ P ∈ S, ∏ i : Fin n, Q.rnDeriv P (ω i) := fun n ↦
    .biInf S hS_count fun P _ ↦ Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv Q P).comp (Filtration.measurable_piLT_apply i.isLt)
  refine isEProcess_iff_forall_singleton.2 ⟨hE, forall_mem_iidNull.2 fun P hP ↦ ?_⟩
  have h := (isEVar_rnDeriv (P := P) hQ).isEProcess_prod_piLT (by simpa using hS P hP)
  rw [iidNull_singleton] at h
  exact h.mono hE fun n ω ↦ iInf₂_le P hP

/-- The change of measure for `n` observations: for `Q ≪ P`, the mean under `Q ^ n` of a function
divided by the likelihood ratio is at most its mean under `P ^ n`. -/
private lemma lintegral_mul_inv_prod_rnDeriv_le [SigmaFinite Q] {P : Measure 𝓧} [SigmaFinite P]
    (hQP : Q ≪ P) {f : (Fin n → 𝓧) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x * (∏ i, Q.rnDeriv P (x i))⁻¹ ∂Measure.pi (fun _ : Fin n ↦ Q) ≤
      ∫⁻ x, f x ∂Measure.pi fun _ : Fin n ↦ P := by
  have hL : Measurable fun x : Fin n → 𝓧 ↦ ∏ i, Q.rnDeriv P (x i) :=
    Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv Q P).comp (measurable_pi_apply i)
  have hg : Measurable fun x ↦ f x * (∏ i, Q.rnDeriv P (x i))⁻¹ := hf.mul hL.inv
  rw [Measure.pi_eq_withDensity_prod_rnDeriv fun _ ↦ hQP,
    lintegral_withDensity_eq_lintegral_mul _ hL hg]
  refine lintegral_mono fun x ↦ ?_
  rw [Pi.mul_apply, mul_left_comm]
  exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)

/-- **The loss of universal inference** for a null of `k` laws that dominate `Q` is at most `log k`
at every time. The statement is trivial for an infinite null. -/
theorem numeraireLoss_biInf_prod_rnDeriv_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : ∀ P ∈ S, Q ≪ P) (n : ℕ) :
    numeraireLoss Q S (fun n ω ↦ ⨅ P ∈ S, ∏ i : Fin n, Q.rnDeriv P (ω i)) n ≤
      ENNReal.log S.encard := by
  obtain hfin | hinf := S.finite_or_infinite
  swap
  · simp [hinf.encard_eq]
  have hU : IsEProcess _ _ _ :=
    isEProcess_biInf_prod_rnDeriv (Q := Q) prob_le_one hS hfin.countable
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hN := isEVar_numeraire_sampleNull Q hS1 n
  have hL (P : Measure 𝓧) : Measurable fun x : Fin n → 𝓧 ↦ ∏ i, Q.rnDeriv P (x i) :=
    Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv Q P).comp (measurable_pi_apply i)
  have hNL (P : Measure 𝓧) : Measurable fun x ↦
      numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) x * (∏ i, Q.rnDeriv P (x i))⁻¹ :=
    hN.measurable.mul (hL P).inv
  -- by Jensen's inequality, it is enough to bound the mean of `E* n / ⨅ P, dQ ^ n / dP ^ n`
  have key : ∫⁻ ω, seqNumeraire Q S n ω / ⨅ P ∈ S, ∏ i : Fin n, Q.rnDeriv P (ω i)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ S.encard := by
    calc ∫⁻ ω, seqNumeraire Q S n ω / ⨅ P ∈ S, ∏ i : Fin n, Q.rnDeriv P (ω i)
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
    _ ≤ ∫⁻ ω, ∑ P ∈ hfin.toFinset, seqNumeraire Q S n ω * (∏ i : Fin n, Q.rnDeriv P (ω i))⁻¹
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
      refine lintegral_mono fun ω ↦ ?_
      rw [div_eq_mul_inv, ← Finset.mul_sum]
      gcongr
      simp only [ENNReal.inv_iInf]
      exact iSup₂_le fun P hP ↦ Finset.single_le_sum
        (f := fun P ↦ (∏ i : Fin n, Q.rnDeriv P (ω i))⁻¹) (fun _ _ ↦ zero_le)
        (hfin.mem_toFinset.2 hP)
    _ = ∑ P ∈ hfin.toFinset, ∫⁻ x, numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) x *
          (∏ i, Q.rnDeriv P (x i))⁻¹ ∂Measure.pi (fun _ : Fin n ↦ Q) := by
      rw [← lintegral_finsetSum _ fun P _ ↦ hNL P]
      simpa only [seqNumeraire_apply, initSeg_apply] using
        (measurePreserving_initSeg (fun _ ↦ Q) n).lintegral_comp
          (Finset.measurable_sum hfin.toFinset fun P _ ↦ hNL P)
    _ ≤ ∑ P ∈ hfin.toFinset, 1 := Finset.sum_le_sum fun P hP ↦ by
      rw [Finite.mem_toFinset] at hP
      have := hS P hP
      exact (lintegral_mul_inv_prod_rnDeriv_le (hQS P hP) hN.measurable).trans
        (hN.lintegral_le_one (pi_mem_sampleNull hP))
    _ = S.encard := by simp [hfin.encard_eq_coe_toFinset_card]
  have hJ := InformationTheory.eintegral_log_le_log_lintegral_add_klDiv
    (μ := Measure.infinitePi fun _ : ℕ ↦ Q) (ν := Measure.infinitePi fun _ : ℕ ↦ Q) .rfl
    ((measurable_seqNumeraire Q S n).div (hU.measurable n)).aemeasurable
  rw [InformationTheory.klDiv_self, EReal.coe_ennreal_zero, add_zero] at hJ
  exact hJ.trans (ENNReal.log_le_log key)

/-- **The price for a finite null** of `k` laws that dominate `Q` is at most `log k`, at every
horizon. The statement is trivial for an infinite null. -/
theorem anytimePrice_le_log_encard [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hQS : ∀ P ∈ S, Q ≪ P) (T : ℕ) : anytimePrice Q S T ≤ ENNReal.log S.encard := by
  obtain hfin | hinf := S.finite_or_infinite
  · exact (isEProcess_biInf_prod_rnDeriv prob_le_one hS hfin.countable).anytimePrice_le
      fun t _ ↦ numeraireLoss_biInf_prod_rnDeriv_le hS hQS t
  · simp [hinf.encard_eq]

end ProbabilityTheory
