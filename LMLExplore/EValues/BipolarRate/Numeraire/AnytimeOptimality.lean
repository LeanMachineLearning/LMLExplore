/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.BipolarRate.LowerRate
public import LMLExplore.EValues.BipolarRate.Numeraire.Price
public import LMLExplore.EValues.EProcess.NumeraireAt
public import LMLExplore.EValues.Null.PointwiseClosure
import LMLExplore.EValues.BipolarRate.Countable
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.Numeraire.Product
import LMLExplore.EValues.BipolarRate.SingleLetter
import LMLExplore.EValues.Numeraire
import LMLExplore.EValues.Numeraire.LogOptimal
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Pi.Basic
import LMLExplore.Probability.ProductMeasure.Restart

/-!
# Numeraires that are products, and e-processes that are optimal at every stopping time

Let `S` be a set of probability measures on `𝓧` (the null) and `Q` a probability measure (the
alternative). The observations are i.i.d. For `n` observations, let `E* n` be the numeraire of the
`n`-sample null against `Q ^ n`, `a n = maxLogGrowth Q S n` its expected logarithm, and
`d = bipolarRate Q S` the limit of `a n / n`. This file compares properties of the pair of `Q` and
`S`, which say in different senses that one observation decides, or that one process is optimal at
all times [EVR26, e-values atlas]:

* `ProbabilityTheory.NumeraireEqRnDeriv Q S`: the numeraire of one observation is the likelihood
  ratio of `Q` to a null law that dominates it;
* `maxLogGrowth Q S 1 = klInf Q S`: one observation attains the smallest relative entropy to the
  null;
* `ProbabilityTheory.NumeraireEqProd Q S`: the numeraires `E* n` are the products of those of one
  observation;
* `ProbabilityTheory.HasAnytimeNumeraire Q S`: one e-process is a numeraire at every bounded
  stopping time;
* `ProbabilityTheory.HasNumeraireEProcess Q S`: versions of the numeraires form an e-process;
* `ProbabilityTheory.HasTestSupermartingaleAtRate Q S`,
  `ProbabilityTheory.HasTestMartingaleAtRate Q S`: a test supermartingale, or a test martingale,
  attains the bipolar rate, along the lower limit of its expected logarithms;
* `bipolarRate Q S = klInf Q S`: the bipolar rate is the smallest relative entropy to the null.

On every measurable space and for a finite bipolar rate, each of the first four properties implies
the next one, the second one implies the last one, and the third one holds exactly when `a 1 = d`
and implies that a test supermartingale attains the rate. Some of these implications need less, and
the statements have the hypotheses that they need.

On a countable alphabet, the first two properties are equivalent when `klInf Q S` is finite and the
null contains all the pointwise limits of its members, those of mass less than one included. As the
null consists of probability measures, this says that it is closed and that no mass escapes along
its sequences. On a finite alphabet this is closedness; on an infinite one, closedness among the
probability measures is not enough.

## Main statements

* `ProbabilityTheory.numeraireEqRnDeriv_iff_exists_klIntegral_le`,
  `ProbabilityTheory.NumeraireEqRnDeriv.maxLogGrowth_one_eq_klInf`: when the numeraire of one
  observation is the likelihood ratio of `Q` to a null law that dominates it.
* `ProbabilityTheory.numeraireEqRnDeriv_iff_maxLogGrowth_one_eq_klInf`: on a countable alphabet, for
  a null that contains all the pointwise limits of its members, those of mass less than one
  included, the first two properties are equivalent when `klInf Q S` is finite.
* `ProbabilityTheory.NumeraireEqProd.maxLogGrowth_eq_mul`: if the numeraires are products, then
  `maxLogGrowth Q S n = n * maxLogGrowth Q S 1`.
* `ProbabilityTheory.numeraireEqProd_iff_maxLogGrowth_one_eq_bipolarRate`,
  `ProbabilityTheory.numeraireEqProd_of_maxLogGrowth_one_eq_klInf`.
* `ProbabilityTheory.NumeraireEqProd.hasAnytimeNumeraire`: the products of the numeraires of one
  observation are optimal at every bounded stopping time.
* `ProbabilityTheory.HasAnytimeNumeraire.hasNumeraireEProcess`.
* `ProbabilityTheory.NumeraireEqProd.hasTestSupermartingaleAtRate`,
  `ProbabilityTheory.HasTestMartingaleAtRate.hasTestSupermartingaleAtRate`.

The implication from `maxLogGrowth Q S 1 = klInf Q S` to `bipolarRate Q S = klInf Q S` is
`ProbabilityTheory.bipolarRate_eq_klInf_of_klInf_le_maxLogGrowth_one`.

## Implementation notes

The numeraire is unique up to a null set of the alternative, and Statlib's `numeraire` is one
version. The properties are equalities almost everywhere or ask for some version, so that they do
not depend on it.

The statements and proofs are adapted from `EValuesResearch/Results/Atlas/Basic.lean` and
`Implications.lean` in the paper project `RemyDegenne/evalues_research`, with the hypothesis
`klInf Q S ≠ ⊤` weakened to `bipolarRate Q S ≠ ⊤` or to `maxLogGrowth Q S 1 ≠ ⊤`, or removed, except
in `numeraireEqRnDeriv_iff_maxLogGrowth_one_eq_klInf`, which keeps it.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {S : Set (Measure 𝓧)}

/-! ### The properties -/

/-- **The numeraire of one observation is a likelihood ratio** of `Q` to a null law: some `P ∈ S`
dominates `Q`, and the numeraire is `Q`-almost surely `dQ / dP`. -/
def NumeraireEqRnDeriv (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∃ P ∈ S, Q ≪ P ∧ numeraire Q S =ᵐ[Q] Q.rnDeriv P

lemma numeraireEqRnDeriv_iff : NumeraireEqRnDeriv Q S ↔
    ∃ P ∈ S, Q ≪ P ∧ numeraire Q S =ᵐ[Q] Q.rnDeriv P :=
  Iff.rfl

/-- **The numeraires are products**: for every `n`, the numeraire of `n` observations is almost
surely the product of the values of the numeraire of one observation. -/
def NumeraireEqProd (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∀ n, numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n)
    =ᵐ[Measure.pi fun _ : Fin n ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k)

lemma numeraireEqProd_iff : NumeraireEqProd Q S ↔
    ∀ n, numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n)
      =ᵐ[Measure.pi fun _ : Fin n ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k) :=
  Iff.rfl

/-- **Some e-process is optimal at every bounded stopping time** of the filtration of the
observations, against the i.i.d. law of `Q`, for the i.i.d. laws of the members of `S`. By
`ProbabilityTheory.isNumeraireAt_iff`, optimality of `E` at the time `τ` says that `E` is an
e-process and that `∫⁻ F_τ / E_τ ∂ℚ ≤ ℚ {0 < E_τ < ∞}` for every e-process `F`, where
`ℚ = Measure.infinitePi fun _ ↦ Q` is the i.i.d. law of the sequence of the observations. -/
def HasAnytimeNumeraire (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
    IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ → (∃ N : ℕ, ∀ ω, τ ω ≤ N) →
      IsNumeraireAt E Filtration.piLT (iidNull S) (Measure.infinitePi fun _ : ℕ ↦ Q) τ

lemma hasAnytimeNumeraire_iff : HasAnytimeNumeraire Q S ↔
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ → (∃ N : ℕ, ∀ ω, τ ω ≤ N) →
        IsNumeraireAt E Filtration.piLT (iidNull S) (Measure.infinitePi fun _ : ℕ ↦ Q) τ :=
  Iff.rfl

/-- **The numeraires have versions that form an e-process**: some e-process, for the i.i.d. laws of
the members of `S`, is at every time `n` almost surely the numeraire of the first `n`
observations. -/
def HasNumeraireEProcess (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E Filtration.piLT (iidNull S) ∧
    ∀ n, E n =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S n

lemma hasNumeraireEProcess_iff : HasNumeraireEProcess Q S ↔
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E Filtration.piLT (iidNull S) ∧
      ∀ n, E n =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S n :=
  Iff.rfl

/-- **Some test supermartingale attains the bipolar rate**, for the filtration of the observations,
along the lower limit of its expected logarithms. -/
def HasTestSupermartingaleAtRate (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestSupermartingale M Filtration.piLT (iidNull S) ∧
    lowerRate M Q = bipolarRate Q S

lemma hasTestSupermartingaleAtRate_iff : HasTestSupermartingaleAtRate Q S ↔
    ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestSupermartingale M Filtration.piLT (iidNull S) ∧
      lowerRate M Q = bipolarRate Q S :=
  Iff.rfl

/-- **Some test martingale attains the bipolar rate**, for the filtration of the observations, along
the lower limit of its expected logarithms. -/
def HasTestMartingaleAtRate (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestMartingale M Filtration.piLT (iidNull S) ∧
    lowerRate M Q = bipolarRate Q S

lemma hasTestMartingaleAtRate_iff : HasTestMartingaleAtRate Q S ↔
    ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestMartingale M Filtration.piLT (iidNull S) ∧
      lowerRate M Q = bipolarRate Q S :=
  Iff.rfl

/-! ### One observation -/

/-- **The numeraire of one observation is a likelihood ratio to a null law exactly when some null
law is at relative entropy at most `maxLogGrowth Q S 1`** from `Q`, when this is finite, for a null
of measures of mass at most one. -/
theorem numeraireEqRnDeriv_iff_exists_klIntegral_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (h : maxLogGrowth Q S 1 ≠ ⊤) :
    NumeraireEqRnDeriv Q S ↔ ∃ P ∈ S, klIntegral Q P ≤ maxLogGrowth Q S 1 := by
  have hSf : ∀ P ∈ S, IsFiniteMeasure P := fun P hP ↦ ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
  rw [maxLogGrowth_one] at h ⊢
  constructor
  · rintro ⟨P, hP, hQP, hN⟩
    have := hSf P hP
    refine ⟨P, hP, le_of_eq ?_⟩
    rw [klIntegral_eq_eintegral_log_rnDeriv hQP, maxEPower_eq_eintegral_numeraire hS]
    exact eintegral_congr_ae (hN.mono fun x hx ↦ by rw [hx])
  · rintro ⟨P, hP, hle⟩
    have := hSf P hP
    have hQP : Q ≪ P := absolutelyContinuous_of_klIntegral_ne_top (ne_top_of_le_ne_top h hle)
    have hP1 : ∀ R ∈ ({P} : Set (Measure 𝓧)), R univ ≤ 1 := by simpa using hS P hP
    have hKL : maxEPower Q {P} = klIntegral Q P := maxEPower_singleton (hS P hP)
    have h_top : maxEPower Q {P} ≠ ⊤ := hKL.trans_ne (ne_top_of_le_ne_top h hle)
    -- the numeraire of `S` and the likelihood ratio are log-optimal e-variables for `{P}`
    have hX : IsEVar (numeraire Q S) {P} :=
      (isEVar_numeraire Q hS).anti_set (singleton_subset_iff.2 hP)
    refine ⟨P, hP, hQP, (hX.ae_eq_numeraire_of_maxEPower_le hP1 ?_ h_top).trans
      ((isEVar_rnDeriv prob_le_one).ae_eq_numeraire_of_maxEPower_le hP1 ?_ h_top).symm⟩
    · rwa [hKL, ← maxEPower_eq_eintegral_numeraire hS]
    · rw [hKL, klIntegral_eq_eintegral_log_rnDeriv hQP]

/-- **If the numeraire of one observation is a likelihood ratio to a null law, one observation
attains the smallest relative entropy**: if the numeraire is `dQ / dP` for a `P ∈ S` that dominates
`Q`, then `maxLogGrowth Q S 1 = klIntegral Q P = klInf Q S`, for a null of measures of mass at most
one. -/
theorem NumeraireEqRnDeriv.maxLogGrowth_one_eq_klInf [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (h : NumeraireEqRnDeriv Q S) :
    maxLogGrowth Q S 1 = klInf Q S := by
  refine le_antisymm ((maxLogGrowth_one Q S).trans_le (maxEPower_le_klInf fun P hP ↦
    ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩)) ?_
  obtain h_top | h_top := eq_or_ne (maxLogGrowth Q S 1) ⊤
  · exact h_top ▸ le_top
  obtain ⟨P, hP, hle⟩ := (numeraireEqRnDeriv_iff_exists_klIntegral_le hS h_top).1 h
  exact (klInf_le_klIntegral hP).trans hle

/-- **On a countable alphabet, the numeraire of one observation is a likelihood ratio to a null law
exactly when one observation attains the smallest relative entropy to the null**, when this one is
finite, for a null of probability measures that contains all the pointwise limits of its members,
for the masses of the letters. The limits of mass less than one are included, so the condition says
that the null is closed and that no mass escapes along its sequences: on a finite alphabet it is
closedness, and on an infinite one closedness among the probability measures is not enough. -/
theorem numeraireEqRnDeriv_iff_maxLogGrowth_one_eq_klInf [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hcl : pointwiseClosure S ⊆ S)
    (hd : klInf Q S ≠ ⊤) : NumeraireEqRnDeriv Q S ↔ maxLogGrowth Q S 1 = klInf Q S := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  refine ⟨fun h ↦ h.maxLogGrowth_one_eq_klInf hS1, fun h ↦ ?_⟩
  have hne : S.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hd (by rw [h, klInf_empty])
  obtain ⟨P, hP, hPd⟩ := exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral Q hS hne
  refine (numeraireEqRnDeriv_iff_exists_klIntegral_le hS1 (h ▸ hd)).2 ⟨P, hcl hP, ?_⟩
  rw [← hPd, h]
  exact bipolarRate_le_klInf Q hS

/-- If the numeraires are products, the numeraire of the first `n` observations of a sequence is
almost surely the product of the values of the numeraire of one observation. -/
lemma NumeraireEqProd.seqNumeraire_ae_eq [IsProbabilityMeasure Q] (h : NumeraireEqProd Q S)
    (n : ℕ) :
    seqNumeraire Q S n =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q]
      fun ω ↦ ∏ i : Fin n, numeraire Q S (ω i) :=
  ((measurePreserving_initSeg (fun _ ↦ Q) n).quasiMeasurePreserving.ae (h n)).mono fun ω hω ↦ by
    simpa only [seqNumeraire_apply, initSeg_apply] using hω

/-- **If the numeraires are products, the largest expected logarithm is additive**: for `n`
observations it is `n` times that of one observation, finite or not. -/
theorem NumeraireEqProd.maxLogGrowth_eq_mul [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (h : NumeraireEqProd Q S) (n : ℕ) : maxLogGrowth Q S n = n * maxLogGrowth Q S 1 := by
  have h1 : ∫ᵉ x, ENNReal.log (numeraire Q S x) ∂Q = maxLogGrowth Q S 1 := by
    rw [maxLogGrowth_one, maxEPower_eq_eintegral_numeraire hS]
  rw [maxLogGrowth_def,
    maxEPower_eq_eintegral_numeraire (measure_univ_le_one_of_mem_sampleNull hS n),
    eintegral_congr_ae ((h n).mono fun x hx ↦ by rw [hx]),
    eintegral_pi_log_prod _ (fun _ ↦ (measurable_numeraire Q S).aemeasurable)
      fun _ ↦ h1.trans_ne (ne_bot_of_le_ne_bot EReal.zero_ne_bot (maxLogGrowth_nonneg Q hS 1))]
  simp [h1, EReal.nsmul_eq_mul]

/-- If the numeraires are products, one observation attains the bipolar rate, finite or not. -/
theorem NumeraireEqProd.maxLogGrowth_one_eq_bipolarRate [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (h : NumeraireEqProd Q S) :
    maxLogGrowth Q S 1 = bipolarRate Q S :=
  (maxLogGrowth_one_le_bipolarRate Q S).antisymm
    (bipolarRate_le_iff.2 fun n _ ↦ (h.maxLogGrowth_eq_mul hS n).le)

/-- **The numeraires are products if and only if one observation attains the bipolar rate**, when
this rate is finite. -/
theorem numeraireEqProd_iff_maxLogGrowth_one_eq_bipolarRate [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hd : bipolarRate Q S ≠ ⊤) :
    NumeraireEqProd Q S ↔ maxLogGrowth Q S 1 = bipolarRate Q S := by
  refine ⟨fun h ↦ h.maxLogGrowth_one_eq_bipolarRate hS, fun h n ↦ ?_⟩
  refine numeraire_sampleNull_ae_eq_prod_of_bipolarRate_le Q hS (isEVar_numeraire Q hS) ?_ hd n
  rw [← h, maxLogGrowth_one, maxEPower_eq_eintegral_numeraire hS]

/-- **If one observation attains the smallest relative entropy to the null, the numeraires are
products**, when the bipolar rate is finite. -/
theorem numeraireEqProd_of_maxLogGrowth_one_eq_klInf [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hd : bipolarRate Q S ≠ ⊤)
    (h : maxLogGrowth Q S 1 = klInf Q S) : NumeraireEqProd Q S :=
  (numeraireEqProd_iff_maxLogGrowth_one_eq_bipolarRate
    (fun P hP ↦ (hS P hP).measure_univ.le) hd).2
      (bipolarRate_eq_maxLogGrowth_one_of_klInf_le Q hS h.ge).symm

/-! ### Products of numeraires at stopping times -/

/-- An e-process `F` stopped at `σ ≤ N`, then multiplied by the values, at the observations `σ` to
`N - 1`, of an e-variable `e` of one observation, has expectation at most `1` under the i.i.d. laws
of the members of the null. -/
private lemma lintegral_apply_mul_prod_Ico_le_one (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {e : 𝓧 → ℝ≥0∞} (he : IsEVar e S) {F : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hF : IsEProcess F Filtration.piLT (iidNull S)) {σ : (ℕ → 𝓧) → ℕ}
    (hσ : IsStoppingTime Filtration.piLT fun ω ↦ (σ ω : WithTop ℕ)) {N : ℕ} (hσN : ∀ ω, σ ω ≤ N)
    {P : Measure 𝓧} (hP : P ∈ S) :
    ∫⁻ ω, F (σ ω) ω * ∏ i ∈ Finset.Ico (σ ω) N, e (ω i) ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      1 := by
  have := hS P hP
  set μ := Measure.infinitePi fun _ : ℕ ↦ P
  obtain ⟨hσm, hσd⟩ := isStoppingTime_piLT_iff_dependsOnBefore.1 hσ
  have hFe : IsEVar (fun ω ↦ F (σ ω) ω) (iidNull S) := by
    simpa only [stoppedValue_natCast] using
      hF.isEVar_stoppedValue_of_le hσ fun ω ↦ Nat.cast_le.2 (hσN ω)
  have hFd : DependsOnBefore σ fun ω ↦ F (σ ω) ω := dependsOnBefore_iff.2 fun u ω ω' h hu ↦ by
    simpa only [stoppedValue_natCast] using (hF.adapted.measurable_stoppedValue hσ)
      |>.eq_of_forall_lt_of_isStoppingTime hσ rfl fun i hi ↦ h i (hi.trans_le hu)
  have hg (t : ℕ) : Measurable fun ω : ℕ → 𝓧 ↦ ∏ i ∈ Finset.range (N - t), e (ω i) :=
    Finset.measurable_prod _ fun i _ ↦ he.measurable.comp (measurable_pi_apply i)
  have hg1 (t : ℕ) : ∫⁻ ω, ∏ i ∈ Finset.range (N - t), e (ω i) ∂μ ≤ 1 := by
    simp_rw [← Fin.prod_univ_eq_prod_range]
    exact ((he.isEProcess_prod_piLT hS).isEVar (N - t)).lintegral_le_one (infinitePi_mem_iidNull hP)
  have hσuniv : {ω | σ ω ≤ N} = univ := eq_univ_of_forall hσN
  calc ∫⁻ ω, F (σ ω) ω * ∏ i ∈ Finset.Ico (σ ω) N, e (ω i) ∂μ
  _ = ∑ t ∈ Finset.range (N + 1), (∫⁻ ω, {ω | σ ω = t}.indicator (fun ω ↦ F (σ ω) ω) ω ∂μ) *
        ∫⁻ ω, ∏ i ∈ Finset.range (N - t), e (ω i) ∂μ := by
    -- the observations after the time `σ` are independent of the past, with the same law
    rw [← hσd.lintegral_indicator_mul_comp_shift_iterate hσm hFd hFe.measurable hg P N, hσuniv]
    simp only [indicator_univ, TauCeti.Probability.shift_iterate_apply,
      Finset.prod_Ico_eq_prod_range, add_comm, μ]
  _ ≤ ∑ t ∈ Finset.range (N + 1), ∫⁻ ω, {ω | σ ω = t}.indicator (fun ω ↦ F (σ ω) ω) ω ∂μ :=
    Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_right' (hg1 t)
  _ = ∫⁻ ω, F (σ ω) ω ∂μ := by
    rw [sum_range_lintegral_indicator_setOf_eq hσm.aemeasurable hFe.measurable.aemeasurable,
      hσuniv, indicator_univ]
  _ ≤ 1 := hFe.lintegral_le_one (infinitePi_mem_iidNull hP)

/-- **If the numeraires are products, the product is optimal at every bounded stopping time**: when
the numeraire of one observation is `Q`-almost surely finite, the products of its values form an
e-process that is a numeraire at every bounded stopping time. -/
theorem NumeraireEqProd.isNumeraireAt [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (h : NumeraireEqProd Q S)
    (hQ : ∀ᵐ x ∂Q, numeraire Q S x ≠ ∞) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime Filtration.piLT τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ N) :
    IsNumeraireAt (fun n ω ↦ ∏ i : Fin n, numeraire Q S (ω i))
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S) (Measure.infinitePi fun _ : ℕ ↦ Q) τ := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have he := isEVar_numeraire Q hS1
  have h0 := Measure.ae_forall_apply_infinitePi (fun _ : ℕ ↦ Q)
    fun _ ↦ (isNumeraire_numeraire Q hS1).ae_ne_zero hS1
  have ht := Measure.ae_forall_apply_infinitePi (fun _ : ℕ ↦ Q) fun _ ↦ hQ
  rw [isNumeraireAt_iff hτ.measurable']
  refine ⟨he.isEProcess_prod_piLT hS, fun F hF ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := WithTop.exists_eq_natCast_of_forall_ne_top fun ω ↦
    WithTop.ne_top_of_le_natCast (hτN ω)
  have hσN (ω : ℕ → 𝓧) : σ ω ≤ N := Nat.cast_le.1 (hτN ω)
  simp only [stoppedValue_natCast]
  rw [measure_fsupport_eq_measure_univ (X := fun ω ↦ ∏ i : Fin (σ ω), numeraire Q S (ω i))
    (ht.mono fun ω hω ↦ ENNReal.prod_ne_top fun i _ ↦ hω i)
    (h0.mono fun ω hω ↦ Finset.prod_ne_zero_iff.2 fun i _ ↦ hω i), measure_univ]
  -- `F` stopped at `σ` and continued by the values of the numeraire of one observation until `N`
  set Y : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ F (σ ω) ω * ∏ i ∈ Finset.Ico (σ ω) N, numeraire Q S (ω i)
  have hY : Measurable[Filtration.piLT N] Y := by
    refine .mul ?_ (measurable_apply_of_countable (mΩ := Filtration.piLT N)
      (u := fun n ω ↦ ∏ i ∈ Finset.Ico n N, numeraire Q S (ω i)) (fun n ↦ ?_) ?_)
    · simpa only [stoppedValue_natCast] using (hF.adapted.measurable_stoppedValue hτ).mono
        (hτ.measurableSpace_le_of_le_const hτN) le_rfl
    · exact Finset.measurable_prod _ fun i hi ↦ he.measurable.comp
        (Filtration.measurable_piLT_apply (Finset.mem_Ico.1 hi).2)
    · simpa only [WithTop.untopA_natCast] using (hτ.measurable_of_le hτN).untopA
  have hYe : IsEVar Y (iidNull S) := ⟨hY.mono (Filtration.piLT.le N) le_rfl,
    forall_mem_iidNull.2 fun P hP ↦ lintegral_apply_mul_prod_Ico_le_one hS he hF hτ hσN hP⟩
  refine (lintegral_congr_ae ?_).trans_le (hYe.lintegral_div_seqNumeraire_le_one hS hY)
  filter_upwards [h0, ht, h.seqNumeraire_ae_eq N] with ω h0 ht hω
  rw [hω, Fin.prod_univ_eq_prod_range (fun i ↦ numeraire Q S (ω i)),
    Fin.prod_univ_eq_prod_range (fun i ↦ numeraire Q S (ω i)),
    ← Finset.prod_range_mul_prod_Ico _ (hσN ω),
    ENNReal.mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun i _ ↦ h0 i)
      (ENNReal.prod_ne_top fun i _ ↦ ht i)]

/-- **If the numeraires are products, one e-process is optimal at every bounded stopping time**,
when the bipolar rate is finite. -/
theorem NumeraireEqProd.hasAnytimeNumeraire [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hd : bipolarRate Q S ≠ ⊤) (h : NumeraireEqProd Q S) :
    HasAnytimeNumeraire Q S := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hE : ∫ᵉ x, ENNReal.log (numeraire Q S x) ∂Q = bipolarRate Q S := by
    rw [← maxEPower_eq_eintegral_numeraire hS1, ← maxLogGrowth_one,
      h.maxLogGrowth_one_eq_bipolarRate hS1]
  have hQ : ∀ᵐ x ∂Q, numeraire Q S x ≠ ∞ :=
    (ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top (measurable_numeraire Q S).aemeasurable
      (hE.trans_ne (ne_bot_of_le_ne_bot EReal.zero_ne_bot (bipolarRate_nonneg Q hS1)))
      (hE.trans_ne hd)).mono fun _ h ↦ h.2
  exact ⟨_, fun τ hτ ⟨_, hτN⟩ ↦ h.isNumeraireAt hS hQ hτ hτN⟩

/-- **An e-process that is optimal at every bounded stopping time is a version of the numeraires**
at the constant times. -/
theorem HasAnytimeNumeraire.hasNumeraireEProcess [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (h : HasAnytimeNumeraire Q S) :
    HasNumeraireEProcess Q S := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  obtain ⟨E, hE⟩ := h
  have hEn (n : ℕ) := hE (fun _ ↦ (n : WithTop ℕ)) (isStoppingTime_const _ n) ⟨n, fun _ ↦ le_rfl⟩
  refine ⟨E, (hEn 0).isEProcess, fun n ↦ ?_⟩
  obtain ⟨X, hX, hXE⟩ := exists_isEVar_eq_comp_initSeg hS ((hEn 0).isEProcess.adapted n)
    ((hEn 0).isEProcess.isEVar n)
  have hval (G : ℕ → (ℕ → 𝓧) → ℝ≥0∞) : stoppedValue G (fun _ ↦ (n : WithTop ℕ)) = G n :=
    stoppedValue_natCast G fun _ ↦ n
  have hmap := measurePreserving_initSeg (fun _ ↦ Q) n
  -- the value at time `n`, as a function of the first `n` observations, is a numeraire
  have hnum : IsNumeraire X (sampleNull S n) (Measure.pi fun _ : Fin n ↦ Q) := by
    refine isNumeraire_iff.2 ⟨hX, fun Y hY ↦ ?_⟩
    have hF : IsEProcess (fun k ω ↦ if k = n then Y (initSeg n ω) else 0)
        (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S) :=
      isEProcess_ite_eq (hY.measurable.comp (Filtration.measurable_piLT_initSeg le_rfl))
        (forall_mem_iidNull.2 fun P hP ↦ have := hS P hP
          ((measurePreserving_initSeg (fun _ ↦ P) n).lintegral_comp hY.measurable).trans_le
            (hY.lintegral_le_one (pi_mem_sampleNull hP)))
    have h := ((isNumeraireAt_iff measurable_const).1 (hEn n)).2 _ hF
    simp only [hval, ite_eq_left, hXE, Function.comp_apply] at h
    refine (hmap.lintegral_comp (hY.measurable.div hX.measurable)).symm.trans_le (h.trans_eq ?_)
    exact hmap.measure_preimage hX.measurable.measurable_fsupport.nullMeasurableSet
  filter_upwards [hmap.quasiMeasurePreserving.ae
    (hnum.ae_eq_numeraire (measure_univ_le_one_of_mem_sampleNull hS1 n))] with ω hω
  rw [hXE, Function.comp_apply, hω, seqNumeraire_apply]

/-! ### Test supermartingales at the bipolar rate -/

/-- **If the numeraires are products, a test supermartingale attains the bipolar rate**: the
products of the values of the numeraire of one observation. -/
theorem NumeraireEqProd.hasTestSupermartingaleAtRate [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (h : NumeraireEqProd Q S) :
    HasTestSupermartingaleAtRate Q S := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  refine ⟨_, (isEVar_numeraire Q hS1).isTestSupermartingale_prod_piLT hS, ?_⟩
  rw [lowerRate_eq_liminf, ← h.maxLogGrowth_one_eq_bipolarRate hS1]
  refine (tendsto_const_nhds.congr' ?_).liminf_eq
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h1 := eintegral_congr_ae
    ((h.seqNumeraire_ae_eq n).mono fun _ hω ↦ congrArg ENNReal.log hω)
  rw [← h1, eintegral_log_seqNumeraire hS1, h.maxLogGrowth_eq_mul hS1 n]
  exact ((EReal.div_eq_iff (EReal.natCast_ne_bot n) (EReal.natCast_ne_top n)
    (by exact_mod_cast hn)).2 (mul_comm _ _)).symm

/-- A test martingale that attains the bipolar rate is a test supermartingale that attains it. -/
theorem HasTestMartingaleAtRate.hasTestSupermartingaleAtRate (h : HasTestMartingaleAtRate Q S) :
    HasTestSupermartingaleAtRate Q S := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM.isTestSupermartingale, h⟩

end ProbabilityTheory
