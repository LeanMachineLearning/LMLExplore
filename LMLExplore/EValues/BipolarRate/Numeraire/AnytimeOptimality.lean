/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.BipolarRate.LowerRate
public import LMLExplore.EValues.EProcess.NumeraireAt
public import LMLExplore.EValues.Null.PointwiseClosure
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.BipolarRate.Countable
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.Numeraire.Basic
import LMLExplore.EValues.BipolarRate.Numeraire.Product
import LMLExplore.EValues.BipolarRate.SingleLetter
import LMLExplore.EValues.Numeraire
import LMLExplore.EValues.Numeraire.LogOptimal
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.ProductMeasure

/-!
# Numeraires that are products, and e-processes that are optimal at every stopping time

Let `S` be a set of probability measures on `𝓧` (the null) and `Q` a probability measure (the
alternative). The observations are i.i.d. For `n` observations, let `E* n` be the numeraire of the
`n`-sample null against `Q ^ n`, `a n = maxLogGrowth Q S n` its expected logarithm, and
`d = bipolarRate Q S` the limit of `a n / n`. This file compares properties of the pair of `Q` and
`S`, which say in different senses that one observation decides, or that one process is optimal at
all times [EVR26, e-values atlas]:

* `ProbabilityTheory.ProjectionMemNull Q S`: the numeraire of one observation is the likelihood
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
and implies that a test supermartingale attains the rate. On a countable alphabet, for a closed
null, the first two properties are equivalent. Some of these implications need less, and the
statements have the hypotheses that they need.

## Main statements

* `ProbabilityTheory.projectionMemNull_iff_exists_klIntegral_le`,
  `ProbabilityTheory.ProjectionMemNull.maxLogGrowth_one_eq_klInf`: when the projection is a null
  law.
* `ProbabilityTheory.projectionMemNull_iff_maxLogGrowth_one_eq_klInf`: on a countable alphabet, for
  a closed null, the first two properties are equivalent.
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
`klInf Q S ≠ ⊤` replaced by the weaker `bipolarRate Q S ≠ ⊤`, or removed.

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

/-- **The projection of `Q` is a null law**: some `P ∈ S` dominates `Q`, and the numeraire of one
observation is `Q`-almost surely the likelihood ratio `dQ / dP`. -/
def ProjectionMemNull (Q : Measure 𝓧) (S : Set (Measure 𝓧)) : Prop :=
  ∃ P ∈ S, Q ≪ P ∧ numeraire Q S =ᵐ[Q] Q.rnDeriv P

lemma projectionMemNull_iff : ProjectionMemNull Q S ↔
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
`ProbabilityTheory.isNumeraireAt_iff`, optimality of `E` at the time `τ` says that
`∫⁻ F_τ / E_τ ≤ Q {0 < E_τ < ∞}` for every e-process `F`. -/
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
    ∀ n, E n =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q]
      fun ω ↦ numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) (initSeg n ω)

lemma hasNumeraireEProcess_iff : HasNumeraireEProcess Q S ↔
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E Filtration.piLT (iidNull S) ∧
      ∀ n, E n =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q]
        fun ω ↦ numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) (initSeg n ω) :=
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

/-- **The projection of `Q` is a null law exactly when some null law is at relative entropy at most
`maxLogGrowth Q S 1`** from `Q`, when this is finite. -/
theorem projectionMemNull_iff_exists_klIntegral_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (h : maxLogGrowth Q S 1 ≠ ⊤) :
    ProjectionMemNull Q S ↔ ∃ P ∈ S, klIntegral Q P ≤ maxLogGrowth Q S 1 := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  constructor
  · rintro ⟨P, hP, hQP, hN⟩
    have := hS P hP
    refine ⟨P, hP, le_of_eq ?_⟩
    rw [klIntegral_eq_eintegral_log_rnDeriv hQP, maxLogGrowth_one,
      maxEPower_eq_eintegral_numeraire hS1]
    exact eintegral_congr_ae (hN.mono fun x hx ↦ by rw [hx])
  · rintro ⟨P, hP, hle⟩
    have := hS P hP
    have hQP : Q ≪ P := absolutelyContinuous_of_klIntegral_ne_top (ne_top_of_le_ne_top h hle)
    have hP1 : ∀ R ∈ ({P} : Set (Measure 𝓧)), R univ ≤ 1 := by simp
    -- the numeraire of `S` is log-optimal for the larger set of the e-variables for `{P}`
    have hmax : maxEPower Q {P} ≤ maxLogGrowth Q S 1 := (maxEPower_singleton (by simp)).trans_le hle
    have hX : IsEVar (numeraire Q S) {P} :=
      (isEVar_numeraire Q hS1).anti_set (singleton_subset_iff.2 hP)
    refine ⟨P, hP, hQP, (hX.ae_eq_numeraire_of_maxEPower_le hP1 (hmax.trans_eq ?_)
      (ne_top_of_le_ne_top h hmax)).trans ((isNumeraire_rnDeriv hQP).ae_eq_numeraire hP1).symm⟩
    rw [maxLogGrowth_one, maxEPower_eq_eintegral_numeraire hS1]

/-- **If the projection is a null law, one observation attains the smallest relative entropy**: if
the numeraire of one observation is the likelihood ratio of `Q` to `P ∈ S`, then
`maxLogGrowth Q S 1 = KL(Q, P) = klInf Q S`. -/
theorem ProjectionMemNull.maxLogGrowth_one_eq_klInf [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (h : ProjectionMemNull Q S) :
    maxLogGrowth Q S 1 = klInf Q S := by
  refine le_antisymm ((maxLogGrowth_one_le_bipolarRate Q S).trans (bipolarRate_le_klInf Q hS)) ?_
  obtain h_top | h_top := eq_or_ne (maxLogGrowth Q S 1) ⊤
  · exact h_top ▸ le_top
  obtain ⟨P, hP, hle⟩ := (projectionMemNull_iff_exists_klIntegral_le hS h_top).1 h
  exact (klInf_le_klIntegral hP).trans hle

/-- **On a countable alphabet, for a closed null, the projection is a null law exactly when one
observation attains the smallest relative entropy to the null**, when this one is finite. The
topology is that of the masses of the letters. -/
theorem projectionMemNull_iff_maxLogGrowth_one_eq_klInf [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hcl : pointwiseClosure S ⊆ S)
    (hd : klInf Q S ≠ ⊤) : ProjectionMemNull Q S ↔ maxLogGrowth Q S 1 = klInf Q S := by
  refine ⟨fun h ↦ h.maxLogGrowth_one_eq_klInf hS, fun h ↦ ?_⟩
  have hne : S.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hd (by rw [h, klInf_empty])
  obtain ⟨P, hP, hPd⟩ := exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral Q hS hne
  refine (projectionMemNull_iff_exists_klIntegral_le hS (h ▸ hd)).2 ⟨P, hcl hP, ?_⟩
  rw [← hPd, h]
  exact bipolarRate_le_klInf Q hS

/-- The expected logarithm of the product of the values of the numeraire of one observation, at `n`
observations, is `n * maxLogGrowth Q S 1`. -/
private lemma eintegral_log_prod_numeraire [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (n : ℕ) :
    ∫ᵉ x, ENNReal.log (∏ k, numeraire Q S (x k)) ∂Measure.pi (fun _ : Fin n ↦ Q) =
      n * maxLogGrowth Q S 1 := by
  have h (k : Fin n) : ∫ᵉ x, ENNReal.log (numeraire Q S (x k)) ∂Measure.pi (fun _ : Fin n ↦ Q) =
      maxLogGrowth Q S 1 := by
    rw [maxLogGrowth_one, maxEPower_eq_eintegral_numeraire hS]
    exact (measurePreserving_eval (fun _ : Fin n ↦ Q) k).hasLaw.eintegral_comp
      (measurable_numeraire _ _).ennreal_log.aemeasurable
  simp_rw [ENNReal.log_prod]
  rw [eintegral_finsetSum (f := fun k (x : Fin n → 𝓧) ↦ ENNReal.log (numeraire Q S (x k))) _
    (fun k _ ↦ ((measurable_numeraire Q S).ennreal_log.comp (measurable_pi_apply k)).aemeasurable)
    fun k _ ↦ (h k).trans_ne (ne_bot_of_le_ne_bot EReal.zero_ne_bot (maxLogGrowth_nonneg Q hS 1))]
  simp [h, EReal.nsmul_eq_mul]

/-- If the numeraires are products, one observation attains the bipolar rate, finite or not. -/
theorem NumeraireEqProd.maxLogGrowth_one_eq_bipolarRate [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (h : NumeraireEqProd Q S) :
    maxLogGrowth Q S 1 = bipolarRate Q S := by
  refine (maxLogGrowth_one_le_bipolarRate Q S).antisymm (bipolarRate_le_iff.2 fun n _ ↦ ?_)
  rw [maxLogGrowth_def,
    maxEPower_eq_eintegral_numeraire (measure_univ_le_one_of_mem_sampleNull hS n),
    ← eintegral_log_prod_numeraire hS n]
  exact (eintegral_congr_ae ((h n).mono fun x hx ↦ by rw [hx])).le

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

/-- A sum over the possible values of a stopping time has one nonzero term. -/
private lemma sum_indicator_mul_eq {Ω : Type*} {F : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ} {ω : Ω}
    {m : ℕ} {s : Finset ℕ} (hm : τ ω = m) (hms : m ∈ s) (g : ℕ → ℝ≥0∞) :
    ∑ n ∈ s, {ω | τ ω = n}.indicator (F n) ω * g n = F m ω * g m := by
  rw [Finset.sum_eq_single_of_mem m hms, indicator_of_mem (by exact hm)]
  intro n _ hn
  rw [indicator_of_notMem, zero_mul]
  exact fun h ↦ hn (by exact_mod_cast (h.symm.trans hm : (n : WithTop ℕ) = m))

/-- An e-process `F` stopped at `τ ≤ N`, then multiplied by the values, at the observations `τ` to
`N - 1`, of an e-variable `e` of one observation, has expectation at most `1` under the i.i.d. laws
of the members of the null. -/
private lemma lintegral_sum_indicator_mul_prod_le_one (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {e : 𝓧 → ℝ≥0∞} (he : IsEVar e S) {F : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hF : IsEProcess F Filtration.piLT (iidNull S)) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime Filtration.piLT τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ N) {P : Measure 𝓧}
    (hP : P ∈ S) :
    ∫⁻ ω, ∑ n ∈ Finset.range (N + 1), {ω | τ ω = n}.indicator (F n) ω *
      ∏ i ∈ Finset.Ico n N, e (ω i) ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤ 1 := by
  have := hS P hP
  have hmeas (n : ℕ) : Measurable[Filtration.piLT n] ({ω | τ ω = n}.indicator (F n)) :=
    (hF.adapted n).indicator (hτ.measurableSet_eq n)
  have hmeas' (n : ℕ) : Measurable ({ω | τ ω = n}.indicator (F n)) :=
    (hmeas n).mono (Filtration.piLT.le n) le_rfl
  have hprod (s : Finset ℕ) : Measurable fun ω : ℕ → 𝓧 ↦ ∏ i ∈ s, e (ω i) :=
    Finset.measurable_prod _ fun i _ ↦ he.measurable.comp (measurable_pi_apply i)
  have hsum := lintegral_finsetSum (μ := Measure.infinitePi fun _ : ℕ ↦ P) (Finset.range (N + 1))
    (f := fun n ω ↦ {ω | τ ω = n}.indicator (F n) ω * ∏ i ∈ Finset.Ico n N, e (ω i))
    fun n _ ↦ (hmeas' n).mul (hprod _)
  rw [hsum]
  calc ∑ n ∈ Finset.range (N + 1), ∫⁻ ω, {ω | τ ω = n}.indicator (F n) ω *
        ∏ i ∈ Finset.Ico n N, e (ω i) ∂(Measure.infinitePi fun _ : ℕ ↦ P)
  _ ≤ ∑ n ∈ Finset.range (N + 1), ∫⁻ ω, {ω | τ ω = n}.indicator (F n) ω
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    -- the values after the time `n` are independent of the past, with a product of mean at most `1`
    have h1 (ω : ℕ → 𝓧) : ∏ i ∈ Finset.Ico n N, e (ω i) =
        (fun ω ↦ ∏ i ∈ Finset.range (N - n), e (ω i)) ((TauCeti.Probability.shift 𝓧)^[n] ω) := by
      simp only [TauCeti.Probability.shift_iterate_apply, Finset.prod_Ico_eq_prod_range, add_comm]
    have h2 : ∫⁻ ω : ℕ → 𝓧, ∏ i ∈ Finset.range (N - n), e (ω i)
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤ 1 := by
      simp_rw [← Fin.prod_univ_eq_prod_range]
      exact ((he.isEProcess_prod_piLT hS).isEVar (N - n)).lintegral_le_one
        (infinitePi_mem_iidNull hP)
    simp only [h1]
    rw [lintegral_mul_comp_shift_iterate P (hmeas n) (hprod (Finset.range (N - n)))]
    exact mul_le_of_le_one_right' h2
  _ = ∫⁻ ω, stoppedValue F τ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P) := by
    rw [← lintegral_finsetSum _ fun n _ ↦ hmeas' n]
    refine lintegral_congr fun ω ↦ ?_
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (WithTop.ne_top_of_le_natCast (hτN ω))
    have hmN : m ≤ N := WithTop.coe_le_coe.1 (hm.trans_le (hτN ω))
    have h1 := sum_indicator_mul_eq (F := F) hm.symm (Finset.mem_range_succ_iff.2 hmN) fun _ ↦ 1
    simp only [mul_one] at h1
    rw [h1, stoppedValue_of_eq_natCast hm.symm]
  _ ≤ 1 := (hF.isEVar_stoppedValue_of_le hτ hτN).lintegral_le_one (infinitePi_mem_iidNull hP)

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
  rw [measure_fsupport_eq_measure_univ (ht.mono fun ω hω ↦ ?_) (h0.mono fun ω hω ↦ ?_),
    measure_univ]
  rotate_left
  · exact ENNReal.prod_ne_top fun i _ ↦ hω i
  · exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hω i
  -- `F` stopped at `τ` and continued by the values of the numeraire of one observation until `N`
  set Y : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ ∑ n ∈ Finset.range (N + 1),
    {ω | τ ω = n}.indicator (F n) ω * ∏ i ∈ Finset.Ico n N, numeraire Q S (ω i)
  have hY : Measurable[Filtration.piLT N] Y := by
    refine Finset.measurable_sum _ fun n hn ↦ .mul ?_ ?_
    · exact ((hF.adapted n).indicator (hτ.measurableSet_eq n)).mono
        (Filtration.piLT.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) le_rfl
    · exact Finset.measurable_prod _ fun i hi ↦ he.measurable.comp
        (Filtration.measurable_piLT_apply (Finset.mem_Ico.1 hi).2)
  have hYe : IsEVar Y (iidNull S) := ⟨hY.mono (Filtration.piLT.le N) le_rfl,
    forall_mem_iidNull.2 fun P hP ↦ lintegral_sum_indicator_mul_prod_le_one hS he hF hτ hτN hP⟩
  obtain ⟨G, hG, hYG⟩ := exists_isEVar_eq_comp_initSeg hS hY hYe
  have hmap := measurePreserving_initSeg (fun _ : ℕ ↦ Q) N
  refine le_of_eq_of_le (lintegral_congr_ae ?_) ((hmap.lintegral_comp
    (hG.measurable.div (measurable_numeraire _ _))).trans_le (lintegral_div_numeraire_le_one _
      (measure_univ_le_one_of_mem_sampleNull hS1 N) hG))
  filter_upwards [h0, ht, hmap.quasiMeasurePreserving.ae (h N)] with ω h0 ht hω
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (WithTop.ne_top_of_le_natCast (hτN ω))
  have hmN : m ≤ N := WithTop.coe_le_coe.1 (hm.trans_le (hτN ω))
  have hYω : G (initSeg N ω) = F m ω * ∏ i ∈ Finset.Ico m N, numeraire Q S (ω i) :=
    (congrFun hYG ω).symm.trans
      (sum_indicator_mul_eq (F := F) hm.symm (Finset.mem_range_succ_iff.2 hmN) _)
  rw [Pi.div_apply, hYω, hω, stoppedValue_of_eq_natCast hm.symm, stoppedValue_of_eq_natCast hm.symm]
  simp only [initSeg_apply]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ numeraire Q S (ω i)),
    Fin.prod_univ_eq_prod_range (fun i ↦ numeraire Q S (ω i)),
    ← Finset.prod_range_mul_prod_Ico _ hmN,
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
  rw [hXE, Function.comp_apply, hω]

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
  have h1 : ∫ᵉ ω : ℕ → 𝓧, ENNReal.log (∏ i : Fin n, numeraire Q S (ω i))
      ∂Measure.infinitePi (fun _ ↦ Q) = n * maxLogGrowth Q S 1 := by
    rw [← eintegral_log_prod_numeraire hS1 n]
    simpa only [initSeg_apply] using
      (measurePreserving_initSeg (fun _ ↦ Q) n).hasLaw.eintegral_comp
        (f := fun x ↦ ENNReal.log (∏ i, numeraire Q S (x i))) (Finset.measurable_prod _ fun i _ ↦
          (measurable_numeraire Q S).comp (measurable_pi_apply i)).ennreal_log.aemeasurable
  rw [h1]
  exact ((EReal.div_eq_iff (EReal.natCast_ne_bot n) (EReal.natCast_ne_top n)
    (by exact_mod_cast hn)).2 (mul_comm _ _)).symm

/-- A test martingale that attains the bipolar rate is a test supermartingale that attains it. -/
theorem HasTestMartingaleAtRate.hasTestSupermartingaleAtRate (h : HasTestMartingaleAtRate Q S) :
    HasTestSupermartingaleAtRate Q S := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM.isTestSupermartingale, h⟩

end ProbabilityTheory
