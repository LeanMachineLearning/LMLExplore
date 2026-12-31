/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Mean
public import LMLExplore.SequentialLearning.ArmStatistic
public import LMLExplore.SequentialLearning.MixtureLikelihood.MaximumLikelihood
import LMLExplore.SequentialLearning.Comap

/-!
# The maximum likelihood estimate of arms in exponential families

Consider arms whose laws are in exponential families: for each arm `a`, a measure `ρ a` and a
statistic `T a` with values in a real inner product space `E a`. The likelihood equations of a
history say that the mean `m_a(η a)` of the statistic of the arm `a` under the estimate `η` is the
empirical mean of the statistic, for every arm `a` that has been pulled. If the empirical mean is
the mean of a member of the family of `a`, with natural parameter in the interior of
`TauCeti.naturalParameterSpace (ρ a) (T a)`, then this natural parameter is a solution, the only one
in the interior if the family is minimal. In general there may be no solution: the empirical mean of
Bernoulli observations can be `0`.

This file defines an estimate of the natural parameters for every history. The coordinate of the arm
`a` is the solution of the likelihood equation if the empirical mean is the mean of a member of the
family, and a given value `η₀ a` otherwise. The value `η₀ a` is also a possible estimate of an arm
that is not pulled: its coordinate is the natural parameter of the mean `0` if `0` is the mean of a
member of the family, and `η₀ a` otherwise. The estimate is a measurable function of the history,
with values in the interiors if `η₀` is, so that a tracking algorithm can follow the values at the
estimate of a measurable function of the model
(`LMLExplore/Identification/Task/OptAllocSelection.lean`).

For finitely many arms and histories without observations, the vectors in the interiors that solve
all the likelihood equations are the maximizers of the likelihood, `LMLExplore.IsExpFamilyMLE`
(`LMLExplore/SequentialLearning/MixtureLikelihood/MaximumLikelihood.lean`). So the estimate is a
maximum likelihood estimate in this sense when the empirical mean of every arm that has been pulled
is the mean of a member of its family. In minimal families, the maximum likelihood estimates in the
interiors agree with it at the arms that have been pulled.

## Main definitions

* `Learning.expFamilyEstimate ρ T η₀ n h a`: the estimate of the natural parameter of the arm `a` at
  the history `h` of `n` rounds.

## Main statements

* `Learning.sumRewards'_mapFeedback_eq_pullCount'_smul_vecMeanMap_expFamilyEstimate`: the
  likelihood equation of an arm, if it has not been pulled or its empirical mean is the mean of a
  member of the family.
* `Learning.expFamilyEstimate_eq_of_sumRewards'_eq`: in a minimal family, for an arm that has been
  pulled and a statistic with values in a finite-dimensional space, a solution of the likelihood
  equation in the interior of the set of the integrable exponential moments is the estimate.
* `Learning.isExpFamilyMLE_expFamilyEstimate`: for finitely many arms with statistics in
  finite-dimensional spaces, if `η₀` is in the interiors and the empirical means of the arms that
  have been pulled are means of members of the families, then the estimate maximizes the likelihood.
* `LMLExplore.IsExpFamilyMLE.expFamilyEstimate_eq`: for finitely many arms with statistics in
  finite-dimensional spaces, a maximum likelihood estimate in the interiors is equal to the estimate
  at every arm that has been pulled and has a minimal family.
* `Learning.measurable_expFamilyEstimate`: for measurable statistics with values in
  finite-dimensional spaces and minimal families, the estimate is a measurable function of the
  history.

## Implementation notes

Adapted from `mleExt` in `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyPlugIn.lean`,
in `RemyDegenne/evalues_research` at commit `6db2ef6`. There all the coordinates take the values
`η₀ a` as soon as one of the empirical means is not the mean of a member. Here each arm has its own
estimate, which depends on its own observations only.
-/

public section

open MeasureTheory Finset TauCeti

namespace Learning

variable {𝓞 α 𝓨 : Type*} [DecidableEq α] {m𝓨 : MeasurableSpace 𝓨} {E : α → Type*}
  [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  {ρ : α → Measure 𝓨} {T : (a : α) → 𝓨 → E a} {η₀ : (a : α) → E a} {n : ℕ} {h : Hist 𝓞 α 𝓨 n}
  {a : α}

open Classical in
/-- The maximum likelihood estimate of the natural parameters of arms in exponential families, at a
history `h` of `n` rounds: the natural parameter of the empirical mean of the statistic of the arm
`a`, if it is the mean of a member of the family of `a`, and `η₀ a` otherwise. -/
noncomputable def expFamilyEstimate (ρ : α → Measure 𝓨) (T : (a : α) → 𝓨 → E a)
    (η₀ : (a : α) → E a) (n : ℕ) (h : Hist 𝓞 α 𝓨 n) (a : α) : E a :=
  if statMean' T n h a ∈ (ρ a).vecExpFamilyMeans (T a) then
    (ρ a).vecNatParam (T a) (statMean' T n h a) else η₀ a

open Classical in
/-- The coordinate of the arm `a` of the estimate is the natural parameter of the empirical mean of
its statistic if this is the mean of a member of the family of `a`, and `η₀ a` otherwise. -/
lemma expFamilyEstimate_apply (ρ : α → Measure 𝓨) (T : (a : α) → 𝓨 → E a) (η₀ : (a : α) → E a)
    (n : ℕ) (h : Hist 𝓞 α 𝓨 n) (a : α) :
    expFamilyEstimate ρ T η₀ n h a = if statMean' T n h a ∈ (ρ a).vecExpFamilyMeans (T a) then
      (ρ a).vecNatParam (T a) (statMean' T n h a) else η₀ a :=
  (rfl)

/-- If the empirical mean of the statistic of an arm is the mean of a member of the family, the
estimate is the natural parameter of this mean. -/
@[simp]
lemma expFamilyEstimate_of_mem (ha : statMean' T n h a ∈ (ρ a).vecExpFamilyMeans (T a)) :
    expFamilyEstimate ρ T η₀ n h a = (ρ a).vecNatParam (T a) (statMean' T n h a) :=
  ite_eq_left ha

/-- If the empirical mean of the statistic of an arm is not the mean of a member of the family, the
estimate is the given value. -/
@[simp]
lemma expFamilyEstimate_of_notMem (ha : statMean' T n h a ∉ (ρ a).vecExpFamilyMeans (T a)) :
    expFamilyEstimate ρ T η₀ n h a = η₀ a :=
  ite_eq_right ha

/-- The estimate is in the interior of the set of the integrable exponential moments if the given
value is. -/
lemma expFamilyEstimate_mem_interior
    (hη₀ : η₀ a ∈ interior (naturalParameterSpace (ρ a) (T a))) :
    expFamilyEstimate ρ T η₀ n h a ∈ interior (naturalParameterSpace (ρ a) (T a)) := by
  by_cases ha : statMean' T n h a ∈ (ρ a).vecExpFamilyMeans (T a)
  · rw [expFamilyEstimate_of_mem ha]
    exact Measure.vecNatParam_mem_interior_naturalParameterSpace ha
  · rwa [expFamilyEstimate_of_notMem ha]

/-- If the empirical mean of the statistic of an arm is the mean of a member of the family, it is
the mean of the statistic under the estimate. -/
lemma vecMeanMap_expFamilyEstimate (ha : statMean' T n h a ∈ (ρ a).vecExpFamilyMeans (T a)) :
    (ρ a).vecMeanMap (T a) (expFamilyEstimate ρ T η₀ n h a) = statMean' T n h a := by
  rw [expFamilyEstimate_of_mem ha, Measure.vecMeanMap_vecNatParam ha]

/-- **The estimate solves the likelihood equations.** For an arm that is not pulled, or such that
the empirical mean of its statistic is the mean of a member of the family, the sum of the statistics
of its feedbacks is the number of its pulls times the mean of the statistic under the estimate. -/
theorem sumRewards'_mapFeedback_eq_pullCount'_smul_vecMeanMap_expFamilyEstimate
    (ha : pullCount' n h a ≠ 0 → statMean' T n h a ∈ (ρ a).vecExpFamilyMeans (T a)) :
    sumRewards' n (Hist.mapFeedback (T a) h) a =
      (pullCount' n h a : ℝ) • (ρ a).vecMeanMap (T a) (expFamilyEstimate ρ T η₀ n h a) := by
  rw [← pullCount'_smul_statMean']
  rcases eq_or_ne (pullCount' n h a) 0 with h0 | h0
  · simp [h0]
  · rw [vecMeanMap_expFamilyEstimate (ha h0)]

variable [∀ a, FiniteDimensional ℝ (E a)]

/-- In a minimal family, if the empirical mean of the statistic is the mean of the member of natural
parameter `η`, in the interior of the set of the integrable exponential moments, then the estimate
is `η`. -/
lemma expFamilyEstimate_eq_of_vecMeanMap_eq (hT : IsMinimalExponentialFamily (ρ a) (T a)) {η : E a}
    (hη : η ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (h_eq : (ρ a).vecMeanMap (T a) η = statMean' T n h a) :
    expFamilyEstimate ρ T η₀ n h a = η := by
  have ha := Measure.vecMeanMap_mem_vecExpFamilyMeans hη
  rw [h_eq] at ha
  rw [expFamilyEstimate_of_mem ha, ← h_eq, Measure.vecNatParam_vecMeanMap hT hη]

/-- **Uniqueness of the maximum likelihood estimate.** For an arm that is pulled, with a minimal
family, a solution `η` of the likelihood equation in the interior of the set of the integrable
exponential moments is the estimate. -/
theorem expFamilyEstimate_eq_of_sumRewards'_eq (hT : IsMinimalExponentialFamily (ρ a) (T a))
    {η : E a} (hη : η ∈ interior (naturalParameterSpace (ρ a) (T a))) (hn : pullCount' n h a ≠ 0)
    (h_eq : sumRewards' n (Hist.mapFeedback (T a) h) a =
      (pullCount' n h a : ℝ) • (ρ a).vecMeanMap (T a) η) :
    expFamilyEstimate ρ T η₀ n h a = η := by
  refine expFamilyEstimate_eq_of_vecMeanMap_eq hT hη ?_
  rw [statMean'_apply, h_eq, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn)]

/-- **The estimate maximizes the likelihood.** For finitely many arms with statistics in
finite-dimensional spaces, let `η₀` be in the interiors of the sets of integrable exponential
moments, and let the empirical mean of the statistic of every arm that is pulled be the mean of a
member of its family. Then the estimate is a maximum likelihood estimate of the history. -/
theorem isExpFamilyMLE_expFamilyEstimate [Finite α] {x : Σ n : ℕ, Hist Unit α 𝓨 n}
    (hη₀ : ∀ a, η₀ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (hx : ∀ a, pullCount' x.1 x.2 a ≠ 0 →
      statMean' T x.1 x.2 a ∈ (ρ a).vecExpFamilyMeans (T a)) :
    LMLExplore.IsExpFamilyMLE ρ T x (expFamilyEstimate ρ T η₀ x.1 x.2) := by
  refine (LMLExplore.isExpFamilyMLE_iff_forall_sum_eq
    fun a ↦ expFamilyEstimate_mem_interior (hη₀ a)).2 fun a ↦ ?_
  rw [← sumRewards'_mapFeedback,
    sumRewards'_mapFeedback_eq_pullCount'_smul_vecMeanMap_expFamilyEstimate (hx a)]

/-- **The maximum likelihood estimates in the interiors agree with the estimate.** For finitely many
arms with statistics in finite-dimensional spaces, a maximum likelihood estimate `η` in the
interiors of the sets of integrable exponential moments is equal to `expFamilyEstimate` at every arm
that is pulled and has a minimal family. -/
theorem _root_.LMLExplore.IsExpFamilyMLE.expFamilyEstimate_eq [Finite α]
    {x : Σ n : ℕ, Hist Unit α 𝓨 n} {η : (a : α) → E a} (h : LMLExplore.IsExpFamilyMLE ρ T x η)
    (hη : ∀ a, η a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (hT : IsMinimalExponentialFamily (ρ a) (T a)) (hn : pullCount' x.1 x.2 a ≠ 0) :
    expFamilyEstimate ρ T η₀ x.1 x.2 a = η a := by
  refine expFamilyEstimate_eq_of_sumRewards'_eq hT (hη a) hn ?_
  rw [sumRewards'_mapFeedback, (LMLExplore.isExpFamilyMLE_iff_forall_sum_eq hη).1 h a]

/-- **The maximum likelihood estimate is measurable.** For minimal families with measurable
statistics in finite-dimensional real inner product spaces, the estimate is a measurable function of
the history. -/
@[fun_prop]
theorem measurable_expFamilyEstimate {m𝓞 : MeasurableSpace 𝓞} {mα : MeasurableSpace α}
    [MeasurableSingletonClass α] [∀ a, MeasurableSpace (E a)] [∀ a, BorelSpace (E a)]
    (hT : ∀ a, Measurable (T a)) (hTρ : ∀ a, IsMinimalExponentialFamily (ρ a) (T a))
    (η₀ : (a : α) → E a) (n : ℕ) : Measurable (expFamilyEstimate (𝓞 := 𝓞) ρ T η₀ n) := by
  classical
  refine .of_eval fun a ↦ ?_
  have hg : Measurable ((ρ a).vecExpFamilyMeans (T a) |>.piecewise
      ((ρ a).vecNatParam (T a)) fun _ ↦ η₀ a) :=
    ContinuousOn.measurable_piecewise
      (fun m hm ↦ (Measure.analyticAt_vecNatParam (hTρ a) hm).continuousAt.continuousWithinAt)
      continuousOn_const (Measure.isOpen_vecExpFamilyMeans (hTρ a)).measurableSet
  convert hg.comp ((measurable_pi_apply a).comp (measurable_statMean' (𝓞 := 𝓞) hT n)) using 2 with h
  by_cases ha : statMean' T n h a ∈ (ρ a).vecExpFamilyMeans (T a)
  · simp [ha]
  · simp [ha]

end Learning
