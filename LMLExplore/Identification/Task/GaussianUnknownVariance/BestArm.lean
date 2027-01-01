/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.Identification.Task.BestArm.Basic
public import LMLExplore.Identification.Task.GaussianUnknownVariance.Basic
import LMLExplore.Identification.Task.DesignRate.VecExpFamily
import LMLExplore.InformationTheory.KullbackLeibler.Gaussian
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Gaussian

/-!
# Best arm identification among Gaussian arms with unknown variances

In best arm identification among finitely many Gaussian arms with unknown means and variances, a
model `θ` gives each arm `a` a mean `μ_a = (θ a).1` and a variance `σ²_a = (θ a).2`, and the
question is which arm has the largest mean
(`baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1`). Let the variances be positive.

The variances of an alternative are free, so that moving the mean of the arm `a` to `x` costs
`log (1 + (μ_a - x)² / σ²_a) / 2` per observation of `a`
(`LMLExplore/Identification/Task/GaussianUnknownVariance/Basic.lean`). As a function of `μ_a` and
`x`, this is a divergence on the real line in the sense of `IsDivergenceOn`, and the cost of the
alternatives to a best arm `i` is a minimum of costs of pairs of arms, as for arms in families
parametrized by their means:
`D(θ, w, ¬i) = min_{b ≠ i} inf_x (w_i / 2) log (1 + (μ_i - x)² / σ²_i) +
(w_b / 2) log (1 + (μ_b - x)² / σ²_b)`.
The supremum over the allocations `w` is `1 / T*(θ)` when `i` is the unique best arm of `θ`, and
`0 < 1 / T*(θ) < ∞` if there is a second arm.

The Gaussian laws of positive variances form an exponential family with the statistic
`x ↦ (x, x²)`, so the rate of the designs is `D* = 1 / T*(θ)`
(`LMLExplore/Identification/Task/DesignRate/VecExpFamily.lean`).

## Main statements

In the namespace `LMLExplore.Identification`:

* `isDivergenceOn_log_one_add_sq_div`: `(x, z) ↦ log (1 + (x - z)² / v) / 2` is a divergence.
* `altCost_baiTask_gaussianMeanVarBandit`: the cost of the alternatives to a best arm;
  `altCost_baiTask_gaussianMeanVarBandit_eq_iInf_pairCost` is the same with `pairCost`.
* `inv_charTime_baiTask_gaussianMeanVarBandit`: the characteristic time, at the models with a unique
  best arm.
* `answerValue_baiTask_gaussianMeanVarBandit_restrict_pos`,
  `charTime_baiTask_gaussianMeanVarBandit_restrict_ne_top`,
  `charTime_baiTask_gaussianMeanVarBandit_ne_zero`: `0 < D(θ, ¬i)` and `T*(θ) < ∞` at the models
  with the unique best arm `i`, and `T*(θ) > 0` if there is a second arm.
* `designRate_baiTask_gaussianMeanVarBandit_restrict_eq_inv_charTime`: `D* = 1 / T*(θ)` at the
  models with a unique best arm.

## Implementation notes

The statements are adapted from
`EValuesResearch/ForLMLExplore/Identification/Task/GaussianUnknownVariance/BestArm.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, with other proofs.

The variances are positive because a Gaussian law of variance `0` is a point mass, at infinite
relative entropy from the nondegenerate Gaussian laws.

## References

* [JDK23] M. Jourdan, R. Degenne and E. Kaufmann, *Dealing with unknown variances in best-arm
  identification*, ALT 2023, Section 2.2 (Lemma 3 and the transportation costs (1)).
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set

open scoped ENNReal NNReal

namespace LMLExplore.Identification

/-- For `v ≠ 0`, the function `(x, z) ↦ log (1 + (x - z)² / v) / 2`, the smallest relative entropy
from `𝒩(x, v)` to a Gaussian law of mean `z`, is a divergence on the real line. -/
lemma isDivergenceOn_log_one_add_sq_div {v : ℝ≥0} (hv : v ≠ 0) :
    IsDivergenceOn (fun x z ↦ log (1 + (x - z) ^ 2 / v) / 2) univ := by
  have hv' : 0 < (v : ℝ) := by positivity
  have h_mono {x z x' z' : ℝ} (h : |x - z| ≤ |x' - z'|) :
      log (1 + (x - z) ^ 2 / v) / 2 ≤ log (1 + (x' - z') ^ 2 / v) / 2 := by
    have := sq_le_sq.2 h
    gcongr
  refine ⟨isOpen_univ, ?_, fun x _ z _ ↦ ?_, fun x _ y hy z hz h ↦ h_mono ?_,
    fun x _ y hy z hz h ↦ h_mono ?_, fun x _ y hy z hz h ↦ h_mono ?_,
    fun x _ y hy z hz h ↦ h_mono ?_⟩
  · refine Continuous.continuousOn (.div_const (.log (by fun_prop) fun p ↦ ?_) _)
    positivity
  · have h : 0 ≤ (x - z) ^ 2 / v := by positivity
    rw [div_eq_zero_iff, or_iff_left two_ne_zero, log_eq_zero, or_iff_right (by positivity),
      or_iff_left (by linarith)]
    simp [hv, sub_eq_zero]
  all_goals
    simp only [univ_inter, mem_Ici, mem_Iic] at hy hz
    grind

variable {α : Type*} [Fintype α] {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {θ : α → ℝ × ℝ≥0} {i : α} {w : α → ℝ}

/-- **The cost of the alternatives in best arm identification among Gaussian arms with unknown
variances** as a minimum of costs of pairs of arms: at a model `θ` of positive variances, for a best
arm `i` and a nonnegative allocation `w`, it is the smallest cost of moving `i` and an arm `b ≠ i`
to a common mean, with the divergences `(x, z) ↦ log (1 + (x - z)² / σ²_c) / 2`. The models are
those of positive variances. -/
theorem altCost_baiTask_gaussianMeanVarBandit_eq_iInf_pairCost (hθ : ∀ c, (θ c).2 ≠ 0)
    (hi : ∀ b, (θ b).1 ≤ (θ i).1) (hw : 0 ≤ w) :
    ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict
        {θ | ∀ a, (θ a).2 ≠ 0}).altCost θ w i =
      ⨅ (b) (_ : b ≠ i), ENNReal.ofReal (pairCost (fun x z ↦ log (1 + (x - z) ^ 2 / (θ i).2) / 2)
        (fun x z ↦ log (1 + (x - z) ^ 2 / (θ b).2) / 2) (θ i).1 (θ b).1 (w i) (w b)) := by
  classical
  have hd (c : α) := isDivergenceOn_log_one_add_sq_div (hθ c)
  have h_open : IsOpenMap fun (θ : α → ℝ × ℝ≥0) a ↦ (θ a).1 :=
    .piMap (fun _ ↦ isOpenMap_fst) (.of_forall fun _ ↦ Prod.fst_surjective)
  have hS : IsOpen {θ : α → ℝ × ℝ≥0 | ∀ a, (θ a).2 ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun a ↦ isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hν := ν_baiTask (Bandits.gaussianMeanVarBandit (α := α)) fun θ a ↦ (θ a).1
  -- the cost is continuous on the models of positive variances, so the alternatives can be replaced
  -- by the models in which some arm `b ≠ i` is at least as good as `i`
  have hc : ContinuousOn ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).cost w θ)
      {θ | ∀ a, (θ a).2 ≠ 0} := by
    refine IdentTask.continuousOn_cost _ (fun c ↦ ?_) w
    simp only [hν, Bandits.gaussianMeanVarBandit_apply]
    exact continuousOn_klDiv_gaussianReal.comp (f := fun θ' : α → ℝ × ℝ≥0 ↦ (θ c, θ' c))
      (by fun_prop) fun θ' hθ' ↦ ⟨hθ c, hθ' c⟩
  rw [altCost_baiTask_restrict_eq_iInf _ h_open hS (hc.mono inter_subset_right)]
  refine iInf_congr fun b ↦ iInf_congr fun hb ↦ le_antisymm ?_
    (le_iInf₂ fun θ' _ ↦ le_iInf fun hib ↦ ?_)
  · -- move the means of `i` and `b` to the point where the cost of the pair is attained
    obtain ⟨x, -, hx⟩ := (hd i).exists_pairCost_eq (hd b) ordConnected_univ (mem_univ (θ i).1)
      (mem_univ (θ b).1) (w i) (w b)
    have h0 (c : α) := mul_nonneg (hw c) ((hd c).nonneg (mem_univ (θ c).1) (mem_univ x))
    rw [hx, ENNReal.ofReal_add (h0 i) (h0 b),
      ← IdentTask.iInf_cost_gaussianMeanVarBandit_pair hν hw hθ hb.symm x]
    exact le_iInf₂ fun θ' hθ' ↦ iInf₂_le_of_le θ' hθ'.1 (iInf_le _ (hθ'.2.1.trans hθ'.2.2.symm).le)
  · -- drop the arms other than `i` and `b`, then move both means to the same point
    have h0 (c : α) := mul_nonneg (hw c) ((hd c).nonneg (mem_univ (θ c).1) (mem_univ (θ' c).1))
    refine le_trans ?_ (IdentTask.sum_ofReal_mul_log_le_cost_gaussianMeanVarBandit hν hw
      (s := {i, b}) (m := fun c ↦ (θ' c).1) (fun c _ ↦ hθ c) fun _ _ ↦ rfl)
    rw [Finset.sum_pair hb.symm, ← ENNReal.ofReal_add (h0 i) (h0 b)]
    exact ENNReal.ofReal_le_ofReal ((hd i).pairCost_le_of_le (hd b) ordConnected_univ (mem_univ _)
      (mem_univ _) (hw i) (hw b) (hi b) (mem_univ _) (mem_univ _) hib)

/-- **The cost of the alternatives in best arm identification among Gaussian arms with unknown
variances** [JDK23, (1)]: at a model `θ` of positive variances, for a best arm `i` and a nonnegative
allocation `w`, it is
`min_{b ≠ i} inf_x (w_i / 2) log (1 + (μ_i - x)² / σ²_i) + (w_b / 2) log (1 + (μ_b - x)² / σ²_b)`.
The models are those of positive variances. -/
theorem altCost_baiTask_gaussianMeanVarBandit (hθ : ∀ c, (θ c).2 ≠ 0)
    (hi : ∀ b, (θ b).1 ≤ (θ i).1) (hw : 0 ≤ w) :
    ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict
        {θ | ∀ a, (θ a).2 ≠ 0}).altCost θ w i =
      ⨅ (b) (_ : b ≠ i) (x : ℝ), ENNReal.ofReal
        (w i / 2 * log (1 + ((θ i).1 - x) ^ 2 / (θ i).2) +
          w b / 2 * log (1 + ((θ b).1 - x) ^ 2 / (θ b).2)) := by
  rw [altCost_baiTask_gaussianMeanVarBandit_eq_iInf_pairCost hθ hi hw]
  refine iInf_congr fun b ↦ iInf_congr fun hb ↦ ?_
  rw [(isDivergenceOn_log_one_add_sq_div (hθ i)).ofReal_pairCost_eq_iInf
    (isDivergenceOn_log_one_add_sq_div (hθ b)) ordConnected_univ (mem_univ _) (mem_univ _) (hw i)
    (hw b)]
  simp only [mem_univ, iInf_pos, div_mul_eq_mul_div, mul_div_assoc]

/-- In best arm identification among Gaussian arms with unknown variances, for the models of a set
`S` of models of positive variances, the value `D(θ, ¬i)` of the unique best arm `i` of a model `θ`
of positive variances is positive. -/
theorem answerValue_baiTask_gaussianMeanVarBandit_restrict_pos {S : Set (α → ℝ × ℝ≥0)}
    (hS : ∀ θ ∈ S, ∀ c, (θ c).2 ≠ 0) (hθ : ∀ c, (θ c).2 ≠ 0) (hi : ∀ b ≠ i, (θ b).1 < (θ i).1) :
    0 < ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).answerValue θ i := by
  classical
  have : Nonempty α := ⟨i⟩
  have hd (c : α) := isDivergenceOn_log_one_add_sq_div (hθ c)
  have hS' : {θ : α → ℝ × ℝ≥0 | ∀ a, (θ a).2 ≠ 0} ∩ S = S := inter_eq_right.2 hS
  -- the uniform allocation has a positive cost on all the models of positive variances
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hu := uniform_mem_simplex α
  rw [← hS', ← IdentTask.restrict_restrict]
  refine lt_of_lt_of_le ?_ ((IdentTask.altCost_le_answerValue _ hu).trans
    (IdentTask.answerValue_le_answerValue_restrict _ S θ i))
  rw [altCost_baiTask_gaussianMeanVarBandit_eq_iInf_pairCost hθ (apply_le_of_forall_ne_lt hi)
    (mem_simplex_iff.1 hu).1]
  refine lt_of_lt_of_eq ((Finset.lt_inf_iff (s := {b | b ≠ i}) ENNReal.zero_lt_top).2 fun b hb ↦
    ENNReal.ofReal_pos.2 ((hd i).pairCost_pos (hd b) ordConnected_univ (mem_univ _) (mem_univ _)
      (hi b (by simpa using hb)).ne' (inv_pos.2 hK) (inv_pos.2 hK))) (by simp [Finset.inf_eq_iInf])

/-- **The characteristic time of best arm identification among Gaussian arms with unknown variances
is finite**: for the models of a set `S` of models of positive variances, `T*(θ) < ∞` at every model
`θ` of positive variances with a unique best arm. -/
theorem charTime_baiTask_gaussianMeanVarBandit_restrict_ne_top {S : Set (α → ℝ × ℝ≥0)}
    (hS : ∀ θ ∈ S, ∀ c, (θ c).2 ≠ 0) (hθ : ∀ c, (θ c).2 ≠ 0) (hi : ∀ b ≠ i, (θ b).1 < (θ i).1) :
    ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).charTime θ ≠ ∞ := by
  rw [charTime_baiTask_restrict_eq_inv_answerValue _ _ S hi, ENNReal.inv_ne_top]
  exact (answerValue_baiTask_gaussianMeanVarBandit_restrict_pos hS hθ hi).ne'

/-- **The characteristic time of best arm identification among Gaussian arms with unknown
variances** [JDK23, (1)]: at a model `θ` of positive variances with the unique best arm `i`,
`1 / T*(θ)` is the largest value over the allocations `w` of
`min_{b ≠ i} inf_x (w_i / 2) log (1 + (μ_i - x)² / σ²_i) + (w_b / 2) log (1 + (μ_b - x)² / σ²_b)`.
The models are those of positive variances. -/
theorem inv_charTime_baiTask_gaussianMeanVarBandit (hθ : ∀ c, (θ c).2 ≠ 0)
    (hi : ∀ b ≠ i, (θ b).1 < (θ i).1) :
    (((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict
        {θ | ∀ a, (θ a).2 ≠ 0}).charTime θ)⁻¹ =
      ⨆ w ∈ simplex α, ⨅ (b) (_ : b ≠ i) (x : ℝ), ENNReal.ofReal
        (w i / 2 * log (1 + ((θ i).1 - x) ^ 2 / (θ i).2) +
          w b / 2 * log (1 + ((θ b).1 - x) ^ 2 / (θ b).2)) := by
  rw [charTime_baiTask_restrict_eq_inv_answerValue _ _ _ hi, inv_inv, IdentTask.answerValue_def]
  exact iSup_congr fun w ↦ iSup_congr fun hw ↦ altCost_baiTask_gaussianMeanVarBandit hθ
    (apply_le_of_forall_ne_lt hi) (mem_simplex_iff.1 hw).1

/-- With at least two arms, the characteristic time of best arm identification among Gaussian arms
with unknown variances is positive at every model `θ` of positive variances with a unique best arm.
The models are those of positive variances. -/
theorem charTime_baiTask_gaussianMeanVarBandit_ne_zero (hθ : ∀ c, (θ c).2 ≠ 0)
    (hi : ∀ b ≠ i, (θ b).1 < (θ i).1) {b : α} (hb : b ≠ i) :
    ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict
        {θ | ∀ a, (θ a).2 ≠ 0}).charTime θ ≠ 0 := by
  rw [← ENNReal.inv_ne_top, inv_charTime_baiTask_gaussianMeanVarBandit hθ hi]
  -- moving `i` to the mean of `b` costs at most `log (1 + (μ_i - μ_b)² / σ²_i) / 2`
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal
    (log (1 + ((θ i).1 - (θ b).1) ^ 2 / (θ i).2) / 2)) ENNReal.ofReal_ne_top
    (iSup₂_le fun w hw ↦ (iInf₂_le_of_le b hb (iInf_le _ (θ b).1)).trans
      (ENNReal.ofReal_le_ofReal ?_))
  have hlog : 0 ≤ log (1 + ((θ i).1 - (θ b).1) ^ 2 / (θ i).2) :=
    log_nonneg (le_add_of_nonneg_right (by positivity))
  have h := mul_le_mul_of_nonneg_right ((simplex_subset_Icc hw).2 i) hlog
  have h0 : log (1 + ((θ b).1 - (θ b).1) ^ 2 / (θ b).2) = 0 := by simp
  rw [Pi.one_apply] at h
  rw [h0, mul_zero, add_zero]
  linarith

/-- **`D* = 1 / T*` for best arm identification among Gaussian arms with unknown variances**
[EVR26, Note 71]. For the models of a set `S` of models of positive variances, at every `θ ∈ S` with
the unique best arm `i`, the rate of the designs of the laws of the arms at `θ` against the laws of
the arms at the alternatives to `i` is the inverse of the characteristic time of `θ`. -/
theorem designRate_baiTask_gaussianMeanVarBandit_restrict_eq_inv_charTime
    {S : Set (α → ℝ × ℝ≥0)} (hS : ∀ θ ∈ S, ∀ c, (θ c).2 ≠ 0) (hθ : θ ∈ S)
    (hi : ∀ b ≠ i, (θ b).1 < (θ i).1) :
    designRate (fun a ↦ Bandits.gaussianMeanVarBandit θ a)
        ((fun θ' a ↦ Bandits.gaussianMeanVarBandit θ' a) ''
          ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).alt i) =
      ((((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).charTime θ)⁻¹ :
        ℝ≥0∞) := by
  have h := IdentTask.designRate_eq_inv_charTime_exponentialFamilyMeasure (S := S) (θ := θ) (i := i)
    (task := (baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S)
    (ρ := fun _ ↦ gaussianReal 0 1) (T := fun _ ↦ gaussianMeanVarStat)
    (η := fun θ a ↦ gaussianMeanVarNatParam (θ a).1 (θ a).2)
    (by rwa [IdentTask.correct_restrict, correct_baiTask_eq_singleton_iff])
    (fun _ ↦ measurable_gaussianMeanVarStat)
    (fun θ hθ a ↦ by simp [exponentialFamilyMeasure_gaussianMeanVarNatParam _ (hS θ hθ a)])
    (fun θ hθ a ↦ gaussianMeanVarNatParam_mem_interior_naturalParameterSpace _ (hS θ hθ a))
    (by rw [IdentTask.alt_restrict]; exact inter_subset_right) hθ
  simpa only [IdentTask.ν_restrict, ν_baiTask] using h

end LMLExplore.Identification
