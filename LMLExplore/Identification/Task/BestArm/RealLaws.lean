/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.Identification.Task.Expert.Basic
public import LMLExplore.Identification.Task.RealLaws
import LMLExplore.Data.Fintype.Lattice
import LMLExplore.Identification.Task.BestArm.Basic
import LMLExplore.Identification.Task.DesignRate.WeakCompact
import LMLExplore.Identification.Task.Expert.WeakCompact
import LMLExplore.InformationTheory.KullbackLeibler.Mixture

/-!
# Best arm identification on a class of real laws, such as the laws on `[0, 1]`

Consider best arm identification on the bandits whose arms have laws in a class `S` of laws on `ℝ`,
`(baiTask lawBandit lawMean).restrict (Set.univ.pi fun _ ↦ S)`. The alternatives to the arm `i` are
the vectors of laws of `S` with a unique best arm `b ≠ i`. They lie in the set
`K = {λ ∈ S^α | ∃ b ≠ i, mean λ i ≤ mean λ b}` of the *closed alternatives* to `i`, which also
contains the vectors in which `i` ties with another best arm.

Let `S` be a convex set of laws with finite means, and let `i` be the best arm of some model of the
task. Then the closed alternatives cost as much as the alternatives: for every vector of laws `θ`
and every vector of weights `w`, `⨅ λ, ∑ a, w a KL(θ a, λ a)` is the same for `λ ∈ K` and for `λ`
an alternative to `i`. This is the closure property under which the formula of
`LMLExplore.Identification.iInf_cost_baiTask_productBandit` for the cost of `K`, with the costs `K⁻`
and `K⁺` of the class, is a formula for `D(θ, w, ¬i)`. Moreover, with at least two arms,
`D(θ, ¬i) ≤ log 2` at every model `θ` with best arm `i`: the mixture, with weights `1 / 2`, of `θ`
and of `θ` with the laws of `i` and of another arm swapped is in `K`.

If `S` is compact for the topology of convergence in distribution and the mean is continuous on `S`,
then `K` is compact and `D(θ, ¬i) > 0` at every model `θ` with best arm `i`. If `S` is also convex
with finite means, then `K` is a weakly compact set with the same costs as the alternatives, as in
`LMLExplore/Identification/Task/DesignRate/WeakCompact.lean` and
`LMLExplore/Identification/Task/Expert/WeakCompact.lean`: against the alternatives to `i`, the rate
of the designs is `D* = 1 / T*(θ)` at every model `θ` with best arm `i`, and one sequence of experts
determines it at all the models.

The laws on `[0, 1]` are such a class, for which `0 < D* = 1 / T*(θ) ≤ log 2` at every model, with
at least two arms [EVR26, Note 55, Corollary 9].

## Main statements

In the namespace `LMLExplore.Identification`, for a class `S` of real laws and finitely many arms:

* `isCompact_setOfPred_exists_lawMean_le_inter_pi`: for `S` compact with a continuous mean, the
  closed alternatives form a weakly compact set.
* `altCost_baiTask_lawBandit_restrict_eq_biInf`: for `S` convex with finite means and `i` the best
  arm of some model, the cost `D(θ, w, ¬i)` of the alternatives is the infimum of the transportation
  cost over the closed alternatives.
* `weightedKLInf_setOfPred_exists_lawMean_le_inter_pi_eq_alt`: the same for the weighted entropy
  infima.
* `answerValue_baiTask_lawBandit_restrict_le_log_two`: `D(θ, ¬i) ≤ log 2` at every model `θ` with
  best arm `i`, for `S` convex with finite means and at least two arms.
* `answerValue_baiTask_lawBandit_restrict_pos`: `0 < D(θ, ¬i)` at every model `θ` with best arm `i`,
  for `S` compact with a continuous mean.
* `designRate_baiTask_lawBandit_restrict_eq_inv_charTime`: `D* = 1 / T*(θ)` at every model, for `S`
  compact with a continuous mean, and convex with finite means.
* `exists_isExpert_determinesDesignRate_baiTask_lawBandit_restrict`: for such an `S` and at least
  one arm, one sequence of experts determines `D*` at every model.

For the laws on `[0, 1]`:

* `designRate_baiTask_unitIntervalLaws_eq_inv_charTime`,
  `designRate_baiTask_unitIntervalLaws_pos`,
  `designRate_baiTask_unitIntervalLaws_le_log_two`: `D* = 1 / T*(θ)` and `0 < D*` at every model,
  and `D* ≤ log 2` with at least two arms.
* `exists_isExpert_determinesDesignRate_baiTask_unitIntervalLaws`: with at least one arm, one
  sequence of experts determines `D*` at every model.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the
paper project `RemyDegenne/evalues_research`, rewritten on the API of LMLExplore, and generalized
from the laws on `[0, 1]` to a class of real laws. There, the mixtures that move a closed
alternative into the alternatives are with the point masses at `0` and `1`, at a cost of
`log (1 / c)` per arm for a weight `c` on the closed alternative. Here they are with the laws of a
model of the task, which are in the class, at the same cost
(`InformationTheory.klDiv_le_klDiv_add_log_inv_mul_of_smul_le`). The bound on `D(θ, ¬i)` there is
`log 3`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Corollary 9.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α : Type*} {mα : MeasurableSpace α} {S : Set (ProbabilityMeasure ℝ)}
  {θ : α → ProbabilityMeasure ℝ} {i : α}

/-! ### The closed alternatives -/

/-- **The closed alternatives form a weakly compact set.** For finitely many arms and a class `S` of
real laws that is compact for the topology of convergence in distribution and on which the mean is
continuous, the vectors of laws of `S` in which some arm `b ≠ i` has a mean at least that of `i`
form a compact set, for the product of these topologies. -/
theorem isCompact_setOfPred_exists_lawMean_le_inter_pi [Finite α] (hS : IsCompact S)
    (hS_mean : ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)[id]) S) (i : α) :
    IsCompact ({θ | ∃ b ≠ i, lawMean θ i ≤ lawMean θ b} ∩ univ.pi fun _ ↦ S) := by
  have hpi := isCompact_univ_pi (ι := α) fun _ ↦ hS
  have hcont (b : α) : ContinuousOn (fun θ ↦ lawMean θ b) (univ.pi fun _ ↦ S) := by
    simp only [lawMean_def]
    exact hS_mean.comp (continuous_apply b).continuousOn fun θ hθ ↦ hθ b (mem_univ b)
  have h_eq : {θ | ∃ b ≠ i, lawMean θ i ≤ lawMean θ b} ∩ univ.pi (fun _ ↦ S) =
      ⋃ b, ⋃ (_ : b ≠ i), {θ ∈ univ.pi fun _ ↦ S | lawMean θ i ≤ lawMean θ b} := by
    ext θ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    grind
  rw [h_eq]
  exact isCompact_iUnion fun b ↦ isCompact_iUnion fun _ ↦
    hpi.of_isClosed_subset (hpi.isClosed.isClosed_le (hcont i) (hcont b)) (sep_subset _ _)

/-- In a convex class `S` of real laws with finite means, the law of every arm `a` of a vector `θ`
of laws of `S` can be mixed with the law of the arm `σ a` of another vector `θ'`, with weights `c`
and `d`. The mixtures have the mixed means and dominate `c` times the laws of `θ`. -/
private lemma exists_mixture (hS : Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S))
    (hS_int : ∀ P ∈ S, Integrable id (P : Measure ℝ)) {θ' : α → ProbabilityMeasure ℝ}
    (hθ : ∀ a, θ a ∈ S) (hθ' : ∀ a, θ' a ∈ S) (σ : α → α) {c d : ℝ≥0} (hcd : c + d = 1) :
    ∃ θ'' : α → ProbabilityMeasure ℝ, (∀ a, θ'' a ∈ S) ∧
      (∀ a, lawMean θ'' a = c * lawMean θ a + d * lawMean θ' (σ a)) ∧
      ∀ a, c • (θ a : Measure ℝ) ≤ θ'' a := by
  choose θ'' hθ'' h_eq using fun a ↦ hS (mem_image_of_mem _ (hθ a))
    (mem_image_of_mem _ (hθ' (σ a))) zero_le zero_le (by exact_mod_cast hcd : (c : ℝ≥0∞) + d = 1)
  refine ⟨θ'', hθ'', fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [lawMean_def, h_eq, integral_add_measure
      ((hS_int _ (hθ a)).smul_measure ENNReal.coe_ne_top)
      ((hS_int _ (hθ' (σ a))).smul_measure ENNReal.coe_ne_top)]
    simp [lawMean_def, NNReal.smul_def]
  · rw [h_eq, Measure.coe_nnreal_smul]
    exact Measure.le_add_right le_rfl

variable [MeasurableSingletonClass α]

/-- The models with best arm `i` of best arm identification on the laws of `S` are the vectors of
laws of `S` in which the mean of `i` is larger than the means of the other arms. -/
private lemma mem_answerSet_iff [Countable α] :
    θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).answerSet i ↔
      (∀ b ≠ i, lawMean θ b < lawMean θ i) ∧ ∀ a, θ a ∈ S := by
  rw [IdentTask.answerSet_restrict, mem_inter_iff, mem_answerSet_baiTask_iff, mem_univ_pi]

variable [Fintype α]

/-- **The cost of the alternatives is the cost of the closed alternatives.** In best arm
identification on a convex class `S` of real laws with finite means, let the arm `i` be the best arm
of some model. Then at every vector of laws `θ` and for every vector of weights `w`, the cost
`D(θ, w, ¬i)` of the alternatives to `i` is the infimum of the transportation cost over the vectors
of laws of `S` in which some arm `b ≠ i` has a mean at least that of `i`. -/
theorem altCost_baiTask_lawBandit_restrict_eq_biInf
    (hS : Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S))
    (hS_int : ∀ P ∈ S, Integrable id (P : Measure ℝ))
    (hi : (((baiTask (lawBandit (α := α)) lawMean).restrict
      (univ.pi fun _ ↦ S)).answerSet i).Nonempty) (θ : α → ProbabilityMeasure ℝ) (w : α → ℝ) :
    ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).altCost θ w i =
      ⨅ θ' ∈ {θ' | ∃ b ≠ i, lawMean θ' i ≤ lawMean θ' b} ∩ univ.pi fun _ ↦ S,
        (baiTask (lawBandit (α := α)) lawMean).cost w θ θ' := by
  obtain ⟨θ₀, hθ₀⟩ := hi
  obtain ⟨hθ₀i, hθ₀S⟩ := mem_answerSet_iff.1 hθ₀
  rw [IdentTask.altCost_def, IdentTask.cost_restrict]
  refine le_antisymm (le_iInf₂ fun θ' ⟨⟨b₀, hb₀⟩, hθ'S⟩ ↦ ?_)
    (biInf_mono (alt_baiTask_restrict_subset _ _ _ i))
  -- Step 1: let `b ≠ i` have the largest mean at `θ'`; the mixture of weight `c < 1` on `θ'`, with
  -- the law of the arm `i` of `θ₀` for `b` and that of the arm `b` of `θ₀` for the other arms, has
  -- unique best arm `b`
  obtain ⟨b, hbi, hb⟩ := Finite.exists_ne_forall_le ⟨b₀, hb₀⟩
  have h_le (c : ℝ≥0) (hc : c ∈ Ioo 0 1) :
      ⨅ θ' ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).alt i,
        (baiTask (lawBandit (α := α)) lawMean).cost w θ θ' ≤
      (baiTask (lawBandit (α := α)) lawMean).cost w θ θ' +
        (∑ a, ENNReal.ofReal (w a)) * ENNReal.ofReal (Real.log c⁻¹) := by
    classical
    obtain ⟨θ'', hθ'', hmean, hle⟩ := exists_mixture hS hS_int (fun a ↦ hθ'S a (mem_univ a)) hθ₀S
      (fun a ↦ if a = b then i else b) (add_tsub_cancel_of_le hc.2.le)
    refine (iInf₂_le θ'' ?_).trans
      (IdentTask.cost_le_cost_add_of_smul_le _ hc.1.ne' (by simpa using hle) w θ)
    rw [IdentTask.alt_restrict]
    refine ⟨(mem_alt_baiTask_iff _ _).2 ⟨b, hbi, fun a hab ↦ ?_⟩, fun a _ ↦ hθ'' a⟩
    have hd : (0 : ℝ) < (1 - c : ℝ≥0) := by simpa using hc.2
    simpa [hmean, hab] using add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hb a) c.coe_nonneg) (mul_lt_mul_of_pos_left (hθ₀i b hbi) hd)
  -- Step 2: this bound on the cost of the mixtures tends to the cost of `θ'` as `c` tends to `1`
  have hlog : Tendsto (fun c : ℝ≥0 ↦ Real.log (c : ℝ)⁻¹) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun c : ℝ≥0 ↦ Real.log (c : ℝ)⁻¹) 1 := by
      fun_prop (disch := simp)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hw : ∑ a, ENNReal.ofReal (w a) ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top
  have h_lim := (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hlog) (.inr hw)).const_add
    ((baiTask (lawBandit (α := α)) lawMean).cost w θ θ')
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  simpa using ge_of_tendsto h_lim (eventually_of_mem (Ioo_mem_nhdsLT one_pos) h_le)

/-- **The closed alternatives have the weighted entropy infima of the alternatives.** In best arm
identification on a convex class `S` of real laws with finite means, let the arm `i` be the best arm
of some model. Then at every vector of laws `θ` and for every vector of weights `x`,
`⨅ λ, ∑ a, x a KL(θ a, λ a)` is the same for `λ` in the vectors of laws of `S` in which some arm
`b ≠ i` has a mean at least that of `i` and for `λ` in the alternatives to `i`. -/
theorem weightedKLInf_setOfPred_exists_lawMean_le_inter_pi_eq_alt
    (hS : Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S))
    (hS_int : ∀ P ∈ S, Integrable id (P : Measure ℝ))
    (hi : (((baiTask (lawBandit (α := α)) lawMean).restrict
      (univ.pi fun _ ↦ S)).answerSet i).Nonempty) (θ : α → ProbabilityMeasure ℝ) (x : α → ℝ≥0) :
    weightedKLInf (fun a ↦ (θ a : Measure ℝ)) ((fun θ' a ↦ (θ' a : Measure ℝ)) ''
        ({θ' | ∃ b ≠ i, lawMean θ' i ≤ lawMean θ' b} ∩ univ.pi fun _ ↦ S)) x =
      weightedKLInf (fun a ↦ (θ a : Measure ℝ)) ((fun θ' a ↦ (θ' a : Measure ℝ)) ''
        ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).alt i) x := by
  have h := altCost_baiTask_lawBandit_restrict_eq_biInf hS hS_int hi θ (fun a ↦ x a)
  simp only [IdentTask.altCost_def, IdentTask.cost_def, IdentTask.ν_restrict, ν_baiTask,
    lawBandit_apply, ENNReal.ofReal_coe_nnreal] at h
  rw [weightedKLInf_def, weightedKLInf_def, iInf_image, iInf_image, h]

/-! ### The value of the game -/

/-- In best arm identification on a convex class `S` of real laws with finite means, with at least
two arms, the value `D(θ, ¬i)` of the pure exploration game is at most `log 2` at every model `θ`
with best arm `i`. -/
theorem answerValue_baiTask_lawBandit_restrict_le_log_two [Nontrivial α]
    (hS : Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S))
    (hS_int : ∀ P ∈ S, Integrable id (P : Measure ℝ))
    (hθ : θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).answerSet i) :
    ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).answerValue θ i ≤
      ENNReal.ofReal (Real.log 2) := by
  classical
  obtain ⟨b, hbi⟩ := exists_ne i
  -- the mixture of weight `1 / 2` of `θ` with `θ` in which the laws of `i` and `b` are swapped
  have hθS := (mem_answerSet_iff.1 hθ).2
  obtain ⟨θ', hθ', hmean, hle⟩ := exists_mixture hS hS_int hθS hθS (Equiv.swap i b) (add_halves 1)
  have hb : lawMean θ' i ≤ lawMean θ' b := by simp [hmean, add_comm]
  rw [IdentTask.answerValue_def]
  refine iSup₂_le fun w hw ↦ ?_
  rw [altCost_baiTask_lawBandit_restrict_eq_biInf hS hS_int ⟨θ, hθ⟩]
  refine (iInf₂_le θ' ⟨⟨b, hbi, hb⟩, fun a _ ↦ hθ' a⟩).trans
    ((IdentTask.cost_le_iSup_klDiv _ hw θ θ').trans (iSup_le fun a ↦ ?_))
  simpa using klDiv_le_klDiv_add_log_inv_mul_of_smul_le (μ := (θ a : Measure ℝ)) (by simp)
    (hle a) (by simp)

/-- In best arm identification on a class `S` of real laws that is compact for the topology of
convergence in distribution and on which the mean is continuous, the value `D(θ, ¬i)` of the pure
exploration game is positive at every model `θ` with best arm `i`. -/
theorem answerValue_baiTask_lawBandit_restrict_pos (hS : IsCompact S)
    (hS_mean : ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)[id]) S)
    (hθ : θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).answerSet i) :
    0 < ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).answerValue θ i := by
  have : Nonempty α := ⟨i⟩
  refine IdentTask.answerValue_pos_of_isCompact _
    (isCompact_setOfPred_exists_lawMean_le_inter_pi hS hS_mean i) ?_ ?_
  · simpa only [IdentTask.ν_restrict, ν_baiTask, lawBandit_apply] using
      image_mono (alt_baiTask_restrict_subset _ _ _ i)
  · simp only [IdentTask.ν_restrict, ν_baiTask, lawBandit_apply]
    rintro ⟨θ', ⟨⟨b, hbi, hb⟩, -⟩, h_eq⟩
    obtain rfl : θ' = θ := funext fun a ↦ ProbabilityMeasure.toMeasure_injective (congr_fun h_eq a)
    exact ((mem_answerSet_iff.1 hθ).1 b hbi).not_ge hb

/-! ### The rate of the designs -/

/-- **The rate of the designs for the best arm on a class of real laws**, a generalization of part
of [EVR26, Note 55, Corollary 9]. Let `S` be a class of real laws with finite means that is convex,
and compact for the topology of convergence in distribution, and on which the mean is continuous. In
best arm identification on the laws of `S`, at every model `θ` with best arm `i`, the rate of the
designs against the alternatives to `i` is the inverse `1 / T*(θ)` of the characteristic time
[GK16]. -/
theorem designRate_baiTask_lawBandit_restrict_eq_inv_charTime (hS : IsCompact S)
    (hS_mean : ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)[id]) S)
    (hS_conv : Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S))
    (hS_int : ∀ P ∈ S, Integrable id (P : Measure ℝ))
    (hθ : θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).answerSet i) :
    designRate (fun a ↦ (θ a : Measure ℝ)) ((fun θ' a ↦ (θ' a : Measure ℝ)) ''
        ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).alt i) =
      ((((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).charTime θ)⁻¹ :
        ℝ≥0∞) := by
  have h := IdentTask.designRate_eq_inv_charTime_of_isCompact
    (task := (baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)) (θ := θ) (i := i)
    (by rw [IdentTask.correct_restrict]
        exact (correct_baiTask_eq_singleton_iff _ _).2 (mem_answerSet_iff.1 hθ).1)
    (isCompact_setOfPred_exists_lawMean_le_inter_pi hS hS_mean i)
  simp only [IdentTask.ν_restrict, ν_baiTask, lawBandit_apply] at h
  exact h (image_mono (alt_baiTask_restrict_subset _ _ _ i)) fun w _ _ ↦
    weightedKLInf_setOfPred_exists_lawMean_le_inter_pi_eq_alt hS_conv hS_int ⟨θ, hθ⟩ θ _

/-- **Experts for the best arm on a class of real laws**, a generalization of part of [EVR26, Note
55, Corollary 9]. Let `S` be a class of real laws with finite means that is convex, and compact for
the topology of convergence in distribution, and on which the mean is continuous. In best arm
identification on the laws of `S`, with at least one arm, some sequence of experts determines `D*`
at every model, for its best arm. -/
theorem exists_isExpert_determinesDesignRate_baiTask_lawBandit_restrict [Nonempty α]
    (hS : IsCompact S)
    (hS_mean : ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)[id]) S)
    (hS_conv : Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S))
    (hS_int : ∀ P ∈ S, Integrable id (P : Measure ℝ)) :
    ∃ (j : ℕ → α) (N : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (N e a)) → ℝ) → ℝ),
      (∀ e, ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).IsExpert
        (j e) (N e) (g e)) ∧
      ∀ (θ : α → ProbabilityMeasure ℝ) (i : α),
        θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).answerSet i →
        ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S)).DeterminesDesignRate
          j N g θ i := by
  obtain ⟨j, N, g, hg, h⟩ := IdentTask.exists_isExpert_determinesDesignRate_of_isCompact
    ((baiTask (lawBandit (α := α)) lawMean).restrict (univ.pi fun _ ↦ S))
  simp only [IdentTask.ν_restrict, ν_baiTask, lawBandit_apply] at h
  exact ⟨j, N, g, hg, fun θ i hθ ↦ h θ i _
    (isCompact_setOfPred_exists_lawMean_le_inter_pi hS hS_mean i)
    (image_mono (alt_baiTask_restrict_subset _ _ _ i)) fun w _ _ ↦
      weightedKLInf_setOfPred_exists_lawMean_le_inter_pi_eq_alt hS_conv hS_int ⟨θ, hθ⟩ θ _⟩

/-! ### The laws on `[0, 1]` -/

/-- **The rate of the designs for the best arm among the laws on `[0, 1]`**, part of [EVR26,
Note 55, Corollary 9]. In best arm identification on the laws on `[0, 1]`, at every model `θ` with
best arm `i`, the rate of the designs against the alternatives to `i` is the inverse `1 / T*(θ)` of
the characteristic time [GK16]. -/
theorem designRate_baiTask_unitIntervalLaws_eq_inv_charTime
    (hθ : θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict
      (univ.pi fun _ ↦ unitIntervalLaws)).answerSet i) :
    designRate (fun a ↦ (θ a : Measure ℝ)) ((fun θ' a ↦ (θ' a : Measure ℝ)) ''
        ((baiTask (lawBandit (α := α)) lawMean).restrict
          (univ.pi fun _ ↦ unitIntervalLaws)).alt i) =
      ((((baiTask (lawBandit (α := α)) lawMean).restrict
        (univ.pi fun _ ↦ unitIntervalLaws)).charTime θ)⁻¹ : ℝ≥0∞) :=
  designRate_baiTask_lawBandit_restrict_eq_inv_charTime isCompact_unitIntervalLaws
    continuousOn_integral_id_unitIntervalLaws convex_image_toMeasure_unitIntervalLaws
    (fun _ ↦ integrable_id_of_mem_unitIntervalLaws) hθ

/-- In best arm identification on the laws on `[0, 1]`, at every model `θ` with best arm `i`, the
rate of the designs against the alternatives to `i` is positive, part of [EVR26, Note 55,
Corollary 9]. -/
theorem designRate_baiTask_unitIntervalLaws_pos
    (hθ : θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict
      (univ.pi fun _ ↦ unitIntervalLaws)).answerSet i) :
    0 < designRate (fun a ↦ (θ a : Measure ℝ)) ((fun θ' a ↦ (θ' a : Measure ℝ)) ''
      ((baiTask (lawBandit (α := α)) lawMean).restrict
        (univ.pi fun _ ↦ unitIntervalLaws)).alt i) := by
  rw [designRate_baiTask_unitIntervalLaws_eq_inv_charTime hθ, EReal.coe_ennreal_pos,
    charTime_baiTask_restrict_eq_inv_answerValue _ _ _ (mem_answerSet_iff.1 hθ).1, inv_inv]
  exact answerValue_baiTask_lawBandit_restrict_pos isCompact_unitIntervalLaws
    continuousOn_integral_id_unitIntervalLaws hθ

/-- In best arm identification on the laws on `[0, 1]`, with at least two arms, at every model `θ`
with best arm `i`, the rate of the designs against the alternatives to `i` is at most `log 2`. That
it is finite is part of [EVR26, Note 55, Corollary 9]. -/
theorem designRate_baiTask_unitIntervalLaws_le_log_two [Nontrivial α]
    (hθ : θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict
      (univ.pi fun _ ↦ unitIntervalLaws)).answerSet i) :
    designRate (fun a ↦ (θ a : Measure ℝ)) ((fun θ' a ↦ (θ' a : Measure ℝ)) ''
      ((baiTask (lawBandit (α := α)) lawMean).restrict
        (univ.pi fun _ ↦ unitIntervalLaws)).alt i) ≤ (Real.log 2 : ℝ) := by
  rw [designRate_baiTask_unitIntervalLaws_eq_inv_charTime hθ,
    charTime_baiTask_restrict_eq_inv_answerValue _ _ _ (mem_answerSet_iff.1 hθ).1, inv_inv]
  refine (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (answerValue_baiTask_lawBandit_restrict_le_log_two convex_image_toMeasure_unitIntervalLaws
      (fun _ ↦ integrable_id_of_mem_unitIntervalLaws) hθ)).trans_eq ?_
  rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg one_le_two)]

/-- **Experts for the best arm among the laws on `[0, 1]`**, part of [EVR26, Note 55, Corollary 9].
In best arm identification on the laws on `[0, 1]`, with at least one arm, some sequence of experts
determines `D*` at every model, for its best arm. -/
theorem exists_isExpert_determinesDesignRate_baiTask_unitIntervalLaws [Nonempty α] :
    ∃ (j : ℕ → α) (N : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (N e a)) → ℝ) → ℝ),
      (∀ e, ((baiTask (lawBandit (α := α)) lawMean).restrict
        (univ.pi fun _ ↦ unitIntervalLaws)).IsExpert (j e) (N e) (g e)) ∧
      ∀ (θ : α → ProbabilityMeasure ℝ) (i : α),
        θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict
          (univ.pi fun _ ↦ unitIntervalLaws)).answerSet i →
        ((baiTask (lawBandit (α := α)) lawMean).restrict
          (univ.pi fun _ ↦ unitIntervalLaws)).DeterminesDesignRate j N g θ i :=
  exists_isExpert_determinesDesignRate_baiTask_lawBandit_restrict isCompact_unitIntervalLaws
    continuousOn_integral_id_unitIntervalLaws convex_image_toMeasure_unitIntervalLaws
    fun _ ↦ integrable_id_of_mem_unitIntervalLaws

end LMLExplore.Identification
