/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.LinearBandit.PhasedElimination.Basic
public import LMLExplore.Data.Finset.RoundRobin
public import LMLExplore.Identification.PhasedElimination
public import LMLExplore.Identification.Task.Transductive.Basic
public import LMLExplore.Probability.Moments.SubGaussian.LeastSquares
import LMLExplore.Algebra.BigOperators.Intervals

/-!
# RAGE: elimination of answers with optimal designs

RAGE (*randomized adaptive gap elimination*) [FJJR19, Algorithm 1] is a fixed-confidence
algorithm for the transductive best-answer task of a linear model
(`LMLExplore.Identification.transductiveTask`): the arm `a` has observations of mean `⟪φ a, θ⟫`
for features `φ : α → E` and an unknown parameter `θ`, and the correct answer is the answer `i`
of largest value `⟪z i, θ⟫` among finitely many answers `z : ι → E`. It is a phased-elimination
algorithm (`phasedElimination`) on the answers. Phase `r` starts with an active set `S_r` of
answers, `S_0` being all the answers, and the tolerance `ε_r = 2⁻¹ ^ (r + 1)`
(`Bandits.PhasedElimination.width`). It takes the design `w S_r` on the arms, of *XY-value*
`ρ(S_r) = max_{i, j ∈ S_r} ‖z i - z j‖²_{V⁺}` for its design operator `V` (`RAGE.xyValue`), and
plays each arm `a` of its support `⌈c_r w(a)⌉` times, where
`c_r = 2 σ² ρ(S_r) log (K (r + 1) (r + 2) / δ) / ε_r²` and `K` is the number of answers
(`Bandits.PhasedElimination.scale`, `RAGE.pulls`). It then computes the least-squares estimate
`θ̂_r` of `θ` from the observations of the phase only (`RAGE.estimate`) and keeps the answers
`i ∈ S_r` with `⟪z j - z i, θ̂_r⟫ < ε_r` for every `j ∈ S_r` (`RAGE.elim`). It stops when at most
one answer is active, and outputs it. The design `w S` is a parameter: an XY-optimal design
minimizes `ρ(S)`, which governs the sample complexity [FJJR19]
(`LMLExplore/Identification/RAGE/SampleComplexity.lean`), while the correctness below holds for
every design whose XY-value is finite, that is, whose design operator has the differences of
the active answers in its range (`RAGE.xyValue_ne_top_iff`).

**Correctness** (the correctness part of [FJJR19, Theorem 2]). Since the pulls of a phase are
fixed when it starts, the observations of a phase are independent given the past, and the
least-squares estimate of the phase in the direction `v = z j - z i`, `i, j ∈ S_r`, exceeds
`⟪v, θ⟫` by at least `ε_r` with probability at most `δ / (K (r + 1) (r + 2))` for σ²-sub-Gaussian
observations, by the fixed-design confidence bound of least squares [LS, (20.2)] and the choice of
`c_r`. Let `i` be the best answer. If at every phase `r` the estimates in the directions
`z j - z i`, `j ∈ S_r`, exceed `⟪z j - z i, θ⟫` by less than `ε_r`, then `i` is never eliminated,
and every answer `j` with gap `Δ_j = ⟪z i - z j, θ⟫ ≥ 2 ε_r` is eliminated at the end of phase
`r`: after the first phase `r` with `2 ε_r` at most the smallest gap, only `i` is active, so RAGE
stops and outputs `i`. A union bound over the phases and the answers shows that this fails with
probability at most `δ`: RAGE is `δ`-correct. It need not be `δ`-PAC in the sense of
`IdentTask.IsDeltaPAC`, which also asks it to stop almost surely: once the best answer is
eliminated, the active set can come down to two answers `j ≠ k` with `z j = z k`, which are then
never eliminated, so that RAGE never stops.

## Main definitions

In the namespace `LMLExplore.Identification.RAGE`:

* `xyValue φ z w S`: the XY-value `max_{i, j ∈ S} ‖z i - z j‖²_{V(w)⁺}` of a design `w`, in
  `ℝ≥0∞`, the G-value (`LMLExplore.gValue`) of the image design on the differences of the answers
  of `S`.
* `pulls`, `feature`: the list of pulls of a phase and the features of its rounds.
* `estimate r S y`: the least-squares estimate of phase `r` with active set `S` from the
  observations `y` of its rounds.
* `elim`: the elimination maps of RAGE.
* `phaseEstimate H r`: the estimate of phase `r` along the histories `H`.

In the namespace `LMLExplore.Identification`:

* `rage φ z w σ2 δ`: RAGE, as an identification algorithm, built with the phased-elimination
  constructor.

## Main statements

* `RAGE.xyValue_le_iff`, `RAGE.xyValue_le_ofReal_iff`, `RAGE.xyValue_ne_top_iff`: the XY-value is
  at most `c` iff the squared norms `invNormSq` of the differences of the answers are; it is at most
  a real `c ≥ 0` iff the differences lie in the range of the design operator with weighted norms at
  most `c`, and it is finite iff they lie in that range.
* `RAGE.mem_activeSet_succ_iff`: the answers kept at the end of phase `r`.
* `RAGE.mem_activeSet_succ_of_forall_inner_sub_lt`,
  `RAGE.inner_sub_lt_two_mul_width_of_mem_activeSet_succ`: if the estimates of phase `r` in the
  directions `z j - z i` exceed `⟪z j - z i, θ⟫` by less than `ε_r`, a best answer `i` is kept
  and every answer kept has gap less than `2 ε_r`.
* `RAGE.two_mul_inner_moorePenroseInverse_mul_log_le_width_sq`: for a design of finite XY-value,
  the sample scale of a phase makes `2 σ² ‖z j - z i‖²_{V⁺} log (K (r + 1) (r + 2) / δ) ≤ ε_r²`
  along its pulls.
* `RAGE.measureReal_width_le_inner_estimate_sub_le`: under the law of the observations of a
  phase, the estimate in the direction `z j - z i` exceeds `⟪z j - z i, θ⟫` by at least `ε_r`
  with probability at most `δ / (K (r + 1) (r + 2))`.
* `RAGE.measure_activeSet_eq_and_width_le_inner_phaseEstimate_sub_le`: the same bound along a
  run, on the event that the active set of phase `r` is `S`.
* `RAGE.activeSet_eq_singleton_and_mem_activeSet`: if the gaps to the answer `i` are at least
  `2 ε_R` and, up to phase `R`, the estimates exceed `⟪z j - z i, θ⟫` by less than `ε_r` while
  `i` is active, then `i` stays active and is the only active answer from phase `R + 1` on.
* `RAGE.measure_exists_mem_activeSet_and_width_le_inner_phaseEstimate_sub_le`: along a run, the
  probability that at some phase `r < R` the answer `i` is active and some estimate in a direction
  `z j - z i` exceeds `⟪z j - z i, θ⟫` by at least `ε_r` is at most `δ`.
* `measureReal_histOutputMeasure_rage_notMem_or_le`: RAGE does not stop, or stops with an answer
  other than the best answer, with probability at most `δ` (the correctness part of
  [FJJR19, Theorem 2]).
* `isDeltaCorrect_rage`: for designs of finite XY-values, RAGE is `δ`-correct for the
  transductive best-answer task of every linear model with σ²-sub-Gaussian observations.

## Implementation notes

[FJJR19] rounds the XY-optimal design with an efficient rounding procedure that loses a factor
`1 + ε` and needs a minimal number of samples; here each arm of the support of the design is
pulled `⌈c_r w(a)⌉` times (`Bandits.PhasedElimination.allocation`, at least once), which pulls
each arm at least `c_r w(a)` times and loses at most the number of support points per phase. The
union bound of [FJJR19] runs over all the pairs of active answers, with
`log (r² K² / δ)` in the sample scale; the correctness only needs the directions from the best
answer, and the sample scale here has `log (K (r + 1) (r + 2) / δ)`. Phases are indexed from `0`,
so that phase `r` here is phase `r + 1` of [FJJR19]. The observations are σ²-sub-Gaussian around
`⟪φ a, θ⟫`, where [FJJR19] takes 1-sub-Gaussian noise.

## References

* [FJJR19] T. Fiez, L. Jain, K. Jamieson and L. Ratliff, *Sequential experimental design for
  transductive linear bandits*, NeurIPS 2019, Algorithm 1 and Theorem 2.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 20.1, equation (20.2).
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real Convexity Filter Topology
open LMLExplore.Bandits (histReward measurable_histReward histReward_history)
open LMLExplore.Bandits.PhasedElimination (width width_pos tendsto_width_atTop scale scale_def
  allocation schedule mem_span_schedule_of_mem_range inner_moorePenroseInverse_designOp_schedule_le)
open scoped ENNReal NNReal InnerProductSpace

namespace LMLExplore.Identification

namespace RAGE

variable {α ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (φ : α → E) (z : ι → E)

/-! ### The XY-value of a design -/

/-- The **XY-value** `max_{i, j ∈ S} ‖z i - z j‖²_{V(w)⁺}` of a design `w` on the arms for the
answers `S`, where `V(w) = ∑_a w a • φ a ⊗ φ a` is the design operator of the image of `w` by the
features: the G-value of this image design on the differences `z i - z j` of the answers of `S`,
which is `∞` if some difference is not in the range of `V(w)`. Least squares on a design that
repeats each arm in proportion to `w` estimates all the differences `⟪z i - z j, θ⟫` with a
variance proportional to at most this value. -/
noncomputable def xyValue (w : StdSimplex ℝ α) (S : Finset ι) : ℝ≥0∞ :=
  gValue ((fun p : ι × ι ↦ z p.1 - z p.2) '' ↑(S ×ˢ S)) (w.map φ)

lemma xyValue_def (w : StdSimplex ℝ α) (S : Finset ι) :
    xyValue φ z w S = gValue ((fun p : ι × ι ↦ z p.1 - z p.2) '' ↑(S ×ˢ S)) (w.map φ) := (rfl)

variable {φ z}

/-- The XY-value of a design is at most `c` iff the squared norm `‖z i - z j‖²_{V(w)⁻¹}` of the
difference of every two answers of `S` is at most `c`. -/
lemma xyValue_le_iff {w : StdSimplex ℝ α} {S : Finset ι} {c : ℝ≥0∞} :
    xyValue φ z w S ≤ c ↔ ∀ i ∈ S, ∀ j ∈ S,
      invNormSq (designOperator (w.map φ) : E →ₗ[ℝ] E) (z i - z j) ≤ c := by
  simp only [xyValue_def, gValue_eq_iSup_invNormSq, iSup₂_le_iff, Set.forall_mem_image,
    coe_product, Set.mem_prod, mem_coe, Prod.forall, and_imp]
  exact ⟨fun h i hi j hj ↦ h i j hi hj, fun h i j hi hj ↦ h i hi j hj⟩

/-- The XY-value of a design is at most `c ≥ 0` iff the difference of every two answers of `S`
lies in the range of the design operator with weighted norm at most `c`. -/
lemma xyValue_le_ofReal_iff {w : StdSimplex ℝ α} {S : Finset ι} {c : ℝ} (hc : 0 ≤ c) :
    xyValue φ z w S ≤ ENNReal.ofReal c ↔ ∀ i ∈ S, ∀ j ∈ S,
      z i - z j ∈ LinearMap.range (designOperator (w.map φ) : E →ₗ[ℝ] E) ∧
        ⟪z i - z j, (designOperator (w.map φ) : E →ₗ[ℝ] E).moorePenroseInverse (z i - z j)⟫_ℝ ≤
          c := by
  simp only [xyValue_def, gValue_le_ofReal_iff hc, Set.forall_mem_image, coe_product,
    Set.mem_prod, mem_coe, Prod.forall, and_imp]
  exact ⟨fun h i hi j hj ↦ h i j hi hj, fun h i j hi hj ↦ h i hi j hj⟩

/-- The XY-value of a design is finite iff the difference of every two answers of `S` lies in the
range of the design operator. -/
lemma xyValue_ne_top_iff {w : StdSimplex ℝ α} {S : Finset ι} :
    xyValue φ z w S ≠ ∞ ↔ ∀ i ∈ S, ∀ j ∈ S,
      z i - z j ∈ LinearMap.range (designOperator (w.map φ) : E →ₗ[ℝ] E) := by
  rw [xyValue_def, gValue_ne_top_iff ((S ×ˢ S).finite_toSet.image _), Set.image_subset_iff,
    coe_product, Set.prod_subset_iff]
  simp only [Set.mem_preimage, SetLike.mem_coe]

/-- For a design of finite XY-value on `S`, the difference of two answers of `S` lies in the range
of the design operator, and its weighted norm is at most the XY-value. -/
lemma mem_range_and_inner_le_toReal_xyValue {w : StdSimplex ℝ α} {S : Finset ι}
    (hw : xyValue φ z w S ≠ ∞) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    z i - z j ∈ LinearMap.range (designOperator (w.map φ) : E →ₗ[ℝ] E) ∧
      ⟪z i - z j, (designOperator (w.map φ) : E →ₗ[ℝ] E).moorePenroseInverse (z i - z j)⟫_ℝ ≤
        (xyValue φ z w S).toReal :=
  (xyValue_le_ofReal_iff ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal hw).ge i hi j hj

/-! ### The phases of RAGE -/

variable (φ z) [Fintype ι] (w : Finset ι → StdSimplex ℝ α) (σ2 : ℝ≥0) (δ : ℝ)

variable [Fintype α]

/-- The **pulls of phase `r`** of RAGE with active set `S`: the arms of the support of the design
`w S`, each arm `a` repeated `⌈c_r w(a)⌉` times, and at least once, for the sample scale
`c_r = 2 σ² ρ(S) log (K (r + 1) (r + 2) / δ) / ε_r²` (`Bandits.PhasedElimination.scale`), where
`ρ(S)` is the XY-value of the design `w S`, `K` the number of answers and `ε_r = 2⁻¹ ^ (r + 1)` the
tolerance of the phase. -/
noncomputable def pulls (r : ℕ) (S : Finset ι) : List α :=
  schedule (allocation (scale (xyValue φ z (w S) S).toReal (Fintype.card ι) σ2 δ r) (w S))

lemma pulls_def (r : ℕ) (S : Finset ι) : pulls φ z w σ2 δ r S =
    schedule (allocation (scale (xyValue φ z (w S) S).toReal (Fintype.card ι) σ2 δ r) (w S)) :=
  (rfl)

variable [Nonempty α]

/-- The feature of the arm of position `s` of phase `r` with active set `S`. -/
noncomputable def feature (r : ℕ) (S : Finset ι) (s : ℕ) : E :=
  φ ((pulls φ z w σ2 δ r S).getD s (Classical.arbitrary α))

/-- The **estimate of phase `r`** of RAGE with active set `S`: the unregularized least-squares
estimate of the parameter from the observations `y s` of the positions `s` of the phase. -/
noncomputable def estimate (r : ℕ) (S : Finset ι) (y : ℕ → ℝ) : E :=
  leastSquaresEstimate 0 (feature φ z w σ2 δ r S) y (pulls φ z w σ2 δ r S).length

lemma feature_def (r : ℕ) (S : Finset ι) (s : ℕ) :
    feature φ z w σ2 δ r S s = φ ((pulls φ z w σ2 δ r S).getD s (Classical.arbitrary α)) := (rfl)

lemma estimate_def (r : ℕ) (S : Finset ι) (y : ℕ → ℝ) :
    estimate φ z w σ2 δ r S y =
      leastSquaresEstimate 0 (feature φ z w σ2 δ r S) y (pulls φ z w σ2 δ r S).length := (rfl)

variable {φ z w σ2 δ} in
/-- The estimate of a phase only depends on the observations of its rounds. -/
lemma estimate_congr {r : ℕ} {S : Finset ι} {y y' : ℕ → ℝ}
    (h : ∀ s < (pulls φ z w σ2 δ r S).length, y s = y' s) :
    estimate φ z w σ2 δ r S y = estimate φ z w σ2 δ r S y' := by
  rw [estimate_def, estimate_def, leastSquaresEstimate_congr (fun _ _ ↦ rfl) h]

/-- The estimate of a phase is linear in the observations: its inner product with `v` is
`∑_s y s ⟪v, V⁺ x s⟫` for the features `x s` of the rounds of the phase. -/
lemma inner_estimate (v : E) (r : ℕ) (S : Finset ι) (y : ℕ → ℝ) :
    ⟪v, estimate φ z w σ2 δ r S y⟫_ℝ = ∑ s ∈ range (pulls φ z w σ2 δ r S).length,
      y s * ⟪v, (designOp 0 (feature φ z w σ2 δ r S) (pulls φ z w σ2 δ r S).length :
        E →ₗ[ℝ] E).moorePenroseInverse (feature φ z w σ2 δ r S s)⟫_ℝ := by
  rw [estimate_def, leastSquaresEstimate_eq_sum, zero_smul, inner_sum]
  simp only [inner_smul_right]

/-- The inner product of a vector with the estimate of a phase depends measurably on the
observations. -/
lemma measurable_inner_estimate (v : E) (r : ℕ) (S : Finset ι) :
    Measurable fun y : ℕ → ℝ ↦ ⟪v, estimate φ z w σ2 δ r S y⟫_ℝ := by
  simp only [inner_estimate]
  exact Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).mul_const _

open Classical in
/-- The **elimination maps** of RAGE: at the end of phase `r` with active set `S` and history `h`,
keep the answers `i ∈ S` with `⟪z j - z i, θ̂_r⟫ < ε_r` for every `j ∈ S`, where `θ̂_r` is the
estimate of the phase from the feedbacks of its rounds, the last rounds of `h`. -/
noncomputable def elim (r : ℕ) (S : Finset ι) (h : Σ m, Hist Unit α ℝ m) : Finset ι :=
  {i ∈ S | ∀ j ∈ S, ⟪z j - z i, estimate φ z w σ2 δ r S
    (fun s ↦ histReward h.2 (h.1 - (pulls φ z w σ2 δ r S).length + s))⟫_ℝ < width r}

open Classical in
lemma elim_def (r : ℕ) (S : Finset ι) (h : Σ m, Hist Unit α ℝ m) :
    elim φ z w σ2 δ r S h = {i ∈ S | ∀ j ∈ S, ⟪z j - z i, estimate φ z w σ2 δ r S
      (fun s ↦ histReward h.2 (h.1 - (pulls φ z w σ2 δ r S).length + s))⟫_ℝ < width r} := (rfl)

variable {φ z w σ2 δ} {r : ℕ} {S : Finset ι} {h : Σ m, Hist Unit α ℝ m} {i : ι}

@[simp]
lemma mem_elim_iff : i ∈ elim φ z w σ2 δ r S h ↔ i ∈ S ∧ ∀ j ∈ S, ⟪z j - z i,
    estimate φ z w σ2 δ r S
      (fun s ↦ histReward h.2 (h.1 - (pulls φ z w σ2 δ r S).length + s))⟫_ℝ < width r := by
  classical
  rw [elim_def, mem_filter]

lemma elim_subset : elim φ z w σ2 δ r S h ⊆ S := fun _ hi ↦ (mem_elim_iff.1 hi).1

variable (φ z w σ2 δ) in
/-- The elimination maps of RAGE are measurable. -/
lemma measurable_elim [MeasurableSpace α] (r : ℕ) (S : Finset ι) :
    Measurable (elim φ z w σ2 δ r S) := by
  refine measurable_finset_iff.2 fun i ↦ measurable_sigma fun m ↦ ?_
  simp only [Function.comp_def, mem_elim_iff]
  exact measurable_const.and (Measurable.forall fun j ↦ measurable_const.imp
    (measurableSet_setOfPred.1 (measurableSet_lt
      ((measurable_inner_estimate φ z w σ2 δ _ r S).comp (Measurable.of_eval fun s ↦
        (measurable_pi_apply _).comp (measurable_histReward m)))
      measurable_const)))

/-! ### Concentration of the estimate of a phase -/

/-- **The sample scale of a phase.** Let the design `w S` have finite XY-value on `S`. For two
answers `i, j ∈ S`, the weighted norm `‖z j - z i‖²_{V⁺}` along the pulls of phase `r` with active
set `S`, where `V` is the design operator of their features, satisfies
`2 σ² ‖z j - z i‖²_{V⁺} log (K (r + 1) (r + 2) / δ) ≤ ε_r²`, where `K` is the number of answers. -/
lemma two_mul_inner_moorePenroseInverse_mul_log_le_width_sq (hw : xyValue φ z (w S) S ≠ ∞)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    2 * σ2 * ⟪z j - z i, (designOp 0 (feature φ z w σ2 δ r S) (pulls φ z w σ2 δ r S).length :
        E →ₗ[ℝ] E).moorePenroseInverse (z j - z i)⟫_ℝ *
      log (Fintype.card ι * ((r + 1) * (r + 2)) / δ) ≤ width r ^ 2 := by
  have hq : 0 ≤ ⟪z j - z i, (designOp 0 (feature φ z w σ2 δ r S) (pulls φ z w σ2 δ r S).length :
      E →ₗ[ℝ] E).moorePenroseInverse (z j - z i)⟫_ℝ := by
    simpa only [RCLike.re_to_real] using (isPositive_designOp ContinuousLinearMap.isPositive_zero
      _ _).toLinearMap.moorePenroseInverse.inner_nonneg_right (z j - z i)
  have hε := width_pos r
  -- if `z j = z i`, `σ² = 0` or the logarithm is nonpositive, the left-hand side is nonpositive
  rcases eq_or_ne (z j - z i) 0 with hv0 | hv0
  · simp only [hv0, inner_zero_left, mul_zero, zero_mul]
    positivity
  rcases eq_or_ne σ2 0 with hσ0 | hσ2
  · simp only [hσ0, NNReal.coe_zero, mul_zero, zero_mul]
    positivity
  rcases le_or_gt (log (Fintype.card ι * ((r + 1) * (r + 2)) / δ)) 0 with hΛ | hΛ
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hΛ).trans (by positivity)
  obtain ⟨hvr, hvρ⟩ := mem_range_and_inner_le_toReal_xyValue hw hj hi
  have hρ : 0 < (xyValue φ z (w S) S).toReal := by
    refine lt_of_lt_of_le ?_ hvρ
    simpa only [RCLike.re_to_real] using
      (isPositive_designOperator _).toLinearMap.re_inner_moorePenroseInverse_apply_pos hvr hv0
  have hσ : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ2)
  have hc : 0 < scale (xyValue φ z (w S) S).toReal (Fintype.card ι) σ2 δ r := by
    rw [scale_def]
    positivity
  -- along the pulls, `‖z j - z i‖²_{V⁺} ≤ ρ(S) / c_r`, and `c_r` is chosen so that
  -- `2 σ² (ρ(S) / c_r) log (K (r + 1) (r + 2) / δ) = ε_r²`
  calc _ ≤ 2 * σ2 * ((xyValue φ z (w S) S).toReal /
          scale (xyValue φ z (w S) S).toReal (Fintype.card ι) σ2 δ r) *
        log (Fintype.card ι * ((r + 1) * (r + 2)) / δ) := by
        gcongr
        exact (inner_moorePenroseInverse_designOp_schedule_le hc (w S) (Classical.arbitrary α)
          hvr).trans (div_le_div_of_nonneg_right hvρ hc.le)
    _ = width r ^ 2 := by
        rw [scale_def]
        generalize log (Fintype.card ι * ((r + 1) * (r + 2)) / δ) = Λ at hΛ ⊢
        field_simp

/-- **Concentration of the estimate of a phase.** Let the observations of each arm `a`
be σ²-sub-Gaussian around `⟪φ a, θ⟫` under `ν a`, with `σ² ≠ 0` and `δ > 0`, and let the design
`w S` have finite XY-value on `S`. For two answers `i, j ∈ S`, under the law of independent
observations `y k ∼ ν a_k` of the pulls `a_k` of phase `r` with active set `S`, the estimate of
the phase exceeds `⟪z j - z i, θ⟫` by at least `ε_r` in the direction `z j - z i` with
probability at most `δ / (K (r + 1) (r + 2))`, where `K` is the number of answers. -/
theorem measureReal_width_le_inner_estimate_sub_le [MeasurableSpace α] {ν : Kernel α ℝ}
    [IsMarkovKernel ν] {θ : E} (hν : ∀ a, HasSubgaussianMGF (fun y ↦ y - ⟪φ a, θ⟫_ℝ) σ2 (ν a))
    (hσ2 : σ2 ≠ 0) (hδ : 0 < δ) (r : ℕ) (hw : xyValue φ z (w S) S ≠ ∞) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) :
    (Measure.pi fun k : Fin (pulls φ z w σ2 δ r S).length ↦ ν (pulls φ z w σ2 δ r S)[k]).real
      {y | width r ≤ ⟪z j - z i, estimate φ z w σ2 δ r S
        (fun s ↦ if hs : s < (pulls φ z w σ2 δ r S).length then y ⟨s, hs⟩ else 0) - θ⟫_ℝ} ≤
      δ / (Fintype.card ι * ((r + 1) * (r + 2))) := by
  set L := (pulls φ z w σ2 δ r S).length
  set x := feature φ z w σ2 δ r S
  set v := z j - z i
  set K : ℝ := Fintype.card ι * ((r + 1) * (r + 2))
  have hK : 0 < K := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    positivity
  -- if `v = 0`, the event is empty
  rcases eq_or_ne v 0 with hv0 | hv0
  · have hempty : {y : Fin L → ℝ | width r ≤ ⟪v, estimate φ z w σ2 δ r S
        (fun s ↦ if hs : s < L then y ⟨s, hs⟩ else 0) - θ⟫_ℝ} = ∅ := by
      ext y
      simp [hv0, (width_pos r).not_ge]
    rw [hempty, measureReal_empty]
    positivity
  -- Step 1: `v` is in the span of the features of the phase, and the threshold of the confidence
  -- bound of least squares is at most `ε_r`
  have hspan : v ∈ Submodule.span ℝ (x '' Set.Iio L) :=
    mem_span_schedule_of_mem_range _ (w S) (Classical.arbitrary α)
      (mem_range_and_inner_le_toReal_xyValue hw hj hi).1
  have hthr : √(2 * σ2 * ⟪v, (designOp 0 x L : E →ₗ[ℝ] E).moorePenroseInverse v⟫_ℝ *
      log (1 / (δ / K))) ≤ width r := by
    rw [one_div_div]
    exact (Real.sqrt_le_sqrt (two_mul_inner_moorePenroseInverse_mul_log_le_width_sq hw hi
      hj)).trans_eq (Real.sqrt_sq (width_pos r).le)
  -- Step 2: the confidence bound of least squares for the independent observations of the phase
  refine le_trans (measureReal_mono fun y hy ↦ ?_)
    (measureReal_sqrt_le_inner_leastSquaresEstimate_sub_le_pi (μ := fun k : Fin L ↦
      ν (pulls φ z w σ2 δ r S)[k]) (x := x) (fun s ↦ ?_) hσ2 hspan hv0 (div_pos hδ hK))
  · rw [Set.mem_ofPred_eq] at hy ⊢
    rw [estimate_def] at hy
    exact hthr.trans hy
  · have hx : x s = φ (pulls φ z w σ2 δ r S)[s] := by
      simp only [x, feature_def, List.getD_eq_getElem _ _ s.isLt, Fin.getElem_fin]
    rw [hx]
    exact hν _

/-! ### The elimination argument along a trajectory -/

open PhasedElimination

variable [DecidableEq ι] {H : ℕ → Σ m, Hist Unit α ℝ m} {R : ℕ} {θ : E}

variable (φ z w σ2 δ) in
/-- The **estimate of phase `r`** of RAGE along the histories `H`: the estimate of the phase from
the feedbacks of its rounds, the last rounds of the history at its end. -/
noncomputable def phaseEstimate (H : ℕ → Σ m, Hist Unit α ℝ m) (r : ℕ) : E :=
  estimate φ z w σ2 δ r (activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r) fun s ↦
    histReward (H (phaseStart univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1))).2
      ((H (phaseStart univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1))).1 -
        (pulls φ z w σ2 δ r (activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r)).length + s)

variable (φ z w σ2 δ) in
lemma phaseEstimate_def (H : ℕ → Σ m, Hist Unit α ℝ m) (r : ℕ) :
    phaseEstimate φ z w σ2 δ H r =
      estimate φ z w σ2 δ r (activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r) fun s ↦
        histReward (H (phaseStart univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1))).2
          ((H (phaseStart univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1))).1 -
            (pulls φ z w σ2 δ r
              (activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r)).length + s) := (rfl)

/-- Along a trajectory, the estimate of phase `r` is the estimate of the phase from the
observations of its rounds. -/
lemma phaseEstimate_sigmaHistory {Ω : Type*} (O : ℕ → Ω → Unit) (X : ℕ → Ω → α)
    (Y : ℕ → Ω → ℝ) (ω : Ω) (r : ℕ) :
    phaseEstimate φ z w σ2 δ (fun m ↦ sigmaHistory O X Y m ω) r =
      estimate φ z w σ2 δ r
        (activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r)
        fun s ↦ Y (phaseStart univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ)
          (fun m ↦ sigmaHistory O X Y m ω) r + s) ω := by
  rw [phaseEstimate_def]
  refine estimate_congr fun s hs ↦ ?_
  simp only [phaseStart_succ, fst_sigmaHistory, Nat.add_sub_cancel]
  -- the history part of `sigmaHistory O X Y n ω` is `history O X Y n ω`
  exact histReward_history (by rw [phaseStart_succ]; omega) ω

/-- At the end of phase `r`, RAGE keeps the answers `i` active in phase `r` with
`⟪z j - z i, θ̂_r⟫ < ε_r` for every answer `j` active in phase `r`. -/
lemma mem_activeSet_succ_iff :
    i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1) ↔
      i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r ∧
        ∀ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r,
          ⟪z j - z i, phaseEstimate φ z w σ2 δ H r⟫_ℝ < width r := by
  rw [activeSet_succ, inter_eq_right.2 elim_subset, mem_elim_iff, phaseEstimate_def]

/-- **The best answer is kept** while the estimates are accurate. Let `i` be a best answer for the
parameter `θ`, active in phase `r`. If the estimate of phase `r` exceeds `⟪z j - z i, θ⟫` by less
than `ε_r` in the direction `z j - z i` of every active answer `j`, then `i` is active in phase
`r + 1`. -/
lemma mem_activeSet_succ_of_forall_inner_sub_lt (hi : ∀ j, ⟪z j, θ⟫_ℝ ≤ ⟪z i, θ⟫_ℝ)
    (hir : i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r)
    (hacc : ∀ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r,
      ⟪z j - z i, phaseEstimate φ z w σ2 δ H r - θ⟫_ℝ < width r) :
    i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1) := by
  refine mem_activeSet_succ_iff.2 ⟨hir, fun j hj ↦ ?_⟩
  have h := hacc j hj
  simp only [inner_sub_left, inner_sub_right] at h ⊢
  linarith [hi j]

/-- **The answers kept have small gaps** while the estimates are accurate. Let the answer `i` be
active in phase `r`, and let the estimate of phase `r` exceed `⟪z j - z i, θ⟫` by less than `ε_r`
in the direction `z j - z i` of every active answer `j`. Then every answer `j` active in phase
`r + 1` has `⟪z i - z j, θ⟫ < 2 ε_r`. -/
lemma inner_sub_lt_two_mul_width_of_mem_activeSet_succ
    (hir : i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r)
    (hacc : ∀ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r,
      ⟪z j - z i, phaseEstimate φ z w σ2 δ H r - θ⟫_ℝ < width r) {j : ι}
    (hj : j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1)) :
    ⟪z i - z j, θ⟫_ℝ < 2 * width r := by
  obtain ⟨hjr, hkeep⟩ := mem_activeSet_succ_iff.1 hj
  have h1 := hkeep i hir
  have h2 := hacc j hjr
  simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
  linarith

/-- A single active answer is never eliminated: if the active set of phase `r` is `{i}`, so is the
active set of every later phase. -/
lemma activeSet_eq_singleton_of_le
    (h : activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r = {i}) {r' : ℕ} (hr : r ≤ r') :
    activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r' = {i} := by
  induction r', hr using Nat.le_induction with
  | base => exact h
  | succ r' _ ih =>
    refine Subset.antisymm (ih ▸ activeSet_succ_subset r') (singleton_subset_iff.2 ?_)
    refine mem_activeSet_succ_iff.2 ⟨ih ▸ mem_singleton_self i, fun j hj ↦ ?_⟩
    rw [ih, mem_singleton] at hj
    simp [hj, width_pos]

/-- **Only the best answer is left.** Let `i` be an answer whose gap `⟪z i - z j, θ⟫` to every
other answer `j` is at least `2 ε_R`. If at every phase `r ≤ R` in which `i` is active, the
estimate of the phase exceeds `⟪z j - z i, θ⟫` by less than `ε_r` in the direction `z j - z i` of
every active answer `j`, then `i` is the only active answer from phase `R + 1` on, and it is active
in every phase. -/
theorem activeSet_eq_singleton_and_mem_activeSet (hgap : ∀ j ≠ i, 2 * width R ≤ ⟪z i - z j, θ⟫_ℝ)
    (hacc : ∀ r ≤ R, i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r →
      ∀ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r,
        ⟪z j - z i, phaseEstimate φ z w σ2 δ H r - θ⟫_ℝ < width r) :
    (∀ r, R + 1 ≤ r → activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r = {i}) ∧
      ∀ r, i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r := by
  have hbest (j : ι) : ⟪z j, θ⟫_ℝ ≤ ⟪z i, θ⟫_ℝ := by
    rcases eq_or_ne j i with rfl | hji
    · exact le_rfl
    · have h := hgap j hji
      rw [inner_sub_left] at h
      linarith [width_pos R]
  -- Step 1: `i` is active in the phases `r ≤ R + 1`.
  have hmem (r : ℕ) (hr : r ≤ R + 1) :
      i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r := by
    induction r with
    | zero => rw [activeSet_zero]; exact mem_univ i
    | succ r ih =>
      have ih := ih (by omega)
      exact mem_activeSet_succ_of_forall_inner_sub_lt hbest ih (hacc r (by omega) ih)
  -- Step 2: only `i` is active in phase `R + 1`, and then in every later phase.
  have hsingle : activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (R + 1) = {i} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hmem (R + 1) le_rfl, fun j hj ↦ ?_⟩
    by_contra hji
    exact (inner_sub_lt_two_mul_width_of_mem_activeSet_succ (hmem R (by omega))
      (hacc R le_rfl (hmem R (by omega))) hj).not_ge (hgap j hji)
  refine ⟨fun r hr ↦ activeSet_eq_singleton_of_le hsingle hr, fun r ↦ ?_⟩
  rcases le_or_gt r (R + 1) with hr | hr
  · exact hmem r hr
  · rw [activeSet_eq_singleton_of_le hsingle hr.le]
    exact mem_singleton_self i

/-! ### The elimination argument along a run -/

section Run

variable [MeasurableSpace α] [MeasurableSingletonClass α] {ν : Kernel α ℝ} [IsMarkovKernel ν]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α}
  {Y : ℕ → Ω → ℝ}

/-- **Concentration of the estimate of a phase along a run.** Let RAGE run against the stochastic
bandit `Environment.bandit ν` whose observations of each arm `a` are σ²-sub-Gaussian around
`⟪φ a, θ⟫`, with `σ² ≠ 0` and `δ > 0`, and let the design `w S` have finite XY-value on `S`. For
two answers `i, j ∈ S`, the probability that the active set of phase `r` is `S` and that the
estimate of the phase exceeds `⟪z j - z i, θ⟫` by at least `ε_r` in the direction `z j - z i` is
at most the probability that the active set of phase `r` is `S` times
`δ / (K (r + 1) (r + 2))`. -/
theorem measure_activeSet_eq_and_width_le_inner_phaseEstimate_sub_le [IsFiniteMeasure P]
    (hseq : IsAlgEnvSeq O X Y
      (samplingRule univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (measurable_elim φ z w σ2 δ))
      (Environment.bandit ν) P)
    (hν : ∀ a, HasSubgaussianMGF (fun y ↦ y - ⟪φ a, θ⟫_ℝ) σ2 (ν a)) (hσ2 : σ2 ≠ 0) (hδ : 0 < δ)
    (r : ℕ) {S : Finset ι} (hw : xyValue φ z (w S) S ≠ ∞) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    P {ω | activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ)
        (fun m ↦ sigmaHistory O X Y m ω) r = S ∧
      width r ≤ ⟪z j - z i, phaseEstimate φ z w σ2 δ (fun m ↦ sigmaHistory O X Y m ω) r - θ⟫_ℝ} ≤
      P {ω | activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ)
        (fun m ↦ sigmaHistory O X Y m ω) r = S} *
        ENNReal.ofReal (δ / (Fintype.card ι * ((r + 1) * (r + 2)))) := by
  set A := {ω | activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ)
    (fun m ↦ sigmaHistory O X Y m ω) r = S}
  set L := (pulls φ z w σ2 δ r S).length
  set Yv : Ω → Fin L → ℝ := fun ω k ↦ Y (phaseStart univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ)
    (fun m ↦ sigmaHistory O X Y m ω) r + k) ω
  set B : Set (Fin L → ℝ) := {y | width r ≤ ⟪z j - z i,
    estimate φ z w σ2 δ r S (fun s ↦ if hs : s < L then y ⟨s, hs⟩ else 0) - θ⟫_ℝ}
  -- on `A`, the estimate of phase `r` is the estimate from the observations `Yv` of the phase
  have hsub : {ω | activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ)
      (fun m ↦ sigmaHistory O X Y m ω) r = S ∧
      width r ≤ ⟪z j - z i, phaseEstimate φ z w σ2 δ (fun m ↦ sigmaHistory O X Y m ω) r - θ⟫_ℝ} ⊆
      A ∩ Yv ⁻¹' B := by
    rintro ω ⟨hA, hle⟩
    refine ⟨hA, ?_⟩
    rw [phaseEstimate_sigmaHistory, hA] at hle
    rw [Set.mem_preimage, Set.mem_ofPred_eq, estimate_congr fun s hs ↦ ?_]
    · exact hle
    · simp [Yv, L, hs]
  rcases eq_or_ne (P A) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact (measure_mono_null (hsub.trans Set.inter_subset_left) h0).le
  -- the observations of phase `r` given `A` are independent with laws `ν a_k`
  have hA : MeasurableSet A := measurable_activeSet (measurable_elim φ z w σ2 δ)
    (fun m ↦ measurable_sigmaHistory hseq.measurable_obs hseq.measurable_action
      hseq.measurable_feedback m) r (measurableSet_singleton S)
  have hlaw := hasLaw_pi_feedback_phaseStart_add_cond hseq r MeasurableSet.univ S
    (by rwa [Set.univ_inter])
  rw [Set.univ_inter] at hlaw
  calc P _ ≤ P (A ∩ Yv ⁻¹' B) := measure_mono hsub
    _ = P[Yv ⁻¹' B | A] * P A := (cond_mul_eq_inter hA _ P).symm
    _ ≤ (Measure.pi fun k : Fin L ↦ ν (pulls φ z w σ2 δ r S)[k]) B * P A := by
        gcongr
        rw [← hlaw.map_eq]
        exact Measure.le_map_apply hlaw.aemeasurable B
    _ ≤ P A * ENNReal.ofReal (δ / (Fintype.card ι * ((r + 1) * (r + 2)))) := by
        rw [mul_comm]
        gcongr
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal
          (measureReal_width_le_inner_estimate_sub_le hν hσ2 hδ r hw hi hj)

/-- **The estimates are accurate with high probability.** Let RAGE run against the stochastic
bandit `Environment.bandit ν` whose observations of each arm `a` are σ²-sub-Gaussian around
`⟪φ a, θ⟫`, with `σ² ≠ 0` and `δ > 0`, and let the designs `w S` of the active sets `S ∋ i` have
finite XY-values. Then the probability that for some phase `r < R` the answer `i` is active and
the estimate of the phase exceeds `⟪z j - z i, θ⟫` by at least `ε_r` in the direction
`z j - z i` of some active answer `j` is at most `δ`. -/
theorem measure_exists_mem_activeSet_and_width_le_inner_phaseEstimate_sub_le
    [IsProbabilityMeasure P]
    (hseq : IsAlgEnvSeq O X Y
      (samplingRule univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (measurable_elim φ z w σ2 δ))
      (Environment.bandit ν) P)
    (hν : ∀ a, HasSubgaussianMGF (fun y ↦ y - ⟪φ a, θ⟫_ℝ) σ2 (ν a)) (hσ2 : σ2 ≠ 0) (hδ : 0 < δ)
    (hw : ∀ S, i ∈ S → xyValue φ z (w S) S ≠ ∞) (R : ℕ) :
    P {ω | ∃ r < R,
      i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r ∧
      ∃ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r,
        width r ≤
          ⟪z j - z i, phaseEstimate φ z w σ2 δ (fun m ↦ sigmaHistory O X Y m ω) r - θ⟫_ℝ} ≤
      ENNReal.ofReal δ := by
  set A : ℕ → Finset ι → Set Ω := fun r S ↦ {ω | activeSet univ (pulls φ z w σ2 δ)
    (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r = S}
  set F : ℕ → Finset ι → ι → Set Ω := fun r S j ↦ {ω | activeSet univ (pulls φ z w σ2 δ)
    (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r = S ∧
      width r ≤ ⟪z j - z i, phaseEstimate φ z w σ2 δ (fun m ↦ sigmaHistory O X Y m ω) r - θ⟫_ℝ}
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  -- Step 1: the active sets of a phase partition the space
  have hsum (r : ℕ) : ∑ S : Finset ι, P (A r S) = 1 := by
    have h := sum_measure_preimage_singleton (μ := P) univ (f := fun ω ↦ activeSet univ
      (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r) fun S _ ↦
      measurable_activeSet (measurable_elim φ z w σ2 δ) (fun m ↦ measurable_sigmaHistory
        hseq.measurable_obs hseq.measurable_action hseq.measurable_feedback m) r
        (measurableSet_singleton S)
    rw [coe_univ, Set.preimage_univ, measure_univ] at h
    exact h
  -- Step 2: the union bound over the active answers `j` of an active set `S ∋ i`
  have hS (r : ℕ) (S : Finset ι) (hiS : i ∈ S) :
      ∑ j ∈ S, P (F r S j) ≤ P (A r S) * ENNReal.ofReal (δ * (((r : ℝ) + 1) * (r + 2))⁻¹) := by
    calc ∑ j ∈ S, P (F r S j)
        ≤ ∑ j ∈ S, P (A r S) * ENNReal.ofReal (δ / (Fintype.card ι * ((r + 1) * (r + 2)))) :=
          sum_le_sum fun j hj ↦ measure_activeSet_eq_and_width_le_inner_phaseEstimate_sub_le
            hseq hν hσ2 hδ r (hw S hiS) hiS hj
      _ = P (A r S) * ENNReal.ofReal (#S * (δ / (Fintype.card ι * ((r + 1) * (r + 2))))) := by
          rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
          ring
      _ ≤ P (A r S) * ENNReal.ofReal (δ * (((r : ℝ) + 1) * (r + 2))⁻¹) := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
          calc (#S : ℝ) * (δ / (Fintype.card ι * ((r + 1) * (r + 2))))
              ≤ Fintype.card ι * (δ / (Fintype.card ι * ((r + 1) * (r + 2)))) := by
                gcongr
                exact card_le_univ S
            _ = δ * (((r : ℝ) + 1) * (r + 2))⁻¹ := by
                field_simp
  -- Step 3: the union bound over the phases and the active sets
  have hsub : {ω | ∃ r < R,
      i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r ∧
      ∃ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (fun m ↦ sigmaHistory O X Y m ω) r,
        width r ≤
          ⟪z j - z i, phaseEstimate φ z w σ2 δ (fun m ↦ sigmaHistory O X Y m ω) r - θ⟫_ℝ} ⊆
      ⋃ r ∈ range R, ⋃ S ∈ ({S | i ∈ S} : Finset (Finset ι)), ⋃ j ∈ S, F r S j := by
    rintro ω ⟨r, hr, hi, j, hj, hle⟩
    simp only [Set.mem_iUnion, mem_range, mem_filter_univ]
    exact ⟨r, hr, _, hi, j, hj, rfl, hle⟩
  calc P _ ≤ P (⋃ r ∈ range R, ⋃ S ∈ ({S | i ∈ S} : Finset (Finset ι)), ⋃ j ∈ S, F r S j) :=
        measure_mono hsub
    _ ≤ ∑ r ∈ range R, ∑ S ∈ ({S | i ∈ S} : Finset (Finset ι)), ∑ j ∈ S, P (F r S j) := by
        refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun r _ ↦ ?_)
        exact (measure_biUnion_finset_le _ _).trans
          (sum_le_sum fun S _ ↦ measure_biUnion_finset_le _ _)
    _ ≤ ∑ r ∈ range R, ∑ S : Finset ι,
          P (A r S) * ENNReal.ofReal (δ * (((r : ℝ) + 1) * (r + 2))⁻¹) := by
        refine sum_le_sum fun r _ ↦ ?_
        refine (sum_le_sum fun S hS' ↦ hS r S ((mem_filter_univ S).1 hS')).trans ?_
        exact sum_le_sum_of_subset (subset_univ _)
    _ = ENNReal.ofReal (∑ r ∈ range R, δ * (((r : ℝ) + 1) * (r + 2))⁻¹) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [← sum_mul, hsum, one_mul]
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_sum]
        exact mul_le_of_le_one_right hδ.le (sum_range_inv_add_one_mul_add_two_le_one R)

end Run

end RAGE

/-! ### RAGE -/

open PhasedElimination RAGE

variable {α ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] (φ : α → E) (z : ι → E) (w : Finset ι → StdSimplex ℝ α) (σ2 : ℝ≥0)
  (δ : ℝ)

/-- **RAGE** [FJJR19, Algorithm 1] for the features `φ`, the answers `z`, the designs `w`, the
variance proxy `σ2` and the confidence level `δ`: the phased-elimination algorithm on the answers
with initial active set `univ`, whose phase `r` with active set `S` pulls the arms of the design
`w S`, each `⌈c_r w(a)⌉` times (`RAGE.pulls`), and then eliminates the answers `i ∈ S` with
`⟪z j - z i, θ̂_r⟫ ≥ ε_r` for some `j ∈ S` (`RAGE.elim`). It stops when at most one answer is
active, and then outputs it. -/
noncomputable def rage : IdentAlg Unit α ℝ ι :=
  phasedElimination univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (measurable_elim φ z w σ2 δ)
    (roundRobinOn · 0)

lemma rage_def : rage φ z w σ2 δ = phasedElimination univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ)
    (measurable_elim φ z w σ2 δ) (roundRobinOn · 0) := (rfl)

@[simp]
lemma alg_rage : (rage φ z w σ2 δ).alg =
    samplingRule univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (measurable_elim φ z w σ2 δ) := by
  rw [rage_def, alg_phasedElimination]


variable [MeasurableSingletonClass α] [MeasurableSingletonClass ι]

/-- **RAGE is correct with high probability** (the correctness part of [FJJR19, Theorem 2]). Let
the observations of each arm `a` be σ²-sub-Gaussian around `⟪φ a, θ⟫` under `ν a`, with `σ² ≠ 0`
and `δ > 0`, let `i` be the unique best answer, `⟪z j, θ⟫ < ⟪z i, θ⟫` for every answer `j ≠ i`,
and let the designs `w S` of the sets `S ∋ i` of answers have finite XY-values. Then RAGE does not
stop, or stops with an answer other than `i`, with probability at most `δ`. -/
theorem measureReal_histOutputMeasure_rage_notMem_or_le {ν : Kernel α ℝ} [IsMarkovKernel ν]
    {θ : E} (hν : ∀ a, HasSubgaussianMGF (fun y ↦ y - ⟪φ a, θ⟫_ℝ) σ2 (ν a)) (hσ2 : σ2 ≠ 0)
    (hδ : 0 < δ) {i : ι} (hw : ∀ S, i ∈ S → xyValue φ z (w S) S ≠ ∞)
    (hi : ∀ j ≠ i, ⟪z j, θ⟫_ℝ < ⟪z i, θ⟫_ℝ) :
    (histOutputMeasure (rage φ z w σ2 δ) (Environment.bandit ν)).real
      {p | p.1 ∉ (rage φ z w σ2 δ).stopSet ∨ p.2 ∉ ({i} : Set ι)} ≤ δ := by
  -- Step 1: a phase `R` with `2 ε_R` at most every gap
  obtain ⟨R, hR⟩ : ∃ R, ∀ j ≠ i, 2 * width R ≤ ⟪z i - z j, θ⟫_ℝ := by
    have hlim : Tendsto (fun R ↦ 2 * width R) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_width_atTop.const_mul 2
    have hev : ∀ᶠ R in atTop, ∀ j ≠ i, 2 * width R ≤ ⟪z i - z j, θ⟫_ℝ := by
      refine eventually_all.2 fun j ↦ ?_
      by_cases hji : j = i
      · exact .of_forall fun _ h ↦ absurd hji h
      · have hpos : 0 < ⟪z i - z j, θ⟫_ℝ := by
          rw [inner_sub_left]
          linarith [hi j hji]
        filter_upwards [(tendsto_order.1 hlim).2 _ hpos] with R hR _ using hR.le
    exact hev.exists
  -- Step 2: the bound in the canonical model of the sampling rule
  set alg := samplingRule univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) (measurable_elim φ z w σ2 δ)
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hP : IsProbabilityMeasure (trajMeasure alg (Environment.bandit ν)) :=
    inferInstanceAs (IsProbabilityMeasure (trajMeasure _ _))
  refine le_trans ?_ (ENNReal.toReal_le_of_le_ofReal hδ.le
    (measure_exists_mem_activeSet_and_width_le_inner_phaseEstimate_sub_le hseq hν hσ2 hδ hw
      (R + 1)))
  rw [rage_def, phasedElimination_def]
  refine (measureReal_histOutputMeasure_ofStop_deterministic_notMem_or_le hseq
    (measurableSet_singleton i)).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun ω hω ↦ ?_))
  -- Step 3: on the event where the estimates are accurate, only `i` is active from phase `R + 1`
  -- on, so RAGE stops with the answer `i`
  by_contra h_good
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_good
  obtain ⟨h_single, h_act⟩ := activeSet_eq_singleton_and_mem_activeSet hR
    fun r hr hir j hj ↦ h_good r (Nat.lt_succ_of_le hr) hir j hj
  obtain ⟨t, h_stop⟩ := exists_stopRule_truncHist_of_card_activeSet_le_one
    ⟨R + 1, by rw [h_single _ le_rfl, card_singleton]⟩
  rcases hω with h_never | ⟨n, h_stop', h_wrong⟩
  exacts [h_never t h_stop, h_wrong (out_activeSet_finalPhase_truncHist_eq
    (out := fun S ↦ roundRobinOn S 0) (fun _ hS ↦ roundRobinOn_mem hS 0) h_stop' h_act)]

/-- **RAGE is `δ`-correct** for transductive best-answer identification (the correctness part of
[FJJR19, Theorem 2]). Let
the observations of each arm `a` under each model `θ` be σ²-sub-Gaussian around `⟪φ a, θ⟫` under
`ν θ a`, with `σ² ≠ 0` and `δ > 0`, and let every design `w S` have finite XY-value on `S`. Then on
every model with a unique best answer, RAGE stops and outputs the best answer with probability at
least `1 - δ`. -/
theorem isDeltaCorrect_rage {ν : E → Kernel α ℝ} [∀ θ, IsMarkovKernel (ν θ)]
    (hν : ∀ θ a, HasSubgaussianMGF (fun y ↦ y - ⟪φ a, θ⟫_ℝ) σ2 (ν θ a)) (hσ2 : σ2 ≠ 0)
    (hw : ∀ S, xyValue φ z (w S) S ≠ ∞) (hδ : 0 < δ) :
    (transductiveTask ν z).IsDeltaCorrect (rage φ z w σ2 δ) δ := by
  refine IdentTask.isDeltaCorrect_iff.2 fun θ hθ ↦ ?_
  rw [M_baiTask] at hθ
  obtain ⟨i, hi⟩ := hθ
  simp only [ν_baiTask, (correct_baiTask_eq_singleton_iff ν (fun θ i ↦ ⟪z i, θ⟫_ℝ)).2 hi]
  exact measureReal_histOutputMeasure_rage_notMem_or_le φ z w σ2 δ (hν θ) hσ2 hδ
    (fun S _ ↦ hw S) hi

end LMLExplore.Identification
