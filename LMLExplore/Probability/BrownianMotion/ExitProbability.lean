/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.BrownianMotion.WienerMeasure
import LMLExplore.Probability.BrownianMotion.Maximum
import LMLExplore.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# The probability that a Brownian motion leaves a closed set

Let `K` be a set of real numbers, `T` a set of times and `m` a real number. The *exit probability*
`ProbabilityTheory.BrownianReal.exitProb K T m` is the probability that a Brownian motion started at
`m` is outside `K` at some time of `T`. For a closed set `K`, and any set `T` of times, it is the
probability of the event `∃ u ∈ T, m + B u ∉ K` for every real Brownian motion `B`, on any
probability space. The probability that `|B|` exceeds `b` before the time `1` is
`exitProb (Icc (-b) b) (Iic 1) 0`.

We prove the Markov property of the exit probabilities at a fixed time: the mean of the exit
probability at the point `m + y`, for a Gaussian `y` of variance `s`, is the exit probability for
the times `s + u`, `u ∈ T`. We also prove that the probability that `|B|` exceeds `b` at some time
of a compact set is a continuous function of `b`, and that an exit at the times of a set is
detected, up to a small probability, by any set of times that is close enough to it.

## Main definitions

* `ProbabilityTheory.BrownianReal.exitProb K T m`: the probability that a Brownian motion started at
  `m` is outside `K` at some time of `T`.

## Main statements

* `ProbabilityTheory.IsBrownianReal.measureReal_exists_add_notMem`: for a closed set `K`, it is the
  probability that `m + B` is outside `K` at some time of `T`, for every Brownian motion `B`.
* `ProbabilityTheory.BrownianReal.measurable_exitProb_Iic`: for a closed set `K`, the exit
  probability before the time `t` is a measurable function of `t` and of the starting point.
* `ProbabilityTheory.BrownianReal.exitProb_Iic_le_of_closedBall_subset`: if `K` contains
  `[m - b, m + b]`, `b > 0`, the exit probability at the times `u ≤ s` is at most `3 s² / b⁴`.
* `ProbabilityTheory.BrownianReal.integral_exitProb_add`: the Markov property at a fixed time, for a
  closed set `K`.
* `ProbabilityTheory.BrownianReal.continuous_exitProb_Icc_neg`: continuity in `b` of the exit
  probability of `[-b, b]` from `0`, for a compact set of times that contains a time other than `0`.
* `ProbabilityTheory.BrownianReal.exists_pos_forall_exitProb_le_add`: approximation by the times of
  a set close to `T`, for a closed set `K`.

## Implementation notes

The exit probability is defined with Wiener measure on `C(ℝ≥0, ℝ)`, so it does not depend on a
Brownian motion or on its probability space. There the event is open for a closed set `K`, whatever
the set `T` of times.

The continuity in `b` is the absence of atoms of the maximum of `|B|`, see
`LMLExplore/Probability/BrownianMotion/Maximum.lean`.

The definition and the statements are adapted from
`EValuesResearch/ForLMLExplore/Probability/BrownianMotion/ExitProbability.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has them for the intervals `[-b, b]` and a
given Brownian motion.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

namespace BrownianReal

variable {K K' : Set ℝ} {T T' : Set ℝ≥0} {m : ℝ}

/-- The probability that a Brownian motion started at `m` is outside `K` at some time of `T`: the
Wiener measure of the set of the paths `w` such that `m + w u ∉ K` for some `u ∈ T`. For a closed
set `K`, it is this probability for every real Brownian motion, see
`ProbabilityTheory.IsBrownianReal.measureReal_exists_add_notMem`. -/
noncomputable def exitProb (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) : ℝ :=
  wienerMeasure.real {w | ∃ u ∈ T, m + w u ∉ K}

/-- The exit probability is the Wiener measure of the set of the paths `w` such that `m + w u ∉ K`
for some `u ∈ T`. -/
lemma exitProb_def (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) :
    exitProb K T m = wienerMeasure.real {w | ∃ u ∈ T, m + w u ∉ K} := (rfl)

/-! ### Elementary properties -/

/-- The exit probability is nonnegative. -/
lemma exitProb_nonneg (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) : 0 ≤ exitProb K T m :=
  measureReal_nonneg

/-- The exit probability is at most `1`. -/
lemma exitProb_le_one (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) : exitProb K T m ≤ 1 :=
  measureReal_le_one

/-- The norm of the exit probability is at most `1`. -/
lemma norm_exitProb_le_one (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) : ‖exitProb K T m‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (exitProb_nonneg K T m)]
  exact exitProb_le_one K T m

/-- The exit probability for an empty set of times is `0`. -/
@[simp]
lemma exitProb_empty (K : Set ℝ) (m : ℝ) : exitProb K ∅ m = 0 := by
  simp [exitProb]

/-- The probability of leaving the whole line is `0`. -/
@[simp]
lemma exitProb_univ (T : Set ℝ≥0) (m : ℝ) : exitProb univ T m = 0 := by
  simp [exitProb]

/-- The probability of being outside `K` at one given time `u` is that of a Gaussian variable of
mean `m` and variance `u`. -/
lemma exitProb_singleton (hK : MeasurableSet K) (u : ℝ≥0) (m : ℝ) :
    exitProb K {u} m = (gaussianReal m u).real Kᶜ := by
  have h := gaussianReal_const_add (hasLaw_eval_wienerMeasure u) m
  rw [zero_add] at h
  simp only [exitProb, mem_singleton_iff, exists_eq_left]
  exact h.measureReal_eq hK.compl

/-- The exit probability is antitone in the set to leave and monotone in the set of times. -/
@[gcongr]
lemma exitProb_mono (hK : K' ⊆ K) (hT : T ⊆ T') (m : ℝ) : exitProb K T m ≤ exitProb K' T' m :=
  measureReal_mono fun _ ⟨u, hu, h⟩ ↦ ⟨u, hT hu, fun h' ↦ h (hK h')⟩

/-- A Brownian motion started at a point of `K` is almost surely in `K` at the time `0`. -/
lemma exitProb_Iic_zero_of_mem (hm : m ∈ K) : exitProb K (Iic 0) m = 0 := by
  have h : exitProb {m} (Iic 0) m = 0 := by
    rw [← bot_eq_zero, Iic_bot, bot_eq_zero, exitProb_singleton (measurableSet_singleton m)]
    simp [measureReal_def]
  exact ((exitProb_mono (singleton_subset_iff.2 hm) subset_rfl m).trans_eq h).antisymm
    (exitProb_nonneg _ _ _)

/-- The exit probability at the times of a union is at most the sum of the exit probabilities. -/
lemma exitProb_union_le (K : Set ℝ) (T T' : Set ℝ≥0) (m : ℝ) :
    exitProb K (T ∪ T') m ≤ exitProb K T m + exitProb K T' m := by
  simp only [exitProb, mem_union, or_and_right, exists_or, ofPred_or]
  exact measureReal_union_le _ _

/-- Moving the starting point by `x` is moving the set by `-x`. -/
lemma exitProb_const_add (K : Set ℝ) (T : Set ℝ≥0) (x m : ℝ) :
    exitProb K T (x + m) = exitProb ((x + ·) ⁻¹' K) T m := by
  simp only [exitProb, mem_preimage, add_assoc]

/-- If `K` contains the `δ`-thickening of `K'`, the exit probability of `K` from a point `z` at a
distance less than `δ` of `m` is at most the exit probability of `K'` from `m`. -/
lemma exitProb_le_exitProb_of_thickening_subset {δ z : ℝ} (hK : Metric.thickening δ K' ⊆ K)
    (hz : z ∈ Metric.ball m δ) (T : Set ℝ≥0) : exitProb K T z ≤ exitProb K' T m := by
  rw [← sub_add_cancel z m, exitProb_const_add]
  gcongr
  refine fun y hy ↦ hK (Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩)
  simpa [Real.dist_eq] using hz

/-- A Brownian motion started outside `K` is outside `K` at the time `0`. -/
lemma exitProb_eq_one (h0 : 0 ∈ T) (hm : m ∉ K) : exitProb K T m = 1 := by
  have h : {w : C(ℝ≥0, ℝ) | ∃ u ∈ T, m + w u ∉ K} =ᵐ[wienerMeasure] univ :=
    eventuallyEqSet_univ.2 (ae_eval_zero_wienerMeasure.mono fun w hw ↦
      ⟨0, h0, by rwa [hw, add_zero]⟩)
  rw [exitProb, measureReal_congr h, probReal_univ]

/-- A Brownian motion started in `K` is in `K` at the time `0`, so this time can be removed. -/
lemma exitProb_insert_zero (hm : m ∈ K) (T : Set ℝ≥0) :
    exitProb K (insert 0 T) m = exitProb K T m := by
  refine measureReal_congr (ae_eval_zero_wienerMeasure.mono fun w hw ↦ ?_)
  simp [hw, hm]

/-! ### Measurability in the starting point and Markov property -/

/-- The set of the pairs of a starting point and of a path that leave a closed set at a time of `T`
is open. -/
private lemma isOpen_exists_notMem (hK : IsClosed K) (T : Set ℝ≥0) :
    IsOpen {p : ℝ × C(ℝ≥0, ℝ) | ∃ u ∈ T, p.1 + p.2 u ∉ K} := by
  have h : {p : ℝ × C(ℝ≥0, ℝ) | ∃ u ∈ T, p.1 + p.2 u ∉ K} =
      ⋃ u ∈ T, {p | p.1 + p.2 u ∉ K} := by
    ext p
    simp
  rw [h]
  exact isOpen_biUnion fun u _ ↦ hK.isOpen_compl.preimage (by fun_prop)

/-- The set of the paths that leave a closed set at a time of `T`, when they are started at `m`, is
measurable. -/
private lemma measurableSet_exists_notMem (hK : IsClosed K) (T : Set ℝ≥0) (m : ℝ) :
    MeasurableSet {w : C(ℝ≥0, ℝ) | ∃ u ∈ T, m + w u ∉ K} :=
  ((isOpen_exists_notMem hK T).preimage (Continuous.prodMk_right m)).measurableSet

/-- The exit probability of a closed set is a measurable function of the starting point. -/
@[fun_prop]
lemma measurable_exitProb (hK : IsClosed K) (T : Set ℝ≥0) : Measurable (exitProb K T) :=
  (measurable_measure_prodMk_left (isOpen_exists_notMem hK T).measurableSet).ennreal_toReal

/-- The exit probability of a closed set is a locally integrable function of the starting point. -/
lemma locallyIntegrable_exitProb (hK : IsClosed K) (T : Set ℝ≥0) :
    LocallyIntegrable (exitProb K T) :=
  (memLp_top_of_bound (measurable_exitProb hK T).aestronglyMeasurable 1
    (.of_forall (norm_exitProb_le_one K T))).locallyIntegrable le_top

/-- The exit probability of a closed set at the times `u ≤ t` is a measurable function of the pair
of `t` and of the starting point. -/
lemma measurable_exitProb_Iic (hK : IsClosed K) :
    Measurable fun p : ℝ≥0 × ℝ ↦ exitProb K (Iic p.1) p.2 := by
  -- the times `u ≤ t` are the times `t * v`, `v ≤ 1`, and `w (t * v)` is continuous in `(t, w)`
  have h (p : ℝ≥0 × ℝ) : {w : C(ℝ≥0, ℝ) | ∃ u ∈ Iic p.1, p.2 + w u ∉ K} =
      Prod.mk p ⁻¹' ⋃ v ∈ Iic (1 : ℝ≥0),
        {q : (ℝ≥0 × ℝ) × C(ℝ≥0, ℝ) | q.1.2 + q.2 (q.1.1 * v) ∉ K} := by
    ext w
    simp only [mem_Iic, mem_ofPred_eq, preimage_iUnion, mem_iUnion, mem_preimage, exists_prop]
    refine ⟨fun ⟨u, hu, hw⟩ ↦ ⟨u / p.1, div_le_one_of_le₀ hu zero_le, ?_⟩,
      fun ⟨v, hv, hw⟩ ↦ ⟨p.1 * v, mul_le_of_le_one_right' hv, hw⟩⟩
    rwa [mul_div_cancel_of_imp' fun h0 ↦ nonpos_iff_eq_zero.1 (hu.trans_eq h0)]
  simp only [exitProb, h]
  exact (measurable_measure_prodMk_left (isOpen_biUnion fun v _ ↦
    hK.isOpen_compl.preimage (by fun_prop)).measurableSet).ennreal_toReal

/-- **Markov property of the exit probabilities at a fixed time.** For a closed set `K`, the mean of
the exit probability at the times of `T`, for a Brownian motion started at `m + y` with `y` Gaussian
of variance `s`, is the exit probability at the times `s + u`, `u ∈ T`. -/
theorem integral_exitProb_add (hK : IsClosed K) (T : Set ℝ≥0) (s : ℝ≥0) (m : ℝ) :
    ∫ y, exitProb K T (m + y) ∂gaussianReal 0 s = exitProb K ((s + ·) '' T) m := by
  have hE : MeasurableSet {p : ℝ × C(ℝ≥0, ℝ) | ∃ u ∈ T, m + p.1 + p.2 u ∉ K} :=
    ((isOpen_exists_notMem hK T).preimage
      (f := fun p : ℝ × C(ℝ≥0, ℝ) ↦ (m + p.1, p.2)) (by fun_prop)).measurableSet
  -- the path at the times `s + u` is the sum of its value at `s` and of the path after `s`
  have h : exitProb K ((s + ·) '' T) m =
      ((gaussianReal 0 s).prod wienerMeasure).real {p | ∃ u ∈ T, m + p.1 + p.2 u ∉ K} := by
    rw [← (hasLaw_prodMk_shift_wienerMeasure s).measureReal_eq hE]
    simp [exitProb, add_assoc]
  rw [h, measureReal_def, Measure.prod_apply hE]
  exact integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (.of_forall fun _ ↦ measure_lt_top _ _)

/-! ### Exit in a short time -/

/-- If `K` contains the interval `[m - b, m + b]`, `b > 0`, a Brownian motion started at `m` is
outside `K` at some time `u ≤ s` with probability at most `3 s² / b⁴`. -/
lemma exitProb_Iic_le_of_closedBall_subset {b : ℝ} (hb : 0 < b) (hK : Metric.closedBall m b ⊆ K)
    (s : ℝ≥0) : exitProb K (Iic s) m ≤ 3 * s ^ 2 / b ^ 4 := by
  have hW := isPreBrownianReal_eval_wienerMeasure.isFilteredPreBrownianReal_natural
    fun t ↦ (ContinuousMap.measurable_eval t).stronglyMeasurable
  lift b to ℝ≥0 using hb.le
  let A : Set C(ℝ≥0, ℝ) := {w | (b : ℝ≥0∞) ≤ ⨆ t ≤ s, ‖w t‖ₑ}
  have hA : {w : C(ℝ≥0, ℝ) | ∃ u ∈ Iic s, m + w u ∉ K} ⊆ A := by
    intro w ⟨u, hu, hw⟩
    have h1 : (b : ℝ) < ‖w u‖ := by
      by_contra! h
      exact hw (hK (by simpa using h))
    exact (ENNReal.coe_le_coe.2 h1.le).trans
      (le_iSup₂ (f := fun t (_ : t ≤ s) ↦ ‖w t‖ₑ) u hu)
  have h4 : ∫ w, ‖w s‖ ^ (4 : ℝ) ∂wienerMeasure = 3 * s ^ 2 := by
    have h := (hasLaw_eval_wienerMeasure s).integral_comp (f := fun y ↦ (y - 0) ^ 4) (by fun_prop)
    rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal] at h
    simpa only [Function.comp_def, sub_zero, Real.norm_eq_abs, Real.rpow_ofNat,
      Even.pow_abs (by decide : Even 4)] using h
  -- Doob's maximal inequality for the fourth moment
  have h : (b : ℝ≥0∞) ^ (4 : ℝ) * wienerMeasure A ≤ ENNReal.ofReal (3 * s ^ 2) := by
    have hL := hW.memLp_eval s (p := ENNReal.ofReal 4) ENNReal.ofReal_ne_top
    refine (hW.martingale.rpow_mul_measure_le_iSup_eNorm_le_setIntegral
      (.of_forall fun w t _ ↦ w.continuous.continuousWithinAt) b (by norm_num) hL).trans
        (ENNReal.ofReal_le_ofReal (h4 ▸ setIntegral_le_integral ?_ (.of_forall fun w ↦ ?_)))
    · simpa using hL.integrable_norm_rpow (by simp) ENNReal.ofReal_ne_top
    · positivity
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((mul_le_mul_right (measure_mono hA) _).trans h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at h'
  rw [le_div_iff₀' (by positivity)]
  exact_mod_cast h'

/-! ### Approximation -/

/-- Leaving a closed set at a time of `S` is detected by the times of any set `T` that is close
enough to `S`: for every `η > 0`, there is `δ > 0` such that, if every time of `S` is at a distance
at most `δ` of a time of `T`, the exit probability at the times of `S` is at most the one at the
times of `T` plus `η`. -/
lemma exists_pos_forall_exitProb_le_add (hK : IsClosed K) (S : Set ℝ≥0) (m : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ T : Set ℝ≥0, (∀ u ∈ S, ∃ v ∈ T, dist v u ≤ δ) →
      exitProb K S m ≤ exitProb K T m + η := by
  -- the paths that are outside `K` on an interval of radius `1 / (n + 1)` around a time of `S`
  let E (n : ℕ) : Set C(ℝ≥0, ℝ) :=
    {w | ∃ u ∈ S, ∀ v, dist v u ≤ 1 / ((n : ℝ) + 1) → m + w v ∉ K}
  have hE : Monotone E := fun n n' hn w ⟨u, hu, h⟩ ↦
    ⟨u, hu, fun v hv ↦ h v (hv.trans (Nat.one_div_le_one_div hn))⟩
  have hsub : {w : C(ℝ≥0, ℝ) | ∃ u ∈ S, m + w u ∉ K} ⊆ ⋃ n, E n := by
    intro w ⟨u, hu, h⟩
    have ho : IsOpen {v | m + w v ∉ K} := hK.isOpen_compl.preimage (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho u h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact mem_iUnion.2 ⟨n, u, hu, fun v hv ↦ hball (Metric.mem_ball.2 (hv.trans_lt hn))⟩
  have hlim : Tendsto (fun n ↦ wienerMeasure.real (E n)) atTop
      (𝓝 (wienerMeasure.real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hE)
  have hlt : exitProb K S m - η < wienerMeasure.real (⋃ n, E n) :=
    (sub_lt_self _ hη).trans_le (measureReal_mono hsub)
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hlt).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun T hT ↦ (sub_lt_iff_lt_add.1 hn).le.trans ?_⟩
  gcongr
  refine measureReal_mono fun w ⟨u, hu, h⟩ ↦ ?_
  obtain ⟨v, hv, hvu⟩ := hT u hu
  exact ⟨v, hv, h v hvu⟩

/-- **Continuity in the bounds of the interval.** For a compact set `T` of times that contains a
time other than `0`, the probability that `|w|` exceeds `b` at some time of `T`, for a Brownian
motion `w` started at `0`, is a continuous function of `b`. -/
theorem continuous_exitProb_Icc_neg (hT : IsCompact T) {t : ℝ≥0} (ht : t ∈ T) (ht0 : t ≠ 0) :
    Continuous fun b ↦ exitProb (Icc (-b) b) T 0 := by
  have hW := isBrownianReal_eval_wienerMeasure
  let M : C(ℝ≥0, ℝ) → ℝ := fun w ↦ ⨆ u : T, |w u|
  have hM : AEMeasurable M wienerMeasure := hW.aemeasurable_iSup_abs hT
  have := (Measure.isProbabilityMeasure_map_iff hM).2 inferInstance
  have : NullSingletonClass (wienerMeasure.map M) :=
    ⟨fun b ↦ hW.map_iSup_abs_absolutelyContinuous hT ht ht0 (measure_singleton b)⟩
  have h (b : ℝ) : exitProb (Icc (-b) b) T 0 = 1 - cdf (wienerMeasure.map M) b := by
    have : Nonempty T := ⟨⟨t, ht⟩⟩
    have h1 : {w : C(ℝ≥0, ℝ) | ∃ u ∈ T, 0 + w u ∉ Icc (-b) b} = {w | b < M w} := by
      ext w
      have hbdd : BddAbove (range fun u : T ↦ |w u|) := by
        rw [← image_eq_range (fun u ↦ |w u|)]
        exact hT.bddAbove_image (by fun_prop)
      simp only [M, mem_ofPred_eq, lt_ciSup_iff hbdd, Subtype.exists, exists_prop, zero_add,
        mem_Icc, ← abs_le, not_le]
    rw [exitProb, h1, (hasLaw_map hM).measureReal_eq (p := (b < ·)) measurableSet_Ioi,
      cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic, Ioi_def]
  simp only [h]
  exact continuous_const.sub (Measure.continuous_cdf_of_noAtoms _)

end BrownianReal

/-! ### Exit probabilities of a Brownian motion -/

open BrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : Set ℝ}

/-- For a Brownian motion `B` and a closed set `K`, the probability that `m + B` is outside `K` at
some time of `T` is `BrownianReal.exitProb K T m`. -/
theorem IsBrownianReal.measureReal_exists_add_notMem (hB : IsBrownianReal B P) (hK : IsClosed K)
    (T : Set ℝ≥0) (m : ℝ) : P.real {ω | ∃ u ∈ T, m + B u ω ∉ K} = exitProb K T m := by
  obtain ⟨F, hF, hFB⟩ := hB.exists_hasLaw_wienerMeasure
  rw [exitProb_def, ← hF.measureReal_eq (measurableSet_exists_notMem hK T m)]
  refine measureReal_congr ?_
  filter_upwards [hFB] with ω hω
  simp only [hω]

/-- For a Brownian motion `B`, the probability that `|B|` exceeds `b` at some time of `T` is
the exit probability of the interval `[-b, b]` from the starting point `0`. -/
theorem IsBrownianReal.measureReal_exists_lt_abs (hB : IsBrownianReal B P) (T : Set ℝ≥0) (b : ℝ) :
    P.real {ω | ∃ u ∈ T, b < |B u ω|} = exitProb (Icc (-b) b) T 0 := by
  rw [← hB.measureReal_exists_add_notMem isClosed_Icc]
  simp only [zero_add, mem_Icc, ← abs_le, not_le]

end ProbabilityTheory
