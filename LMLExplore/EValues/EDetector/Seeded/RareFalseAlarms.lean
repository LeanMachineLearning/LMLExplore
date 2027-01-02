/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.Seeded.Delay
import LMLExplore.EValues.EDetector.Seeded.ExponentialTail
import LMLExplore.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Long windows in which an alarm with a large average run length is rare

Let `T` be an alarm that reads the observations and auxiliary variables of law `π`, with a finite
delay of Pollak for the pre-change laws `P ∈ S₁` and the post-change law `Q`. If its robust average
run length is larger than `n / ε`, then for every `P ∈ S₁` there is a time `k` after which false
alarms are rare during `n` observations: `ℙ(T ≤ k + n | T > k) ≤ ε` without a change. If moreover
the sets of small `P`-measure have a small `Q`-measure, uniformly over `P ∈ S₁`, such a time `k` can
be chosen at most `K` and with `ℙ(T > k) ≥ c > 0`, for `K` and `c` that do not depend on `P`.

Given that there is no alarm before `k`, the past satisfies two conditions with a probability
bounded from below: from this past, the mean delay under `Q` is small, and a false alarm in the next
`n` observations has a small probability under `P`. These are the conditions on a guess of
`ProbabilityTheory.mul_one_sub_div_sub_log_two_le_mul_guessRate_of_appendSeq`, which bounds from
below the best rate of a guessing scheme [EVR26, Note 61, Steps 2 and 3 of the proof of Theorem 5].

## Main statements

* `ProbabilityTheory.exists_forall_exists_le_measure_lt_and_cond_le`: the time `k ≤ K` at which
  there is no alarm yet with probability at least `c` and after which false alarms are rare.
* `ProbabilityTheory.one_sub_mul_measure_lt_le_prod_pi`: the probability that the past before `k`
  satisfies the two conditions.

## Implementation notes

The statements are adapted from
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/RareFalseAlarms.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`. There, for an average run length at least
`b`, the conditional probability of a false alarm is at most `2 n / b`, and the two conditions on
the past are bounds by `(1 + ε) D` and by `8 n / (ε b)`. Here the conditional probability is at most
any number larger than `n / b`, and the bounds `D'` and `ρ` of the two conditions are arbitrary.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {𝓖 : Filtration ℕ m𝓢}
  {π : Measure 𝓢} {S₁ : Set (Measure 𝓧)} {P Q : Measure 𝓧} {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}

/-- **After some bounded time, false alarms are rare in a long window.** Let `T` be a stopping time
of `𝓖.prod Filtration.piLT`, for auxiliary variables of law `π` and a filtration `𝓖` of these
variables. Let `S₁` be a set of probability measures, and let `Q` be a probability measure such that
the sets of small `P`-measure have a small `Q`-measure, uniformly over `P ∈ S₁`. Suppose that the
delay of Pollak of `T` is finite, and that its robust average run length is larger than `n / ε`.
Then there are `K` and `c ≠ 0` such that, for every `P ∈ S₁`, some `k ≤ K` has `ℙ(T > k) ≥ c` and
`ℙ(T ≤ k + n | T > k) ≤ ε`, without a change. -/
theorem exists_forall_exists_le_measure_lt_and_cond_le [IsProbabilityMeasure π]
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hQ : ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S₁, ∀ s, MeasurableSet s → P s ≤ δ → Q s ≤ ε)
    (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) (hD : seededPollakDelay T π S₁ Q ≠ ∞)
    {n : ℕ} {ε : ℝ≥0∞} (hn : n / ε < robustARL T (image2 Measure.prod {π} (iidNull S₁))) :
    ∃ K : ℕ, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ P ∈ S₁, ∃ k ≤ K,
      c ≤ π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | (k : WithTop ℕ) < T ω} ∧
      (π.prod (Measure.infinitePi fun _ : ℕ ↦ P))[
        {ω | T ω ≤ (k + n : ℕ)} | {ω | (k : WithTop ℕ) < T ω}] ≤ ε := by
  have hTm : Measurable T := hT.measurable'
  -- after any time `k` without an alarm, the mean of `T - k` is at most `B`, uniformly over `S₁`
  obtain ⟨B, hB, hres⟩ := exists_lintegral_toENNReal_sub_le_mul hS₁ hQ hT hD
  set b := robustARL T (image2 Measure.prod {π} (iidNull S₁))
  have hc : (b - n / ε) / B ≠ 0 := ENNReal.div_ne_zero.2 ⟨(tsub_pos_of_lt hn).ne', hB⟩
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hB hc)
  refine ⟨K, (b - n / ε) / B, hc, fun P hP ↦ ?_⟩
  have := hS₁ P hP
  have hb : b ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) :=
    robustARL_le (mem_image2_of_mem rfl (infinitePi_mem_iidNull hP))
  obtain ⟨k, hk, hle⟩ := exists_cond_le_and_lintegral_toENNReal_le_add hTm.aemeasurable
    (μ := π.prod (Measure.infinitePi fun _ : ℕ ↦ P)) (by simpa using hn.trans_le hb)
  have hck : (b - n / ε) / B ≤
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | (k : WithTop ℕ) < T ω} := by
    refine ENNReal.div_le_of_le_mul' (tsub_le_iff_left.2 ((hb.trans hle).trans ?_))
    grw [hres P hP k]
    simp
  refine ⟨k, ?_, hck, hk⟩
  -- the probability of `k < T` is at most `B / (k + 1)`, so `k` is bounded
  have h1 : (b - n / ε) / B ≤ B / (k + 1) := by
    refine hck.trans ((measure_natCast_lt_le_lintegral_toENNReal_div hTm.aemeasurable k).trans ?_)
    gcongr
    simpa using (hres P hP 0).trans (mul_le_of_le_one_right' prob_le_one)
  have h2 : (k : ℝ≥0∞) + 1 ≤ B / ((b - n / ε) / B) := by
    have hctop := ne_top_of_le_ne_top (ENNReal.div_ne_top hB (by simp)) h1
    rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))] at h1
    rwa [ENNReal.le_div_iff_mul_le (.inl hc) (.inl hctop), mul_comm]
  exact_mod_cast (le_self_add.trans h2).trans hK.le

/-- **Good pasts are likely.** Let `T` be a stopping time of `𝓖.prod Filtration.piLT`, for auxiliary
variables of finite law `π` and a filtration `𝓖` of these variables. Let `P` and `Q` be probability
measures, and suppose that the delay of Pollak of `T` for a change from `P` to `Q` is at most `D`
and that `ℙ(T ≤ k + n | T > k) ≤ ε` without a change. Consider the pasts, made of the auxiliary
variables and of the first `k` observations, after which the mean of `(T - k)⁺` is at most `D'` if
the next observations have law `Q`, and `T ≤ k + n` has probability at most `ρ` if they have law
`P`. Their probability is at least `1 - (D / D' + ε / ρ)`, truncated at `0`, times that of
`T > k`. -/
theorem one_sub_mul_measure_lt_le_prod_pi [IsFiniteMeasure π] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) {D D' ε ρ : ℝ≥0∞}
    (hD : seededPollakDelay T π {P} Q ≤ D) {k n : ℕ}
    (hε : (π.prod (Measure.infinitePi fun _ : ℕ ↦ P))[
      {ω | T ω ≤ (k + n : ℕ)} | {ω | (k : WithTop ℕ) < T ω}] ≤ ε) :
    (1 - (D / D' + ε / ρ)) *
        π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | (k : WithTop ℕ) < T ω} ≤
      (π.prod (Measure.pi fun _ : Fin k ↦ P)) {h |
        ∫⁻ y, (ENat.toENNReal (T (h.1, appendSeq h.2 y)) - k)
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ D' ∧
        Measure.infinitePi (fun _ : ℕ ↦ P)
          {y | T (h.1, appendSeq h.2 y) ≤ ((k + n : ℕ) : WithTop ℕ)} ≤ ρ} := by
  have hTm : Measurable T := hT.measurable'
  set μ := π.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  set A : Set (𝓢 × (ℕ → 𝓧)) := {ω | (k : WithTop ℕ) < T ω}
  have hA : MeasurableSet[𝓖.prod Filtration.piLT k] A := hT.measurableSet_gt k
  have hφ : MeasurePreserving (Prod.map id (initSeg k)) μ
      (π.prod (Measure.pi fun _ : Fin k ↦ P)) :=
    (MeasurePreserving.id π).prod (measurePreserving_initSeg (fun _ ↦ P) k)
  -- the conditional mean of the delay and the conditional probability of a false alarm
  set d : 𝓢 × (Fin k → 𝓧) → ℝ≥0∞ := fun h ↦
    ∫⁻ y, (ENat.toENNReal (T (h.1, appendSeq h.2 y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  set r : 𝓢 × (Fin k → 𝓧) → ℝ≥0∞ := fun h ↦ Measure.infinitePi (fun _ : ℕ ↦ P)
    {y | T (h.1, appendSeq h.2 y) ≤ ((k + n : ℕ) : WithTop ℕ)}
  have hd : Measurable d := by fun_prop
  have hr : Measurable r := by
    have h1 : Measurable fun p : (𝓢 × (Fin k → 𝓧)) × (ℕ → 𝓧) ↦ T (p.1.1, appendSeq p.1.2 p.2) := by
      fun_prop
    exact measurable_measure_prodMk_left (measurableSet_le h1 measurable_const)
  -- Step 1: over the event `A`, their integrals are at most `D * μ A` and `ε * μ A`
  have hdA : ∫⁻ ω in A, d (Prod.map id (initSeg k) ω) ∂μ ≤ D * μ A := by
    have h1 := (seededPollakDelay_le_iff (by simpa)).1 hD P rfl k
    rwa [setLIntegral_prod_changeLaw hA (by fun_prop),
      prod_changeLaw_apply_eq_prod_infinitePi hA] at h1
  have hrA : ∫⁻ ω in A, r (Prod.map id (initSeg k) ω) ∂μ ≤ ε * μ A := by
    have h1 := prod_changeLaw_inter_eq_setLIntegral (π := π) (P := P) (Q := P) hA
      (hTm (measurableSet_Iic (a := ((k + n : ℕ) : WithTop ℕ))))
    rw [changeLaw_self, inter_comm, ← cond_mul_eq_inter ((𝓖.prod Filtration.piLT).le k _ hA)] at h1
    exact h1.symm.trans_le (mul_le_mul_left hε _)
  -- Step 2: Markov's inequality for both
  have hdA' : μ.restrict A {ω | D' < d (Prod.map id (initSeg k) ω)} ≤ D / D' * μ A := by
    rw [← ENNReal.mul_div_right_comm]
    exact (meas_gt_le_lintegral_div (hd.comp hφ.measurable).aemeasurable D').trans
      (ENNReal.div_le_div_right hdA _)
  have hrA' : μ.restrict A {ω | ρ < r (Prod.map id (initSeg k) ω)} ≤ ε / ρ * μ A := by
    rw [← ENNReal.mul_div_right_comm]
    exact (meas_gt_le_lintegral_div (hr.comp hφ.measurable).aemeasurable ρ).trans
      (ENNReal.div_le_div_right hrA _)
  rw [ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _, one_mul, tsub_le_iff_right, add_mul]
  calc μ A
  _ ≤ μ.restrict A (Prod.map id (initSeg k) ⁻¹' {h | d h ≤ D' ∧ r h ≤ ρ} ∪
      ({ω | D' < d (Prod.map id (initSeg k) ω)} ∪ {ω | ρ < r (Prod.map id (initSeg k) ω)})) := by
    rw [← Measure.restrict_apply_univ A]
    refine measure_mono fun ω _ ↦ ?_
    simp only [mem_union, mem_preimage, mem_ofPred_eq, ← not_le]
    tauto
  _ ≤ π.prod (Measure.pi fun _ : Fin k ↦ P) {h | d h ≤ D' ∧ r h ≤ ρ} +
      (D / D' * μ A + ε / ρ * μ A) := by
    grw [measure_union_le, measure_union_le, Measure.restrict_apply_le, hφ.measure_preimage_le,
      hdA', hrA']

end ProbabilityTheory
