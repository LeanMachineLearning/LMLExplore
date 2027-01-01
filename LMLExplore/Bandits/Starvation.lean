/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins
import LMLExplore.Analysis.Asymptotics.Lemmas
import LMLExplore.Data.ENat.Basic
import LMLExplore.Data.EReal.Basic
import LMLExplore.Probability.Kernel.Basic
import LMLExplore.SequentialLearning.DivergenceDecomposition

/-!
# The regret of consistent algorithms that starve the best arm

The Lai–Robbins lower bound [LS, Theorem 16.2] says that a consistent algorithm has regret at least
`L log n` up to lower order terms, where `L = ∑_{a : Δ_a > 0} Δ_a / d_inf(ν a, μ*)`. It accounts for
the rounds spent on telling the arms apart. Suppose that the algorithm also *starves* the best arm
`b`: for some fixed `k`, the expected number of rounds `t < n` before which `b` was pulled fewer
than `k` times is at least `x log n`. At least that many rounds, up to `k` of them, play another
arm, and they cost `Δ x log n`, where `Δ` is the smallest gap of the other arms. Both costs are of
order `log n`, and this file proves that they add up: the regret is at least `(L + x Δ) log n` up to
lower order terms. For `x > 0`, the algorithm is not asymptotically optimal.

This applies to Thompson sampling with the Jeffreys prior for gamma arms of known shapes, when the
best arm is unique (`Bandits/ThompsonSampling/Gamma/UniqueBestArm.lean`).

## Main statements

* `klBer_le_lintegral_pullCount_mul_klDiv_of_stop`: the change of measure behind the lower bounds
  on numbers of pulls, for an algorithm observed until round `u` on an event of the first `u`
  rounds, and until round `n` otherwise.
* `eventually_mul_log_le_integral_pullCount_of_stop`: the resulting bound
  `liminf_n E[N_a(τ_n)] / log n ≥ 1 / D(κ a, κ' a)` on the pulls of `a` before such a time `τ_n`,
  if the events on which the observation stops early have probabilities tending to `0`.
* `eventually_mul_log_le_integral_pullCount_ite_of_isConsistent`: for a consistent algorithm, the
  Lai–Robbins lower bound on the number of pulls of a suboptimal arm holds without the pulls that
  follow round `u n` in the runs that starve the best arm at that round.
* `sum_gap_mul_integral_pullCount_add_le_integral_regret`: the regret is at least the regret before
  that time, plus `Δ` times the expected number of later rounds at which the best arm is starved.
* `eventually_mul_log_le_integral_regret_of_mul_log_le_sum_measureReal`: the lower bound
  `liminf_n E[R_n] / log n ≥ L + x Δ` for unstructured classes of bandits.
* `eventually_mul_log_le_integral_regret_expFamily_of_mul_log_le_sum_measureReal`: the same bound
  for arms in exponential families, with `L = ∑_{a : Δ_a > 0} Δ_a / d_{ρ a}(μ_a, μ*)`.

## Implementation notes

The two costs add up because they are incurred at different times. With `u n = ⌊√(log n)⌋`, stop a
run at round `u n` if the best arm was pulled fewer than `k` times before it. A consistent algorithm
rarely stops, so that the change of measure still gives the Lai–Robbins constant for the pulls
before the stop, while the rounds between `u n` and `n` at which the best arm is starved all come
after the stop, and cost `Δ (x log n - u n)`, with `u n = o(log n)`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Chapter 16.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset Real Learning Bandits
open scoped ENNReal Topology

namespace LMLExplore.Bandits

section ChangeOfMeasure

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [Finite α] [StandardBorelSpace α]
  {m𝓧 : MeasurableSpace 𝓧} {alg : Algorithm Unit α 𝓧} {κ κ' : Kernel α 𝓧} [IsMarkovKernel κ]
  [IsMarkovKernel κ'] {a : α} [MeasurableSpace.CountablyGenerated 𝓧]

/-- **Change of measure with an early stop.** Let the bandits `κ` and `κ'` differ at the arm `a`
only. Fix `u` and `n`, an event `U` of the histories of `u` rounds and an event `E` of the histories
of `n` rounds. If `E` has probability at most `δ` under `κ'`, and `E` without `U` has probability
at least `q ≥ δ` under `κ`, then `kl(q, δ) ≤ E_κ[N_a(τ)] D(κ a, κ' a)`, where `τ` is `u` on the
event `U` and `n` outside of it: the pulls of `a` after round `u` on the event `U` do not count. -/
theorem klBer_le_lintegral_pullCount_mul_klDiv_of_stop (hκ : ∀ b ≠ a, κ b = κ' b) {u n : ℕ}
    {U : Set (Hist Unit α 𝓧 u)} [DecidablePred (· ∈ U)] (hU : MeasurableSet U)
    {E : Set (Hist Unit α 𝓧 n)} (hE : MeasurableSet E) {δ q : ℝ} (hδq : δ ≤ q)
    (hEκ' : (trajMeasure alg (Environment.bandit κ')).real
      (history IT.obs IT.action IT.feedback n ⁻¹' E) ≤ δ)
    (hEκ : q ≤ (trajMeasure alg (Environment.bandit κ)).real
      (history IT.obs IT.action IT.feedback n ⁻¹' E \
        history IT.obs IT.action IT.feedback u ⁻¹' U)) :
    klBer q δ ≤ (∫⁻ ω, (pullCount IT.action a
        (if history IT.obs IT.action IT.feedback u ω ∈ U then u else n) ω : ℝ≥0∞)
          ∂trajMeasure alg (Environment.bandit κ)) * klDiv (κ a) (κ' a) := by
  have := Fintype.ofFinite α
  -- Step 1: the stopping rule: stop at round `u` on the event `U`, and at round `n` otherwise
  set S : Set (Σ m, Hist Unit α 𝓧 m) := {x | x.1 = n} ∪ Sigma.mk u '' U
  have hS : MeasurableSet S := (measurable_sigma_fst (measurableSet_singleton n)).union
    ((measurableEmbedding_sigmaMk u).measurableSet_image.2 hU)
  set H := sigmaHistory (Ω := ℕ → Round Unit α 𝓧) IT.obs IT.action IT.feedback
  have hHn (ω) : H n ω ∈ S := Or.inl (fst_sigmaHistory n ω)
  have hτn (ω) : Function.hittingAfter (H · ω) S 0 ≤ n :=
    Function.hittingAfter_le_of_mem n.zero_le (hHn ω)
  have hτ (ω) : Function.hittingAfter (H · ω) S 0 ≠ ⊤ :=
      ((hτn ω).trans_lt (WithTop.coe_lt_top n)).ne
  -- outside of `U`, the rule stops at `n`
  have hτU (ω) (hω : history IT.obs IT.action IT.feedback u ω ∉ U) :
      Function.hittingAfter (H · ω) S 0 = n := by
    refine Function.hittingAfter_eq_coe_iff.2 ⟨n.zero_le, hHn ω, ?_⟩
    rintro j ⟨-, hj⟩ (h | ⟨h, hh, heq⟩)
    · exact hj.ne h
    · obtain rfl : u = j := congrArg Sigma.fst heq
      rw [sigma_mk_injective heq] at hh
      exact hω hh
  -- Step 2: the events of the stopped history are events of the run
  have hEm : MeasurableSet (Sigma.mk n '' E) :=
    (measurableEmbedding_sigmaMk n).measurableSet_image.2 hE
  have hlaw (κ₀ : Kernel α 𝓧) [IsMarkovKernel κ₀] :
      (stoppedHistMeasure alg (Environment.bandit κ₀) S).real (Sigma.mk n '' E) =
        (trajMeasure alg (Environment.bandit κ₀)).real
          (stoppedValue H (fun ω ↦ Function.hittingAfter (H · ω) S 0) ⁻¹' (Sigma.mk n '' E)) := by
    have h := (IT.isAlgEnvSeq_trajMeasure alg
      (Environment.bandit κ₀)).hasLaw_stoppedValue_sigmaHistory hS
    rw [measureReal_def, ← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hEm,
      measureReal_def]
  -- Step 3: data processing and the divergence decomposition at the stopping time
  calc klBer q δ
      ≤ klBer ((stoppedHistMeasure alg (Environment.bandit κ) S).real (Sigma.mk n '' E))
          ((stoppedHistMeasure alg (Environment.bandit κ') S).real (Sigma.mk n '' E)) := by
        refine klBer_le_klBer ?_ hδq ?_
        · -- a stopped history in `E` is the history of `n` rounds
          rw [hlaw]
          refine (measureReal_mono ?_).trans hEκ'
          rintro ω ⟨h, hh, heq⟩
          have hfst : n = (Function.hittingAfter (H · ω) S 0).untopA := congrArg Sigma.fst heq
          rw [stoppedValue, ← hfst] at heq
          rw [sigma_mk_injective heq] at hh
          exact hh
        · rw [hlaw]
          refine hEκ.trans (measureReal_mono ?_)
          rintro ω ⟨hωE, hωU⟩
          rw [Set.mem_preimage, stoppedValue, hτU ω hωU, WithTop.untopA_natCast]
          exact ⟨_, hωE, rfl⟩
    _ ≤ klDiv (stoppedHistMeasure alg (Environment.bandit κ) S)
          (stoppedHistMeasure alg (Environment.bandit κ') S) := klBer_measureReal_le_klDiv hEm
    _ ≤ _ := klDiv_stoppedHistMeasure_le hS (ae_of_all _ hτ)
    _ = (∫⁻ ω, (pullCount IT.action a (ENat.toNat (Function.hittingAfter (H · ω) S 0)) ω : ℝ≥0∞)
          ∂trajMeasure alg (Environment.bandit κ)) * klDiv (κ a) (κ' a) :=
        Finset.sum_eq_single_of_mem a (mem_univ a) fun b _ hb ↦ by simp [hκ b hb]
    _ ≤ _ := by
        gcongr with ω
        refine ENat.toNat_le_of_le_natCast ?_
        split_ifs with hω
        · exact Function.hittingAfter_le_of_mem u.zero_le (Or.inr ⟨_, hω, rfl⟩)
        · exact hτn ω

/-- **Lower bound on the number of pulls before an early stop.** Let the bandits `κ` and `κ'`
differ at the arm `a` only, let `u n ≤ n` for every large `n`, and let `U n` be events of the
histories of `u n` rounds whose probabilities under `κ` tend to `0`. Suppose that the algorithm
pulls `a` `o(n)` times in expectation under `κ`, and the other arms `o(n ^ p)` times under `κ'`,
for every `p > 0`. Then `liminf_n E_κ[N_a(τ_n)] / log n ≥ 1 / D(κ a, κ' a)`, where `τ_n` is `u n`
on the event `U n` and `n` outside of it: the pulls of `a` that follow the rare events `U n` do not
contribute to the lower bound. -/
theorem eventually_mul_log_le_integral_pullCount_of_stop (hκ : ∀ b ≠ a, κ b = κ' b) {u : ℕ → ℕ}
    (hu : ∀ᶠ n in atTop, u n ≤ n) {U : ∀ n, Set (Hist Unit α 𝓧 (u n))}
    [∀ n, DecidablePred (· ∈ U n)] (hU : ∀ n, MeasurableSet (U n))
    (hUκ : Tendsto (fun n ↦ (trajMeasure alg (Environment.bandit κ)).real
      (history IT.obs IT.action IT.feedback (u n) ⁻¹' U n)) atTop (𝓝 0))
    (haκ : Tendsto (fun n : ℕ ↦ (∫ ω, (pullCount IT.action a n ω : ℝ)
      ∂trajMeasure alg (Environment.bandit κ)) / n) atTop (𝓝 0))
    (halg : ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, ∫ ω, ((n : ℝ) - pullCount IT.action a n ω)
      ∂trajMeasure alg (Environment.bandit κ') ≤ (n : ℝ) ^ p)
    (hD : klDiv (κ a) (κ' a) ≠ ∞) {c : ℝ} (hc : c * (klDiv (κ a) (κ' a)).toReal < 1) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤ ∫ ω, (pullCount IT.action a
      (if history IT.obs IT.action IT.feedback (u n) ω ∈ U n then u n else n) ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact .of_forall fun n ↦ (mul_nonpos_of_nonpos_of_nonneg hc0 (log_natCast_nonneg n)).trans
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  set P := trajMeasure alg (Environment.bandit κ)
  set r := (klDiv (κ a) (κ' a)).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  -- Step 1: the exponent `p = (1 - c r) / 2 ∈ (0, 1)`, with `c r < 1 - p`, and the margin `η`
  set p := (1 - c * r) / 2 with hp_def
  have hcr : 0 ≤ c * r := mul_nonneg hc0.le hr
  obtain ⟨η, ⟨hη0, hη2⟩, hη⟩ := exists_eventually_mul_log_le_of_klBerReal_le (c := c) (p := p) hr
    (by linarith) two_pos (by linarith)
  filter_upwards [hu, hη, hUκ.eventually_le_const (half_pos hη0),
    haκ.eventually_le_const (show 0 < η / 4 by positivity), halg p (by linarith),
    eventually_ne_atTop 0] with n hun hηn hUn han hn' hn
  obtain ⟨hδη, hX⟩ := hηn
  have hn0 : (0 : ℝ) < n := by positivity
  set δ := 2 * (n : ℝ) ^ (p - 1) with hδ_def
  have hδ : 0 < δ := by positivity
  set N : (ℕ → Round Unit α 𝓧) → ℕ := fun ω ↦ pullCount IT.action a
    (if history IT.obs IT.action IT.feedback (u n) ω ∈ U n then u n else n) ω
  have hNint : Integrable (fun ω ↦ (N ω : ℝ)) P :=
    integrable_pullCount_of_le IT.measurable_action a (n := n)
      (.ite (measurable_history IT.measurable_obs IT.measurable_action IT.measurable_feedback
        (u n) (hU n)) measurable_const measurable_const) fun ω ↦ by split_ifs <;> simp [hun]
  -- Step 2: the event `E = {2 N_a(n) ≤ n}` of the histories of `n` rounds
  set E : Set (Hist Unit α 𝓧 n) := {h | 2 * pullCount' n h a ≤ n}
  have hE : MeasurableSet E := ((measurable_pullCount' n a).const_mul 2) measurableSet_Iic
  have hpre : history IT.obs IT.action IT.feedback n ⁻¹' E =
      {ω | 2 * pullCount IT.action a n ω ≤ n} := by
    ext ω
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
    rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)]
  -- Step 3: under `κ'`, `E` has probability at most `δ`; under `κ`, `E` without `U n` has
  -- probability at least `1 - η`
  have hEκ' : (trajMeasure alg (Environment.bandit κ')).real
      (history IT.obs IT.action IT.feedback n ⁻¹' E) ≤ δ := by
    rw [hpre]
    refine measureReal_two_mul_pullCount_le_le IT.measurable_action hn (hn'.trans_eq ?_)
    rw [hδ_def, rpow_sub_one hn0.ne']
    field_simp
  have hEκ : 1 - η ≤ P.real (history IT.obs IT.action IT.feedback n ⁻¹' E \
      history IT.obs IT.action IT.feedback (u n) ⁻¹' U n) := by
    have h1 : P.real {ω | n < 2 * pullCount IT.action a n ω} ≤ η / 2 :=
      measureReal_lt_two_mul_pullCount_le IT.measurable_action hn
        (by rw [div_le_iff₀ hn0] at han; linarith)
    have h2 := probReal_compl_eq_one_sub (μ := P) (measurableSet_le
      ((measurable_pullCount IT.measurable_action a n).const_mul 2) (measurable_const (a := n)))
    rw [Set.compl_ofPred] at h2
    simp only [not_le] at h2
    refine le_trans ?_ le_measureReal_sdiff
    rw [hpre]
    linarith
  have hkl := klBer_le_lintegral_pullCount_mul_klDiv_of_stop (alg := alg) hκ (hU n) hE
    (by linarith) hEκ' hEκ
  -- Step 4: back to real numbers
  have hNX : ∫⁻ ω, (N ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (N ω : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hNint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
    simp_rw [ENNReal.ofReal_natCast]
  have hX0 : 0 ≤ ∫ ω, (N ω : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [hNX, ← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul hX0,
    klBer_eq_ofReal_klBerReal ⟨by linarith, by linarith⟩ ⟨hδ.le, by linarith⟩
      (klBer_ne_top ⟨hδ, by linarith⟩),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hX0 hr)] at hkl
  exact hX _ hkl

end ChangeOfMeasure

section Regret

variable {α Ω : Type*} [MeasurableSpace α] [DecidableEq α] [Finite α] {ν : Kernel α ℝ} {b : α}
  {Δ : ℝ}

/-- If every arm other than `b` has gap at least `Δ ≥ 0`, then the regret of `n` rounds is at least
the regret before the time `τ`, which is `u` if `b` was pulled fewer than `k` times before `u ≤ n`
and `n` otherwise, plus `Δ` times the number of rounds between `u` and `n` before which `b` was
pulled fewer than `k` times, up to `k` of them. -/
lemma regret_add_mul_card_sub_le_regret (hΔ0 : 0 ≤ Δ) (hΔ : ∀ a ≠ b, Δ ≤ gap ν a) (A : ℕ → Ω → α)
    {u n : ℕ} (hun : u ≤ n) (k : ℕ) (ω : Ω) :
    regret ν A (if pullCount A b u ω < k then u else n) ω +
      Δ * ((#{t ∈ Ico u n | pullCount A b t ω < k} : ℝ) - k) ≤ regret ν A n ω := by
  split_ifs with h
  · -- the rounds that do not play `b` cost `Δ`, and at most `k` rounds play `b` after fewer than
    -- `k` pulls
    have hcard : #{t ∈ Ico u n | pullCount A b t ω < k} ≤ #{t ∈ Ico u n | A t ω ≠ b} + k := by
      refine le_trans ?_ (Nat.add_le_add_left (card_filter_action_eq_and_pullCount_lt_le
        (A := A) b k n ω) _)
      refine (card_le_card fun t ht ↦ ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_Ico, mem_union, mem_range] at ht ⊢
      by_cases hb : A t ω = b
      · exact Or.inr ⟨ht.1.2, hb, ht.2⟩
      · exact Or.inl ⟨ht.1, hb⟩
    have hsum : Δ * #{t ∈ Ico u n | A t ω ≠ b} ≤ ∑ t ∈ Ico u n, gap ν (A t ω) := by
      rw [mul_comm, ← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun t ht ↦ hΔ _ (mem_filter.1 ht).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ gap_nonneg)
    have hcard' : (#{t ∈ Ico u n | pullCount A b t ω < k} : ℝ) - k ≤
        #{t ∈ Ico u n | A t ω ≠ b} := by
      rw [sub_le_iff_le_add]
      exact_mod_cast hcard
    rw [regret_eq_sum_gap, regret_eq_sum_gap, ← sum_range_add_sum_Ico _ hun]
    linarith [mul_le_mul_of_nonneg_left hcard' hΔ0]
  · have hempty : #{t ∈ Ico u n | pullCount A b t ω < k} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t ht ↦ not_lt.2 ((not_lt.1 h).trans (pullCount_mono b (mem_Ico.1 ht).1 ω))
    rw [hempty, Nat.cast_zero, zero_sub, mul_neg]
    linarith [mul_nonneg hΔ0 k.cast_nonneg]

/-- In expectation, the regret of `n` rounds is at least the regret before the time `τ`, which is
`u` if `b` was pulled fewer than `k` times before `u ≤ n` and `n` otherwise, plus `Δ` times the sum
over the rounds between `u` and `n` of the probabilities that `b` was pulled fewer than `k` times,
up to `k`. -/
theorem sum_gap_mul_integral_pullCount_add_le_integral_regret [Fintype α]
    [MeasurableSingletonClass α] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ a ≠ b, Δ ≤ gap ν a) {A : ℕ → Ω → α} (hA : ∀ t, Measurable (A t))
    {u n : ℕ} (hun : u ≤ n) (k : ℕ) :
    ∑ a, gap ν a *
        ∫ ω, (pullCount A a (if pullCount A b u ω < k then u else n) ω : ℝ) ∂P +
      Δ * (∑ t ∈ Ico u n, P.real {ω | pullCount A b t ω < k} - k) ≤ P[regret ν A n] := by
  have hms (t : ℕ) : MeasurableSet {ω | pullCount A b t ω < k} :=
    (measurable_pullCount hA b t) measurableSet_Iio
  have hint (a : α) : Integrable (fun ω ↦
      (pullCount A a (if pullCount A b u ω < k then u else n) ω : ℝ)) P :=
    integrable_pullCount_of_le hA a (n := n) (.ite (hms u) measurable_const measurable_const)
      fun ω ↦ by split_ifs <;> simp [hun]
  have hreg (m : Ω → ℕ) (ω : Ω) :
      regret ν A (m ω) ω = ∑ a, gap ν a * (pullCount A a (m ω) ω : ℝ) := by
    simp_rw [regret_eq_sum_pullCount_mul_gap, mul_comm]
  have hcard (ω : Ω) : (#{t ∈ Ico u n | pullCount A b t ω < k} : ℝ) =
      ∑ t ∈ Ico u n, {ω | pullCount A b t ω < k}.indicator 1 ω := by
    simp [Set.indicator_apply]
  have hi1 (t : ℕ) : Integrable ({ω | pullCount A b t ω < k}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator (hms t)
  have hr1 : Integrable (fun ω ↦ ∑ a, gap ν a *
      (pullCount A a (if pullCount A b u ω < k then u else n) ω : ℝ)) P :=
    integrable_finsetSum _ fun a _ ↦ (hint a).const_mul _
  have hr2 : Integrable (fun ω ↦
      Δ * (∑ t ∈ Ico u n, {ω | pullCount A b t ω < k}.indicator (1 : Ω → ℝ) ω - k)) P :=
    ((integrable_finsetSum _ fun t _ ↦ hi1 t).sub (integrable_const _)).const_mul _
  calc _ = ∫ ω, (∑ a, gap ν a *
          (pullCount A a (if pullCount A b u ω < k then u else n) ω : ℝ) +
        Δ * (∑ t ∈ Ico u n, {ω | pullCount A b t ω < k}.indicator (1 : Ω → ℝ) ω - k)) ∂P := by
        rw [integral_add hr1 hr2, integral_finsetSum _ fun a _ ↦ (hint a).const_mul _,
          integral_const_mul, integral_sub (integrable_finsetSum _ fun t _ ↦ hi1 t)
            (integrable_const _), integral_finsetSum _ fun t _ ↦ hi1 t]
        simp [integral_const_mul, integral_indicator_one, hms]
    _ ≤ P[regret ν A n] := by
        refine integral_mono (hr1.add hr2) ?_ fun ω ↦ ?_
        · exact (integrable_finsetSum _ fun a _ ↦ (integrable_pullCount hA a n).const_mul
            (gap ν a)).congr (ae_of_all _ fun ω ↦ (hreg (fun _ ↦ n) ω).symm)
        · have h := regret_add_mul_card_sub_le_regret hΔ0 hΔ A hun k ω
          rwa [hreg (fun ω ↦ if pullCount A b u ω < k then u else n), hcard] at h

end Regret

section Starvation

variable {α : Type*} [MeasurableSpace α] [DecidableEq α] [Finite α] [StandardBorelSpace α]
  {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν] {M : α → Set (Measure ℝ)}
  {b : α} {Δ : ℝ} {k : ℕ}

/-- **Lai–Robbins lower bound on the numbers of pulls before an early stop.** Let `alg` be
consistent over the bandits whose arm `a` has a law in `M a`, for sets `M a` of probability
measures, and let `ν` be a bandit of that class in which all the arms other than `b` have gap at
least `Δ > 0`. Let `u n ≤ n` for every large `n`, with `u n → ∞`. For an arm `a` with positive gap,
`liminf_n E[T_a(τ_n)] / log n ≥ 1 / d_inf(ν a, μ*)`, where `τ_n` is `u n` if `b` was pulled fewer
than `k` times before `u n`, and `n` otherwise: for every `c < 1 / d_inf(ν a, μ*)`, eventually
`c log n ≤ E[T_a(τ_n)]`. -/
theorem eventually_mul_log_le_integral_pullCount_ite_of_isConsistent {a : α}
    (hM : ∀ Q ∈ M a, IsProbabilityMeasure Q) (halg : IsConsistent alg {ν | ∀ a, ν a ∈ M a})
    (hν : ∀ a, ν a ∈ M a) (ha : 0 < gap ν a) (hΔ0 : 0 < Δ) (hΔ : ∀ a ≠ b, Δ ≤ gap ν a) (k : ℕ)
    {u : ℕ → ℕ} (hu : ∀ᶠ n in atTop, u n ≤ n) (hu' : Tendsto u atTop atTop) {c : ℝ}
    (hc : ENNReal.ofReal c < (dInf (M a) (ν a) (⨆ b, (ν b)[id]))⁻¹) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤ ∫ ω, (pullCount IT.action a
      (if pullCount IT.action b (u n) ω < k then u n else n) ω : ℝ)
        ∂trajMeasure alg (Environment.bandit ν) := by
  classical
  -- an alternative with a law `Q ∈ M a` of mean above `μ*` at `a`, and `c D(ν a, Q) < 1`
  obtain ⟨Q, hQM, hQ, hQD⟩ := dInf_lt_iff.1 (ENNReal.lt_inv_iff_lt_inv.1 hc)
  have := hM Q hQM
  obtain ⟨ν', _, hν'a, hν'⟩ :=
    Kernel.exists_isMarkovKernel_apply_eq_and_forall_ne ν a Q
  have hD : klDiv (ν a) (ν' a) ≠ ∞ := by
    rw [hν'a]
    exact hQD.ne_top
  have hν'M : ν' ∈ {ν | ∀ a, ν a ∈ M a} := fun b ↦ by
    rcases eq_or_ne b a with rfl | hb
    · rwa [hν'a]
    · rw [hν' b hb]
      exact hν b
  set U : ∀ n, Set (Hist Unit α ℝ (u n)) := fun n ↦ {h | pullCount' (u n) h b < k}
  have hU (n : ℕ) (ω : ℕ → Round Unit α ℝ) :
      history IT.obs IT.action IT.feedback (u n) ω ∈ U n ↔ pullCount IT.action b (u n) ω < k := by
    rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback), Set.mem_ofPred_eq]
  have hc1 : c * (klDiv (ν a) (ν' a)).toReal < 1 := by
    rw [← hν'a] at hQD
    have h := EReal.coe_mul_coe_ennreal_lt_one_of_ofReal_lt_inv (ENNReal.lt_inv_iff_lt_inv.1 hQD)
    rw [← EReal.coe_ennreal_toReal hD, ← EReal.coe_mul] at h
    exact_mod_cast h
  have hstop := eventually_mul_log_le_integral_pullCount_of_stop (alg := alg) (U := U)
    (fun b hb ↦ (hν' b hb).symm) hu
    (fun n ↦ (measurable_pullCount' (u n) b) measurableSet_Iio)
    (((halg.tendsto_measureReal_pullCount_lt hν hΔ0 hΔ k).comp hu').congr fun n ↦
      congrArg _ (Set.ext fun ω ↦ (hU n ω).symm))
    (halg.tendsto_integral_pullCount_div hν ha)
    (fun p hp ↦ halg.eventually_integral_sub_pullCount_le_rpow hν'M (sub_pos.2 (by rwa [hν'a]))
      (fun b hb ↦ sub_iSup_le_gap (hν' b hb).symm a) hp) hD hc1
  filter_upwards [hstop] with n hn
  simpa only [hU] using hn

/-- **Lower bound on the regret of a consistent algorithm that starves the best arm.** Let `alg` be
consistent over the bandits whose arm `a` has a law in `M a`, for sets `M a` of probability
measures, and let `ν` be a bandit of that class in which all the arms other than `b` have gap at
least `Δ > 0`. Suppose that, for some `x` and every large `n`, the expected number of rounds `t < n`
before which `b` was pulled fewer than `k` times is at least `x log n`. Then
`liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d_inf(ν a, μ*) + x Δ`: for every `c` below the sum
and every `c' < x Δ`, eventually `(c + c') log n ≤ E[R_n]`. -/
theorem eventually_mul_log_le_integral_regret_of_mul_log_le_sum_measureReal [Fintype α]
    (hM : ∀ a, ∀ Q ∈ M a, IsProbabilityMeasure Q) (halg : IsConsistent alg {ν | ∀ a, ν a ∈ M a})
    (hν : ∀ a, ν a ∈ M a) (hΔ0 : 0 < Δ) (hΔ : ∀ a ≠ b, Δ ≤ gap ν a) {x : ℝ}
    (hstarve : ∀ᶠ n : ℕ in atTop, x * log n ≤ ∑ t ∈ range n,
      (trajMeasure alg (Environment.bandit ν)).real {ω | pullCount IT.action b t ω < k})
    {c c' : ℝ} (hc : ENNReal.ofReal c < ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
      ENNReal.ofReal (gap ν a) / dInf (M a) (ν a) (⨆ b, (ν b)[id])) (hc' : c' < x * Δ) :
    ∀ᶠ n : ℕ in atTop, (c + c') * log n ≤
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) := by
  set P := trajMeasure alg (Environment.bandit ν)
  -- Step 1: the early stop at `u n = ⌊√(log n)⌋` if the arm `b` was pulled fewer than `k` times
  set u : ℕ → ℕ := fun n ↦ ⌊√(log n)⌋₊
  have hlog_tendsto : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu' : Tendsto u atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp hlog_tendsto)
  have hu_le (n : ℕ) : (u n : ℝ) ≤ √(log n) := Nat.floor_le (sqrt_nonneg _)
  have hu : ∀ᶠ n in atTop, u n ≤ n := by
    filter_upwards [hlog_tendsto.eventually_ge_atTop 1] with n hn
    have h1 : √(log n) ≤ log n := (sqrt_le_left (by linarith)).2 (by nlinarith)
    exact_mod_cast (hu_le n).trans (h1.trans (log_le_self n.cast_nonneg))
  set T : ℕ → (ℕ → Round Unit α ℝ) → ℕ := fun n ω ↦
    if pullCount IT.action b (u n) ω < k then u n else n
  -- Step 2: the regret before the early stop
  simp_rw [div_eq_mul_inv] at hc
  have hstop := Asymptotics.eventually_mul_le_sum_mul_of_forall_eventually_mul_le (S := univ)
    (w := gap ν) (fun _ _ ↦ gap_nonneg) (f := fun n : ℕ ↦ log n) (.of_forall log_natCast_nonneg)
    (u := fun a n ↦ ∫ ω, (pullCount IT.action a (T n ω) ω : ℝ) ∂P)
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) _
    (fun a _ ha c hc ↦ eventually_mul_log_le_integral_pullCount_ite_of_isConsistent (hM a) halg
      hν ha hΔ0 hΔ k hu hu' hc) hc
  -- Step 3: the regret after the early stop, `Δ (x log n - u n - k)` up to negligible terms
  have hrest : ∀ᶠ n : ℕ in atTop, c' * log n ≤ Δ * (x * log n - √(log n) - k) := by
    have h0 : Tendsto (fun n : ℕ ↦ Δ * (√(log n))⁻¹ + Δ * k / log n) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_sqrt_atTop.comp hlog_tendsto)).const_mul Δ).add
        ((tendsto_const_nhds (x := Δ * k)).div_atTop hlog_tendsto)
    filter_upwards [h0.eventually_le_const (sub_pos.2 hc'), hlog_tendsto.eventually_gt_atTop 0]
      with n hn hlog
    have h := mul_le_mul_of_nonneg_right hn hlog.le
    rw [add_mul, mul_assoc, inv_mul_eq_div, div_sqrt, div_mul_cancel₀ _ hlog.ne'] at h
    linarith
  filter_upwards [hstop, hrest, hu, hstarve] with n h1 h2 hun hn
  refine le_trans ?_ (sum_gap_mul_integral_pullCount_add_le_integral_regret (P := P) hΔ0.le hΔ
    IT.measurable_action hun k)
  have hsum : x * log n - √(log n) ≤
      ∑ t ∈ Ico (u n) n, P.real {ω | pullCount IT.action b t ω < k} := by
    have hle : ∑ t ∈ range (u n), P.real {ω | pullCount IT.action b t ω < k} ≤ u n := by
      simpa using sum_le_card_nsmul (range (u n)) _ 1 fun _ _ ↦ measureReal_le_one
    rw [← sum_range_add_sum_Ico _ hun] at hn
    linarith [hu_le n]
  have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right hsum (k : ℝ)) hΔ0.le
  rw [add_mul]
  exact add_le_add h1 (h2.trans h3)

/-- **Lower bound on the regret of a consistent algorithm that starves the best arm, for exponential
families.** Let `alg` be consistent over the bandits with at least two arms whose arm `a` has a law
in the exponential family of `ρ a`, a member `(ρ a)_η` with `η` in the interior of
`integrableExpSet id (ρ a)`. Let `ν` be a bandit of that class in which all the arms other than `b`
have gap at least `Δ > 0`, and whose largest mean `μ*` is a mean of the family of every arm with
positive gap. Suppose that, for some `x` and every large `n`, the expected number of rounds `t < n`
before which `b` was pulled fewer than `k` times is at least `x log n`. Then
`liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d_{ρ a}(μ_a, μ*) + x Δ`: for every `c` below that
constant, eventually `c log n ≤ E[R_n]`. -/
theorem eventually_mul_log_le_integral_regret_expFamily_of_mul_log_le_sum_measureReal
    [Fintype α] [Nontrivial α] {ρ : α → Measure ℝ}
    (halg : IsConsistent alg
      {ν | ∀ a, ν a ∈ (ρ a).expFamily id '' interior (integrableExpSet id (ρ a))})
    (hν : ∀ a, ν a ∈ (ρ a).expFamily id '' interior (integrableExpSet id (ρ a)))
    (hμs : ∀ a, 0 < gap ν a → (ν (bestArm ν))[id] ∈ (ρ a).expFamilyMeans id)
    (hΔ0 : 0 < Δ) (hΔ : ∀ a ≠ b, Δ ≤ gap ν a) {x : ℝ}
    (hstarve : ∀ᶠ n : ℕ in atTop, x * log n ≤ ∑ t ∈ range n,
      (trajMeasure alg (Environment.bandit ν)).real {ω | pullCount IT.action b t ω < k})
    {c : ℝ} (hc : c < ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
      gap ν a / (ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id] + x * Δ) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) := by
  set L := ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
    gap ν a / (ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id] with hL_def
  -- the Lai–Robbins constant `L` is positive, since there is an arm other than `b`
  have hterm (a : α) (ha : 0 < gap ν a) :
      0 < gap ν a / (ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id] :=
    div_pos ha (Measure.expFamilyDiv_pos (Measure.integral_mem_expFamilyMeans_of_mem_image (hν a))
      (hμs a ha) (sub_pos.1 (ha.trans_eq gap_eq_bestArm_sub)).ne)
  obtain ⟨a₀, ha₀⟩ := exists_ne b
  have hL : 0 < L := sum_pos (fun a ha ↦ hterm a (mem_filter.1 ha).2)
    ⟨a₀, mem_filter.2 ⟨mem_univ _, hΔ0.trans_le (hΔ a₀ ha₀)⟩⟩
  -- split the slack between the two terms
  set ε := (L + x * Δ - c) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have h := eventually_mul_log_le_integral_regret_of_mul_log_le_sum_measureReal (b := b)
    (M := fun a ↦ (ρ a).expFamily id '' interior (integrableExpSet id (ρ a)))
    (fun a _ hQ ↦ Measure.isProbabilityMeasure_of_mem_image_expFamily
      (Set.mem_range_of_mem_image _ _ (hν a)) (Set.image_mono interior_subset hQ))
    halg hν hΔ0 hΔ hstarve (c := L - ε) (c' := x * Δ - ε)
    (by rw [sum_ofReal_gap_div_dInf_expFamily hν hμs, ← hL_def, ENNReal.ofReal_lt_ofReal_iff hL]
        linarith)
    (by linarith)
  have hsum : L - ε + (x * Δ - ε) = c := by linarith
  rwa [hsum] at h

end Starvation

end LMLExplore.Bandits
