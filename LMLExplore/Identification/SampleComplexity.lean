/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Correctness.Basic
public import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
public import LMLExplore.SequentialLearning.Wald
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.ENat.Basic
import LMLExplore.SequentialLearning.StoppedHistory
import TauCeti.Data.ENat.ENNReal

/-!
# Sample complexity of identification algorithms and Wald's identities

The *sample complexity* of an identification algorithm `A` in an environment `env` is the expected
number of rounds it plays, `𝔼[τ]`, where `τ` is its stopping time. Since the stopping time is a
measurable function of the trajectory, whose law `trajMeasure A.alg env` is determined by the
sampling rule and the environment, it is the same along every algorithm-environment sequence of
the sampling rule.

For finitely many actions, *Wald's identities* express the expectation of a sum over the rounds
before a random time `τ` through the expected numbers of pulls `N_a(τ)` of the actions:
`𝔼[τ] = ∑ a, 𝔼[N_a(τ)]` when `τ` is almost surely finite
(`LMLExplore.lintegral_toENNReal_eq_sum_lintegral_pullCount`), and
`𝔼[∑_{t < τ} f(A_t)] = ∑ a, 𝔼[N_a(τ)] f(a)` for `f ≥ 0` (`LMLExplore.sum_lintegral_pullCount_mul`),
both for any measurable random time; and, for the rewards `Y_t` of a stationary environment `ν`
with integrable reward distributions of means `μ_a` and a stopping time `τ` with `𝔼[τ] < ∞`,
`𝔼[∑_{t < τ} Y_t] = ∑ a, 𝔼[N_a(τ)] μ_a`
(`Learning.IsAlgEnvSeq.integral_sum_feedback_eq_sum_integral_pullCount_mul`). All three are in
`LMLExplore/SequentialLearning/Wald.lean`. This file applies these identities at the stopping
time of an identification algorithm.

## Main definitions

* `LMLExplore.Identification.expectedStoppingTime A env`: the expected number of rounds `𝔼[τ]`
  played by `A` in `env`, an `ℝ≥0∞`-valued lower integral under `trajMeasure A.alg env`.
* `LMLExplore.Identification.expectedPullProportion A env a`: the expected proportion
  `𝔼[N_a(τ)] / 𝔼[τ]` of the rounds at which the action `a` is played.

## Main statements

* `Learning.IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime`: the expected stopping time
  along any algorithm-environment sequence of the sampling rule is `expectedStoppingTime A env`.
  If it is finite, `Learning.IdentAlg.integrable_toNat_stoppingTime` and
  `Learning.IdentAlg.integral_toNat_stoppingTime_eq_toReal_expectedStoppingTime` give the
  integrability and the mean of the stopping time as a real number.
* `LMLExplore.Identification.StopsAS.of_expectedStoppingTime_ne_top`: an algorithm with
  `𝔼[τ] < ∞` stops almost surely.
* `LMLExplore.Identification.expectedStoppingTime_le_of_stopSet_subset`: an algorithm with the
  same sampling rule that stops after more histories has a smaller expected stopping time.
* `LMLExplore.Identification.expectedStoppingTime_le_add_tsum_measure_compl`: if the algorithm
  has stopped after `T` rounds on an event `E T` for every `T ≥ T₀`, then
  `𝔼[τ] ≤ T₀ + ∑_{T ≥ T₀} P((E T)ᶜ)` [DKM19, Lemma 1].
* `LMLExplore.Identification.mul_one_sub_le_expectedStoppingTime`: Markov's inequality
  `(T + 1) (1 - P(τ ≤ T)) ≤ 𝔼[τ]`, with `P(τ ≤ T)` the probability that the algorithm stops after
  at most `T` rounds. `LMLExplore.Identification.mul_ofReal_le_expectedStoppingTime`: if `c < c'`
  and the algorithm stops after at most `⌈c' L⌉` rounds with probability at most `1 - c / c'`, then
  `c L ≤ 𝔼[τ]`.
* `LMLExplore.Identification.eventually_expectedStoppingTime_le_mul_log`: if, up to a summable
  sequence, the probability that `A δ` has not stopped after `n` rounds vanishes when
  `log (1 / δ) ≤ κ n` and tends to `0` as `δ → 0`, uniformly in `n`, when
  `κ n < log (1 / δ) ≤ a n`, then `𝔼[τ_δ] ≤ c log (1 / δ)` for every `c > 1 / a` and all small
  enough `δ > 0`.
* `LMLExplore.Identification.limsup_expectedStoppingTime_div_log_le`,
  `LMLExplore.Identification.liminf_expectedStoppingTime_div_log_le`: if `𝔼[τ_δ] ≤ c log (1 / δ)`
  for every `c > x`, for all small enough `δ > 0`, respectively for arbitrarily small `δ > 0`, then
  `limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ x`, respectively with the limit inferior.
* `LMLExplore.Identification.le_liminf_expectedStoppingTime_div_log`: if
  `c log (1 / δ) ≤ 𝔼[τ_δ]` for all small enough `δ > 0`, for every `c < x`, then
  `x ≤ liminf_{δ → 0} 𝔼[τ_δ] / log (1 / δ)`.
* `LMLExplore.Identification.tendsto_expectedStoppingTime_div_log_of_forall_eventually`: if
  `c log (1 / δ) ≤ 𝔼[τ_δ]` for all small enough `δ > 0` for every `c < x`, and
  `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ > 0` for every `c > x`, then
  `𝔼[τ_δ] / log (1 / δ) → x`.
* `Learning.IdentAlg.lintegral_stoppingTime_eq_sum_lintegral_pullCount`,
  `LMLExplore.Identification.expectedStoppingTime_eq_sum_lintegral_pullCount`: Wald's identity
  `𝔼[τ] = ∑ a, 𝔼[N_a(τ)]` at the stopping time `τ` of an identification algorithm that stops
  almost surely, along any algorithm-environment sequence and on the canonical space.
* `Learning.IdentAlg.integral_sum_feedback_eq_sum_integral_pullCount_mul`: Wald's identity for the
  rewards, `𝔼[∑_{t < τ} Y_t] = ∑ a, 𝔼[N_a(τ)] μ_a`, at the stopping time `τ` of an identification
  algorithm with `𝔼[τ] < ∞` in a stationary environment with integrable reward distributions.
* `LMLExplore.Identification.lintegral_pullCount_le_expectedStoppingTime`: `𝔼[N_a(τ)] ≤ 𝔼[τ]`.
* `LMLExplore.Identification.StopsAS.lintegral_pullCount_eq_lintegral_pullCount'`: for an
  algorithm that stops almost surely, `𝔼[N_a(τ)]` is the mean number of pulls of `a` in the stopped
  history, under its law `stoppedHistMeasure A.alg env A.stopSet`.
* `LMLExplore.Identification.expectedStoppingTime_mul_ofReal_expectedPullProportion`,
  `LMLExplore.Identification.sum_expectedPullProportion`: if `𝔼[τ] < ∞`, then
  `𝔼[τ] (𝔼[N_a(τ)] / 𝔼[τ]) = 𝔼[N_a(τ)]`, and if moreover `𝔼[τ] ≠ 0`, the expected proportions of
  pulls sum to `1`.

## Implementation notes

`LMLExplore.Identification.eventually_expectedStoppingTime_le_mul_log` is adapted from
`eventually_le_mul_log_of_forall_le_add_tsum` in
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/Expectation.lean` in the paper project
`RemyDegenne/evalues_research` at commit `6db2ef6`, where it is a step of the bound on the expected
stopping time of [EVR26, Note 59, Section 5].

## References

* E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016).
* [DKM19] R. Degenne, W. M. Koolen and P. Ménard, *Non-asymptotic pure exploration by solving
  games*, NeurIPS 2019, Lemma 1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 5.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Chapter 33.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal NNReal

variable {𝓞 𝓐 𝓨 𝓓 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓} {mΩ : MeasurableSpace Ω}
  {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {env : Environment 𝓞 𝓐 𝓨}
  {O : ℕ → Ω → 𝓞} {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {P : Measure Ω}

/-! ### The expected stopping time -/

namespace LMLExplore.Identification

/-- The expected number of rounds `𝔼[τ]` played by the identification algorithm `A` in the
environment `env`: the lower integral of its stopping time under `trajMeasure A.alg env`. -/
noncomputable def expectedStoppingTime (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Environment 𝓞 𝓐 𝓨) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (A.stoppingTime IT.obs IT.action IT.feedback ω) ∂(trajMeasure A.alg env)

/-- The defining formula of `expectedStoppingTime`. -/
lemma expectedStoppingTime_def (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Environment 𝓞 𝓐 𝓨) :
    expectedStoppingTime A env =
      ∫⁻ ω, ENat.toENNReal (A.stoppingTime IT.obs IT.action IT.feedback ω)
        ∂(trajMeasure A.alg env) :=
  (rfl)

/-- An identification algorithm with a finite expected stopping time in `env` stops almost surely
in `env`. -/
lemma StopsAS.of_expectedStoppingTime_ne_top (h : expectedStoppingTime A env ≠ ∞) :
    StopsAS A env := by
  rw [stopsAS_iff_ae_stoppingTime_ne_top (IT.isAlgEnvSeq_trajMeasure A.alg env)]
  exact ae_ne_top_of_lintegral_toENNReal_ne_top (A.measurable_stoppingTime
    IT.measurable_obs IT.measurable_action IT.measurable_feedback).aemeasurable h

/-- **Stopping earlier lowers the expected stopping time.** If the identification algorithm `A'`
has the same sampling rule as `A` and stops after every history after which `A` stops, then
`𝔼[τ'] ≤ 𝔼[τ]` in every environment. -/
lemma expectedStoppingTime_le_of_stopSet_subset {A' : IdentAlg 𝓞 𝓐 𝓨 𝓓} (halg : A'.alg = A.alg)
    (hs : A.stopSet ⊆ A'.stopSet) :
    expectedStoppingTime A' env ≤ expectedStoppingTime A env := by
  rw [expectedStoppingTime_def, expectedStoppingTime_def, halg]
  exact lintegral_mono fun ω ↦
    ENat.toENNReal_le.2 (IdentAlg.stoppingTime_le_of_stopSet_subset hs)

end LMLExplore.Identification

namespace Learning.IdentAlg

open LMLExplore.Identification

/-- The expected stopping time of `A` along any algorithm-environment sequence of its sampling
rule in `env` is `expectedStoppingTime A env`. -/
lemma lintegral_stoppingTime_eq_expectedStoppingTime [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O X Y A.alg env P) :
    ∫⁻ ω, ENat.toENNReal (A.stoppingTime O X Y ω) ∂P = expectedStoppingTime A env :=
  h.hasLaw_trajectory.lintegral_comp
    (f := fun ω ↦ ENat.toENNReal (A.stoppingTime IT.obs IT.action IT.feedback ω))
    (A.measurable_toENNReal_stoppingTime IT.measurable_obs IT.measurable_action
      IT.measurable_feedback).aemeasurable

/-- If the expected stopping time of `A` in `env` is finite, its stopping time, as a real number, is
integrable along any algorithm-environment sequence of its sampling rule. -/
lemma integrable_toNat_stoppingTime [IsProbabilityMeasure P] (h : IsAlgEnvSeq O X Y A.alg env P)
    (hA : expectedStoppingTime A env ≠ ∞) :
    Integrable (fun ω ↦ (ENat.toNat (A.stoppingTime O X Y ω) : ℝ)) P := by
  have h_toReal (ω) : (ENat.toNat (A.stoppingTime O X Y ω) : ℝ) =
      (ENat.toENNReal (A.stoppingTime O X Y ω)).toReal := (ENat.toReal_toENNReal _).symm
  simp_rw [h_toReal]
  refine integrable_toReal_of_lintegral_ne_top (A.measurable_toENNReal_stoppingTime
    h.measurable_obs h.measurable_action h.measurable_feedback).aemeasurable ?_
  rwa [lintegral_stoppingTime_eq_expectedStoppingTime h]

/-- If the expected stopping time of `A` in `env` is finite, it is the mean of its stopping time, as
a real number, along any algorithm-environment sequence of its sampling rule. -/
lemma integral_toNat_stoppingTime_eq_toReal_expectedStoppingTime [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O X Y A.alg env P) (hA : expectedStoppingTime A env ≠ ∞) :
    ∫ ω, (ENat.toNat (A.stoppingTime O X Y ω) : ℝ) ∂P = (expectedStoppingTime A env).toReal := by
  have hτ := (A.measurable_toENNReal_stoppingTime h.measurable_obs h.measurable_action
    h.measurable_feedback).aemeasurable (μ := P)
  rw [← lintegral_stoppingTime_eq_expectedStoppingTime h] at hA ⊢
  have h_toReal (ω) : (ENat.toNat (A.stoppingTime O X Y ω) : ℝ) =
      (ENat.toENNReal (A.stoppingTime O X Y ω)).toReal := (ENat.toReal_toENNReal _).symm
  simp_rw [h_toReal]
  exact integral_toReal hτ (ae_lt_top' hτ hA)

end Learning.IdentAlg

namespace LMLExplore.Identification

/-- **Expected stopping time from good events** [DKM19, Lemma 1]. If, along an
algorithm-environment sequence of the sampling rule of `A` in `env`, the algorithm has stopped
after `T` rounds on an event `E T` for every `T ≥ T₀`, then
`𝔼[τ] ≤ T₀ + ∑_{T ≥ T₀} P((E T)ᶜ)`. -/
lemma expectedStoppingTime_le_add_tsum_measure_compl [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O X Y A.alg env P) {E : ℕ → Set Ω} {T₀ : ℕ}
    (hE : ∀ T ≥ T₀, ∀ ω ∈ E T, A.stoppingTime O X Y ω ≤ T) :
    expectedStoppingTime A env ≤ T₀ + ∑' T, P (E (T + T₀))ᶜ := by
  rw [← IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime h]
  exact lintegral_toENNReal_le_add_tsum_measure_compl
    (A.isStoppingTime_stoppingTime h).measurable'.aemeasurable hE

/-- The expected stopping time is at least `(T + 1) (1 - P(τ ≤ T))`, where `P(τ ≤ T)` is the
probability that the algorithm stops after at most `T` rounds. -/
lemma mul_one_sub_le_expectedStoppingTime (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Environment 𝓞 𝓐 𝓨)
    (T : ℕ) :
    ((T : ℝ≥0∞) + 1) * (1 - histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T}) ≤
      expectedStoppingTime A env := by
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg env
  have hτ := A.measurable_stoppingTime hseq.measurable_obs hseq.measurable_action
    hseq.measurable_feedback
  set τ := A.stoppingTime (IT.obs (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨)) IT.action IT.feedback
  have h_compl : 1 - histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T} =
      trajMeasure A.alg env {ω | τ ω ≤ T}ᶜ := by
    rw [← IdentAlg.measure_stoppingTime_le_eq_histOutputMeasure hseq,
      prob_compl_eq_one_sub (measurableSet_le hτ measurable_const)]
  calc ((T : ℝ≥0∞) + 1) * (1 - histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T})
  _ = ((T : ℝ≥0∞) + 1) * trajMeasure A.alg env {ω | τ ω ≤ T}ᶜ := by rw [h_compl]
  _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajMeasure A.alg env := by
      refine ENNReal.mul_le_of_le_div' ((measure_mono fun ω hω ↦ ?_).trans
        (measure_natCast_lt_le_lintegral_toENNReal_div hτ.aemeasurable T))
      rwa [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
  _ = expectedStoppingTime A env := (expectedStoppingTime_def A env).symm

/-- **A lower bound on the expected stopping time from the probability to stop early.** Let
`c < c'`. If the algorithm stops after at most `⌈c' L⌉` rounds with probability at most
`1 - c / c'`, then `c L ≤ 𝔼[τ]`. -/
lemma mul_ofReal_le_expectedStoppingTime {c c' : ℝ≥0} (hc : c < c') {L : ℝ}
    (h : histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c' * L⌉₊} ≤ 1 - c / c') :
    c * ENNReal.ofReal L ≤ expectedStoppingTime A env := by
  have hc' : (c' : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (pos_of_gt hc).ne'
  have hcc' : (c : ℝ≥0∞) / c' ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hc.le)
  calc (c : ℝ≥0∞) * ENNReal.ofReal L
  _ = ENNReal.ofReal (c' * L) * (c / c') := by
    rw [ENNReal.ofReal_mul c'.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_right_comm,
      ENNReal.mul_div_cancel hc' ENNReal.coe_ne_top]
  _ ≤ (⌈c' * L⌉₊ + 1) * (1 - (1 - c / c')) := by
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hcc', ← ENNReal.ofReal_natCast]
    gcongr
    exact (ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans le_self_add
  _ ≤ (⌈c' * L⌉₊ + 1) *
      (1 - histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c' * L⌉₊}) := by gcongr
  _ ≤ expectedStoppingTime A env := mul_one_sub_le_expectedStoppingTime A env _

end LMLExplore.Identification

/-! ### The asymptotic sample complexity -/

namespace LMLExplore.Identification

section Asymptotic

open Filter Topology

variable {A : ℝ → IdentAlg 𝓞 𝓐 𝓨 𝓓} {x : ℝ≥0∞}

/-- **Expected stopping times of order `log (1 / δ)` from tails.** Let `a, κ > 0` and let `φ` be
summable. Let `p δ n` be the probability that the algorithm `A δ` has not stopped after `n` rounds
in the environment `env`. Assume that

* for all small enough `δ > 0`, `p δ n ≤ φ n` for every `n ≥ n₀` with `log (1 / δ) ≤ κ n`;
* for every `ε > 0`, for all small enough `δ > 0` (depending on `ε`), `p δ n ≤ φ n + ε` for every
  `n ≥ n₀` with `κ n < log (1 / δ) ≤ a n`.

Then for every `c > 1 / a`, `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ > 0`. -/
theorem eventually_expectedStoppingTime_le_mul_log {a κ c : ℝ≥0} (hκ : 0 < κ) (hc : 1 < a * c)
    {φ : ℕ → ℝ≥0∞} (hφ : ∑' n, φ n ≠ ∞) {n₀ : ℕ}
    (h_late : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, Real.log (1 / δ) ≤ κ * n → trajMeasure (A δ).alg env
      {ω | (A δ).stoppingTime IT.obs IT.action IT.feedback ω ≤ n}ᶜ ≤ φ n)
    (h_mid : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, κ * n < Real.log (1 / δ) →
      Real.log (1 / δ) ≤ a * n → trajMeasure (A δ).alg env
        {ω | (A δ).stoppingTime IT.obs IT.action IT.feedback ω ≤ n}ᶜ ≤ φ n + ε) :
    ∀ᶠ δ in 𝓝[>] 0,
      expectedStoppingTime (A δ) env ≤ c * ENNReal.ofReal (Real.log (1 / δ)) := by
  -- a constant `c'` with `1 / a < c' < c`, and the bound `ε` of order `κ (c - c')`
  have ha : 0 < a := pos_of_mul_pos_left (one_pos.trans hc) zero_le
  obtain ⟨c', hac', hc'c⟩ := exists_between ((inv_lt_iff_one_lt_mul₀' ha).2 hc)
  have hac : 1 < a * c' := (inv_lt_iff_one_lt_mul₀' ha).1 hac'
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = c' + r := ⟨c - c', tsub_pos_of_lt hc'c, by
    rw [add_tsub_cancel_of_le hc'c.le]⟩
  have hε : 0 < κ * r / 2 := by positivity
  filter_upwards [h_late, h_mid _ hε, Real.eventually_exists_add_le_mul_and_forall_add_le_mul hac 0
    n₀ hφ, Real.tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop (κ : ℝ)]
    with δ hlate hmid ⟨N, hN, hNc, hNa⟩ hκδ
  set L := Real.log (1 / δ)
  have hL : 0 ≤ L := κ.coe_nonneg.trans hκδ
  set f : ℕ → ℝ≥0∞ := fun n ↦ if n ∈ range ⌈L / κ⌉₊ then (κ * r / 2 : ℝ≥0) else 0 with hf
  -- after the time `N`, the probability that the algorithm has not stopped is at most `φ + f`
  have htail (n : ℕ) (hn : N ≤ n) : trajMeasure (A δ).alg env
      {ω | (A δ).stoppingTime IT.obs IT.action IT.feedback ω ≤ n}ᶜ ≤ φ n + f n := by
    rcases le_or_gt L (κ * n) with hκn | hκn
    · exact (hlate n (hN.trans hn) hκn).trans le_self_add
    · have hmem : n ∈ range ⌈L / κ⌉₊ := by
        rwa [mem_range, Nat.lt_ceil, lt_div_iff₀' (by exact_mod_cast hκ)]
      rw [hf]
      simpa only [ite_eq_left hmem] using
        hmid n (hN.trans hn) hκn (by simpa using hNa n hn)
  have hsum : ∑' n, f n ≤ ENNReal.ofReal (r * L) := by
    have hcard : ∑' n, f n = ⌈L / κ⌉₊ * (κ * r / 2 : ℝ≥0) := by
      rw [tsum_eq_sum fun n hn ↦ ite_eq_right hn, sum_congr rfl fun n hn ↦ ite_eq_left hn]
      simp
    rw [hcard, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    calc (⌈L / κ⌉₊ : ℝ) * (κ * r / 2) ≤ (L / κ + 1) * (κ * r / 2) := by
          gcongr
          exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = r * (L + κ) / 2 := by field_simp
    _ ≤ r * L := by linarith [mul_le_mul_of_nonneg_left hκδ r.coe_nonneg]
  calc expectedStoppingTime (A δ) env
  _ ≤ N + ∑' n, (φ (n + N) + f (n + N)) :=
      (expectedStoppingTime_le_add_tsum_measure_compl (IT.isAlgEnvSeq_trajMeasure _ _)
        (E := fun n ↦ {ω | (A δ).stoppingTime IT.obs IT.action IT.feedback ω ≤ n})
        fun _ _ _ hω ↦ hω).trans (by gcongr with n; exact htail _ (Nat.le_add_left N n))
  _ ≤ N + (∑' n, φ n + ∑' n, f n) := by
      rw [tsum_add]
      exact add_le_add_right (add_le_add
        (tsum_comp_le_tsum_of_injective (add_left_injective N) φ)
        (tsum_comp_le_tsum_of_injective (add_left_injective N) f)) _
  _ ≤ c' * ENNReal.ofReal L + r * ENNReal.ofReal L := by
      rw [← add_assoc]
      refine add_le_add hNc (hsum.trans_eq ?_)
      rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  _ = (c' + r : ℝ≥0) * ENNReal.ofReal L := by rw [ENNReal.coe_add, add_mul]

/-- **Upper bound on the asymptotic sample complexity.** If, for every `c > x`, the algorithms
`A δ` satisfy `𝔼[τ_δ] ≤ c log (1 / δ)` in the environment `env` for all small enough `δ > 0`, then
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ x`. -/
theorem limsup_expectedStoppingTime_div_log_le
    (h_upper : ∀ c : ℝ≥0, x < c → ∀ᶠ δ in 𝓝[>] 0,
      expectedStoppingTime (A δ) env ≤ c * ENNReal.ofReal (Real.log (1 / δ))) :
    limsup (fun δ ↦ expectedStoppingTime (A δ) env / ENNReal.ofReal (Real.log (1 / δ)))
      (𝓝[>] 0) ≤ x := by
  refine (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).2 fun y hy ↦ ?_
  obtain ⟨c, hxc, hcy⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
  filter_upwards [h_upper c hxc] with δ hδ
  exact (ENNReal.div_le_of_le_mul hδ).trans hcy.le

/-- If, for every `c > x`, the algorithms `A δ` satisfy `𝔼[τ_δ] ≤ c log (1 / δ)` in the environment
`env` for arbitrarily small `δ > 0`, then `liminf_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ x`. -/
theorem liminf_expectedStoppingTime_div_log_le
    (h_upper : ∀ c : ℝ≥0, x < c → ∃ᶠ δ in 𝓝[>] 0,
      expectedStoppingTime (A δ) env ≤ c * ENNReal.ofReal (Real.log (1 / δ))) :
    liminf (fun δ ↦ expectedStoppingTime (A δ) env / ENNReal.ofReal (Real.log (1 / δ)))
      (𝓝[>] 0) ≤ x := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  obtain ⟨c, hxc, hcy⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
  exact (liminf_le_of_frequently_le' ((h_upper c hxc).mono fun _ ↦
    ENNReal.div_le_of_le_mul)).trans hcy.le

/-- **Lower bound on the asymptotic sample complexity.** If, for every `c < x`, the algorithms
`A δ` satisfy `c log (1 / δ) ≤ 𝔼[τ_δ]` in the environment `env` for all small enough `δ > 0`, then
`x ≤ liminf_{δ → 0} 𝔼[τ_δ] / log (1 / δ)`. -/
theorem le_liminf_expectedStoppingTime_div_log
    (h_lower : ∀ c : ℝ≥0, (c : ℝ≥0∞) < x → ∀ᶠ δ in 𝓝[>] 0,
      c * ENNReal.ofReal (Real.log (1 / δ)) ≤ expectedStoppingTime (A δ) env) :
    x ≤ liminf (fun δ ↦ expectedStoppingTime (A δ) env / ENNReal.ofReal (Real.log (1 / δ)))
      (𝓝[>] 0) :=
  ENNReal.le_liminf_div_ofReal_log_one_div h_lower

/-- **Asymptotic sample complexity from matching bounds.** If, for every `c < x`,
`c log (1 / δ) ≤ 𝔼[τ_δ]` for all small enough `δ > 0`, and, for every `c > x`,
`𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ > 0`, then `𝔼[τ_δ] / log (1 / δ) → x` as
`δ → 0⁺`. -/
theorem tendsto_expectedStoppingTime_div_log_of_forall_eventually
    (h_lower : ∀ c : ℝ≥0, (c : ℝ≥0∞) < x → ∀ᶠ δ in 𝓝[>] 0,
      c * ENNReal.ofReal (Real.log (1 / δ)) ≤ expectedStoppingTime (A δ) env)
    (h_upper : ∀ c : ℝ≥0, x < c → ∀ᶠ δ in 𝓝[>] 0,
      expectedStoppingTime (A δ) env ≤ c * ENNReal.ofReal (Real.log (1 / δ))) :
    Tendsto (fun δ ↦ expectedStoppingTime (A δ) env / ENNReal.ofReal (Real.log (1 / δ)))
      (𝓝[>] 0) (𝓝 x) :=
  tendsto_of_le_liminf_of_limsup_le (le_liminf_expectedStoppingTime_div_log h_lower)
    (limsup_expectedStoppingTime_div_log_le h_upper)

end Asymptotic

end LMLExplore.Identification

/-! ### Wald's identities -/

namespace Learning.IdentAlg

open LMLExplore.Identification

variable [Fintype 𝓐] [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐]

/-- **Wald's identity at the stopping time.** If `A` stops almost surely in `env`, then along any
algorithm-environment sequence of its sampling rule, `𝔼[τ] = ∑ a, 𝔼[N_a(τ)]`, where `N_a(τ)` is
the number of pulls of the action `a` before the stopping time `τ`. -/
lemma lintegral_stoppingTime_eq_sum_lintegral_pullCount [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O X Y A.alg env P) (hA : StopsAS A env) :
    ∫⁻ ω, ENat.toENNReal (A.stoppingTime O X Y ω) ∂P =
      ∑ a, ∫⁻ ω, (pullCount X a (ENat.toNat (A.stoppingTime O X Y ω)) ω : ℝ≥0∞) ∂P :=
  LMLExplore.lintegral_toENNReal_eq_sum_lintegral_pullCount h.measurable_action
    (A.measurable_stoppingTime h.measurable_obs h.measurable_action h.measurable_feedback)
    (hA.ae_stoppingTime_ne_top h)

end Learning.IdentAlg

namespace LMLExplore.Identification

variable [Fintype 𝓐] [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐]

/-- **Wald's identity for the expected stopping time.** If `A` stops almost surely in `env`, then
`expectedStoppingTime A env = ∑ a, 𝔼[N_a(τ)]`, the expectations being under the canonical law
`trajMeasure A.alg env` of the trajectory. -/
lemma expectedStoppingTime_eq_sum_lintegral_pullCount (hA : StopsAS A env) :
    expectedStoppingTime A env =
      ∑ a, ∫⁻ ω, (pullCount IT.action a
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
          ∂(trajMeasure A.alg env) :=
  IdentAlg.lintegral_stoppingTime_eq_sum_lintegral_pullCount
    (IT.isAlgEnvSeq_trajMeasure A.alg env) hA

omit [Fintype 𝓐] [MeasurableSingletonClass 𝓐] in
/-- The expected number of pulls of an action before the stopping time is at most the expected
stopping time: `𝔼[N_a(τ)] ≤ 𝔼[τ]`. -/
lemma lintegral_pullCount_le_expectedStoppingTime (a : 𝓐) :
    ∫⁻ ω, (pullCount IT.action a
      (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
        ∂(trajMeasure A.alg env) ≤ expectedStoppingTime A env :=
  lintegral_mono fun ω ↦ LMLExplore.natCast_pullCount_toNat_le a _ ω

omit [Fintype 𝓐] in
/-- For an algorithm that stops almost surely, the expected number of pulls of an action before the
stopping time is its expected number of pulls in the stopped history, under the law of the stopped
history. -/
lemma StopsAS.lintegral_pullCount_eq_lintegral_pullCount' (hA : StopsAS A env) (a : 𝓐) :
    ∫⁻ ω, (pullCount IT.action a
      (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
        ∂(trajMeasure A.alg env) =
      ∫⁻ x, (pullCount' x.1 x.2 a : ℝ≥0∞) ∂stoppedHistMeasure A.alg env A.stopSet := by
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg env
  rw [← hseq.lintegral_pullCount_hittingAfter A.measurableSet_stopSet a]
  simp_rw [← IdentAlg.stoppingTime_apply]
  -- the two readings of the stopping time as a natural number agree where it is finite
  refine lintegral_congr_ae ((hA.ae_stoppingTime_ne_top hseq).mono fun ω hω ↦ ?_)
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast_of_ne_top hω
  simp only [ht, WithTop.untopA_natCast, ENat.toNat_withTop_natCast]

/-! ### The expected proportions of pulls -/

omit [Fintype 𝓐] [MeasurableSingletonClass 𝓐] in
variable (A env) in
/-- The expected proportion `𝔼[N_a(τ)] / 𝔼[τ]` of the rounds played by `A` in `env` at which the
action `a` is played, where `N_a(τ)` is the number of pulls of `a` before the stopping time `τ`.
It is `0` when `𝔼[τ]` is `0` or `∞`. -/
noncomputable def expectedPullProportion (a : 𝓐) : ℝ :=
  ((∫⁻ ω, (pullCount IT.action a
    (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
    ∂(trajMeasure A.alg env)) / expectedStoppingTime A env).toReal

omit [Fintype 𝓐] [MeasurableSingletonClass 𝓐] in
variable (A env) in
/-- The defining formula of `expectedPullProportion`. -/
lemma expectedPullProportion_def (a : 𝓐) :
    expectedPullProportion A env a =
      ((∫⁻ ω, (pullCount IT.action a
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
          ∂(trajMeasure A.alg env)) / expectedStoppingTime A env).toReal :=
  (rfl)

omit [Fintype 𝓐] [MeasurableSingletonClass 𝓐] in
variable (A env) in
lemma expectedPullProportion_nonneg (a : 𝓐) : 0 ≤ expectedPullProportion A env a :=
  ENNReal.toReal_nonneg

omit [Fintype 𝓐] [MeasurableSingletonClass 𝓐] in
/-- If `𝔼[τ] = 0`, the expected proportions of pulls vanish. -/
lemma expectedPullProportion_eq_zero_of_expectedStoppingTime_eq_zero
    (h : expectedStoppingTime A env = 0) (a : 𝓐) : expectedPullProportion A env a = 0 := by
  simp [expectedPullProportion_def, h]

omit [Fintype 𝓐] [MeasurableSingletonClass 𝓐] in
/-- If `𝔼[τ] = ∞`, the expected proportions of pulls vanish. -/
lemma expectedPullProportion_eq_zero_of_expectedStoppingTime_eq_top
    (h : expectedStoppingTime A env = ∞) (a : 𝓐) : expectedPullProportion A env a = 0 := by
  rw [expectedPullProportion_def, h, ENNReal.div_top, ENNReal.toReal_zero]

omit [Fintype 𝓐] [MeasurableSingletonClass 𝓐] in
/-- If `𝔼[τ] < ∞`, the expected proportions of pulls recover the expected numbers of pulls:
`𝔼[τ] * (𝔼[N_a(τ)] / 𝔼[τ]) = 𝔼[N_a(τ)]`. -/
lemma expectedStoppingTime_mul_ofReal_expectedPullProportion
    (h : expectedStoppingTime A env ≠ ∞) (a : 𝓐) :
    expectedStoppingTime A env * ENNReal.ofReal (expectedPullProportion A env a) =
      ∫⁻ ω, (pullCount IT.action a
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
        ∂(trajMeasure A.alg env) := by
  have hle := lintegral_pullCount_le_expectedStoppingTime (A := A) (env := env) a
  rcases eq_or_ne (expectedStoppingTime A env) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact (nonpos_iff_eq_zero.1 (h0 ▸ hle)).symm
  rw [expectedPullProportion_def, ENNReal.ofReal_toReal (ENNReal.div_ne_top (hle.trans_lt
    h.lt_top).ne h0), ENNReal.mul_div_cancel h0 h]

/-- If `0 < 𝔼[τ] < ∞`, the expected proportions of pulls sum to `1`. -/
lemma sum_expectedPullProportion (h0 : expectedStoppingTime A env ≠ 0)
    (h : expectedStoppingTime A env ≠ ∞) : ∑ a, expectedPullProportion A env a = 1 := by
  rw [← ENNReal.ofReal_eq_one, ← ENNReal.mul_eq_left h0 h,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ expectedPullProportion_nonneg A env a, Finset.mul_sum]
  simp_rw [expectedStoppingTime_mul_ofReal_expectedPullProportion h]
  exact (expectedStoppingTime_eq_sum_lintegral_pullCount
    (StopsAS.of_expectedStoppingTime_ne_top h)).symm

end LMLExplore.Identification

/-! ### Wald's identity for the rewards -/

namespace Learning.IdentAlg

open LMLExplore.Identification

variable [Fintype 𝓐] [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐]

/-- **Wald's identity for the rewards at the stopping time.** If `A` has finite expected stopping
time `𝔼[τ] < ∞` in a stationary environment `ν` with integrable reward distributions, then along
any algorithm-environment sequence of its sampling rule, the expected sum of the rewards collected
before stopping is `∑ a, 𝔼[N_a(τ)] μ_a`, where `N_a(τ)` is the number of pulls of the action `a`
before `τ` and `μ_a` is the mean of `ν a`. -/
lemma integral_sum_feedback_eq_sum_integral_pullCount_mul [IsProbabilityMeasure P]
    {A : IdentAlg Unit 𝓐 ℝ 𝓓} {ν : Kernel 𝓐 ℝ} [IsMarkovKernel ν] {O : ℕ → Ω → Unit}
    {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → ℝ} (h : IsAlgEnvSeq O X Y A.alg (Environment.bandit ν) P)
    (hA : expectedStoppingTime A (Environment.bandit ν) ≠ ∞) (hν : ∀ a, Integrable id (ν a)) :
    ∫ ω, ∑ t ∈ range (ENat.toNat (A.stoppingTime O X Y ω)), Y t ω ∂P =
      ∑ a, (∫ ω, (pullCount X a (ENat.toNat (A.stoppingTime O X Y ω)) ω : ℝ) ∂P) * ∫ y, y ∂(ν a) :=
  h.integral_sum_feedback_eq_sum_integral_pullCount_mul
    (A.isStoppingTime_filtrationAction_stoppingTime h)
    (by rwa [A.lintegral_stoppingTime_eq_expectedStoppingTime h]) hν

end Learning.IdentAlg
