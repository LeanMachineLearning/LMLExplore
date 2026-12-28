/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Log.Basic
public import LMLExplore.Analysis.SpecialFunctions.Log.SqrtMulLog
public import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
public import LMLExplore.Basic.ENNReal.Inv
public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Identification.Task.TransportationCost
public import LMLExplore.SequentialLearning.CalibrationExp
public import LMLExplore.SequentialLearning.FiniteActions
public import LMLExplore.Topology.Semicontinuity.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Generalized likelihood ratio stopping rules

A fixed-confidence identification algorithm for a task stops when the data rule out every
alternative to some answer. Let `Z n h λ ∈ [0, ∞]` measure how much the history `h` of the first
`n` rounds speaks against the model `λ`: in the parametric setting of Chernoff (1959) and
Garivier and Kaufmann (2016), `Z n h λ` is the log-likelihood ratio of the maximum-likelihood
model against `λ`, which for arms in exponential families is `∑ a, N_a d(μ̂_a, λ_a)` with the pull
counts `N_a`, the empirical means `μ̂_a` and the divergence `d` of the family. The
*generalized likelihood ratio statistic* of the answer `i` is the smallest such evidence against an
alternative to `i`,
`GLR_n(h, ¬i) = inf_{λ ∈ ¬i} Z n h λ`.
The GLRT (Chernoff's stopping rule) runs any sampling rule, recommends an answer `rec n h` after
each round and stops as soon as `GLR_n(h, ¬rec n h)` exceeds a threshold `β n h`. The thresholds
may read the history, for instance through the pull counts [KK21]; thresholds depending on the
round only are the case `fun n _ ↦ β n`.

Whatever the sampling rule and the recommendation rule, if the GLRT stops with an answer `i` that
is not correct for the true model `θ`, then `θ` is an alternative to `i`, so that
`β n h < GLR_n(h, ¬i) ≤ Z n h θ`: the evidence against the true model exceeds the threshold. The
probability of stopping with an incorrect answer is therefore at most the probability of the
deviation event `∃ n, β n hₙ < Z n hₙ θ` of the true model, which time-uniform concentration
inequalities bound by `δ` for suitable thresholds. Together with almost sure stopping, this makes
the GLRT `δ`-PAC on every task.

The alternatives to an answer `i` may also be covered by pieces `A i j`, each with its own
statistic `Z i j` and threshold `β i j`: the *GLRT with pieces* stops with `i` when
`inf_{λ ∈ A i j} Z i j n h λ` exceeds `β i j n h` for every piece `j`. If it stops with an answer
`i` that is not correct for `θ` and `θ ∈ A i j`, then the evidence `Z i j n h θ` against `θ`
exceeds `β i j n h`, so only the deviations of the statistics of pieces containing the true model
matter. In best arm identification, the pieces of the arm `i` are the half-spaces
`{λ | λ i ≤ λ b}`, `b ≠ i`, on which the evidence of the two arms `i, b` suffices, and the error
probability is a union bound over the `K - 1` pairs of the best arm with another arm
[GK16, Proposition 12].

The sample complexity of the GLRT reduces to the growth of the GLR statistic along the run. If on
an event `E T` the statistic after `T` rounds exceeds the threshold, then `τ ≤ T` on `E T`, and
`𝔼[τ] ≤ T₀ + ∑_{T ≥ T₀} P((E T)ᶜ)`. If the statistic grows linearly, at least `κ T` on `E T`, and
the thresholds are *asymptotically tight* on the histories of `E T`, that is, at most
`(1 + ε) log (1 / δ) + ε T` for every `ε > 0`, small `δ` and `T ≥ ε log (1 / δ)`, then the threshold
is crossed on `E T` as soon as `T ≥ log (1 / δ) / η` for any `η < κ`, hence `𝔼[τ_δ] ≤ c log (1 / δ)`
for small `δ` and every `c > 1 / κ` when `∑ T, P((E T)ᶜ) < ∞`. Each sampling rule then only has
to prove the linear growth of the statistic, typically from the convergence of its empirical
proportions of pulls to an optimal allocation, with `κ` close to the inverse of the characteristic
time.

For an estimator `est` of the model, with `θ̂ = est n h` and the pull counts `N_a`, the *plug-in
statistic* is `Z n h λ = ∑ a, N_a KL(ν_a(θ̂), ν_a(λ))`. Its GLR statistic is the transportation cost
of the estimated model with the pull counts as allocation,
`GLR_n(h, ¬i) = D(θ̂, N, ¬i) = n D(θ̂, N / n, ¬i)`. If `(θ', w) ↦ D(θ', w, ¬i)` is lower
semicontinuous at `(θ, w)` for every `w` in a compact set `W` of allocations, it is at least `κ T`
after `T` rounds, for any `κ < inf_{w ∈ W} D(θ, w, ¬i)`, as soon as `θ̂_T` is close to `θ` and
`N(T) / T` is close to `W`. If, for all neighbourhoods of `θ` and of `W`, the estimates and the
proportions of pulls are in them on events whose complements have probabilities with a finite sum
over `T`, then `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every
`c > (inf_{w ∈ W} D(θ, w, ¬i))⁻¹` [GK16, proof of Theorem 14]. This holds for every task, every
estimator and every sampling rule, which enters only through the convergence of its allocations on
these events.

## Main definitions

* `IdentTask.glr task Z n h i`: the generalized likelihood ratio statistic
  `inf_{λ ∈ ¬i} Z n h λ` of the answer `i` after `n` rounds with history `h`.
* `IdentTask.glrt task Z alg β rec hrec hstop`: the identification algorithm with sampling rule
  `alg` that stops after `n` rounds with history `h` if `β n h < task.glr Z n h (rec n h)` and then
  answers `rec n h`.
* `IdentTask.plugInCost task est n h λ`: the plug-in statistic `∑ a, N_a KL(ν_a(θ̂), ν_a(λ))` of
  the estimator `est` for the history `h` of the first `n` rounds against the model `λ`, the
  transportation cost from the estimated model `θ̂ = est n h` with the pull counts `N` as
  allocation.
* `coverGlrt alg A Z β rec hrec hstop`: the GLRT with pieces `A i j`, statistics `Z i j` and
  thresholds `β i j`, which stops after `n` rounds with history `h` if for every piece `j` of the
  recommended answer `i = rec n h`, `β i j n h < inf_{λ ∈ A i j} Z i j n h λ`, and then answers `i`.
* `IsAsymptoticallyTightOn β H`: the family of thresholds `β δ n h` is asymptotically tight on the
  sets `H n` of histories of `n` rounds.
* `unionBoundThreshold K x n`: the threshold `K log (2 n (n + 1)) + x` after `n` rounds, for `K`
  arms and the level `x` [LS, Lemma 33.7], which does not read the history; the GLRT uses it as
  `fun n _ ↦ unionBoundThreshold K x n`.
* `unionBoundLevel K δ`: the level `x_δ = log (1 / δ) + 2 K (1 + log (1 + log (1 / δ)))` of
  confidence `δ`.
* `iteratedLogThreshold S x n h`: the threshold `3 ∑ a ∈ S, log (1 + log N_a) + #S 𝒞^exp(x / #S)`
  of Kaufmann and Koolen for the arms of `S` at the level `x` [KK21, Proposition 15], which reads
  the history `h` through the pull counts `N_a`.

## Main statements

* `IdentTask.glr_eq_altCost`: when the statistic is the transportation cost `cost_θ₀(w, ·)` of a
  model `θ₀` and an allocation `w`, the GLR statistic is the cost `D(θ₀, w, ¬i)` of the
  alternatives.
* `IdentTask.stoppingTime_glrt_le`: the GLRT has stopped after `n` rounds if its stopping
  condition holds after `n` rounds.
* `IdentTask.measureReal_histOutputMeasure_glrt_le`: for every sampling rule and every model `θ`,
  the probability that the GLRT stops with an answer that is not correct for `θ` is at most the
  probability of the deviation event `∃ n, β n hₙ < Z n hₙ θ`.
* `IdentTask.measureReal_stoppingTime_ne_top_and_notMem_le_of_isRun_glrt`: the same bound along
  every run of the GLRT.
* `IdentTask.isDeltaPAC_glrt`: if the deviation event has probability at most `δ` on every
  admissible model and the GLRT stops almost surely, then it is `δ`-PAC on the task.
* `measureReal_histOutputMeasure_coverGlrt_le`: for every sampling rule, the probability that the
  GLRT with pieces stops with an answer outside a set `s` is at most the probability that at some
  round the recommended answer is not in `s` and the evidence against `θ` exceeds the threshold on
  every piece of that answer containing `θ`.
* `measureReal_histOutputMeasure_coverGlrt_le_of_mem`: for a choice of a piece `j i ∋ θ` of each
  answer `i ∉ s`, the same probability is at most that of `∃ n, ∃ i ∉ s, β i (j i) n hₙ <
  Z i (j i) n hₙ θ`.
* `IdentTask.isDeltaPAC_coverGlrt`: the GLRT with pieces is `δ`-PAC on a task when these deviation
  events have probability at most `δ` on every admissible model and it stops almost surely.
* `IdentTask.glrt_eq_coverGlrt`: the GLRT is the GLRT with the single piece `task.alt i` for each
  answer `i`.
* `IdentTask.expectedStoppingTime_glrt_le_add_tsum`: if the stopping condition holds after `T`
  rounds on an event `E T` for every `T ≥ T₀`, then `𝔼[τ] ≤ T₀ + ∑_{T ≥ T₀} P((E T)ᶜ)`.
* `IdentTask.expectedStoppingTime_glrt_le_add_tsum_of_le`: the same bound with
  `T₀ = max T₁ (⌊B⌋₊ + 1)` when every round `T ≥ T₁` on `E T` at which the GLRT does not stop
  has `T ≤ B`.
* `IdentTask.expectedStoppingTime_glrt_le_add_tsum_of_sub_mul_sqrt_mul_log_le`
  [DKM19, Lemmas 1–2]: the non-asymptotic sample complexity when these rounds satisfy the stopping
  inequality `T - C √(T log T) ≤ x`, with `B = x + C √(x log x) / (1 - κ)` for
  `κ = C (1 + log x) / (2 √(x log x)) < 1`.
* `isAsymptoticallyTightOn_of_le_add`: the asymptotically tight families of
  [JDK23, Definition 8] are asymptotically tight on all histories.
  `isAsymptoticallyTightOn_univ_of_le_log_add` and `isAsymptoticallyTightOn_univ_of_le_log_div`:
  so are thresholds at most `log (1 / δ) + f n` with `f n = o(n)` from above, and at most
  `log (r n / δ)` with `r n = O(n ^ p)`.
* `IdentTask.eventually_expectedStoppingTime_glrt_le`: if, on events `E T` with
  `∑ T, P((E T)ᶜ) < ∞`, the GLR statistic of the recommended answer is at least `κ T` after `T`
  rounds and the history is in a set on which the thresholds are asymptotically tight, then
  `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > 1 / κ`.
* `IdentTask.glr_plugInCost`, `IdentTask.glr_plugInCost_eq_mul`: the GLR statistic of the plug-in
  statistic is `D(θ̂, N, ¬i) = n D(θ̂, N / n, ¬i)`.
* `IdentTask.exists_mem_nhds_mul_le_glr_plugInCost`: the GLR statistic of the plug-in statistic
  after `n` rounds is at least `κ n` when the estimate is close to `θ` and the proportions of pulls
  are close to `W`, for every `κ` below `D(θ, w, ¬i)` at all `w ∈ W`.
* `IdentTask.eventually_expectedStoppingTime_glrt_plugInCost_le`: **asymptotic sample complexity
  of the plug-in GLRT** [GK16, proof of Theorem 14], for every task, estimator and sampling rule
  whose allocations converge to `W` on good events: `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough
  `δ`, for every `c > (inf_{w ∈ W} D(θ, w, ¬i))⁻¹`, for asymptotically tight thresholds.
* `div_pow_mul_exp_sub_unionBoundLevel_le`: `f(x_δ) ≤ δ` for the tail bound
  `f(x) = (x / K) ^ K exp (K - x)` of the time-uniform deviation inequality of
  `SequentialLearning/SubGaussianDeviation.lean`, which makes the thresholds `β_{x_δ}` `δ`-correct
  for Gaussian arms (`Identification/GaussianThreshold.lean`).
* `isLittleO_unionBoundLevel_sub_log`, `eventually_unionBoundLevel_le`:
  `x_δ - log (1 / δ) = o(log (1 / δ))` as `δ → 0`, so that `x_δ ≤ (1 + ε) log (1 / δ)` for all
  small enough `δ`, for every `ε > 0`.
* `natCast_mul_div_pow_mul_exp_sub_unionBoundLevel_div_le`: `k f(x_{δ / k}) ≤ δ`, the level of a
  union bound over `k` events.
* `antitoneOn_unionBoundLevel`: the level `x_δ` decreases with `δ ∈ (0, 1]`.
* `eventually_unionBoundThreshold_rpow_inv_le`: for `s > 1` and small `δ`, the thresholds
  `β_{x_{δ ^ (1 / s)}}` are at most `log ((2 n (n + 1)) ^ K / δ)`, a polynomial-rate threshold of
  the form required by `isAsymptoticallyTightOn_univ_of_le_log_div`, whose rate
  `(2 n (n + 1)) ^ K` is `O(n ^ (2 K))` (`isBigO_two_mul_mul_add_one_pow`).
* `eventually_unionBoundThreshold_unionBoundLevel_le_mul_sqrt`: the thresholds
  `β_{x_{(n + 1) ^ (-p)}}(n)` of the confidence levels `(n + 1) ^ (-p)` are `o(√n)`.
* `IdentTask.stopsAS_glrt_unionBoundThreshold`: a GLRT with the thresholds `β_{x_δ}` and a finite
  expected stopping time at arbitrarily small `δ` stops almost surely at every `δ ∈ (0, 1]`.

## References

* [C59] H. Chernoff, *Sequential design of experiments*, Ann. Math. Statist. 30 (1959).
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Proposition 12 and the proof of Theorem 14.
* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, Theorem 10.
* [DKM19] R. Degenne, W. M. Koolen and P. Ménard, *Non-asymptotic pure exploration by solving
  games*, NeurIPS 2019, Theorem 1 and Lemmas 1–2.
* [JDK23] M. Jourdan, R. Degenne and E. Kaufmann, *Dealing with unknown variances in best-arm
  identification*, ALT 2023, Definition 8 (numbering of arXiv:2210.00974).
* [KK21] E. Kaufmann and W. M. Koolen, *Mixture martingales revisited with applications to
  sequential tests and confidence intervals*, JMLR 22 (2021), Proposition 15, whose thresholds
  depend on the pull counts.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Lemma 33.7.
-/

public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨) {Z Z' : (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞} {n : ℕ}
  {h : Hist Unit α 𝓨 n} {θ : Θ} {i j : ℐ}

/-! ### The generalized likelihood ratio statistic -/

/-- The *generalized likelihood ratio statistic* `GLR_n(h, ¬i) = inf_{λ ∈ ¬i} Z n h λ` of the
answer `i` after `n` rounds with history `h`, for the statistic `Z`: the smallest evidence
`Z n h λ` against an alternative `λ` to `i`. It is `∞` if `i` has no alternative.

For the log-likelihood ratio `Z n h λ` of the maximum-likelihood model against `λ`, this is the
generalized likelihood ratio of the composite hypothesis `¬i`. -/
noncomputable def glr (Z : (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞) (n : ℕ) (h : Hist Unit α 𝓨 n)
    (i : ℐ) : ℝ≥0∞ :=
  ⨅ θ' ∈ task.alt i, Z n h θ'

lemma glr_def (Z : (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞) (n : ℕ) (h : Hist Unit α 𝓨 n)
    (i : ℐ) : task.glr Z n h i = ⨅ θ' ∈ task.alt i, Z n h θ' := (rfl)

lemma le_glr_iff {c : ℝ≥0∞} : c ≤ task.glr Z n h i ↔ ∀ θ' ∈ task.alt i, c ≤ Z n h θ' :=
  le_iInf₂_iff

lemma glr_le (hθ : θ ∈ task.alt i) : task.glr Z n h i ≤ Z n h θ :=
  iInf₂_le θ hθ

/-- The GLR statistic of an answer that is not correct for an admissible model `θ` is at most the
evidence against `θ`. -/
lemma glr_le_of_notMem_correct (hθ : θ ∈ task.M) (hi : i ∉ task.correct θ) :
    task.glr Z n h i ≤ Z n h θ :=
  task.glr_le (task.mem_alt_iff.2 ⟨hθ, hi⟩)

lemma glr_mono (hZ : ∀ θ' ∈ task.alt i, Z n h θ' ≤ Z' n h θ') :
    task.glr Z n h i ≤ task.glr Z' n h i :=
  iInf₂_mono hZ

/-- The GLR statistic is antitone in the set of alternatives. -/
lemma glr_le_glr_of_alt_subset (hij : task.alt i ⊆ task.alt j) :
    task.glr Z n h j ≤ task.glr Z n h i :=
  biInf_mono hij

/-- The GLR statistic of an answer without alternatives is `∞`. -/
lemma glr_eq_top_of_alt_eq_empty (hi : task.alt i = ∅) : task.glr Z n h i = ∞ := by
  simp [glr_def, hi]

/-- The GLR statistic of the restriction of a task to `S` is the infimum over the alternatives in
`S`. -/
lemma glr_restrict (S : Set Θ) :
    (task.restrict S).glr Z n h i = ⨅ θ' ∈ task.alt i ∩ S, Z n h θ' := by
  rw [glr_def, alt_restrict]

/-- When the statistic is the transportation cost `cost_θ₀(w, ·)` from a model `θ₀` with the
allocation `w`, the GLR statistic is the cost `D(θ₀, w, ¬i)` of the alternatives to `i`. For arms
in exponential families whose vector of empirical means `μ̂` is a model, this applies with
`θ₀ = μ̂` and `w` the pull counts `N(h)`, and gives `GLR_n(h, ¬i) = D(μ̂, N(h), ¬i)`. -/
lemma glr_eq_altCost [Fintype α] {w : α → ℝ} {θ₀ : Θ}
    (hZ : ∀ θ' ∈ task.alt i, Z n h θ' = task.cost w θ₀ θ') :
    task.glr Z n h i = task.altCost θ₀ w i := by
  rw [glr_def, altCost_def]
  exact biInf_congr hZ

/-! ### The GLRT -/

variable (Z) {mℐ : MeasurableSpace ℐ} (alg : Algorithm Unit α 𝓨)
  (β : (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
  (rec : (n : ℕ) → Hist Unit α 𝓨 n → ℐ) (hrec : ∀ n, Measurable (rec n))
  (hstop : ∀ n, MeasurableSet {h | β n h < task.glr Z n h (rec n h)})

/-- The *GLRT* with sampling rule `alg`, statistic `Z`, thresholds `β` and recommendation rule
`rec` (Chernoff's stopping rule): after `n` rounds with history `h`, it stops if the GLR statistic
of the recommended answer `rec n h` exceeds the threshold `β n h`, and then answers `rec n h`. -/
noncomputable def glrt : IdentAlg Unit α 𝓨 ℐ :=
  ofStop alg (fun n h ↦ β n h < task.glr Z n h (rec n h)) hstop
    fun n ↦ Kernel.deterministic (rec n) (hrec n)

lemma glrt_def : task.glrt Z alg β rec hrec hstop = ofStop alg
    (fun n h ↦ β n h < task.glr Z n h (rec n h)) hstop
    (fun n ↦ Kernel.deterministic (rec n) (hrec n)) := (rfl)

@[simp]
lemma alg_glrt : (task.glrt Z alg β rec hrec hstop).alg = alg := by
  rw [glrt_def, alg_ofStop]

@[simp]
lemma mem_stopSet_glrt {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (task.glrt Z alg β rec hrec hstop).stopSet ↔
      β h.1 h.2 < task.glr Z h.1 h.2 (rec h.1 h.2) := by
  rw [glrt_def, mem_stopSet_ofStop]

@[simp]
lemma output_glrt (h : Σ n, Hist Unit α 𝓨 n) :
    (task.glrt Z alg β rec hrec hstop).output h = Measure.dirac (rec h.1 h.2) := by
  rw [glrt_def, output_ofStop, Kernel.sigma_apply, Kernel.deterministic_apply]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- The GLRT has stopped after `n` rounds if its stopping condition holds after `n` rounds. -/
lemma stoppingTime_glrt_le {ω : Ω}
    (hn : β n (history O X Y n ω) <
      task.glr Z n (history O X Y n ω) (rec n (history O X Y n ω))) :
    (task.glrt Z alg β rec hrec hstop).stoppingTime O X Y ω ≤ n :=
  IdentAlg.stoppingTime_le_of_mem_stopSet ((task.mem_stopSet_glrt Z alg β rec hrec hstop).2 hn)

end LMLExplore.Identification.IdentTask

/-! ### GLRT with covers of the alternatives -/

namespace LMLExplore.Identification

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {mℐ : MeasurableSpace ℐ} {ι : ℐ → Type*} (alg : Algorithm Unit α 𝓨)
  (A : (i : ℐ) → ι i → Set Θ) (Z : (i : ℐ) → ι i → (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞)
  (β : (i : ℐ) → ι i → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
  (rec : (n : ℕ) → Hist Unit α 𝓨 n → ℐ) (hrec : ∀ n, Measurable (rec n))
  (hstop : ∀ n, MeasurableSet
    {h | ∀ j, β (rec n h) j n h < ⨅ θ ∈ A (rec n h) j, Z (rec n h) j n h θ})

/-- The *GLRT with pieces* `A i j` (the alternatives to the answer `i` are typically covered by
the pieces `A i j`, `j : ι i`), with sampling rule `alg`, statistics `Z i j`, thresholds `β i j`
and recommendation rule `rec`: after `n` rounds with history `h`, it stops if for every piece
`A (rec n h) j` of the recommended answer, the smallest evidence `inf_{λ ∈ A (rec n h) j} Z λ`
against a model of the piece, measured by the statistic of the piece, exceeds the threshold of the
piece, and then answers `rec n h`.

The GLRT `IdentTask.glrt` is the case of a single piece `task.alt i` for each answer
(`IdentTask.glrt_eq_coverGlrt`). Several pieces let each piece use its own statistic and
threshold: in best arm identification, the alternatives to `a` are covered by the half-spaces
`{λ | λ a ≤ λ b}`, `b ≠ a`, on which the evidence of the pair of arms `a, b` suffices, with a
threshold for two arms instead of `K`. -/
noncomputable def coverGlrt : IdentAlg Unit α 𝓨 ℐ :=
  ofStop alg (fun n h ↦ ∀ j, β (rec n h) j n h < ⨅ θ ∈ A (rec n h) j, Z (rec n h) j n h θ) hstop
    fun n ↦ Kernel.deterministic (rec n) (hrec n)

lemma coverGlrt_def : coverGlrt alg A Z β rec hrec hstop = ofStop alg
    (fun n h ↦ ∀ j, β (rec n h) j n h < ⨅ θ ∈ A (rec n h) j, Z (rec n h) j n h θ) hstop
    (fun n ↦ Kernel.deterministic (rec n) (hrec n)) := (rfl)

@[simp]
lemma alg_coverGlrt : (coverGlrt alg A Z β rec hrec hstop).alg = alg := by
  rw [coverGlrt_def, alg_ofStop]

@[simp]
lemma mem_stopSet_coverGlrt {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (coverGlrt alg A Z β rec hrec hstop).stopSet ↔ ∀ j, β (rec h.1 h.2) j h.1 h.2 <
      ⨅ θ ∈ A (rec h.1 h.2) j, Z (rec h.1 h.2) j h.1 h.2 θ := by
  rw [coverGlrt_def, mem_stopSet_ofStop]

@[simp]
lemma output_coverGlrt (h : Σ n, Hist Unit α 𝓨 n) :
    (coverGlrt alg A Z β rec hrec hstop).output h = Measure.dirac (rec h.1 h.2) := by
  rw [coverGlrt_def, output_ofStop, Kernel.sigma_apply, Kernel.deterministic_apply]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {n : ℕ} {θ : Θ} {s : Set ℐ}

/-- The GLRT with pieces has stopped after `n` rounds if its stopping condition holds after `n`
rounds. -/
lemma stoppingTime_coverGlrt_le {ω : Ω} (hn : ∀ j, β (rec n (history O X Y n ω)) j n
      (history O X Y n ω) < ⨅ θ ∈ A (rec n (history O X Y n ω)) j,
        Z (rec n (history O X Y n ω)) j n (history O X Y n ω) θ) :
    (coverGlrt alg A Z β rec hrec hstop).stoppingTime O X Y ω ≤ n :=
  IdentAlg.stoppingTime_le_of_mem_stopSet
    ((mem_stopSet_coverGlrt alg A Z β rec hrec hstop).2 hn)

/-- **Error probability of the GLRT with pieces**, for every sampling rule. Let `s` be a
measurable set of answers, the correct answers of a model `θ`. The probability that the GLRT with
pieces stops with an answer `i ∉ s` is at most the probability that at some round `n`, the
recommended answer `i` is not in `s` and the evidence against `θ` exceeds the threshold for every
piece of `i` that contains `θ`. -/
theorem measureReal_histOutputMeasure_coverGlrt_le {env : Environment Unit α 𝓨}
    (hseq : IsAlgEnvSeq O X Y alg env P) (θ : Θ) (hs : MeasurableSet s) :
    (histOutputMeasure (coverGlrt alg A Z β rec hrec hstop) env).real
        {p | p.1 ∈ (coverGlrt alg A Z β rec hrec hstop).stopSet ∧ p.2 ∉ s} ≤
      P.real {ω | ∃ n, rec n (history O X Y n ω) ∉ s ∧ ∀ j, θ ∈ A (rec n (history O X Y n ω)) j →
        β (rec n (history O X Y n ω)) j n (history O X Y n ω) <
          Z (rec n (history O X Y n ω)) j n (history O X Y n ω) θ} := by
  rw [coverGlrt_def]
  refine (measureReal_histOutputMeasure_ofStop_deterministic_le hseq hs).trans
    (measureReal_mono fun ω ⟨n, hn_stop, hn_wrong⟩ ↦ ?_)
  exact ⟨n, hn_wrong, fun j hj ↦ (hn_stop j).trans_le (iInf₂_le θ hj)⟩

/-- **Error probability of the GLRT with pieces, for a choice of pieces containing the model**
([GK16, Proposition 12], for best arm identification), for every sampling rule. Let `s` be a
measurable set of answers, the correct answers of a model `θ`, and let `j i` be a piece of each
answer `i ∉ s` that contains `θ`. Then the probability that the GLRT with pieces stops with an
answer not in `s` is at most the probability that at some round `n`, for some answer `i ∉ s`, the
evidence `Z i (j i) n hₙ θ` against `θ` exceeds the threshold `β i (j i) n hₙ`. -/
theorem measureReal_histOutputMeasure_coverGlrt_le_of_mem {env : Environment Unit α 𝓨}
    (hseq : IsAlgEnvSeq O X Y alg env P) (hs : MeasurableSet s) (j : (i : ℐ) → ι i)
    (hj : ∀ i ∉ s, θ ∈ A i (j i)) :
    (histOutputMeasure (coverGlrt alg A Z β rec hrec hstop) env).real
        {p | p.1 ∈ (coverGlrt alg A Z β rec hrec hstop).stopSet ∧ p.2 ∉ s} ≤
      P.real {ω | ∃ n, ∃ i ∉ s,
        β i (j i) n (history O X Y n ω) < Z i (j i) n (history O X Y n ω) θ} :=
  (measureReal_histOutputMeasure_coverGlrt_le alg A Z β rec hrec hstop hseq θ hs).trans
    (measureReal_mono fun _ ⟨n, hn, hn_dev⟩ ↦ ⟨n, _, hn, hn_dev _ (hj _ hn)⟩)

namespace IdentTask

variable (task : IdentTask α Θ ℐ 𝓨)

/-- **The GLRT with pieces is `δ`-PAC**, for every sampling rule and every task
([GK16, Proposition 12], [DK19, Theorem 10]): if on every admissible model `θ`, the probability
that at some round the recommended answer is not correct for `θ` and the evidence against `θ`
exceeds the threshold for every piece of that answer containing `θ` is at most `δ`, and the GLRT
with pieces stops almost surely, then it is `δ`-PAC on the task. -/
theorem isDeltaPAC_coverGlrt {δ : ℝ} (hc : ∀ θ ∈ task.M, MeasurableSet (task.correct θ))
    (hdev : ∀ θ ∈ task.M, (trajMeasure alg (Environment.bandit (task.ν θ))).real
      {ω | ∃ n, rec n (history IT.obs IT.action IT.feedback n ω) ∉ task.correct θ ∧
        ∀ j, θ ∈ A (rec n (history IT.obs IT.action IT.feedback n ω)) j →
          β (rec n (history IT.obs IT.action IT.feedback n ω)) j n
              (history IT.obs IT.action IT.feedback n ω) <
            Z (rec n (history IT.obs IT.action IT.feedback n ω)) j n
              (history IT.obs IT.action IT.feedback n ω) θ} ≤ δ)
    (h_stops : ∀ θ ∈ task.M,
      StopsAS (coverGlrt alg A Z β rec hrec hstop) (Environment.bandit (task.ν θ))) :
    task.IsDeltaPAC (coverGlrt alg A Z β rec hrec hstop) δ :=
  (isDeltaCorrectOnStop_iff.2 fun θ hθ ↦ (measureReal_histOutputMeasure_coverGlrt_le alg A Z β
    rec hrec hstop (IT.isAlgEnvSeq_trajMeasure alg _) θ (hc θ hθ)).trans (hdev θ hθ)).isDeltaPAC
    hc h_stops

end IdentTask

end LMLExplore.Identification

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {mℐ : MeasurableSpace ℐ} (task : IdentTask α Θ ℐ 𝓨) (Z : (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞)
  (alg : Algorithm Unit α 𝓨) (β : (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
  (rec : (n : ℕ) → Hist Unit α 𝓨 n → ℐ) (hrec : ∀ n, Measurable (rec n))
  (hstop : ∀ n, MeasurableSet {h | β n h < task.glr Z n h (rec n h)})
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {θ : Θ}

/-- The GLRT is the GLRT with the single piece `task.alt i` for each answer `i`, with the same
statistic and thresholds for all the answers. -/
lemma glrt_eq_coverGlrt :
    task.glrt Z alg β rec hrec hstop = coverGlrt alg (fun i (_ : Unit) ↦ task.alt i)
      (fun _ _ ↦ Z) (fun _ _ ↦ β) rec hrec (by simpa only [forall_const, glr_def] using hstop) := by
  rw [glrt_def, coverGlrt_def]
  congr 1
  simp only [forall_const, glr_def]

/-! ### Error probability of the GLRT -/

/-- **Error probability of the GLRT**, for every sampling rule (the reduction in the proof of
[GK16, Proposition 12]). For every model `θ`, the probability that the GLRT stops with an answer
that is not correct for `θ` is at most the probability of the deviation event
`∃ n, β n hₙ < Z n hₙ θ` of `θ`, along any algorithm-environment sequence of the sampling rule. Only
the probabilities in `env = Environment.bandit (task.ν θ)` matter for correctness; the inclusion of
the events holds in every environment. -/
theorem measureReal_histOutputMeasure_glrt_le {env : Environment Unit α 𝓨}
    (hseq : IsAlgEnvSeq O X Y alg env P) (hθ : θ ∈ task.M)
    (hc : MeasurableSet (task.correct θ)) :
    (histOutputMeasure (task.glrt Z alg β rec hrec hstop) env).real
        {p | p.1 ∈ (task.glrt Z alg β rec hrec hstop).stopSet ∧ p.2 ∉ task.correct θ} ≤
      P.real {ω | ∃ n, β n (history O X Y n ω) < Z n (history O X Y n ω) θ} := by
  rw [task.glrt_eq_coverGlrt Z alg β rec hrec hstop]
  exact (measureReal_histOutputMeasure_coverGlrt_le_of_mem alg _ _ _ rec hrec _ hseq hc
    (fun _ ↦ ()) fun _ hi ↦ task.mem_alt_iff.2 ⟨hθ, hi⟩).trans
    (measureReal_mono fun _ ⟨n, _, _, hn⟩ ↦ ⟨n, hn⟩)

/-- **Error probability of the GLRT along a run**, for every sampling rule. Along every run of the
GLRT, the probability that it stops with an answer that is not correct for the model `θ` is at
most the probability of the deviation event `∃ n, β n hₙ < Z n hₙ θ` of `θ`. -/
theorem measureReal_stoppingTime_ne_top_and_notMem_le_of_isRun_glrt {env : Environment Unit α 𝓨}
    {out : Ω → ℐ} (hrun : (task.glrt Z alg β rec hrec hstop).IsRun env O X Y out P)
    (hθ : θ ∈ task.M) (hc : MeasurableSet (task.correct θ)) :
    P.real {ω | (task.glrt Z alg β rec hrec hstop).stoppingTime O X Y ω ≠ ⊤ ∧
        out ω ∉ task.correct θ} ≤
      P.real {ω | ∃ n, β n (history O X Y n ω) < Z n (history O X Y n ω) θ} := by
  rw [hrun.measureReal_stoppingTime_ne_top_and_notMem_eq hc]
  exact task.measureReal_histOutputMeasure_glrt_le Z alg β rec hrec hstop
    (task.alg_glrt Z alg β rec hrec hstop ▸ hrun.isAlgEnvSeq) hθ hc

/-- **The GLRT is `δ`-PAC**, for every sampling rule and every task ([GK16, Proposition 12],
[DKM19, Theorem 1], [DK19, Theorem 10]): if on every admissible model `θ` the deviation event
`∃ n, β n hₙ < Z n hₙ θ` has probability at most `δ` and the GLRT stops almost surely, then it is
`δ`-PAC on the task. -/
theorem isDeltaPAC_glrt {δ : ℝ} (hc : ∀ θ ∈ task.M, MeasurableSet (task.correct θ))
    (hdev : ∀ θ ∈ task.M, (trajMeasure alg (Environment.bandit (task.ν θ))).real
      {ω | ∃ n, β n (history IT.obs IT.action IT.feedback n ω) <
        Z n (history IT.obs IT.action IT.feedback n ω) θ} ≤ δ)
    (h_stops : ∀ θ ∈ task.M,
      StopsAS (task.glrt Z alg β rec hrec hstop) (Environment.bandit (task.ν θ))) :
    task.IsDeltaPAC (task.glrt Z alg β rec hrec hstop) δ :=
  (isDeltaCorrectOnStop_iff.2 fun θ hθ ↦ (task.measureReal_histOutputMeasure_glrt_le Z alg β rec
    hrec hstop (IT.isAlgEnvSeq_trajMeasure alg _) hθ (hc θ hθ)).trans (hdev θ hθ)).isDeltaPAC
    hc h_stops

/-! ### Sample complexity of the GLRT -/

/-- **Sample complexity of the GLRT from good events** [DKM19, Lemma 1], for every sampling rule.
If, along an algorithm-environment sequence of the sampling rule in `env`, the stopping condition
of the GLRT holds after `T` rounds on an event `E T` for every `T ≥ T₀`, then
`𝔼[τ] ≤ T₀ + ∑_{T ≥ T₀} P((E T)ᶜ)`. -/
theorem expectedStoppingTime_glrt_le_add_tsum {env : Environment Unit α 𝓨}
    (hseq : IsAlgEnvSeq O X Y alg env P) {E : ℕ → Set Ω} {T₀ : ℕ}
    (hE : ∀ T ≥ T₀, ∀ ω ∈ E T,
      β T (history O X Y T ω) < task.glr Z T (history O X Y T ω) (rec T (history O X Y T ω))) :
    expectedStoppingTime (task.glrt Z alg β rec hrec hstop) env ≤ T₀ + ∑' T, P (E (T + T₀))ᶜ :=
  expectedStoppingTime_le_add_tsum_measure_compl (by rwa [alg_glrt])
    fun T hT ω hω ↦ task.stoppingTime_glrt_le Z alg β rec hrec hstop (hE T hT ω hω)

/-- **Sample complexity of the GLRT from a stopping inequality** [DKM19, Lemma 1], for every
sampling rule. Suppose that, along an algorithm-environment sequence of the sampling rule in
`env`, for every `T ≥ T₁`, a round `T` on the event `E T` at which the stopping condition of the
GLRT fails satisfies `T ≤ B`. Then, with `T₀ = max T₁ (⌊B⌋₊ + 1)`,
`𝔼[τ] ≤ T₀ + ∑_{T ≥ T₀} P((E T)ᶜ)`. -/
theorem expectedStoppingTime_glrt_le_add_tsum_of_le {env : Environment Unit α 𝓨}
    (hseq : IsAlgEnvSeq O X Y alg env P) {E : ℕ → Set Ω} {T₁ : ℕ} {B : ℝ}
    (hE : ∀ T ≥ T₁, ∀ ω ∈ E T,
      task.glr Z T (history O X Y T ω) (rec T (history O X Y T ω)) ≤ β T (history O X Y T ω) →
        (T : ℝ) ≤ B) :
    expectedStoppingTime (task.glrt Z alg β rec hrec hstop) env ≤
      (max T₁ (⌊B⌋₊ + 1) : ℕ) + ∑' T, P (E (T + max T₁ (⌊B⌋₊ + 1)))ᶜ := by
  refine task.expectedStoppingTime_glrt_le_add_tsum Z alg β rec hrec hstop hseq
    fun T hT ω hω ↦ not_le.1 fun hle ↦ ?_
  -- a round `T ≥ ⌊B⌋₊ + 1` at which the GLRT does not stop would have `B < T ≤ B`
  have hB : B < T := (Nat.lt_floor_add_one B).trans_le (by exact_mod_cast le_of_max_le_right hT)
  exact (hE T (le_of_max_le_left hT) ω hω hle).not_gt hB

/-- **Non-asymptotic sample complexity of the GLRT** [DKM19, Lemmas 1–2], for every sampling
rule. Let `C ≥ 0` and `x > 1` with `κ = C (1 + log x) / (2 √(x log x)) < 1`. Suppose that, along
an algorithm-environment sequence of the sampling rule in `env`, for every `T ≥ T₁`, a round `T`
on the event `E T` at which the stopping condition of the GLRT fails satisfies the stopping
inequality `T - C √(T log T) ≤ x`. Then, with `T₀ = max T₁ (⌊x + C √(x log x) / (1 - κ)⌋₊ + 1)`,
`𝔼[τ] ≤ T₀ + ∑_{T ≥ T₀} P((E T)ᶜ)`.

In [DKM19], `x = log (1 / δ) / D` for the value `D` of the pure exploration game, so that
`T₀ = log (1 / δ) / D (1 + o(1))` as `δ → 0` (`Real.isLittleO_mul_sqrt_mul_log_div_id_atTop`). -/
theorem expectedStoppingTime_glrt_le_add_tsum_of_sub_mul_sqrt_mul_log_le
    {env : Environment Unit α 𝓨} (hseq : IsAlgEnvSeq O X Y alg env P) {E : ℕ → Set Ω} {T₁ : ℕ}
    {C x : ℝ} (hC : 0 ≤ C) (hx : 1 < x) (hκ : C * (1 + Real.log x) / (2 * √(x * Real.log x)) < 1)
    (hE : ∀ T ≥ T₁, ∀ ω ∈ E T,
      task.glr Z T (history O X Y T ω) (rec T (history O X Y T ω)) ≤ β T (history O X Y T ω) →
        (T : ℝ) - C * √(T * Real.log T) ≤ x) :
    expectedStoppingTime (task.glrt Z alg β rec hrec hstop) env ≤
      (max T₁ (⌊x + C * √(x * Real.log x) /
        (1 - C * (1 + Real.log x) / (2 * √(x * Real.log x)))⌋₊ + 1) : ℕ) +
      ∑' T, P (E (T + max T₁ (⌊x + C * √(x * Real.log x) /
        (1 - C * (1 + Real.log x) / (2 * √(x * Real.log x)))⌋₊ + 1)))ᶜ :=
  task.expectedStoppingTime_glrt_le_add_tsum_of_le Z alg β rec hrec hstop hseq fun T hT ω hω hle ↦
    Real.le_add_mul_sqrt_mul_log_div_of_sub_le hC hx hκ (hE T hT ω hω hle)

end LMLExplore.Identification.IdentTask

/-! ### Asymptotic sample complexity of the GLRT -/

namespace LMLExplore.Identification

open Filter Topology Real

open scoped NNReal

section AsymptoticallyTight

variable {α 𝓨 : Type*} {β : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  {H H' : (n : ℕ) → Set (Hist Unit α 𝓨 n)}

/-- A family of thresholds `β δ n h` is *asymptotically tight* on the sets `H n` of histories of `n`
rounds if, for every `ε > 0` and all small enough `δ > 0`,
`β δ n h ≤ (1 + ε) log (1 / δ) + ε n` for every `n ≥ ε log (1 / δ)` and every `h ∈ H n`.
This contains the asymptotically tight families of [JDK23, Definition 8]
(`isAsymptoticallyTightOn_of_le_add`). The thresholds are not constrained during the first
`o(log (1 / δ))` rounds, nor on the histories that are not in `H n`, on which they may be
infinite. -/
def IsAsymptoticallyTightOn (β : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
    (H : (n : ℕ) → Set (Hist Unit α 𝓨 n)) : Prop :=
  ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ n : ℕ, ε * log (1 / δ) ≤ n → ∀ h ∈ H n,
    β δ n h ≤ ENNReal.ofReal ((1 + ε) * log (1 / δ) + ε * n)

lemma isAsymptoticallyTightOn_iff :
    IsAsymptoticallyTightOn β H ↔
      ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ n : ℕ, ε * log (1 / δ) ≤ n → ∀ h ∈ H n,
        β δ n h ≤ ENNReal.ofReal ((1 + ε) * log (1 / δ) + ε * n) := Iff.rfl

/-- Asymptotic tightness on sets of histories implies asymptotic tightness on smaller sets. -/
lemma IsAsymptoticallyTightOn.mono (hβ : IsAsymptoticallyTightOn β H) (hH : ∀ n, H' n ⊆ H n) :
    IsAsymptoticallyTightOn β H' :=
  fun ε hε ↦ (hβ ε hε).mono fun _ h n hn _ hh ↦ h n hn _ (hH n hh)

/-- **The asymptotically tight families of thresholds of [JDK23, Definition 8]**. If, for all small
enough `δ`, the thresholds satisfy `β δ n h ≤ f δ + g n` for every `n ≥ N δ` and `h ∈ H n`, where
`limsup_{δ → 0} f δ / log (1 / δ) ≤ 1`, `limsup_{δ → 0} N δ / log (1 / δ) ≤ 0` and
`limsup_{n → ∞} g n / n ≤ 0`, then they are asymptotically tight on `H`. In [JDK23, Definition 8],
`g n = C n ^ p` with `p < 1`, and `H n` is the set of all histories. -/
lemma isAsymptoticallyTightOn_of_le_add {f N : ℝ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, f δ ≤ (1 + ε) * log (1 / δ))
    (hN : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, N δ ≤ ε * log (1 / δ))
    (hg : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, g n ≤ ε * n)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n : ℕ, N δ ≤ n → ∀ h ∈ H n,
      β δ n h ≤ ENNReal.ofReal (f δ + g n)) :
    IsAsymptoticallyTightOn β H := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hg ε hε)
  filter_upwards [hf ε hε, hN ε hε, hβ,
    (tendsto_log_one_div_nhdsGT_zero.const_mul_atTop hε).eventually_ge_atTop (n₀ : ℝ)]
    with δ hfδ hNδ hβδ hδ n hn h hh
  exact (hβδ n (hNδ.trans hn) h hh).trans
    (ENNReal.ofReal_le_ofReal (add_le_add hfδ (hn₀ n (Nat.cast_le.1 (hδ.trans hn)))))

/-- Thresholds with `β δ n h ≤ log (1 / δ) + f n` from a round `n₀` on, where `f n ≤ ε n` eventually
for every `ε > 0`, are asymptotically tight on all histories. -/
lemma isAsymptoticallyTightOn_univ_of_le_log_add {f : ℕ → ℝ}
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ ε * n) {n₀ : ℕ}
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (1 / δ) + f n)) :
    IsAsymptoticallyTightOn β fun _ ↦ Set.univ := by
  have hL := tendsto_log_one_div_nhdsGT_zero
  refine isAsymptoticallyTightOn_of_le_add (f := fun δ ↦ log (1 / δ)) (N := fun _ ↦ n₀)
    (fun ε hε ↦ ?_) (fun ε hε ↦ (hL.const_mul_atTop hε).eventually_ge_atTop _) hf ?_
  · filter_upwards [hL.eventually_ge_atTop 0] with δ hδ
    nlinarith
  · exact hβ.mono fun δ hβδ n hn h _ ↦ hβδ n (Nat.cast_le.1 hn) h

/-- The thresholds `log (r n / δ)` of [GK16, Theorem 14], with `r n = O(n ^ p)`, are asymptotically
tight on all histories, as are thresholds that are at most `log (r n / δ)` from a round `n₀` on. -/
lemma isAsymptoticallyTightOn_univ_of_le_log_div {r : ℕ → ℝ} {p : ℝ}
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p) {n₀ : ℕ}
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    IsAsymptoticallyTightOn β fun _ ↦ Set.univ := by
  refine isAsymptoticallyTightOn_univ_of_le_log_add (f := fun n ↦ log (r n)) (n₀ := n₀)
    (fun ε hε ↦ eventually_log_le_mul_of_isBigO hr hε) ?_
  filter_upwards [hβ, Ioo_mem_nhdsGT one_pos] with δ hβδ hδ n hn h
  exact (hβδ n hn h).trans
    (ENNReal.ofReal_le_ofReal (log_div_le_log_one_div_add_log _ hδ.1 hδ.2.le))

end AsymptoticallyTight

namespace IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {mℐ : MeasurableSpace ℐ} (task : IdentTask α Θ ℐ 𝓨) (Z : (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞)
  (alg : Algorithm Unit α 𝓨) {β : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  (rec : (n : ℕ) → Hist Unit α 𝓨 n → ℐ)
  (hrec : ∀ n, Measurable (rec n))
  (hstop : ∀ δ n, MeasurableSet {h | β δ n h < task.glr Z n h (rec n h)})
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨}
  {E : ℕ → Set Ω} {κ c : ℝ≥0} {T₀ : ℕ}

/-- **Asymptotic sample complexity of the GLRT** (the reduction in the proof of
[GK16, Theorem 14]), for every sampling rule. Consider the GLRTs with thresholds `β δ` that are
asymptotically tight on sets `H n` of histories: for every `ε > 0` and all small enough `δ`,
`β δ n h ≤ (1 + ε) log (1 / δ) + ε n` for `n ≥ ε log (1 / δ)` and `h ∈ H n`. Suppose that, along an
algorithm-environment sequence of the sampling rule in `env`, on an event `E T`, the history of
the first `T` rounds is in `H T` and the GLR statistic of the recommended answer after `T` rounds
is at least `κ T`, for every `T ≥ T₀`, and that `∑ T, P((E T)ᶜ) < ∞`. Then
`𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > 1 / κ`, that is,
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ 1 / κ`.

For an asymptotically optimal sampling rule, `κ` is any rate below the inverse `T*(θ)⁻¹` of the
characteristic time. -/
theorem eventually_expectedStoppingTime_glrt_le (hseq : IsAlgEnvSeq O X Y alg env P)
    (hE_sum : ∑' T, P (E T)ᶜ ≠ ∞) (hκc : 1 < κ * c) {H : (n : ℕ) → Set (Hist Unit α 𝓨 n)}
    (hE : ∀ T ≥ T₀, ∀ ω ∈ E T, history O X Y T ω ∈ H T ∧
      κ * T ≤ task.glr Z T (history O X Y T ω) (rec T (history O X Y T ω)))
    (hβ : IsAsymptoticallyTightOn β H) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.glrt Z alg (β δ) rec hrec (hstop δ)) env ≤
      c * ENNReal.ofReal (log (1 / δ)) := by
  obtain ⟨ε, hε, h_cross⟩ :=
    Real.exists_eventually_exists_add_le_mul_and_forall_ofReal_lt_mul hκc
  filter_upwards [hβ ε hε, h_cross T₀ hE_sum] with δ hβδ ⟨N, hN₀, hNc, hN⟩
  -- From `N` rounds on, the stopping condition holds on `E T`, so `𝔼[τ_δ] ≤ N + ∑ T, P((E T)ᶜ)`.
  have h_stop : ∀ T ≥ N, ∀ ω ∈ E T,
      β δ T (history O X Y T ω) <
        task.glr Z T (history O X Y T ω) (rec T (history O X Y T ω)) := fun T hT ω hω ↦
    have hET := hE T (hN₀.trans hT) ω hω
    ((hβδ T (hN T hT).1 _ hET.1).trans_lt (hN T hT).2).trans_le hET.2
  calc expectedStoppingTime (task.glrt Z alg (β δ) rec hrec (hstop δ)) env
  _ ≤ N + ∑' T, P (E (T + N))ᶜ :=
    task.expectedStoppingTime_glrt_le_add_tsum Z alg (β δ) rec hrec (hstop δ) hseq h_stop
  _ ≤ N + ∑' T, P (E T)ᶜ := add_le_add_right
    (tsum_comp_le_tsum_of_injective (add_left_injective N) fun T ↦ P (E T)ᶜ) _
  _ ≤ c * ENNReal.ofReal (log (1 / δ)) := hNc

end IdentTask

end LMLExplore.Identification

/-! ### The plug-in GLR statistic -/

namespace LMLExplore.Identification.IdentTask

open Filter Topology Real

open scoped NNReal

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] [DecidableEq α] {mα : MeasurableSpace α}
  {m𝓨 : MeasurableSpace 𝓨} (task : IdentTask α Θ ℐ 𝓨) (est : (n : ℕ) → Hist Unit α 𝓨 n → Θ)
  {n : ℕ} {h : Hist Unit α 𝓨 n} {i : ℐ}

/-- The *plug-in statistic* of the estimator `est`: the statistic `∑ a, N_a KL(ν_a(θ̂), ν_a(λ))` of
the history `h` of the first `n` rounds against the model `λ`, with `N_a` the number of pulls of
the arm `a` in `h` and `θ̂ = est n h` the estimate of the model from `h`. It is the transportation
cost from the estimated model `θ̂` to `λ` with the pull counts as allocation. When the arm laws of
the models are the members of exponential families with divergence `d`, indexed by their means,
the estimate is the vector `μ̂` of empirical means, and `μ̂` and `λ` are vectors of means of the
families, it is `∑ a, N_a d(μ̂_a, λ_a)`, the log-likelihood ratio of the maximum-likelihood model
against `λ`. -/
noncomputable def plugInCost (n : ℕ) (h : Hist Unit α 𝓨 n) (θ' : Θ) : ℝ≥0∞ :=
  task.cost (fun a ↦ (pullCount' n h a : ℝ)) (est n h) θ'

lemma plugInCost_def (n : ℕ) (h : Hist Unit α 𝓨 n) (θ' : Θ) :
    task.plugInCost est n h θ' = task.cost (fun a ↦ (pullCount' n h a : ℝ)) (est n h) θ' :=
  (rfl)

/-- The GLR statistic of the plug-in statistic is the cost `D(θ̂, N, ¬i)` of the alternatives to
`i` from the estimated model `θ̂ = est n h` with the pull counts `N` as allocation. -/
lemma glr_plugInCost :
    task.glr (task.plugInCost est) n h i =
      task.altCost (est n h) (fun a ↦ (pullCount' n h a : ℝ)) i :=
  task.glr_eq_altCost fun _ _ ↦ task.plugInCost_def est n h _

/-- After `n ≠ 0` rounds, the GLR statistic of the plug-in statistic is `n D(θ̂, N / n, ¬i)`, with
the estimated model `θ̂ = est n h` and the proportions of pulls `N / n` as allocation. -/
lemma glr_plugInCost_eq_mul (hn : n ≠ 0) :
    task.glr (task.plugInCost est) n h i =
      n * task.altCost (est n h) (fun a ↦ (pullCount' n h a : ℝ) / n) i := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h_smul :
      (fun a ↦ (pullCount' n h a : ℝ)) = (n : ℝ≥0) • fun a ↦ (pullCount' n h a : ℝ) / n := by
    ext a
    simp [NNReal.smul_def, field]
  rw [glr_plugInCost, h_smul, task.altCost_smul hn', ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_natCast]

/-! ### Sample complexity of the plug-in GLRT -/

section SampleComplexity

open Metric

variable [TopologicalSpace Θ] {θ : Θ} {W : Set (α → ℝ)} {κ : ℝ≥0} {rec : Θ → ℐ}

/-- **Linear growth of the plug-in statistic near a model** [GK16, proof of Theorem 14]. Let `W`
be a compact set of allocations such that `(θ', w) ↦ D(θ', w, ¬i)` is lower semicontinuous at
`(θ, w)` on the allocations of the simplex for every `w ∈ W`, let `κ < D(θ, w, ¬i)` for every
`w ∈ W`, and let the recommendation be `i` near `θ`. Then there are a neighbourhood `U` of `θ` and
a neighbourhood `V` of `W` such that, after `n ≠ 0` rounds with history `h`, if the estimate
`θ̂ = est n h` is in `U` and the proportions of pulls `N / n` are in `V`, then the GLR statistic of
the recommendation `rec(θ̂)` is at least `κ n`. -/
lemma exists_mem_nhds_mul_le_glr_plugInCost (hW : IsCompact W)
    (h_lsc : ∀ w ∈ W, LowerSemicontinuousWithinAt
      (fun q : Θ × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (θ, w))
    (hκ : ∀ w ∈ W, (κ : ℝ≥0∞) < task.altCost θ w i) (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i) :
    ∃ U ∈ 𝓝 θ, ∃ V ∈ 𝓝ˢ W, ∀ n ≠ 0, ∀ h : Hist Unit α 𝓨 n, est n h ∈ U →
      (fun a ↦ (pullCount' n h a : ℝ) / n) ∈ V →
        κ * n ≤ task.glr (task.plugInCost est) n h (rec (est n h)) := by
  -- Near `θ`, on the allocations of a thickening of `W`, the cost of the alternatives exceeds `κ`.
  obtain ⟨U, hU, η, hη, hUη⟩ := hW.exists_forall_mem_thickening_lt_of_lowerSemicontinuousWithinAt
    h_lsc hκ
  refine ⟨U ∩ {θ' | rec θ' = i}, inter_mem hU hrec_eq, thickening η W,
    thickening_mem_nhdsSet W hη, fun n hn h hθ hV ↦ ?_⟩
  rw [hθ.2, glr_plugInCost_eq_mul task est hn, mul_comm]
  exact mul_le_mul_right (hUη _ hθ.1 _ (pullCount'_div_mem_simplex _ hn) hV).le _

variable {mℐ : MeasurableSpace ℐ} (alg : Algorithm Unit α 𝓨)
  {hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h)}
  {β : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | β δ n h < task.glr (task.plugInCost est) n h (rec (est n h))}}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨}

/-- **Asymptotic sample complexity of the plug-in GLRT** [GK16, proof of Theorem 14], for every
task, every topological space of models, every estimator and every sampling rule. Let `W` be a
compact set of allocations such that `(θ', w) ↦ D(θ', w, ¬i)` is lower semicontinuous at `(θ, w)`
on the allocations of the simplex for every `w ∈ W`, and let the GLRT use the plug-in statistic of
the estimator `θ̂` and recommend `i` near `θ`, with thresholds that are asymptotically tight on sets
`H n` of histories. Suppose that the allocations converge on good events: along an
algorithm-environment sequence of the sampling rule in `env`, for all neighbourhoods `U` of `θ` and
`V` of `W`, there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, the
estimate `θ̂_T` is in `U`, the proportions of pulls `N(T) / T` are in `V` and the history of the
first `T` rounds is in `H T`. Then `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every
`c > (inf_{w ∈ W} D(θ, w, ¬i))⁻¹`:
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ (inf_{w ∈ W} D(θ, w, ¬i))⁻¹`. -/
theorem eventually_expectedStoppingTime_glrt_plugInCost_le (hseq : IsAlgEnvSeq O X Y alg env P)
    (hW : IsCompact W)
    (h_lsc : ∀ w ∈ W, LowerSemicontinuousWithinAt
      (fun q : Θ × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (θ, w))
    (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i) {H : (n : ℕ) → Set (Hist Unit α 𝓨 n)}
    (h_conv : ∀ U ∈ 𝓝 θ, ∀ V ∈ 𝓝ˢ W, ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T in atTop, ∀ ω ∈ E T, est T (history O X Y T ω) ∈ U ∧
        (fun a ↦ (pullCount X a T ω : ℝ) / T) ∈ V ∧ history O X Y T ω ∈ H T)
    {c : ℝ≥0} (hc : (⨅ w ∈ W, task.altCost θ w i)⁻¹ < c)
    (hβ : IsAsymptoticallyTightOn β H) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.glrt (task.plugInCost est) alg (β δ)
      (fun n h ↦ rec (est n h)) hrec (hstop δ)) env ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  -- A rate `κ` with `c⁻¹ < κ < D(θ, w, ¬i)` for all `w ∈ W`, at which the GLR statistic grows on
  -- the good events of the neighbourhoods of `exists_mem_nhds_mul_le_glr_plugInCost`.
  obtain ⟨κ, hκ, hκc⟩ := ENNReal.exists_nnreal_lt_one_lt_mul_of_inv_lt hc
  obtain ⟨U, hU, V, hV, hUV⟩ := task.exists_mem_nhds_mul_le_glr_plugInCost est hW h_lsc
    (fun w hw ↦ hκ.trans_le (iInf₂_le w hw)) hrec_eq
  obtain ⟨E, hE_sum, hE⟩ := h_conv U hU V hV
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hE.and (eventually_ne_atTop 0))
  refine task.eventually_expectedStoppingTime_glrt_le (task.plugInCost est) alg _ hrec hstop hseq
    hE_sum hκc (T₀ := T₁) (fun T hT ω hω ↦ ?_) hβ
  obtain ⟨hTE, hT0⟩ := hT₁ T hT
  obtain ⟨hθ, hN, hH⟩ := hTE ω hω
  refine ⟨hH, hUV T hT0 _ hθ ?_⟩
  simpa only [pullCount_eq_pullCount' (O := O) (R' := Y)] using hN

end SampleComplexity

end LMLExplore.Identification.IdentTask

/-! ### Union-bound thresholds and levels -/

namespace LMLExplore.Identification

open Filter Topology Real Asymptotics

/-- The GLR stopping threshold `K log (2 n (n + 1)) + x` after `n` rounds, for `K` arms and the
level `x` [LS, Lemma 33.7]. For Gaussian arms and a level `x ≥ K`, the GLRT with these thresholds
stops with an incorrect answer with probability at most `(x / K) ^ K exp (K - x)`
(`IdentTask.measureReal_histOutputMeasure_glrt_unionBoundThreshold_le`). -/
noncomputable def unionBoundThreshold (K : ℕ) (x : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (K * log (2 * n * (n + 1)) + x)

lemma unionBoundThreshold_def (K : ℕ) (x : ℝ) (n : ℕ) :
    unionBoundThreshold K x n = ENNReal.ofReal (K * log (2 * n * (n + 1)) + x) := (rfl)

/-- The level `x_δ = log (1 / δ) + 2 K (1 + log (1 + log (1 / δ)))` of confidence `δ` for `K`
arms: an explicit upper bound on the inverse at `δ` of the decreasing map
`x ↦ (x / K) ^ K exp (K - x)` on `[K, ∞)` (`div_pow_mul_exp_sub_unionBoundLevel_le`), with
`x_δ = (1 + o(1)) log (1 / δ)` as `δ → 0` (`isLittleO_unionBoundLevel_sub_log`). -/
noncomputable def unionBoundLevel (K : ℕ) (δ : ℝ) : ℝ :=
  log (1 / δ) + 2 * K * (1 + log (1 + log (1 / δ)))

lemma unionBoundLevel_def (K : ℕ) (δ : ℝ) :
    unionBoundLevel K δ = log (1 / δ) + 2 * K * (1 + log (1 + log (1 / δ))) := (rfl)

variable {K : ℕ} {δ : ℝ}

/-- For `δ ∈ (0, 1]`, the level `x_δ` is at least `K`, as the deviation inequality of
`SequentialLearning/SubGaussianDeviation.lean` requires. -/
lemma card_le_unionBoundLevel (hδ : 0 < δ) (hδ1 : δ ≤ 1) : (K : ℝ) ≤ unionBoundLevel K δ := by
  have hL : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hδ hδ1)
  have hlog : 0 ≤ log (1 + log (1 / δ)) := log_nonneg (by linarith)
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  rw [unionBoundLevel_def]
  nlinarith

/-- **The level `x_δ` has confidence `δ`**: for `K` arms and `δ ∈ (0, 1]`,
`(x_δ / K) ^ K exp (K - x_δ) ≤ δ`. -/
theorem div_pow_mul_exp_sub_unionBoundLevel_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (unionBoundLevel K δ / K) ^ K * exp (K - unionBoundLevel K δ) ≤ δ := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp [unionBoundLevel_def, exp_log hδ]
  set L := log (1 / δ) with hL_def
  have hL : 0 ≤ L := log_nonneg (one_le_one_div hδ hδ1)
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hK)
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hL1 : 0 < 1 + L := by linarith
  have hx0 : 0 ≤ unionBoundLevel K δ / K :=
    div_nonneg (hK0.le.trans (card_le_unionBoundLevel hδ hδ1)) hK0.le
  have hexp : exp (1 + 2 * log (1 + L)) = exp 1 * (1 + L) ^ 2 := by
    rw [exp_add, two_mul, exp_add, exp_log hL1, sq]
  -- `x_δ / K ≤ e (1 + L)²`, with `L = log (1 / δ)`.
  have h_le : unionBoundLevel K δ / K ≤ exp 1 * (1 + L) ^ 2 := by
    have hlog : log (1 + L) ≤ L := by linarith [log_le_sub_one_of_pos hL1]
    have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    rw [div_le_iff₀ hK0, unionBoundLevel_def, ← hL_def]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 he) hK0.le) (sq_nonneg (1 + L)),
      mul_le_mul_of_nonneg_left hlog hK0.le, mul_le_mul_of_nonneg_right hK1 hL]
  calc (unionBoundLevel K δ / K) ^ K * exp (K - unionBoundLevel K δ)
  _ ≤ (exp 1 * (1 + L) ^ 2) ^ K * exp (K - unionBoundLevel K δ) := by
    gcongr
  _ = exp (-L) := by
    rw [← hexp, ← exp_natCast_mul, ← exp_add, unionBoundLevel_def, ← hL_def]
    ring_nf
  _ = δ := by rw [hL_def, one_div, log_inv, neg_neg, exp_log hδ]

/-- For `δ ∈ (0, 1]` and `k` events, the level `x_{δ / k}` is at least `K`. -/
lemma card_le_unionBoundLevel_div (k : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (K : ℝ) ≤ unionBoundLevel K (δ / k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [unionBoundLevel_def]
    linarith [K.cast_nonneg (α := ℝ)]
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hk)
  exact card_le_unionBoundLevel (div_pos hδ (zero_lt_one.trans_le hk1))
    ((div_le_one₀ (zero_lt_one.trans_le hk1)).2 (hδ1.trans hk1))

/-- **The level `x_{δ / k}` has confidence `δ` for a union bound over `k` events**: for `K` arms,
`δ ∈ (0, 1]` and `k` events, `k (x / K) ^ K exp (K - x) ≤ δ` for `x = x_{δ / k}`. -/
theorem natCast_mul_div_pow_mul_exp_sub_unionBoundLevel_div_le (k : ℕ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    k * ((unionBoundLevel K (δ / k) / K) ^ K * exp (K - unionBoundLevel K (δ / k))) ≤ δ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hδ.le
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hk)
  rw [← le_div_iff₀' hk0]
  exact div_pow_mul_exp_sub_unionBoundLevel_le (div_pos hδ hk0)
    ((div_le_one₀ hk0).2 (hδ1.trans hk1))

/-- **The level `x_δ` is `(1 + o(1)) log (1 / δ)`** as `δ → 0`: `x_δ - log (1 / δ)` is
negligible compared to `log (1 / δ)`. -/
theorem isLittleO_unionBoundLevel_sub_log (K : ℕ) :
    (fun δ ↦ unionBoundLevel K δ - log (1 / δ)) =o[𝓝[>] 0] fun δ ↦ log (1 / δ) := by
  -- `2 K (1 + log (1 + L)) = o(L)` as `L → ∞`.
  have h_add : (fun L : ℝ ↦ 1 + L) =O[atTop] id :=
    (isLittleO_const_id_atTop (1 : ℝ)).isBigO.add (isBigO_refl _ _)
  have h_log : (fun L : ℝ ↦ log (1 + L)) =o[atTop] id :=
    (isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_left _ 1 tendsto_id)).trans_isBigO
      h_add
  have h : (fun L : ℝ ↦ 2 * K * (1 + log (1 + L))) =o[atTop] id :=
    ((isLittleO_const_id_atTop (1 : ℝ)).add h_log).const_mul_left _
  refine (h.comp_tendsto tendsto_log_one_div_nhdsGT_zero).congr_left fun δ ↦ ?_
  simp only [Function.comp_apply, unionBoundLevel_def]
  ring

/-- For every `ε > 0`, the level is at most `(1 + ε) log (1 / δ)` for all small enough `δ`. -/
lemma eventually_unionBoundLevel_le (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, unionBoundLevel K δ ≤ (1 + ε) * log (1 / δ) := by
  filter_upwards [(isLittleO_unionBoundLevel_sub_log K).bound hε, Ioo_mem_nhdsGT one_pos]
    with δ h hδ
  have hL : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hδ.1 hδ.2.le)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hL] at h
  linarith [le_abs_self (unionBoundLevel K δ - log (1 / δ))]

/-- The level decreases with the confidence: `x_δ' ≤ x_δ` for `0 < δ ≤ δ' ≤ 1`. -/
lemma antitoneOn_unionBoundLevel (K : ℕ) : AntitoneOn (unionBoundLevel K) (Set.Ioc 0 1) := by
  intro δ hδ δ' hδ' hδδ'
  have hL' : 0 ≤ log (1 / δ') := log_nonneg (one_le_one_div hδ'.1 hδ'.2)
  have hL : log (1 / δ') ≤ log (1 / δ) :=
    log_le_log (one_div_pos.2 hδ'.1) (one_div_le_one_div_of_le hδ.1 hδδ')
  have hlog : log (1 + log (1 / δ')) ≤ log (1 + log (1 / δ)) :=
    log_le_log (by linarith) (by linarith)
  rw [unionBoundLevel_def, unionBoundLevel_def]
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  nlinarith

/-- The rate `r n = (2 n (n + 1)) ^ K` of the union-bound thresholds is polynomial:
`r n = O(n ^ (2 K))`, the growth required of `r` by
`isAsymptoticallyTightOn_univ_of_le_log_div`. -/
lemma isBigO_two_mul_mul_add_one_pow (K : ℕ) :
    (fun n : ℕ ↦ (2 * n * (n + 1) : ℝ) ^ K) =O[atTop] fun n ↦ (n : ℝ) ^ ((2 * K : ℕ) : ℝ) := by
  have h : (fun n : ℕ ↦ (2 * n * (n + 1) : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    nlinarith
  simpa only [rpow_natCast, pow_mul] using h.pow K

/-- **Union-bound thresholds are thresholds `log (r n / δ)`** at a higher confidence: for every
`s > 1` and all small enough `δ > 0`, the thresholds `K log (2 n (n + 1)) + x_{δ ^ (1 / s)}` of the
confidence level `δ ^ (1 / s)` are at most `log ((2 n (n + 1)) ^ K / δ)` after `n ≥ 1` rounds, the
form of the thresholds of [GK16, Theorem 14] with `r n = (2 n (n + 1)) ^ K` polynomial in `n`. -/
lemma eventually_unionBoundThreshold_rpow_inv_le (K : ℕ) {s : ℝ} (hs : 1 < s) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ 1, unionBoundThreshold K (unionBoundLevel K (δ ^ s⁻¹)) n ≤
      ENNReal.ofReal (log ((2 * n * (n + 1) : ℝ) ^ K / δ)) := by
  have hs0 : 0 < s := one_pos.trans hs
  filter_upwards [(tendsto_rpow_nhdsGT_zero (inv_pos.2 hs0)).eventually
    (eventually_unionBoundLevel_le K (sub_pos.2 hs)), self_mem_nhdsWithin] with δ hδ hδ0 n hn
  have hδ0 : 0 < δ := Set.mem_Ioi.1 hδ0
  have hn' : (0 : ℝ) < 2 * n * (n + 1) := by
    have : (1 : ℝ) ≤ n := mod_cast hn
    positivity
  -- `x_{δ ^ (1 / s)} ≤ s log (1 / δ ^ (1 / s)) = log (1 / δ)`.
  have h_log : (1 + (s - 1)) * log (1 / δ ^ s⁻¹) = -log δ := by
    rw [one_div, log_inv, log_rpow hδ0]
    field_simp
    ring
  rw [unionBoundThreshold_def, log_div (pow_ne_zero _ hn'.ne') hδ0.ne', log_pow]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The thresholds `K log (2 n (n + 1)) + x_{(n + 1) ^ (-p)}` of the confidence levels
`(n + 1) ^ (-p)`, `p ≥ 0`, are `O(log n)`, hence `o(√n)`: for every `ε > 0`, they are at most
`ε √n` for all large `n`. They are the smallest radii of the confidence regions of Sticky
Track-and-Stop in `IdentTask.measure_exists_ge_notMem_confidenceRegion_le_of_klDiv_le`, which its
sample complexity bound requires to be `o(√n)`. -/
theorem eventually_unionBoundThreshold_unionBoundLevel_le_mul_sqrt (K : ℕ) {p ε : ℝ}
    (hp : 0 ≤ p) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      unionBoundThreshold K (unionBoundLevel K (((n : ℝ) + 1) ^ p)⁻¹) n ≤
        ENNReal.ofReal (ε * √(n : ℝ)) := by
  set A : ℝ := 2 * K + p + 2 * K * p
  set B : ℝ := (K + A) * log 2 + 2 * K
  have hA : 0 ≤ A := by positivity
  -- `A log n + B = o(√n)`.
  have h_o : (fun n : ℕ ↦ A * log n + B) =o[atTop] fun n : ℕ ↦ √(n : ℝ) :=
    (isLittleO_log_natCast_sqrt_natCast.const_mul_left A).add (isLittleO_const_sqrt_natCast B)
  filter_upwards [h_o.bound hε, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (sqrt_nonneg _)] at hn
  rw [unionBoundThreshold_def, unionBoundLevel_def, one_div, inv_inv,
    log_rpow (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((le_abs_self _).trans (by simpa using hn)))
  -- `log (n + 1) ≤ log 2 + log n`, `log (2 n (n + 1)) ≤ log 2 + 2 log (n + 1)` and
  -- `log (1 + p log (n + 1)) ≤ p log (n + 1)`.
  set L := log ((n : ℝ) + 1)
  have hL0 : 0 ≤ L := log_nonneg (by linarith)
  have hL : L ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have h_two : log (2 * n * (n + 1)) ≤ log 2 + 2 * L := by
    rw [← log_rpow (by positivity), ← log_mul two_ne_zero (by positivity)]
    refine log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    nlinarith
  have h_one_add : log (1 + p * L) ≤ p * L := by
    have := log_le_sub_one_of_pos (by positivity : 0 < 1 + p * L)
    linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 := mul_le_mul_of_nonneg_left h_two hK
  have h2 := mul_le_mul_of_nonneg_left h_one_add hK
  have h3 := mul_le_mul_of_nonneg_left hL hA
  simp only [A, B] at h3 ⊢
  nlinarith

end LMLExplore.Identification

/-! ### The GLRT with the union-bound thresholds -/

namespace LMLExplore.Identification.IdentTask

open Filter Topology

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {mℐ : MeasurableSpace ℐ} {task : IdentTask α Θ ℐ 𝓨} {Z : (n : ℕ) → Hist Unit α 𝓨 n → Θ → ℝ≥0∞}
  {alg : Algorithm Unit α 𝓨} {rec : (n : ℕ) → Hist Unit α 𝓨 n → ℐ}
  {hrec : ∀ n, Measurable (rec n)} {K : ℕ}
  {hstop : ∀ δ n, MeasurableSet
    {h | unionBoundThreshold K (unionBoundLevel K δ) n < task.glr Z n h (rec n h)}}
  {env : Environment Unit α 𝓨}

/-- **The GLRT with the union-bound thresholds stops almost surely.** If, for arbitrarily small
confidence levels `δ₀ > 0`, the GLRT with the thresholds `K log (2 n (n + 1)) + x_δ₀` has a finite
expected stopping time, then the GLRT with the thresholds `K log (2 n (n + 1)) + x_δ` stops almost
surely for every `δ ∈ (0, 1]`, since the level `x_δ` decreases with `δ`. -/
lemma stopsAS_glrt_unionBoundThreshold
    (h : ∃ᶠ δ in 𝓝[>] 0, expectedStoppingTime
      (task.glrt Z alg (fun n _ ↦ unionBoundThreshold K (unionBoundLevel K δ) n) rec hrec
        (hstop δ)) env ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    StopsAS (task.glrt Z alg (fun n _ ↦ unionBoundThreshold K (unionBoundLevel K δ) n) rec hrec
      (hstop δ)) env := by
  -- Some confidence level `δ₀ ≤ δ` has a finite expected stopping time, and the thresholds of `δ`
  -- are below those of `δ₀`.
  obtain ⟨δ₀, hδ₀, hδ₀δ⟩ := (h.and_eventually (Ioc_mem_nhdsGT hδ)).exists
  refine StopsAS.of_expectedStoppingTime_ne_top (ne_top_of_le_ne_top hδ₀
    (expectedStoppingTime_le_of_stopSet_subset (by simp only [alg_glrt]) fun h hh ↦ ?_))
  rw [mem_stopSet_glrt, unionBoundThreshold_def] at hh ⊢
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hh
  gcongr
  exact antitoneOn_unionBoundLevel _ ⟨hδ₀δ.1, hδ₀δ.2.trans hδ1⟩ ⟨hδ, hδ1⟩ hδ₀δ.2

end LMLExplore.Identification.IdentTask

/-! ### Thresholds with iterated-logarithm corrections -/

namespace LMLExplore.Identification

open Real

open scoped Finset

variable {α 𝓨 : Type*} [DecidableEq α]

/-- The GLR stopping threshold of Kaufmann and Koolen for the arms of a set `S` at the level `x`,
after `n` rounds with history `h` [KK21, Proposition 15]:
`3 ∑ a ∈ S, log (1 + log N_a) + #S 𝒞^exp(x / #S)`, with the pull counts `N_a` of `h` and the
calibration function `𝒞^exp` (`LMLExplore.calibrationExp`). The iterated-logarithm corrections
read the history through the pull counts. Each correction is nonnegative, and is written as a
separate term of the sum in `ℝ≥0∞`. -/
noncomputable def iteratedLogThreshold (S : Finset α) (x : ℝ) (n : ℕ) (h : Hist Unit α 𝓨 n) :
    ℝ≥0∞ :=
  ∑ a ∈ S, ENNReal.ofReal (3 * log (1 + log (pullCount' n h a))) +
    ENNReal.ofReal (#S * calibrationExp (x / #S))

lemma iteratedLogThreshold_def (S : Finset α) (x : ℝ) (n : ℕ) (h : Hist Unit α 𝓨 n) :
    iteratedLogThreshold S x n h =
      ∑ a ∈ S, ENNReal.ofReal (3 * log (1 + log (pullCount' n h a))) +
        ENNReal.ofReal (#S * calibrationExp (x / #S)) := (rfl)

/-- The threshold of the empty set of arms is `0`. -/
@[simp]
lemma iteratedLogThreshold_empty (x : ℝ) (n : ℕ) (h : Hist Unit α 𝓨 n) :
    iteratedLogThreshold ∅ x n h = 0 := by
  simp [iteratedLogThreshold_def]

/-- The threshold is a measurable function of the history. -/
lemma measurable_iteratedLogThreshold {mα : MeasurableSpace α} [MeasurableSingletonClass α]
    {m𝓨 : MeasurableSpace 𝓨} (S : Finset α) (x : ℝ) (n : ℕ) :
    Measurable fun h : Hist Unit α 𝓨 n ↦ iteratedLogThreshold S x n h := by
  simp_rw [iteratedLogThreshold_def]
  refine Measurable.add_const (Finset.measurable_sum _ fun a _ ↦ ?_) _
  exact ENNReal.measurable_ofReal.comp
    ((measurable_from_nat (f := fun k : ℕ ↦ 3 * log (1 + log k))).comp
      (measurable_pullCount' n a))

end LMLExplore.Identification
