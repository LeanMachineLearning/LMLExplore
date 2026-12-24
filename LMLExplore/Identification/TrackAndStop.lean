/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.CTracking
public import LMLExplore.Identification.DTracking
public import LMLExplore.Identification.GLR
public import LMLExplore.Identification.Task.Continuity
public import LMLExplore.Analysis.Convex.Normed
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Track-and-Stop

Track-and-Stop [GK16] is the fixed-confidence identification algorithm that samples the arms so
that their proportions of pulls follow an optimal allocation at the current estimate of the model,
and stops with the generalized likelihood ratio test. For an identification task with models `Θ`
and observations in `𝓨`, and an estimator `est` of the model, after `n` rounds with history `h`,
with pull counts `N_a` and estimated model `θ̂ = est n h`, it
* samples with the D-tracking rule of `Identification/DTracking.lean` or the C-tracking rule of
  `Identification/CTracking.lean`, whose target is `w(θ̂)` for a target map `w`, typically a
  selection of the optimal allocations `w*(θ̂, ¬i)`;
* recommends the answer `rec(θ̂)`, typically the correct answer of `θ̂`;
* stops when the GLR statistic of the plug-in statistic
  `GLR_n(h, ¬rec(θ̂)) = inf_{λ ∈ ¬rec(θ̂)} ∑ a, N_a KL(ν_a(θ̂), ν_a(λ))` exceeds a threshold
  `β n h`, which may depend on the history.

The sample complexity bounds below are first proved for any topological space of models and any
estimator that is close to the true model `μ` from every linear round `ε T` on, except on events
whose probabilities have a finite sum over `T`, and then applied to tasks whose models are vectors
of means `μ : α → ℝ` of arms with real observations, with the vector `μ̂` of empirical means as
estimator. Gaussian arms with unknown variances, whose estimator is the vector of empirical means
and variances, are in `Identification/Task/GaussianUnknownVariance/TrackAndStop.lean`. The bounds
follow from the sample complexity of the plug-in GLRT,
`IdentTask.eventually_expectedStoppingTime_glrt_plugInCost_le` of `Identification/GLR.lean`: if the
estimates converge to `μ` and the proportions of pulls `N(T) / T` converge to a compact set `W` of
allocations, on events whose complements have probabilities with a finite sum over `T`, if the
recommendation is `i` near `μ`, and if `(μ', w') ↦ D(μ', w', ¬i)` is lower semicontinuous at
`(μ, w)` for every `w ∈ W`, then `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every
`c > (inf_{w ∈ W} D(μ, w, ¬i))⁻¹`. The thresholds need to be asymptotically tight
(`IsAsymptoticallyTightOn`) only on the histories in which every arm has at least `√n / 2` pulls
(`exploredHist`), which contain the histories of both tracking rules from a fixed round on.

**Sample complexity with D-tracking** [GK16, Theorem 14]. Let the true model `μ` have rewards
dominated by exponential families with means `μ a`, let the target map be continuous at `μ` and the
recommendation be `i` near `μ`. By the forced exploration of D-tracking, for every `ε > 0` the
empirical means stay close to `μ` from round `ε T` on, except on events whose probabilities have a
finite sum over `T` [GK16, Lemma 19]. Outside these events, the targets `w(μ̂)` stay close to `w(μ)`
from round `ε T` on, so that the proportions of pulls `N(T) / T` are close to `w(μ)`. The reduction
above with `W = {w(μ)}` then gives, for thresholds `β δ n h ≤ log (r n / δ)` with `r n = O(n ^ p)`,
the bound `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > D(μ, w(μ), ¬i)⁻¹`,
provided `(μ', w') ↦ D(μ', w', ¬i)` is lower semicontinuous at `(μ, w(μ))`. When `w(μ)` is an
optimal allocation for the single correct answer `i` of `μ`, `D(μ, w(μ), ¬i) = T*(μ)⁻¹` and the
sample complexity of Track-and-Stop is at most the characteristic time:
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*(μ)`. This upper bound holds for all such thresholds,
including ones that are not `δ`-correct, such as `β = 0`.
Asymptotic optimality, that is, matching the lower bound `𝔼[τ_δ] ≥ T*(μ) kl(δ, 1 - δ)` of
`Identification/LowerBound.lean`, also needs the `δ`-correctness of the thresholds, which is not
proved here; for arms dominated by exponential families whose relative entropies are at most the
extended divergences of the families it is in `Identification/AsymptoticOptimality.lean`.

**Sample complexity with C-tracking** [DK19, Lemma 6 and Theorem 7]. When the optimal
allocations `w*(μ, ¬i)` are not unique, a selection `w` of them is in general not continuous at
`μ`, and the proportions of pulls of D-tracking, which follow the current targets, need not
converge. The optimal allocations form a convex compact set, and they are upper hemicontinuous
when `(μ', w') ↦ D(μ', w', ¬i)` is continuous [DK19, Lemma 28], so that the targets `w(μ̂(s))`
eventually lie in every neighbourhood of `w*(μ, ¬i)`. C-tracking makes the pull counts follow the
cumulated targets up to `(K - 1) (1 + √T)` [GK16, Lemma 7], and averages of points close to a
convex set are close to it: on the good events of forced exploration, the proportions of pulls
`N(T) / T` approach `w*(μ, ¬i)`. The reduction above with `W = w*(μ, ¬i)` then gives
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*(μ)` for Track-and-Stop with C-tracking, whatever the
selection of the optimal allocations. The two analyses share the step from forced exploration to
the good events, and differ only in how the proportions of pulls follow the targets.

**Union-bound thresholds.** The thresholds `K log (2 n (n + 1)) + x_δ` of `Identification/GLR.lean`,
which are `δ`-correct for Gaussian arms, are not of the form `log (r n / δ)`, since
`x_δ - log (1 / δ)` is unbounded, but for every `s > 1` they are at most
`log ((2 n (n + 1)) ^ K / δ ^ s)` for small `δ`. The bound at the confidence level `δ ^ s`
therefore gives `𝔼[τ_δ] ≤ c' s log (1 / δ)` for every `c' > T*(μ)`, and `c' s` is any constant
above `T*(μ)`. A finite expected stopping time at small `δ` gives almost sure stopping at every
`δ ∈ (0, 1]`, since the thresholds decrease with `δ` (`IdentTask.stopsAS_glrt_unionBoundThreshold`).

## Main definitions

* `IdentTask.trackAndStop task est w hw β rec hrec hstop`: Track-and-Stop with D-tracking of the
  targets `w(θ̂)`, recommendation `rec(θ̂)` and GLR stopping with the plug-in statistic of `est` and
  thresholds `β`.
* `IdentTask.cTrackAndStop task est w hw β rec hrec hstop`: Track-and-Stop with C-tracking of the
  targets `w(θ̂)`, recommendation `rec(θ̂)` and GLR stopping with the plug-in statistic of `est` and
  thresholds `β`.

## Main statements

* `IdentTask.eventually_expectedStoppingTime_trackAndStop_le_of_isAsymptoticallyTightOn`: the
  sample complexity with D-tracking for any space of models, any estimator that converges on good
  events and asymptotically tight thresholds: `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`,
  for every `c > D(θ, w(θ), ¬i)⁻¹`, if the target map is continuous at `θ`.
* `IdentTask.eventually_expectedStoppingTime_cTrackAndStop_le_of_isAsymptoticallyTightOn`:
  the same with C-tracking, for targets that converge to a convex compact set `C` and every
  `c > (inf_{v ∈ C} D(θ, v, ¬i))⁻¹`. In the same namespace `IdentTask`,
  `eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt_of_isAsymptoticallyTightOn`
  is the case of targets that are optimal allocations near `θ`, for every `c > T*(θ)`.
* `IdentTask.eventually_expectedStoppingTime_trackAndStop_le`: [GK16, Theorem 14] for any target
  map continuous at `μ`: `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every
  `c > D(μ, w(μ), ¬i)⁻¹`.
* `IdentTask.eventually_expectedStoppingTime_trackAndStop_le_of_charTime_lt`: **sample complexity
  at the characteristic time** [GK16, Theorem 14]: if `w(μ)` is an optimal allocation for the
  single correct answer `i` of `μ`, then `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for
  every `c > T*(μ)`. The `δ`-correctness of the thresholds, which turns this upper bound into
  asymptotic optimality, is not established here; see
  `IdentTask.tendsto_expectedStoppingTime_trackAndStop_unionBoundThreshold_div_log_of_klDiv_le`
  in `Identification/AsymptoticOptimality.lean`.
* `IdentTask.eventually_expectedStoppingTime_trackAndStop_unionBoundThreshold_le`: the same bound
  for the union-bound thresholds `K log (2 n (n + 1)) + x_δ` of `Identification/GLR.lean`.
* `IdentTask.stopsAS_trackAndStop_unionBoundThreshold`: with these thresholds, Track-and-Stop
  stops almost surely for every `δ ∈ (0, 1]`.
* `IdentTask.eventually_expectedStoppingTime_cTrackAndStop_le`: [DK19, Theorem 7] for targets that
  converge to a convex compact set `C`, the reduction with `W = C`: `𝔼[τ_δ] ≤ c log (1 / δ)` for
  all small enough `δ`, for every `c > (inf_{v ∈ C} D(μ, v, ¬i))⁻¹`.
* `IdentTask.eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt`: **sample complexity
  of Track-and-Stop with C-tracking at the characteristic time** [DK19, Theorem 7]: if the targets
  are optimal allocations near `μ` and `(μ', w') ↦ D(μ', w', ¬i)` is continuous within
  `univ ×ˢ simplex` at every `(μ, v)` with `v` in the simplex, then `𝔼[τ_δ] ≤ c log (1 / δ)` for
  all small enough `δ`, for every `c > T*(μ)`.
* `IdentTask.eventually_expectedStoppingTime_cTrackAndStop_unionBoundThreshold_le`,
  `IdentTask.stopsAS_cTrackAndStop_unionBoundThreshold`: the same bound for the union-bound
  thresholds, with which Track-and-Stop with C-tracking stops almost surely for every
  `δ ∈ (0, 1]`.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Section 3 and Theorem 14.
* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, Lemma 6 and Theorem 7.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Real
open scoped Topology ENNReal NNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] [DecidableEq α] {mα : MeasurableSpace α}
  {m𝓨 : MeasurableSpace 𝓨} (task : IdentTask α Θ ℐ 𝓨) (est : (n : ℕ) → Hist Unit α 𝓨 n → Θ)

/-! ### Track-and-Stop -/

variable [Nonempty α] [MeasurableSingletonClass α] {mℐ : MeasurableSpace ℐ}

/-- **Track-and-Stop** with D-tracking [GK16, Section 3], for any task and any estimator `est` of
the model: the GLRT of the task with the plug-in statistic `IdentTask.plugInCost est`, thresholds
`β`, the recommendation `rec(θ̂)` and the D-tracking sampling rule with targets `w(θ̂)`, where
`θ̂ = est n h` is the estimate of the model from the history `h` of the first `n` rounds. After `n`
rounds with history `h`, it stops if `β n h < GLR_n(h, ¬rec(θ̂))` and then answers `rec(θ̂)`. The
target map `w` is typically a selection of the optimal allocations `w*(θ̂, ¬rec(θ̂))`, and `rec(θ̂)`
a correct answer of `θ̂`. -/
noncomputable def trackAndStop (w : Θ → α → ℝ)
    (hw : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ w (est n h))
    (β : (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞) (rec : Θ → ℐ)
    (hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h))
    (hstop : ∀ n, MeasurableSet {h | β n h < task.glr (task.plugInCost est) n h (rec (est n h))}) :
    IdentAlg Unit α 𝓨 ℐ :=
  task.glrt (task.plugInCost est) (dTracking (fun n h ↦ w (est n h)) hw) β
    (fun n h ↦ rec (est n h)) hrec hstop

variable {w : Θ → α → ℝ} {hw : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ w (est n h)}
  {β : (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞} {rec : Θ → ℐ}
  {hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h)}
  {hstop : ∀ n, MeasurableSet {h | β n h < task.glr (task.plugInCost est) n h (rec (est n h))}}

lemma trackAndStop_def : task.trackAndStop est w hw β rec hrec hstop =
    task.glrt (task.plugInCost est) (dTracking (fun n h ↦ w (est n h)) hw) β
      (fun n h ↦ rec (est n h)) hrec hstop := (rfl)

/-- The sampling rule of Track-and-Stop is D-tracking of the targets `w(θ̂)`. -/
@[simp]
lemma alg_trackAndStop :
    (task.trackAndStop est w hw β rec hrec hstop).alg = dTracking (fun n h ↦ w (est n h)) hw := by
  rw [trackAndStop_def, alg_glrt]

/-- Track-and-Stop stops after the history `h` of the first `n` rounds iff the GLR statistic of
the recommendation `rec(θ̂)` exceeds the threshold `β n h`. -/
@[simp]
lemma mem_stopSet_trackAndStop {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (task.trackAndStop est w hw β rec hrec hstop).stopSet ↔
      β h.1 h.2 < task.glr (task.plugInCost est) h.1 h.2 (rec (est h.1 h.2)) := by
  rw [trackAndStop_def, mem_stopSet_glrt]

/-- Track-and-Stop answers the recommendation `rec(θ̂)` of the estimated model. -/
@[simp]
lemma output_trackAndStop (h : Σ n, Hist Unit α 𝓨 n) :
    (task.trackAndStop est w hw β rec hrec hstop).output h =
      Measure.dirac (rec (est h.1 h.2)) := by
  rw [trackAndStop_def, output_glrt]

/-- **Track-and-Stop with C-tracking** [GK16, Section 3; DK19, Theorem 7], for any task and any
estimator `est` of the model: the GLRT of the task with the plug-in statistic
`IdentTask.plugInCost est`, thresholds `β`, the recommendation `rec(θ̂)` and the C-tracking
sampling rule with targets `w(θ̂)`, where `θ̂ = est n h` is the estimate of the model from the
history `h` of the first `n` rounds. After `n` rounds with history `h`, it stops if
`β n h < GLR_n(h, ¬rec(θ̂))` and then answers `rec(θ̂)`. Unlike D-tracking
(`IdentTask.trackAndStop`), C-tracking follows the averages of the past targets, so that the target
map `w` may be any selection of the optimal allocations `w*(θ̂, ¬rec(θ̂))`, even when these are not
unique. -/
noncomputable def cTrackAndStop (w : Θ → α → ℝ)
    (hw : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ w (est n h))
    (β : (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞) (rec : Θ → ℐ)
    (hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h))
    (hstop : ∀ n, MeasurableSet {h | β n h < task.glr (task.plugInCost est) n h (rec (est n h))}) :
    IdentAlg Unit α 𝓨 ℐ :=
  task.glrt (task.plugInCost est) (cTracking (fun n h ↦ w (est n h)) hw) β
    (fun n h ↦ rec (est n h)) hrec hstop

lemma cTrackAndStop_def : task.cTrackAndStop est w hw β rec hrec hstop =
    task.glrt (task.plugInCost est) (cTracking (fun n h ↦ w (est n h)) hw) β
      (fun n h ↦ rec (est n h)) hrec hstop := (rfl)

/-- The sampling rule of Track-and-Stop with C-tracking is C-tracking of the targets `w(θ̂)`. -/
@[simp]
lemma alg_cTrackAndStop :
    (task.cTrackAndStop est w hw β rec hrec hstop).alg = cTracking (fun n h ↦ w (est n h)) hw := by
  rw [cTrackAndStop_def, alg_glrt]

/-- Track-and-Stop with C-tracking stops after the history `h` of the first `n` rounds iff the
GLR statistic of the recommendation `rec(θ̂)` exceeds the threshold `β n h`. -/
@[simp]
lemma mem_stopSet_cTrackAndStop {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (task.cTrackAndStop est w hw β rec hrec hstop).stopSet ↔
      β h.1 h.2 < task.glr (task.plugInCost est) h.1 h.2 (rec (est h.1 h.2)) := by
  rw [cTrackAndStop_def, mem_stopSet_glrt]

/-- Track-and-Stop with C-tracking answers the recommendation `rec(θ̂)` of the estimated model. -/
@[simp]
lemma output_cTrackAndStop (h : Σ n, Hist Unit α 𝓨 n) :
    (task.cTrackAndStop est w hw β rec hrec hstop).output h =
      Measure.dirac (rec (est h.1 h.2)) := by
  rw [cTrackAndStop_def, output_glrt]

end LMLExplore.Identification.IdentTask

/-! ### Sample complexity for a general estimator -/

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {m𝓨 : MeasurableSpace 𝓨} {mℐ : MeasurableSpace ℐ}
  [TopologicalSpace Θ] (task : IdentTask α Θ ℐ 𝓨) {est : (n : ℕ) → Hist Unit α 𝓨 n → Θ} {θ : Θ}
  {i : ℐ} {w : Θ → α → ℝ} {hw : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ w (est n h)}
  {rec : Θ → ℐ} {hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h)}
  {β : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | β δ n h < task.glr (task.plugInCost est) n h (rec (est n h))}}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨} {c : ℝ≥0}

omit [MeasurableSingletonClass α] in
/-- The deterministic step of the analysis of Track-and-Stop [GK16, proof of Theorem 14]. Along a
sequence of arms following the D-tracking rule with targets `v k`, suppose that from round `t₀` on,
the targets are `ε`-close to the probability vector `l`. If `t₀ ≥ 1 / (4 ε²)`, `t₀ ≤ T`,
`t₀ ≤ 3 ε T` and `1 ≤ ε T`, then the proportions of pulls after `T` rounds are `3 K ε`-close
to `l`. -/
private lemma dist_pullCount_div_lt {Ω : Type*} {A : ℕ → Ω → α} {ω : Ω} {v : ℕ → α → ℝ}
    {l : α → ℝ} {ε η : ℝ} {t₀ T : ℕ} (hl : l ∈ simplex α) (hε : 0 < ε)
    (hεη : 3 * Fintype.card α * ε ≤ η) (hv : ∀ k ≥ t₀, dist (v k) l < ε)
    (hforced : ∀ (k : ℕ) a, (pullCount A a k ω : ℝ) < √(k : ℝ) - Fintype.card α / 2 →
      pullCount A (A k ω) k ω ≤ pullCount A a k ω)
    (htrack : ∀ k : ℕ, (∀ a, √(k : ℝ) - Fintype.card α / 2 ≤ pullCount A a k ω) → ∀ a,
      k * v k a - pullCount A a k ω ≤ k * v k (A k ω) - pullCount A (A k ω) k ω)
    (ht₀ : 1 / (4 * ε ^ 2) ≤ t₀) (hT : t₀ ≤ T) (ht₀T : (t₀ : ℝ) ≤ 3 * ε * T) (hεT : 1 ≤ ε * T) :
    dist (fun a ↦ (pullCount A a T ω : ℝ) / T) l < η := by
  have hv_close : ∀ k ≥ t₀, ∀ a, |v k a - l a| ≤ ε :=
    fun k hk a ↦ (Real.dist_eq _ _ ▸ (dist_pi_lt_iff hε).1 (hv k hk) a).le
  -- The exploration threshold `√k - K / 2` is below `2 ε k` from round `t₀` on.
  have hg (k : ℕ) (hk : t₀ ≤ k) : √(k : ℝ) - Fintype.card α / 2 ≤ 2 * ε * k := by
    have hk' : 1 / (4 * ε ^ 2) ≤ (k : ℝ) := ht₀.trans (Nat.cast_le.2 hk)
    rw [div_le_iff₀ (by positivity)] at hk'
    have hsq : √(k : ℝ) ≤ 2 * ε * k := by
      rw [sqrt_le_left (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [show (0 : ℝ) ≤ Fintype.card α / 2 by positivity]
  refine (dist_pi_lt_iff (hε.trans_le (le_mul_of_one_le_left hε.le ?_) |>.trans_le hεη)).2
    fun a ↦ ?_
  · have : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
    linarith
  have h := abs_pullCount_div_sub_le (mem_simplex_iff.1 hl).1 (mem_simplex_iff.1 hl).2
    (fun k _ ↦ hforced k) (fun k _ ↦ htrack k) hv_close hg hT ht₀T hεT a
  rw [Real.dist_eq]
  linarith

/-- **Sample complexity of Track-and-Stop for a general estimator** [GK16, proof of Theorem 14].
Consider a run of the D-tracking rule with targets `w(θ̂)` in `env`, for any estimator `θ̂` with
values in a topological space of models. Let the target map `w` be continuous at `θ` with `w(θ)` a
probability vector, let the recommendation be `i` near `θ`, and let `(θ', w') ↦ D(θ', w', ¬i)` be
lower semicontinuous at `(θ, w(θ))` on the allocations of the simplex. Suppose that the estimates
converge on good events: for every neighbourhood `U` of `θ` and every `ε > 0`, there are events
`E T` with `∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, the estimates are in `U` at every round
`t ≥ ε T`. Then for thresholds that are asymptotically tight on the histories in which every arm
has at least `√n / 2` pulls, Track-and-Stop satisfies `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough
`δ`, for every `c > D(θ, w(θ), ¬i)⁻¹`. -/
theorem eventually_expectedStoppingTime_trackAndStop_le_of_isAsymptoticallyTightOn
    (hseq : IsAlgEnvSeq O A Y (dTracking (fun n h ↦ w (est n h)) hw) env P)
    (hw_mem : w θ ∈ simplex α) (hw_cont : ContinuousAt w θ) (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i)
    (h_lsc : LowerSemicontinuousWithinAt (fun q : Θ × (α → ℝ) ↦ task.altCost q.1 q.2 i)
      (Set.univ ×ˢ simplex α) (θ, w θ))
    (h_est : ∀ U ∈ 𝓝 θ, ∀ ε > (0 : ℝ), ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t → est t (history O A Y t ω) ∈ U)
    (hc : (task.altCost θ (w θ) i)⁻¹ < c)
    (hβ : IsAsymptoticallyTightOn β (exploredHist α 𝓨)) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.trackAndStop est w hw (β δ) rec hrec (hstop δ)) env ≤
      c * ENNReal.ofReal (log (1 / δ)) := by
  set K : ℝ := (Fintype.card α : ℝ)
  -- The reduction with `W = {w(θ)}`: it remains to show that the allocations converge on good
  -- events.
  simp only [trackAndStop_def]
  refine task.eventually_expectedStoppingTime_glrt_plugInCost_le est _ hseq
    (isCompact_singleton (x := w θ)) (fun v hv ↦ (Set.mem_singleton_iff.1 hv) ▸ h_lsc) hrec_eq
    (fun U hU V hV ↦ ?_) (by rwa [iInf_singleton]) hβ
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1 (nhdsSet_singleton (x := w θ) ▸ hV)
  set ε := η / (3 * K)
  have hε : 0 < ε := by positivity
  -- The good events: from round `t₀ = ⌈a T⌉` on, the estimates are in `U` with targets `ε`-close to
  -- `w(θ)`, and the run follows the D-tracking rule and explores.
  obtain ⟨a, ha, ha_lt⟩ : ∃ a > 0, a < min (3 * ε) 1 := exists_between (by positivity)
  obtain ⟨haε, ha1⟩ := lt_min_iff.1 ha_lt
  obtain ⟨E, hE_sum, hE⟩ := h_est _ (inter_mem hU (hw_cont (Metric.ball_mem_nhds _ hε))) a ha
  have hG := (DTracking.pullCount_action_le_of_lt hseq).and
    ((DTracking.mul_sub_pullCount_le_of_forall_le hseq).and
      (DTracking.sqrt_div_two_le_pullCount hseq))
  refine ⟨fun T ↦ E T ∩ {ω | _}, tsum_measure_compl_inter_ne_top_of_mem_ae hE_sum hG, ?_⟩
  -- For all large `T`, on the good event of round `T`, the estimate after `T` rounds is in `U` and
  -- the proportions of pulls are `η`-close to `w(θ)`.
  have haT := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  filter_upwards [hE, eventually_natCeil_mul_le_mul ha.le haε,
    eventually_natCeil_mul_le_mul ha.le ha1, haT.eventually_ge_atTop (1 / (4 * ε ^ 2)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε),
    eventually_ge_atTop ((Fintype.card α + 2) ^ 2)]
    with T hET h3ε hT_le ht₀ hεT hKT ω ⟨hωE, hω_forced, hω_track, hω_pull⟩
  have hT_le' : ⌈a * T⌉₊ ≤ T := by exact_mod_cast hT_le.trans_eq (one_mul _)
  have hω_est (k : ℕ) (hk : ⌈a * T⌉₊ ≤ k) := hET ω hωE k (Nat.ceil_le.1 hk)
  refine ⟨(hω_est T hT_le').1, hηV (Metric.mem_ball.2 ?_),
    history_mem_exploredHist_iff.2 (hω_pull T hKT)⟩
  exact dist_pullCount_div_lt hw_mem hε (le_of_eq (by simp only [ε, K]; field_simp))
    (fun k hk ↦ (hω_est k hk).2) hω_forced hω_track (ht₀.trans (Nat.le_ceil _)) hT_le' h3ε
    (by rwa [div_le_iff₀' hε] at hεT)

end LMLExplore.Identification.IdentTask

/-! ### Sample complexity -/

namespace LMLExplore.Identification.IdentTask

variable {α ℐ : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {mℐ : MeasurableSpace ℐ} (task : IdentTask α (α → ℝ) ℐ ℝ)
  {i : ℐ} {w : (α → ℝ) → α → ℝ} {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMean' n h)}
  {rec : (α → ℝ) → ℐ} {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
  {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ} {μ : α → ℝ}
  {β : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | β δ n h < task.glr (task.plugInCost empMean') n h (rec (empMean' n h))}}
  {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ}

/-- **Sample complexity of Track-and-Stop** [GK16, Theorem 14]. Let the rewards of each arm `a` of
the model `μ` be dominated on `Set.univ` by the member of mean `μ a` of a nondegenerate
exponential family `(ρ a, T a)`. Let the target map `w` be continuous at `μ` with `w(μ)` a
probability vector, let the recommendation be `i` near `μ`, and let `(μ', w') ↦ D(μ', w', ¬i)` be
lower semicontinuous at `(μ, w(μ))` on the allocations of the simplex. Then for thresholds
`β δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with `r n = O(n ^ p)`, Track-and-Stop with the empirical
means as estimator satisfies `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every
`c > D(μ, w(μ), ¬i)⁻¹`. The constant does not depend on `p`, unlike in [GK16, Theorem 14], whose
bound for `r(t) = O(t ^ α)` has a factor `α ∈ [1, e / 2]`. -/
theorem eventually_expectedStoppingTime_trackAndStop_le (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hw_mem : w μ ∈ simplex α) (hw_cont : ContinuousAt w μ) (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_lsc : LowerSemicontinuousWithinAt (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i)
      (Set.univ ×ˢ simplex α) (μ, w μ))
    {c : ℝ≥0} (hc : (task.altCost μ (w μ) i)⁻¹ < c)
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.trackAndStop empMean' w hw (β δ) rec hrec (hstop δ))
      (Environment.bandit (task.ν μ)) ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  have hseq := IT.isAlgEnvSeq_trajMeasure (dTracking (fun n h ↦ w (empMean' n h)) hw)
    (Environment.bandit (task.ν μ))
  refine task.eventually_expectedStoppingTime_trackAndStop_le_of_isAsymptoticallyTightOn hseq hw_mem
    hw_cont hrec_eq h_lsc (fun U hU ε hε ↦ ?_) hc
    ((isAsymptoticallyTightOn_univ_of_le_log_div hr hβ).mono fun _ ↦ Set.subset_univ _)
  obtain ⟨E, hE_sum, hE⟩ :=
    exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_ae_mem_exploredHist hseq
      measurable_id hT hμ hν ((DTracking.sqrt_div_two_le_pullCount hseq).mono fun _ hω n hn ↦
        history_mem_exploredHist_iff.2 (hω n hn)) hε hU
  exact ⟨E, hE_sum, Eventually.of_forall hE⟩

/-- **Sample complexity of Track-and-Stop at the characteristic time** [GK16, Theorem 14], the
upper bound `𝔼[τ_δ] ≤ c log (1 / δ)` with `c > T*(μ)`. Let the rewards of each arm `a`
of the model `μ` be dominated on `Set.univ` by the member of mean `μ a` of a nondegenerate
exponential family `(ρ a, T a)`, let `i` be the single correct answer of `μ`, let the target map
`w` be continuous at `μ` with `w(μ)` an optimal allocation `w*(μ, ¬i)`, let the recommendation be
`i` near `μ`, and let `(μ', w') ↦ D(μ', w', ¬i)` be lower semicontinuous at `(μ, w(μ))` on the
allocations of the simplex. Then for thresholds `β δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with
`r n = O(n ^ p)`, Track-and-Stop with the empirical means as estimator satisfies
`𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > T*(μ)`:
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*(μ)`. This is asymptotic optimality
only for `δ`-correct thresholds, whose correctness is not proved here. The union-bound thresholds
`K log (2 n (n + 1)) + x_δ` are `δ`-correct when, in addition, the relative entropy between arms
is at most the extended divergence of the families, and asymptotic optimality is then
`IdentTask.tendsto_expectedStoppingTime_trackAndStop_unionBoundThreshold_div_log_of_klDiv_le` in
`Identification/AsymptoticOptimality.lean`. -/
theorem eventually_expectedStoppingTime_trackAndStop_le_of_charTime_lt
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hcorrect : task.correct μ = {i}) (hw_opt : w μ ∈ task.optAlloc μ i)
    (hw_cont : ContinuousAt w μ) (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_lsc : LowerSemicontinuousWithinAt (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i)
      (Set.univ ×ˢ simplex α) (μ, w μ))
    {c : ℝ≥0} (hc : task.charTime μ < c) (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.trackAndStop empMean' w hw (β δ) rec hrec (hstop δ))
      (Environment.bandit (task.ν μ)) ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  -- At an optimal allocation, `D(μ, w(μ), ¬i)⁻¹ = D(μ, ¬i)⁻¹ = T*(μ)`.
  rw [task.charTime_eq_inv_answerValue hcorrect, ← (task.mem_optAlloc_iff.1 hw_opt).2] at hc
  exact task.eventually_expectedStoppingTime_trackAndStop_le hT hμ hν
    (task.mem_optAlloc_iff.1 hw_opt).1 hw_cont hrec_eq h_lsc hc hr hβ

end LMLExplore.Identification.IdentTask

/-! ### Union-bound thresholds -/

namespace LMLExplore.Identification.IdentTask

open Filter Topology

variable {α ℐ : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {mℐ : MeasurableSpace ℐ} {task : IdentTask α (α → ℝ) ℐ ℝ}
  {w : (α → ℝ) → α → ℝ}
  {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMean' n h)} {rec : (α → ℝ) → ℐ}
  {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
  {hstop : ∀ δ n, MeasurableSet {h | unionBoundThreshold (Fintype.card α)
    (unionBoundLevel (Fintype.card α) δ) n <
      task.glr (task.plugInCost empMean') n h (rec (empMean' n h))}}
  {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ} {μ : α → ℝ}
  {i : ℐ}

/-- **Sample complexity of Track-and-Stop with the union-bound thresholds** [GK16, Theorem 14].
Under the assumptions of `IdentTask.eventually_expectedStoppingTime_trackAndStop_le_of_charTime_lt`
on the model `μ`, Track-and-Stop with the thresholds `K log (2 n (n + 1)) + x_δ` satisfies
`𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > T*(μ)`:
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*(μ)`. These thresholds are `δ`-correct when, in
addition, `klDiv (ν μ' a) (ν θ a) ≤ dbar_a(μ' a, θ a)` on every admissible model `θ`
(`IdentTask.isDeltaPAC_trackAndStop_unionBoundThreshold_of_klDiv_le`). -/
theorem eventually_expectedStoppingTime_trackAndStop_unionBoundThreshold_le
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hcorrect : task.correct μ = {i}) (hw_opt : w μ ∈ task.optAlloc μ i)
    (hw_cont : ContinuousAt w μ) (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_lsc : LowerSemicontinuousWithinAt (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i)
      (Set.univ ×ˢ simplex α) (μ, w μ))
    {c : ℝ≥0} (hc : task.charTime μ < c) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.trackAndStop empMean' w hw
      (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
      rec hrec (hstop δ)) (Environment.bandit (task.ν μ)) ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  refine eventually_le_mul_ofReal_log_of_rpow_inv (fun c' hc' s hs ↦ ?_) hc
  -- At the confidence level `δ ^ (1 / s)`, the thresholds are at most `log (r n / δ)` with
  -- `r n = (2 n (n + 1)) ^ K`.
  exact task.eventually_expectedStoppingTime_trackAndStop_le_of_charTime_lt (hw := hw)
    (hrec := hrec) (hstop := fun δ' ↦ hstop (δ' ^ s⁻¹)) hT hμ hν hcorrect hw_opt
    hw_cont hrec_eq h_lsc hc' (isBigO_two_mul_mul_add_one_pow _)
    ((eventually_unionBoundThreshold_rpow_inv_le _ hs).mono fun _ h n hn _ ↦ h n hn)

/-- **Track-and-Stop with the union-bound thresholds stops almost surely**, with the thresholds
`K log (2 n (n + 1)) + x_δ` of every confidence level `δ ∈ (0, 1]`, on a model `μ` with
`T*(μ) < ∞` that satisfies the assumptions of
`IdentTask.eventually_expectedStoppingTime_trackAndStop_unionBoundThreshold_le`. -/
theorem stopsAS_trackAndStop_unionBoundThreshold
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hcorrect : task.correct μ = {i}) (hw_opt : w μ ∈ task.optAlloc μ i)
    (hw_cont : ContinuousAt w μ) (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_lsc : LowerSemicontinuousWithinAt (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i)
      (Set.univ ×ˢ simplex α) (μ, w μ))
    (h_charTime : task.charTime μ ≠ ∞) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    StopsAS (task.trackAndStop empMean' w hw
      (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
      rec hrec (hstop δ)) (Environment.bandit (task.ν μ)) := by
  have hc : task.charTime μ < (task.charTime μ).toNNReal + 1 := by
    rw [ENNReal.coe_toNNReal h_charTime]
    exact ENNReal.lt_add_right h_charTime one_ne_zero
  have h := eventually_expectedStoppingTime_trackAndStop_unionBoundThreshold_le (hw := hw)
    (hrec := hrec) (hstop := hstop) hT hμ hν hcorrect hw_opt hw_cont hrec_eq h_lsc hc
  simp only [trackAndStop_def] at h ⊢
  exact stopsAS_glrt_unionBoundThreshold (h.mono fun _ hδ' ↦ ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hδ').frequently hδ hδ1

end LMLExplore.Identification.IdentTask

/-! ### Track-and-Stop with C-tracking -/

namespace LMLExplore.Identification.IdentTask

open Filter Topology Metric Finset

section GeneralEstimator

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {m𝓨 : MeasurableSpace 𝓨} {mℐ : MeasurableSpace ℐ}
  [TopologicalSpace Θ] (task : IdentTask α Θ ℐ 𝓨) {est : (n : ℕ) → Hist Unit α 𝓨 n → Θ} {θ : Θ}
  {i : ℐ} {w : Θ → α → ℝ} {hw : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ w (est n h)}
  {rec : Θ → ℐ} {hrec : ∀ n, Measurable fun h : Hist Unit α 𝓨 n ↦ rec (est n h)}
  {β : ℝ → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | β δ n h < task.glr (task.plugInCost est) n h (rec (est n h))}}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨} {c : ℝ≥0}

omit [MeasurableSingletonClass α] in
/-- The deterministic step of the analyses of Track-and-Stop with C-tracking [DK19, Lemma 6 and
proof of Theorem 7] and of Sticky Track-and-Stop [DK19, Lemma 17]. Along a sequence of arms whose
pull counts follow the cumulated targets `v s` up to `e` after `T` rounds, suppose that the
targets are allocations, `ε`-close to the convex set `C` from round `t₀` on. Since averages of
points close to `C` are close to `C` (`Convex.exists_mem_norm_sum_sub_smul_le`), if the elements of
`C` have norm at most `B` and `e + (1 + B) t₀ + ε T < η T`, then the proportions of pulls after `T`
rounds are `η`-close to `C`. -/
lemma pullCount_div_mem_thickening {Ω : Type*} {A : ℕ → Ω → α} {ω : Ω}
    {v : ℕ → α → ℝ} {C : Set (α → ℝ)} {B e ε η : ℝ} {t₀ T : ℕ} (hv_mem : ∀ s, v s ∈ simplex α)
    (hC : Convex ℝ C) (hCB : ∀ c ∈ C, ‖c‖ ≤ B) (hv : ∀ k ≥ t₀, v k ∈ thickening ε C)
    (htrack : ∀ a, |(pullCount A a T ω : ℝ) - ∑ s ∈ range T, v s a| ≤ e) (hT : t₀ ≤ T)
    (hTη : e + (1 + B) * t₀ + ε * T < η * T) :
    (fun a ↦ (pullCount A a T ω : ℝ) / T) ∈ thickening η C := by
  obtain ⟨c₀, hc₀, hdc₀⟩ := mem_thickening_iff.1 (hv T hT)
  have hε : 0 < ε := dist_nonneg.trans_lt hdc₀
  have he : 0 ≤ e := (abs_nonneg _).trans (htrack (Classical.arbitrary α))
  -- At `T = 0` the condition `e < 0` on the tracking error fails.
  have hT' : (0 : ℝ) < T := by
    obtain rfl | hT0 := eq_or_ne T 0
    · obtain rfl := Nat.le_zero.1 hT
      norm_num at hTη
      linarith
    · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)
  -- The targets are allocations, of norm at most `1`.
  have hv1 (s : ℕ) : ‖v s‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(mem_simplex_iff.1 (hv_mem s)).1 a], (simplex_subset_Icc (hv_mem s)).2 a⟩
  -- The average of the targets is close to a point `cbar` of the convex set `C`.
  obtain ⟨cbar, hcbar, h_avg⟩ := hC.exists_mem_norm_sum_sub_smul_le ⟨c₀, hc₀⟩ hT
    (fun s _ ↦ hv1 s) hCB fun s hs _ ↦ hv s hs
  have h_sum (a : α) : |∑ s ∈ range T, v s a - T * cbar a| ≤ (1 + B) * t₀ + ε * (T - t₀) := by
    have h := (norm_le_pi_norm (∑ s ∈ range T, v s - (T : ℝ) • cbar) a).trans h_avg
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      using h
  -- The proportions of pulls are `η`-close to `cbar`.
  have hq_dist (a : α) : |(pullCount A a T ω : ℝ) / T - cbar a| < η := by
    have h_eq : (pullCount A a T ω : ℝ) / T - cbar a = ((pullCount A a T ω - ∑ s ∈ range T, v s a)
        + (∑ s ∈ range T, v s a - T * cbar a)) / T := by
      field_simp
      ring
    rw [h_eq, abs_div, abs_of_pos hT', div_lt_iff₀ hT']
    linarith [abs_add_le (pullCount A a T ω - ∑ s ∈ range T, v s a)
      (∑ s ∈ range T, v s a - T * cbar a), htrack a, h_sum a,
      mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) t₀)]
  have hη : 0 < η := (abs_nonneg _).trans_lt (hq_dist (Classical.arbitrary α))
  exact mem_thickening_iff.2
    ⟨cbar, hcbar, (dist_pi_lt_iff hη).2 fun a ↦ Real.dist_eq _ _ ▸ hq_dist a⟩

omit [MeasurableSingletonClass α] in
/-- `pullCount_div_mem_thickening` for the tracking error `(K - 1) (1 + √T)` of C-tracking and
targets `η / 4`-close to the convex set `C` from round `t₀` on: if `(1 + √T) / T ≤ η / (4 K)` and
`t₀ ≤ η T / (4 (1 + B))`, the proportions of pulls after `T` rounds are `η`-close to `C`. -/
lemma pullCount_div_mem_thickening_of_le {Ω : Type*} {A : ℕ → Ω → α} {ω : Ω}
    {v : ℕ → α → ℝ} {C : Set (α → ℝ)} {B η : ℝ} {t₀ T : ℕ} (hv_mem : ∀ s, v s ∈ simplex α)
    (hC : Convex ℝ C) (hB : 0 < B) (hCB : ∀ c ∈ C, ‖c‖ ≤ B)
    (hv : ∀ k ≥ t₀, v k ∈ thickening (η / 4) C)
    (htrack : ∀ a, |(pullCount A a T ω : ℝ) - ∑ s ∈ range T, v s a| ≤
      (Fintype.card α - 1) * (1 + √(T : ℝ)))
    (hT : t₀ ≤ T) (hη : 0 < η) (hT0 : 0 < T)
    (h_sqrt : (1 + √(T : ℝ)) / T ≤ η / (4 * Fintype.card α))
    (h_t₀ : (t₀ : ℝ) ≤ η / (4 * (1 + B)) * T) :
    (fun a ↦ (pullCount A a T ω : ℝ) / T) ∈ thickening η C := by
  refine pullCount_div_mem_thickening hv_mem hC hCB hv htrack hT ?_
  -- `(K - 1) (1 + √T) + (1 + B) t₀ + η T / 4 ≤ 3 η T / 4 < η T`.
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT0
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  rw [div_le_iff₀ hT'] at h_sqrt
  have h1 : (Fintype.card α - 1) * (1 + √(T : ℝ)) ≤ η / 4 * T := by
    have : (Fintype.card α - 1) * (1 + √(T : ℝ)) ≤ Fintype.card α * (1 + √(T : ℝ)) := by
      gcongr
      linarith
    refine this.trans ?_
    calc Fintype.card α * (1 + √(T : ℝ)) ≤ Fintype.card α * (η / (4 * Fintype.card α) * T) := by
          gcongr
    _ = η / 4 * T := by field_simp
  have h2 : (1 + B) * t₀ ≤ η / 4 * T := by
    calc (1 + B) * t₀ ≤ (1 + B) * (η / (4 * (1 + B)) * T) := by gcongr
    _ = η / 4 * T := by field_simp
  have h3 : 0 < η * T := mul_pos hη hT'
  linarith

/-- **Sample complexity of Track-and-Stop with C-tracking for a general estimator** [DK19, Lemma 6
and Theorem 7]. Consider a run of the C-tracking rule with targets `w(θ̂)` in `env`, for any
estimator `θ̂` with values in a topological space of models. Let the targets `w` be allocations that
converge at `θ` to a convex compact set `C` (they eventually lie in every neighbourhood of `C`),
let the recommendation be `i` near `θ`, and let `(θ', w') ↦ D(θ', w', ¬i)` be lower semicontinuous
at every point of `{θ} × C` on the allocations of the simplex. Suppose that the estimates converge
on good events, as in
`IdentTask.eventually_expectedStoppingTime_trackAndStop_le_of_isAsymptoticallyTightOn`. Then for
thresholds that are asymptotically tight on the histories in which every arm has at least `√n / 2`
pulls, Track-and-Stop with C-tracking satisfies `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`,
for every `c > (inf_{v ∈ C} D(θ, v, ¬i))⁻¹`. -/
theorem eventually_expectedStoppingTime_cTrackAndStop_le_of_isAsymptoticallyTightOn
    (hseq : IsAlgEnvSeq O A Y (cTracking (fun n h ↦ w (est n h)) hw) env P)
    (hw_mem : ∀ θ', w θ' ∈ simplex α) {C : Set (α → ℝ)} (hC_conv : Convex ℝ C)
    (hC_compact : IsCompact C) (hw_tendsto : Tendsto w (𝓝 θ) (𝓝ˢ C))
    (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i)
    (h_lsc : ∀ v ∈ C, LowerSemicontinuousWithinAt
      (fun q : Θ × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (θ, v))
    (h_est : ∀ U ∈ 𝓝 θ, ∀ ε > (0 : ℝ), ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t → est t (history O A Y t ω) ∈ U)
    (hc : (⨅ v ∈ C, task.altCost θ v i)⁻¹ < c)
    (hβ : IsAsymptoticallyTightOn β (exploredHist α 𝓨)) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.cTrackAndStop est w hw (β δ) rec hrec (hstop δ))
      env ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  set K : ℝ := (Fintype.card α : ℝ)
  have hK : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  have hw0 (n : ℕ) (h : Hist Unit α 𝓨 n) (a : α) : 0 ≤ w (est n h) a :=
    (mem_simplex_iff.1 (hw_mem _)).1 a
  have hw1 (n : ℕ) (h : Hist Unit α 𝓨 n) : ∑ a, w (est n h) a = 1 :=
    (mem_simplex_iff.1 (hw_mem _)).2
  -- The reduction with `W = C`: it remains to show that the allocations converge to `C` on good
  -- events.
  simp only [cTrackAndStop_def]
  refine task.eventually_expectedStoppingTime_glrt_plugInCost_le est _ hseq hC_compact h_lsc hrec_eq
    (fun U hU V hV ↦ ?_) hc hβ
  obtain ⟨η, hη, hηV⟩ := (hasBasis_nhdsSet_thickening hC_compact).mem_iff.1 hV
  obtain ⟨B, hB, hCB⟩ := hC_compact.isBounded.exists_pos_norm_le
  -- The good events: from round `t₀ = ⌈a T⌉` on, the estimates are in `U` with targets
  -- `η / 4`-close to `C`, the pull counts follow the cumulated targets and the run explores.
  obtain ⟨a, ha, ha_lt⟩ : ∃ a > 0, a < min (η / (4 * (1 + B))) 1 := exists_between (by positivity)
  obtain ⟨haη, ha1⟩ := lt_min_iff.1 ha_lt
  obtain ⟨E, hE_sum, hE⟩ := h_est _ (inter_mem hU (hw_tendsto
    (thickening_mem_nhdsSet C (by positivity : 0 < η / 4)))) a ha
  have hG := (CTracking.abs_pullCount_sub_sum_le_mul_one_add_sqrt hw0 hw1 hseq).and
    (CTracking.sqrt_div_two_le_pullCount hw0 hw1 hseq)
  refine ⟨fun T ↦ E T ∩ {ω | _}, tsum_measure_compl_inter_ne_top_of_mem_ae hE_sum hG, ?_⟩
  -- For all large `T`, on the good event of round `T`, the estimate after `T` rounds is in `U` and
  -- the proportions of pulls are `η`-close to `C`, as the tracking error is `o(T)`.
  filter_upwards [hE, eventually_natCeil_mul_le_mul ha.le haη,
    eventually_natCeil_mul_le_mul ha.le ha1,
    (tendsto_one_add_sqrt_div_atTop.comp tendsto_natCast_atTop_atTop).eventually_le_const
      (by positivity : 0 < η / (4 * K)),
    eventually_gt_atTop 0, eventually_ge_atTop (16 * Fintype.card α ^ 2)]
    with T hET h_t₀ hT_le h_sqrt_le hT0 hKT ω ⟨hωE, hω_track, hω_pull⟩
  have hT_le' : ⌈a * T⌉₊ ≤ T := by exact_mod_cast hT_le.trans_eq (one_mul _)
  have hω_est (k : ℕ) (hk : ⌈a * T⌉₊ ≤ k) := hET ω hωE k (Nat.ceil_le.1 hk)
  exact ⟨(hω_est T hT_le').1, hηV (pullCount_div_mem_thickening_of_le (fun _ ↦ hw_mem _) hC_conv
    hB hCB (fun k hk ↦ (hω_est k hk).2) (hω_track T) hT_le' hη hT0 h_sqrt_le h_t₀),
    history_mem_exploredHist_iff.2 (hω_pull T hKT)⟩

/-- **Sample complexity of Track-and-Stop with C-tracking at the characteristic time, for a general
estimator** [DK19, Theorem 7]. Consider a run of the C-tracking rule with targets `w(θ̂)` in `env`,
for any estimator `θ̂` with values in a topological space of models. Let `i` be the single correct
answer of `θ`, let `(θ', w') ↦ D(θ', w', ¬i)` be continuous at every point `(θ, v)` with `v` in the
simplex, on the allocations of the simplex, let the targets `w` be allocations, and optimal
allocations `w(θ') ∈ w*(θ', ¬i)` near `θ`, and let the recommendation be `i` near `θ`. Suppose that
the estimates converge on good events, as in
`IdentTask.eventually_expectedStoppingTime_trackAndStop_le_of_isAsymptoticallyTightOn`. Then for
thresholds that are asymptotically tight on the histories in which every arm has at least `√n / 2`
pulls, Track-and-Stop with C-tracking satisfies `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`,
for every `c > T*(θ)`. -/
theorem eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt_of_isAsymptoticallyTightOn
    (hseq : IsAlgEnvSeq O A Y (cTracking (fun n h ↦ w (est n h)) hw) env P)
    (hcorrect : task.correct θ = {i}) (hw_mem : ∀ θ', w θ' ∈ simplex α)
    (hw_opt : ∀ᶠ θ' in 𝓝 θ, w θ' ∈ task.optAlloc θ' i) (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i)
    (h_cont : ∀ v ∈ simplex α, ContinuousWithinAt
      (fun q : Θ × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (θ, v))
    (h_est : ∀ U ∈ 𝓝 θ, ∀ ε > (0 : ℝ), ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t → est t (history O A Y t ω) ∈ U)
    (hc : task.charTime θ < c) (hβ : IsAsymptoticallyTightOn β (exploredHist α 𝓨)) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.cTrackAndStop est w hw (β δ) rec hrec (hstop δ))
      env ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  -- On the optimal allocations, `D(θ, v, ¬i) = D(θ, ¬i) = T*(θ)⁻¹`.
  rw [task.charTime_eq_inv_answerValue hcorrect] at hc
  have hc' : (⨅ v ∈ task.optAlloc θ i, task.altCost θ v i)⁻¹ < c :=
    (ENNReal.inv_le_inv.2 (le_iInf₂ fun v hv ↦ (task.mem_optAlloc_iff.1 hv).2.ge)).trans_lt hc
  -- The optimal allocations form a compact set, to which the targets converge.
  have h_usc : UpperSemicontinuousOn (task.altCost θ · i) (simplex α) := fun v hv ↦
    ((h_cont v hv).comp (Continuous.prodMk_right θ).continuousWithinAt
      fun _ hv' ↦ ⟨Set.mem_univ _, hv'⟩).upperSemicontinuousWithinAt
  have h_uhc := task.upperHemicontinuousWithinAt_optAlloc (s := Set.univ) h_cont
  rw [upperHemicontinuousWithinAt_iff, nhdsWithin_univ] at h_uhc
  have hw_tendsto : Tendsto w (𝓝 θ) (𝓝ˢ (task.optAlloc θ i)) := fun t ht ↦ by
    rw [Filter.mem_map]
    filter_upwards [h_uhc t ht, hw_opt] with θ' h1 h2 using subset_of_mem_nhdsSet h1 h2
  exact task.eventually_expectedStoppingTime_cTrackAndStop_le_of_isAsymptoticallyTightOn hseq hw_mem
    (task.convex_optAlloc θ i) (task.isCompact_optAlloc h_usc) hw_tendsto hrec_eq
    (fun v hv ↦ (h_cont v (task.mem_optAlloc_iff.1 hv).1).lowerSemicontinuousWithinAt)
    h_est hc' hβ

end GeneralEstimator

variable {α ℐ : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {mℐ : MeasurableSpace ℐ} (task : IdentTask α (α → ℝ) ℐ ℝ)
  {i : ℐ}

variable {w : (α → ℝ) → α → ℝ} {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMean' n h)}
  {rec : (α → ℝ) → ℐ} {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ} {μ : α → ℝ}
  {β : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | β δ n h < task.glr (task.plugInCost empMean') n h (rec (empMean' n h))}}
  {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ}

/-- **Convergence of the empirical means on good events under C-tracking.** In a run of C-tracking
with targets that are allocations against the arms of the model `μ`, whose rewards are dominated on
`Set.univ` by the members of means `μ a` of nondegenerate exponential families, for every
neighbourhood `U` of `μ` and every `ε > 0` there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on
which, for all large `T`, the empirical means are in `U` at every round `t ≥ ε T`. -/
private lemma exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_cTracking
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (hseq : IsAlgEnvSeq O A Y (cTracking (fun n h ↦ w (empMean' n h)) hw)
      (Environment.bandit (task.ν μ)) P) :
    ∀ U ∈ 𝓝 μ, ∀ ε > (0 : ℝ), ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
        empMean' t (history O A Y t ω) ∈ U := by
  intro U hU ε hε
  obtain ⟨E, hE_sum, hE⟩ :=
    exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_ae_mem_exploredHist hseq
      measurable_id hT hμ hν
      ((CTracking.sqrt_div_two_le_pullCount (fun _ _ ↦ (mem_simplex_iff.1 (hw_mem _)).1)
        (fun _ _ ↦ (mem_simplex_iff.1 (hw_mem _)).2) hseq).mono fun _ hω n hn ↦
          history_mem_exploredHist_iff.2 (hω n hn)) hε hU
  exact ⟨E, hE_sum, Eventually.of_forall hE⟩

/-- **Sample complexity of Track-and-Stop with C-tracking** [DK19, Lemma 6 and Theorem 7]. Let the
rewards of each arm `a` of the model `μ` be dominated on `Set.univ` by the member of mean `μ a`
of a nondegenerate exponential family `(ρ a, T a)`. Let the targets `w` be allocations that
converge at `μ` to a convex compact set `C` (they eventually lie in every neighbourhood of `C`),
let the recommendation be `i` near `μ`, and let `(μ', w') ↦ D(μ', w', ¬i)` be lower
semicontinuous at every point of `{μ} × C` on the allocations of the simplex. Then for thresholds
`β δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with `r n = O(n ^ p)`, Track-and-Stop with C-tracking and
the empirical means as estimator satisfies `𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for
every `c > (inf_{v ∈ C} D(μ, v, ¬i))⁻¹`. -/
theorem eventually_expectedStoppingTime_cTrackAndStop_le (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α) {C : Set (α → ℝ)} (hC_conv : Convex ℝ C)
    (hC_compact : IsCompact C) (hw_tendsto : Tendsto w (𝓝 μ) (𝓝ˢ C))
    (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_lsc : ∀ v ∈ C, LowerSemicontinuousWithinAt
      (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (μ, v))
    {c : ℝ≥0} (hc : (⨅ v ∈ C, task.altCost μ v i)⁻¹ < c)
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.cTrackAndStop empMean' w hw (β δ) rec hrec (hstop δ))
      (Environment.bandit (task.ν μ)) ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  have hseq := IT.isAlgEnvSeq_trajMeasure (cTracking (fun n h ↦ w (empMean' n h)) hw)
    (Environment.bandit (task.ν μ))
  exact task.eventually_expectedStoppingTime_cTrackAndStop_le_of_isAsymptoticallyTightOn
    hseq hw_mem hC_conv hC_compact hw_tendsto hrec_eq h_lsc
    (task.exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_cTracking hT hμ hν hw_mem
      hseq) hc
    ((isAsymptoticallyTightOn_univ_of_le_log_div hr hβ).mono fun _ ↦ Set.subset_univ _)

/-- **Sample complexity of Track-and-Stop with C-tracking at the characteristic time**
[DK19, Theorem 7], the upper bound `𝔼[τ_δ] ≤ c log (1 / δ)` with `c > T*(μ)`, even when the
optimal allocations are not unique. Let the rewards of each arm `a` of the model `μ` be dominated
on `Set.univ` by the member of mean `μ a` of a nondegenerate exponential family `(ρ a, T a)`,
let `i` be the single correct answer of `μ`, let `(μ', w') ↦ D(μ', w', ¬i)` be continuous at
every point `(μ, v)` with `v` in the simplex, on the allocations of the simplex, let the targets
`w` be allocations, and optimal allocations `w(μ') ∈ w*(μ', ¬i)` near `μ`, and let the
recommendation be `i` near `μ`. Then for thresholds `β δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with
`r n = O(n ^ p)`, Track-and-Stop with C-tracking and the empirical means as estimator satisfies
`𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > T*(μ)`. Unlike D-tracking
(`IdentTask.eventually_expectedStoppingTime_trackAndStop_le_of_charTime_lt`), this does not need
`w` to be continuous at `μ`. -/
theorem eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hcorrect : task.correct μ = {i}) (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ᶠ μ' in 𝓝 μ, w μ' ∈ task.optAlloc μ' i) (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_cont : ∀ v ∈ simplex α, ContinuousWithinAt
      (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (μ, v))
    {c : ℝ≥0} (hc : task.charTime μ < c) (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.cTrackAndStop empMean' w hw (β δ) rec hrec (hstop δ))
      (Environment.bandit (task.ν μ)) ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  have hseq := IT.isAlgEnvSeq_trajMeasure (cTracking (fun n h ↦ w (empMean' n h)) hw)
    (Environment.bandit (task.ν μ))
  refine
    task.eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt_of_isAsymptoticallyTightOn
    hseq hcorrect hw_mem hw_opt hrec_eq h_cont
    (task.exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_cTracking hT hμ hν hw_mem
      hseq) hc
    ((isAsymptoticallyTightOn_univ_of_le_log_div hr hβ).mono fun _ ↦ Set.subset_univ _)

end LMLExplore.Identification.IdentTask

/-! ### Union-bound thresholds for Track-and-Stop with C-tracking -/

namespace LMLExplore.Identification.IdentTask

open Filter Topology

variable {α ℐ : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {mℐ : MeasurableSpace ℐ} {task : IdentTask α (α → ℝ) ℐ ℝ}
  {w : (α → ℝ) → α → ℝ}
  {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMean' n h)} {rec : (α → ℝ) → ℐ}
  {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
  {hstop : ∀ δ n, MeasurableSet {h | unionBoundThreshold (Fintype.card α)
    (unionBoundLevel (Fintype.card α) δ) n <
      task.glr (task.plugInCost empMean') n h (rec (empMean' n h))}}
  {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ} {μ : α → ℝ}
  {i : ℐ}

/-- **Sample complexity of Track-and-Stop with C-tracking with the union-bound thresholds**
[DK19, Theorem 7]. Under the assumptions of
`IdentTask.eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt` on the model `μ`,
Track-and-Stop with C-tracking and the thresholds `K log (2 n (n + 1)) + x_δ` satisfies
`𝔼[τ_δ] ≤ c log (1 / δ)` for all small enough `δ`, for every `c > T*(μ)`:
`limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*(μ)`. -/
theorem eventually_expectedStoppingTime_cTrackAndStop_unionBoundThreshold_le
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hcorrect : task.correct μ = {i}) (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ᶠ μ' in 𝓝 μ, w μ' ∈ task.optAlloc μ' i) (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_cont : ∀ v ∈ simplex α, ContinuousWithinAt
      (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (μ, v))
    {c : ℝ≥0} (hc : task.charTime μ < c) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (task.cTrackAndStop empMean' w hw
      (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
      rec hrec (hstop δ)) (Environment.bandit (task.ν μ)) ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  refine eventually_le_mul_ofReal_log_of_rpow_inv (fun c' hc' s hs ↦ ?_) hc
  -- At the confidence level `δ ^ (1 / s)`, the thresholds are at most `log (r n / δ)` with
  -- `r n = (2 n (n + 1)) ^ K`.
  exact task.eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt (hw := hw)
    (hrec := hrec) (hstop := fun δ' ↦ hstop (δ' ^ s⁻¹)) hT hμ hν hcorrect hw_mem
    hw_opt hrec_eq h_cont hc' (isBigO_two_mul_mul_add_one_pow _)
    ((eventually_unionBoundThreshold_rpow_inv_le _ hs).mono fun _ h n hn _ ↦ h n hn)

/-- **Track-and-Stop with C-tracking and the union-bound thresholds stops almost surely**, with
the thresholds `K log (2 n (n + 1)) + x_δ` of every confidence level `δ ∈ (0, 1]`, on a model `μ`
with `T*(μ) < ∞` that satisfies the assumptions of
`IdentTask.eventually_expectedStoppingTime_cTrackAndStop_unionBoundThreshold_le`. -/
theorem stopsAS_cTrackAndStop_unionBoundThreshold
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn id (task.ν μ a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hcorrect : task.correct μ = {i}) (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ᶠ μ' in 𝓝 μ, w μ' ∈ task.optAlloc μ' i) (hrec_eq : ∀ᶠ μ' in 𝓝 μ, rec μ' = i)
    (h_cont : ∀ v ∈ simplex α, ContinuousWithinAt
      (fun q : (α → ℝ) × (α → ℝ) ↦ task.altCost q.1 q.2 i) (Set.univ ×ˢ simplex α) (μ, v))
    (h_charTime : task.charTime μ ≠ ∞) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    StopsAS (task.cTrackAndStop empMean' w hw
      (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
      rec hrec (hstop δ)) (Environment.bandit (task.ν μ)) := by
  have hc : task.charTime μ < (task.charTime μ).toNNReal + 1 := by
    rw [ENNReal.coe_toNNReal h_charTime]
    exact ENNReal.lt_add_right h_charTime one_ne_zero
  have h := eventually_expectedStoppingTime_cTrackAndStop_unionBoundThreshold_le (hw := hw)
    (hrec := hrec) (hstop := hstop) hT hμ hν hcorrect hw_mem hw_opt hrec_eq h_cont hc
  simp only [cTrackAndStop_def] at h ⊢
  exact stopsAS_glrt_unionBoundThreshold (h.mono fun _ hδ' ↦ ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hδ').frequently hδ hδ1

end LMLExplore.Identification.IdentTask
