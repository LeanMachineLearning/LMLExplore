/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Log.Basic
public import LMLExplore.Identification.ForcedExploration
public import LMLExplore.Identification.SumTracking
import LMLExplore.Analysis.Real.Sqrt
import LMLExplore.MeasureTheory.MeasurableSpace.Selection

/-!
# The C-tracking sampling rule

The C-tracking rule of Garivier and Kaufmann (2016) follows a sequence of target allocations
computed from the data, typically the optimal allocations `w*(μ̂(t))` at the empirical means in
Track-and-Stop, through their cumulated sums. To force the exploration of every arm, each target
`w(s)` is first moved to an allocation that gives at least `ε_s = 1 / (2 √(K² + s))` to every arm
(`cTrackingRate`), where `K` is the number of arms, and the rule `sumTracking` of
`LMLExplore/Identification/SumTracking.lean` follows the sums of these allocations: with `N_a(t)`
the number of pulls of arm `a` in the first `t` rounds, at round `t` it plays an arm maximizing the
sum over `s ≤ t` of the allocations given to `a`, minus `N_a(t)`.

* The rule `cTracking` follows the mixtures `w^{ε_s}(s) = (1 - K ε_s) w(s) + ε_s` of the targets
  with the uniform allocation (`cTrackingTarget`).
* The rule of [GK16] follows the projections of the targets, for the sup norm, on the allocations
  with entries at least `ε_s` (`truncatedSimplex`). They are not unique in general, and the
  statements hold for every measurable choice.

Unlike D-tracking (`LMLExplore/Identification/DTracking/Basic.lean`), whose proportions of pulls
follow the current target, the proportions of pulls of C-tracking follow the average of the past
targets. This is what the analysis of Track-and-Stop needs when the optimal allocations are not
unique [DK19, Lemma 6 and Theorem 7]: the averages of targets chosen in a convex set of optimal
allocations stay close to that set, while the targets themselves may oscillate.

The guarantees of both rules are cases of those of `sumTracking`, for targets at distance at most
`(K - 1) ε_s` of the original ones. Along every run whose targets are allocations [GK16, Lemma 7]:
after `n` rounds, every arm has at least `√(n + K²) - 2 K + 1` pulls, and
`|N_a(n) - ∑_{s < n} w_a(s)| ≤ (K - 1) (1 + √n)`; the proportions of pulls of every arm get close to
the averages of its targets, and converge to the limit of its targets whenever these converge.

## Main definitions

* `LMLExplore.Identification.cTrackingTarget ε w`: the mixture `(1 - K ε) w + ε` of the allocation
  `w` with the uniform allocation.
* `LMLExplore.Identification.cTrackingRate K s`: the exploration rate `1 / (2 √(K² + s))`.
* `LMLExplore.Identification.cTracking w hw`: the C-tracking sampling rule with targets `w`, the
  rule `sumTracking` for the mixtures of the targets at the rates `cTrackingRate K s`.

## Main statements

* `LMLExplore.Identification.isLittleO_cTrackingTarget_sub`: if the targets of an arm converge to
  `l` and `ε_n √n → e`, then the mixtures are `w n a + v / (2 √n) + o(1 / √n)` with
  `v = 2 e (1 - K l)`.
* `LMLExplore.Identification.tendsto_cTrackingRate_mul_sqrt`: `ε_s √s → 1 / 2` for the exploration
  rate of C-tracking, so that `e = 1 / 2` for `cTracking`.
* `LMLExplore.Identification.exists_measurable_infDist_truncatedSimplex_eq_dist`: the projections of
  the targets on the truncated simplex can be chosen as measurable functions of the history.

In the namespace `LMLExplore.Identification.CTracking`, along every run of `cTracking w hw`:

* `sum_sub_pullCount_le`: almost surely, the arm played at round `k` maximizes the cumulated
  mixtures of the targets minus the pull counts.
* `abs_pullCount_sub_sum_le_mul_one_add_sqrt`, `sqrt_add_sub_le_pullCount`: the guarantees of
  C-tracking [GK16, Lemma 7].
* `sqrt_div_two_le_pullCount`: almost surely, after `n ≥ 16 K²` rounds, every arm has at least
  `√n / 2` pulls; `ae_history_mem_exploredHist` states it as the membership of the histories of
  the run in `exploredHist`.
* `tendsto_pullCount_atTop`: almost surely, every arm is pulled infinitely often.
* `tendsto_pullCount_div_sub_inv_mul_sum`, `tendsto_pullCount_div`: almost surely, the
  proportions of pulls of every arm get close to the averages of its targets, and converge to the
  limit of its targets whenever these converge.
* `tsum_measure_exists_ge_empMean_notMem_Ioo_ne_top`: under the forced exploration of C-tracking,
  the empirical means of exponential-family arms stay close to the means after `t₀ T` rounds,
  except on events whose probabilities have a finite sum over `T` [GK16, Lemma 19].

In the same namespace, along every run of `sumTracking p hp` for projections `p` of the targets `w`:

* `abs_pullCount_sub_sum_le_mul_one_add_sqrt_of_infDist_eq_dist` and
  `sqrt_add_sub_le_pullCount_of_mem_truncatedSimplex`: the guarantees of [GK16, Lemma 7]. The second
  one holds for all targets `p` with entries at least `ε_s`.
* `tendsto_pullCount_div_of_infDist_eq_dist`: almost surely, the proportions of pulls of every
  arm converge to the limit of its targets `w` whenever these converge.

## Implementation notes

The asymptotics of the exploration rate and of the mixtures, and the measurable choice of the
projections, are adapted from `EValuesResearch/ForLMLExplore/Identification/SumTracking.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Section 3.1 and Lemmas 7 and 19.
* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, Lemma 6 and Theorem 7.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Finset Asymptotics
open scoped Topology ENNReal

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [Fintype α]

/-! ### The mixtures of the targets with the uniform allocation -/

/-- The target of C-tracking for the allocation `w` and the exploration rate `ε`: the mixture
`(1 - K ε) w + ε` of `w` with the uniform allocation, which gives at least `ε` to every arm. It
replaces the `ℓ^∞` projection of `w` on the allocations with entries at least `ε` of [GK16]: both
are allocations with entries at least `ε` and at distance at most `(K - 1) ε` from `w`, the two
properties that the guarantees of C-tracking use. -/
noncomputable def cTrackingTarget (ε : ℝ) (w : α → ℝ) (a : α) : ℝ :=
  (1 - Fintype.card α * ε) * w a + ε

/-- The target of C-tracking is `(1 - K ε) w a + ε` on the arm `a`. -/
lemma cTrackingTarget_apply (ε : ℝ) (w : α → ℝ) (a : α) :
    cTrackingTarget ε w a = (1 - Fintype.card α * ε) * w a + ε :=
  (rfl)

/-- The target of C-tracking gives at least `ε` to every arm. -/
lemma le_cTrackingTarget {ε : ℝ} {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a)
    (hε : Fintype.card α * ε ≤ 1) (a : α) : ε ≤ cTrackingTarget ε w a := by
  rw [cTrackingTarget_apply]
  nlinarith [hw0 a]

/-- The target of C-tracking with a nonnegative exploration rate is nonnegative. -/
lemma cTrackingTarget_nonneg {ε : ℝ} {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hε0 : 0 ≤ ε)
    (hε : Fintype.card α * ε ≤ 1) (a : α) : 0 ≤ cTrackingTarget ε w a :=
  hε0.trans (le_cTrackingTarget hw0 hε a)

/-- The target of C-tracking of an allocation is an allocation. -/
lemma sum_cTrackingTarget {ε : ℝ} {w : α → ℝ} (hw1 : ∑ a, w a = 1) :
    ∑ a, cTrackingTarget ε w a = 1 := by
  simp only [cTrackingTarget_apply, sum_add_distrib, ← mul_sum, hw1, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- The target of C-tracking of an allocation is in the truncated simplex: it is an allocation that
gives at least `ε` to every arm. -/
lemma cTrackingTarget_mem_truncatedSimplex {ε : ℝ} {w : α → ℝ} (hw : w ∈ simplex α) (hε0 : 0 ≤ ε)
    (hε : Fintype.card α * ε ≤ 1) : cTrackingTarget ε w ∈ truncatedSimplex α ε := by
  obtain ⟨hw0, hw1⟩ := mem_simplex_iff.1 hw
  exact mem_truncatedSimplex_iff.2 ⟨mem_simplex_iff.2 ⟨cTrackingTarget_nonneg hw0 hε0 hε,
    sum_cTrackingTarget hw1⟩, le_cTrackingTarget hw0 hε⟩

/-- The target of C-tracking differs from `w` by `ε (1 - K w a)` on the arm `a`. -/
lemma cTrackingTarget_sub_self (ε : ℝ) (w : α → ℝ) (a : α) :
    cTrackingTarget ε w a - w a = ε * (1 - Fintype.card α * w a) := by
  rw [cTrackingTarget_apply]
  ring

/-- The target of C-tracking of an allocation `w` is `(K - 1) ε`-close to `w` on every arm. -/
lemma abs_cTrackingTarget_sub_le {ε : ℝ} {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hε : 0 ≤ ε) (a : α) : |cTrackingTarget ε w a - w a| ≤ (Fintype.card α - 1) * ε := by
  rw [cTrackingTarget_sub_self, abs_mul, abs_of_nonneg hε, mul_comm]
  gcongr
  exact abs_one_sub_card_mul_le_of_mem_simplex (mem_simplex_iff.2 ⟨hw0, hw1⟩) a

/-- The target of C-tracking is a measurable function of the allocation. -/
@[fun_prop]
lemma measurable_cTrackingTarget (ε : ℝ) : Measurable (cTrackingTarget (α := α) ε) := by
  refine Measurable.of_eval fun a ↦ ?_
  simp_rw [cTrackingTarget_apply]
  fun_prop

/-- **The shift of the targets of C-tracking.** If the targets `w n a` of an arm `a` converge to `l`
and the exploration rates satisfy `ε n √n → e`, then the mixtures of the targets with the uniform
allocation are `w n a + v / (2 √n) + o(1 / √n)`, with `v = 2 e (1 - K l)`. -/
theorem isLittleO_cTrackingTarget_sub {ε : ℕ → ℝ} {e : ℝ}
    (hε : Tendsto (fun n : ℕ ↦ ε n * √(n : ℝ)) atTop (𝓝 e)) {w : ℕ → α → ℝ} {a : α} {l : ℝ}
    (hw : Tendsto (fun n ↦ w n a) atTop (𝓝 l)) :
    (fun n : ℕ ↦ cTrackingTarget (ε n) (w n) a -
      (w n a + 2 * e * (1 - Fintype.card α * l) / (2 * √(n : ℝ)))) =o[atTop]
        fun n : ℕ ↦ (√(n : ℝ))⁻¹ := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  refine (isLittleO_iff_tendsto' (hpos.mono fun n hn h ↦ absurd h (inv_pos.2 hn).ne')).2 ?_
  -- Times `√n`, the difference is `ε n √n (1 - K w n a) - e (1 - K l)`.
  have hlim : Tendsto (fun n : ℕ ↦ ε n * √(n : ℝ) * (1 - Fintype.card α * w n a) -
      e * (1 - Fintype.card α * l)) atTop (𝓝 0) := by
    simpa using (hε.mul ((hw.const_mul (Fintype.card α : ℝ)).const_sub 1)).sub_const
      (e * (1 - Fintype.card α * l))
  refine hlim.congr' (hpos.mono fun n hn ↦ ?_)
  simp only [← sub_sub, cTrackingTarget_sub_self]
  field_simp

/-! ### The exploration rate -/

/-- The exploration rate `ε_s = 1 / (2 √(K² + s))` of C-tracking after `s` rounds with `K` arms
[GK16]. -/
noncomputable def cTrackingRate (K s : ℕ) : ℝ := 1 / (2 * √((K : ℝ) ^ 2 + s))

/-- The exploration rate of C-tracking is `ε_s = 1 / (2 √(K² + s))`. -/
lemma cTrackingRate_def (K s : ℕ) : cTrackingRate K s = 1 / (2 * √((K : ℝ) ^ 2 + s)) :=
  (rfl)

/-- The exploration rate of C-tracking is nonnegative. -/
lemma cTrackingRate_nonneg (K s : ℕ) : 0 ≤ cTrackingRate K s := by
  rw [cTrackingRate_def]
  positivity

/-- `K ε_s ≤ 1`, so the target of C-tracking is a mixture of the target and the uniform
allocation. -/
lemma mul_cTrackingRate_le_one (K s : ℕ) : K * cTrackingRate K s ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hsq : (K : ℝ) ≤ √((K : ℝ) ^ 2 + s) :=
    Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) s])
  rw [cTrackingRate_def, mul_one_div, div_le_one (by positivity)]
  linarith

/-- The sum of the exploration rates of C-tracking over the first `n` rounds is at most `√n`. -/
lemma sum_cTrackingRate_le {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ∑ s ∈ range n, cTrackingRate K s ≤ √(n : ℝ) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  calc ∑ s ∈ range n, cTrackingRate K s
      ≤ ∑ s ∈ range n, (√((s : ℝ) + 1) - √(s : ℝ)) := by
        refine sum_le_sum fun s _ ↦ ?_
        have hs := Nat.cast_nonneg (α := ℝ) s
        refine le_trans ?_ (Real.one_div_two_mul_sqrt_add_one_le_sqrt_add_one_sub_sqrt hs)
        rw [cTrackingRate_def]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) zero_le_two)
    _ = √(n : ℝ) := by
        have h := sum_range_sub (fun s : ℕ ↦ √(s : ℝ)) n
        push_cast at h
        simpa using h

/-- The sum of the exploration rates of C-tracking over the first `n` rounds is at least
`√(n + K²) - K`. -/
lemma sqrt_add_sub_le_sum_cTrackingRate {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    √((n : ℝ) + K ^ 2) - K ≤ ∑ s ∈ range n, cTrackingRate K s := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  calc √((n : ℝ) + K ^ 2) - K
      = ∑ s ∈ range n, (√((K : ℝ) ^ 2 + s + 1) - √((K : ℝ) ^ 2 + s)) := by
        have h := sum_range_sub (fun s : ℕ ↦ √((K : ℝ) ^ 2 + s)) n
        push_cast at h
        simp only [← add_assoc] at h
        rw [h, add_zero, Real.sqrt_sq (by linarith), add_comm]
    _ ≤ ∑ s ∈ range n, cTrackingRate K s := by
        refine sum_le_sum fun s _ ↦ ?_
        rw [cTrackingRate_def]
        exact Real.sqrt_add_one_sub_sqrt_le_one_div_two_mul_sqrt (by positivity)

/-- The exploration rate `ε_s = 1 / (2 √(K² + s))` of C-tracking is equivalent to `1 / (2 √s)`:
`ε_s √s → 1 / 2`. -/
lemma tendsto_cTrackingRate_mul_sqrt (K : ℕ) :
    Tendsto (fun s : ℕ ↦ cTrackingRate K s * √(s : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun s : ℕ ↦ 1 / 2 * √((s : ℝ) / (s + (K : ℝ) ^ 2))) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_natCast_div_add_atTop ((K : ℝ) ^ 2)).sqrt.const_mul (1 / 2 : ℝ)
  refine h.congr fun s ↦ ?_
  rw [cTrackingRate_def, Real.sqrt_div (Nat.cast_nonneg s), add_comm ((K : ℝ) ^ 2)]
  ring

/-- The exploration rate of C-tracking tends to `0`. -/
lemma tendsto_cTrackingRate (K : ℕ) : Tendsto (cTrackingRate K) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℕ ↦ √((K : ℝ) ^ 2 + s)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  exact (h.const_mul_atTop two_pos).const_div_atTop 1

/-- The products of the exploration rate of C-tracking with a constant tend to `0`. -/
private lemma tendsto_const_mul_cTrackingRate (c : ℝ) (K : ℕ) :
    Tendsto (fun s ↦ c * cTrackingRate K s) atTop (𝓝 0) := by
  simpa using (tendsto_cTrackingRate K).const_mul c

/-- The sums of the exploration rates of C-tracking tend to infinity. -/
lemma tendsto_sum_cTrackingRate {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun n : ℕ ↦ ∑ s ∈ range n, cTrackingRate K s) atTop atTop :=
  tendsto_atTop_mono (sqrt_add_sub_le_sum_cTrackingRate hK) <|
    tendsto_atTop_add_const_right _ _ <| Real.tendsto_sqrt_atTop.comp <|
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-! ### The projections on the truncated simplex -/

variable {𝓞 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓨 : MeasurableSpace 𝓨}
  {w : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ} [MeasurableSpace α] [Nonempty α]

/-- **The projections of [GK16] have a measurable choice.** The projections of the targets `w(s)`,
for the sup norm, on the truncated simplex of level `ε_s = cTrackingRate K s` are not unique in
general, and they can be chosen as measurable functions of the history. The rule `sumTracking p`,
for such a choice `p`, is the C-tracking rule of [GK16, Section 3.1]. -/
theorem exists_measurable_infDist_truncatedSimplex_eq_dist (hw : ∀ n, Measurable (w n)) :
    ∃ p : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ, (∀ n, Measurable (p n)) ∧ ∀ n h,
      p n h ∈ truncatedSimplex α (cTrackingRate (Fintype.card α) n) ∧
        Metric.infDist (w n h) (truncatedSimplex α (cTrackingRate (Fintype.card α) n)) =
          dist (w n h) (p n h) := by
  have hle (n : ℕ) : cTrackingRate (Fintype.card α) n ≤ (Fintype.card α : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]
    exact mul_cTrackingRate_le_one _ n
  choose g hg hgp using fun n ↦ (isClosed_truncatedSimplex α _).exists_measurable_infDist_eq_dist
    ⟨_, uniform_mem_truncatedSimplex α (hle n)⟩
  exact ⟨fun n h ↦ g n (w n h), fun n ↦ (hg n).comp (hw n), fun n h ↦ hgp n (w n h)⟩

/-! ### The algorithm -/

variable [DecidableEq α] [MeasurableSingletonClass α]

/-- The **C-tracking** sampling rule with target rule `w` [GK16, Section 3.1], with mixtures in
place of projections: the deterministic algorithm that follows the sums of the mixtures
`w^{ε_s}(s)` of the targets `w(s)` with the uniform allocation (`cTrackingTarget`), with the
exploration rates `ε_s = cTrackingRate K s`. After `n` rounds with history `h`, it plays an arm
maximizing `∑_{s ≤ n} w^{ε_s}_a(s) - N_a` (ties broken by LML's `argmax`). -/
noncomputable def cTracking (w : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ)
    (hw : ∀ n, Measurable (w n)) : Algorithm 𝓞 α 𝓨 :=
  sumTracking (fun n h ↦ cTrackingTarget (cTrackingRate (Fintype.card α) n) (w n h))
    fun n ↦ (measurable_cTrackingTarget _).comp (hw n)

variable {hw : ∀ n, Measurable (w n)}

/-- C-tracking is the rule that follows the sums of the mixtures of the targets with the uniform
allocation. -/
lemma cTracking_eq_sumTracking :
    cTracking w hw =
      sumTracking (fun n h ↦ cTrackingTarget (cTrackingRate (Fintype.card α) n) (w n h))
        (fun n ↦ (measurable_cTrackingTarget _).comp (hw n)) :=
  (rfl)

instance : (cTracking w hw).IsDeterministic := by
  rw [cTracking_eq_sumTracking]
  infer_instance

/-! ### Run lemmas -/

namespace CTracking

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {env : Environment 𝓞 α 𝓨} {P : Measure Ω}
  [IsFiniteMeasure P] {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-! #### Targets close to other ones at the exploration rate

The mixtures with the uniform allocation, which `cTracking` follows, and the projections on the
truncated simplex, which the rule of [GK16] follows, are allocations with entries at least `ε_s` and
at distance at most `(K - 1) ε_s` of the original targets `w(s)`. The guarantees of both rules only
depend on these two properties. -/

section Close

variable {p : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ} {hp : ∀ n, Measurable (p n)}

/-- **Tracking of nearby targets at the exploration rate of C-tracking.** If the targets `p(s)`
whose sums the rule follows are allocations with `|p_a(s) - w_a(s)| ≤ (K - 1) ε_s` for every arm
`a`, where `ε_s = cTrackingRate K s`, then almost surely, after every number `n` of rounds,
`|N_a(n) - ∑_{s < n} w_a(s)| ≤ (K - 1) (1 + √n)` for every arm `a`, with `w(s)` the value of `w` at
the history of the first `s` rounds. -/
theorem abs_pullCount_sub_sum_le_mul_one_add_sqrt_of_abs_sub_le (hp_mem : ∀ n h, p n h ∈ simplex α)
    (hpw : ∀ n h a, |p n h a - w n h a| ≤
      (Fintype.card α - 1) * cTrackingRate (Fintype.card α) n)
    (h : IsAlgEnvSeq O A Y (sumTracking p hp) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a, |(pullCount A a n ω : ℝ) - ∑ s ∈ range n, w s (history O A Y s ω) a| ≤
      (Fintype.card α - 1) * (1 + √(n : ℝ)) := by
  filter_upwards [SumTracking.abs_pullCount_sub_sum_le_add_sum hp_mem hpw h] with ω hω n a
  have hK : 1 ≤ Fintype.card α := Fintype.card_pos
  have hK' : (0 : ℝ) ≤ Fintype.card α - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hK)
  refine (hω n a).trans ?_
  rw [← mul_sum, mul_one_add]
  gcongr
  exact sum_cTrackingRate_le hK n

/-- **Forced exploration at the rate of C-tracking.** If the targets `p(s)` whose sums the rule
follows are allocations with entries at least `ε_s = cTrackingRate K s`, then almost surely, after
every number `n` of rounds, every arm `a` satisfies `√(n + K²) - 2 K + 1 ≤ N_a(n)`. For the
projections of [GK16], this is the first part of [GK16, Lemma 7], which has the bound
`√(n + K²) - 2 K`. -/
theorem sqrt_add_sub_le_pullCount_of_mem_truncatedSimplex
    (hp_mem : ∀ n h, p n h ∈ truncatedSimplex α (cTrackingRate (Fintype.card α) n))
    (h : IsAlgEnvSeq O A Y (sumTracking p hp) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a,
      √((n : ℝ) + Fintype.card α ^ 2) - 2 * Fintype.card α + 1 ≤ pullCount A a n ω := by
  filter_upwards [SumTracking.sum_sub_le_pullCount
    (fun n h ↦ truncatedSimplex_subset_simplex α _ (hp_mem n h))
    (fun n h ↦ (mem_truncatedSimplex_iff.1 (hp_mem n h)).2) h] with ω hω n a
  linarith [hω n a, sqrt_add_sub_le_sum_cTrackingRate (Fintype.card_pos (α := α)) n]

end Close

/-! #### The mixtures with the uniform allocation -/

/-- **Tracking step of C-tracking.** Almost surely, the arm played at every round `k` maximizes
`∑_{s ≤ k} w^{ε_s}_a(s) - N_a(k)`, with `w(s)` the target of the history of the first `s`
rounds. -/
lemma sum_sub_pullCount_le (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ k a,
      ∑ s ∈ range (k + 1), cTrackingTarget (cTrackingRate (Fintype.card α) s)
          (w s (history O A Y s ω)) a - pullCount A a k ω ≤
        ∑ s ∈ range (k + 1), cTrackingTarget (cTrackingRate (Fintype.card α) s)
          (w s (history O A Y s ω)) (A k ω) - pullCount A (A k ω) k ω := by
  rw [cTracking_eq_sumTracking] at h
  exact SumTracking.sum_sub_pullCount_le h

variable (hw0 : ∀ n h a, 0 ≤ w n h a) (hw1 : ∀ n h, ∑ a, w n h a = 1)
include hw0 hw1

omit [DecidableEq α] [MeasurableSpace α] [Nonempty α] [MeasurableSingletonClass α] in
/-- The mixtures that C-tracking follows are in the truncated simplex of level `ε_n`. -/
private lemma cTrackingTarget_cTrackingRate_mem (n : ℕ) (h : Hist 𝓞 α 𝓨 n) :
    cTrackingTarget (cTrackingRate (Fintype.card α) n) (w n h) ∈
      truncatedSimplex α (cTrackingRate (Fintype.card α) n) :=
  cTrackingTarget_mem_truncatedSimplex (mem_simplex_iff.2 ⟨hw0 n h, hw1 n h⟩)
    (cTrackingRate_nonneg _ n) (mul_cTrackingRate_le_one _ n)

/-- **Tracking of C-tracking** [GK16, Lemma 7]. If the targets are allocations, then almost
surely, after every number `n` of rounds, `|N_a(n) - ∑_{s < n} w_a(s)| ≤ (K - 1) (1 + √n)` for
every arm `a`, with `w(s)` the target of the history of the first `s` rounds. ([GK16] states the
bound `K (1 + √n)`, for projections in place of mixtures.) -/
theorem abs_pullCount_sub_sum_le_mul_one_add_sqrt (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a, |(pullCount A a n ω : ℝ) - ∑ s ∈ range n, w s (history O A Y s ω) a| ≤
      (Fintype.card α - 1) * (1 + √(n : ℝ)) := by
  rw [cTracking_eq_sumTracking] at h
  exact abs_pullCount_sub_sum_le_mul_one_add_sqrt_of_abs_sub_le
    (fun n h ↦ truncatedSimplex_subset_simplex α _ (cTrackingTarget_cTrackingRate_mem hw0 hw1 n h))
    (fun n h ↦ abs_cTrackingTarget_sub_le (hw0 n h) (hw1 n h) (cTrackingRate_nonneg _ n)) h

/-- **Forced exploration of C-tracking** [GK16, Lemma 7]. If the targets are allocations, then
almost surely, after every number `n` of rounds, every arm `a` satisfies
`√(n + K²) - 2 K + 1 ≤ N_a(n)`. ([GK16] states the bound `√(n + K²) - 2 K`, for projections in
place of mixtures.) -/
theorem sqrt_add_sub_le_pullCount (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a,
      √((n : ℝ) + Fintype.card α ^ 2) - 2 * Fintype.card α + 1 ≤ pullCount A a n ω := by
  rw [cTracking_eq_sumTracking] at h
  exact sqrt_add_sub_le_pullCount_of_mem_truncatedSimplex
    (cTrackingTarget_cTrackingRate_mem hw0 hw1) h

/-- **Forced exploration of C-tracking**, in the form `√n / 2 ≤ N_a(n)`. If the targets are
allocations, then almost surely, after every number `n ≥ 16 K²` of rounds, every arm `a` has been
pulled at least `√n / 2` times. -/
theorem sqrt_div_two_le_pullCount (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ n, 16 * Fintype.card α ^ 2 ≤ n → ∀ a, √(n : ℝ) / 2 ≤ pullCount A a n ω := by
  filter_upwards [sqrt_add_sub_le_pullCount hw0 hw1 h] with ω hω n hn a
  -- `√n ≥ 4 K`, so `√(n + K²) - 2 K + 1 ≥ √n / 2`.
  have hn' : (16 * Fintype.card α ^ 2 : ℝ) ≤ n := by exact_mod_cast hn
  have h_sqrt_n : 4 * (Fintype.card α : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    linarith
  have h_le : √(n : ℝ) ≤ √((n : ℝ) + Fintype.card α ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith [hω n a]

omit hw0 hw1 in
/-- **Forced exploration of C-tracking**, in terms of histories. If the targets are allocations,
then almost surely, for every `n ≥ 16 K²`, every arm has at least `√n / 2` pulls in the history of
the first `n` rounds. -/
theorem ae_history_mem_exploredHist {w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ}
    {hw : ∀ n, Measurable (w n)} {env : Environment Unit α 𝓨} {O : ℕ → Ω → Unit}
    (hw0 : ∀ n h a, 0 ≤ w n h a) (hw1 : ∀ n h, ∑ a, w n h a = 1)
    (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ n ≥ 16 * Fintype.card α ^ 2, history O A Y n ω ∈ exploredHist α 𝓨 n :=
  (sqrt_div_two_le_pullCount hw0 hw1 h).mono fun _ hω n hn ↦
    history_mem_exploredHist_iff.2 (hω n hn)

/-- If the targets are allocations, then almost surely, C-tracking pulls every arm infinitely
often. -/
theorem tendsto_pullCount_atTop (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a, Tendsto (fun n ↦ pullCount A a n ω) atTop atTop := by
  rw [cTracking_eq_sumTracking] at h
  have hmem := cTrackingTarget_cTrackingRate_mem hw0 hw1
  exact SumTracking.tendsto_pullCount_atTop
    (fun n h ↦ truncatedSimplex_subset_simplex α _ (hmem n h))
    (fun n h ↦ (mem_truncatedSimplex_iff.1 (hmem n h)).2)
    (tendsto_sum_cTrackingRate Fintype.card_pos) h

/-- **Proportions of pulls of C-tracking.** If the targets are allocations, then almost surely,
for every arm `a`, the difference between the proportion of pulls `N_a(n) / n` and the average
`n⁻¹ ∑_{s < n} w_a(s)` of the targets tends to `0`, with `w(s)` the target of the history of
the first `s` rounds. -/
theorem tendsto_pullCount_div_sub_inv_mul_sum (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a, Tendsto (fun n : ℕ ↦ (pullCount A a n ω : ℝ) / n -
      (n : ℝ)⁻¹ * ∑ s ∈ range n, w s (history O A Y s ω) a) atTop (𝓝 0) := by
  rw [cTracking_eq_sumTracking] at h
  exact SumTracking.tendsto_pullCount_div_sub_inv_mul_sum_of_abs_sub_le
    (fun n h ↦ truncatedSimplex_subset_simplex α _ (cTrackingTarget_cTrackingRate_mem hw0 hw1 n h))
    (fun n h ↦ abs_cTrackingTarget_sub_le (hw0 n h) (hw1 n h) (cTrackingRate_nonneg _ n))
    (tendsto_const_mul_cTrackingRate _ _) h

/-- **Convergence of the proportions of pulls of C-tracking.** If the targets are allocations,
then almost surely, for every arm `a` and every `l : ℝ`, if the targets `w_a(k)` of the histories
of the run converge to `l`, then the proportions of pulls `N_a(n) / n` converge to `l`. -/
theorem tendsto_pullCount_div (h : IsAlgEnvSeq O A Y (cTracking w hw) env P) :
    ∀ᵐ ω ∂P, ∀ a (l : ℝ), Tendsto (fun k ↦ w k (history O A Y k ω) a) atTop (𝓝 l) →
      Tendsto (fun n ↦ (pullCount A a n ω : ℝ) / n) atTop (𝓝 l) := by
  rw [cTracking_eq_sumTracking] at h
  exact SumTracking.tendsto_pullCount_div_of_abs_sub_le
    (fun n h ↦ truncatedSimplex_subset_simplex α _ (cTrackingTarget_cTrackingRate_mem hw0 hw1 n h))
    (fun n h ↦ abs_cTrackingTarget_sub_le (hw0 n h) (hw1 n h) (cTrackingRate_nonneg _ n))
    (tendsto_const_mul_cTrackingRate _ _) h

/-! #### The projections on the truncated simplex -/

section Projection

variable {p : (n : ℕ) → Hist 𝓞 α 𝓨 n → α → ℝ} {hp : ∀ n, Measurable (p n)}
  (hp_mem : ∀ n h, p n h ∈ truncatedSimplex α (cTrackingRate (Fintype.card α) n))
  (hp_dist : ∀ n h, Metric.infDist (w n h)
    (truncatedSimplex α (cTrackingRate (Fintype.card α) n)) = dist (w n h) (p n h))
include hp_dist

omit [DecidableEq α] [MeasurableSpace α] [Nonempty α] [MeasurableSingletonClass α] in
/-- The projections are `(K - 1) ε_n`-close to the targets. -/
private lemma abs_sub_le_of_infDist_eq_dist (n : ℕ) (h : Hist 𝓞 α 𝓨 n) (a : α) :
    |p n h a - w n h a| ≤ (Fintype.card α - 1) * cTrackingRate (Fintype.card α) n :=
  abs_sub_le_of_infDist_truncatedSimplex_eq_dist (mem_simplex_iff.2 ⟨hw0 n h, hw1 n h⟩)
    (cTrackingRate_nonneg _ n) (mul_cTrackingRate_le_one _ n) (hp_dist n h) a

include hp_mem

/-- **Tracking of C-tracking with projections**, the second part of [GK16, Lemma 7]. If the targets
`w(s)` are allocations, and the rule follows the sums of projections `p(s)` of the `w(s)`, for the
sup norm, on the truncated simplex of level `cTrackingRate K s`, then almost surely, after every
number `n` of rounds, `|N_a(n) - ∑_{s < n} w_a(s)| ≤ (K - 1) (1 + √n)` for every arm `a`, with
`w(s)` the target of the history of the first `s` rounds. ([GK16] states the bound
`K (1 + √n)`.) -/
theorem abs_pullCount_sub_sum_le_mul_one_add_sqrt_of_infDist_eq_dist
    (h : IsAlgEnvSeq O A Y (sumTracking p hp) env P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) a, |(pullCount A a n ω : ℝ) - ∑ s ∈ range n, w s (history O A Y s ω) a| ≤
      (Fintype.card α - 1) * (1 + √(n : ℝ)) :=
  abs_pullCount_sub_sum_le_mul_one_add_sqrt_of_abs_sub_le
    (fun n h ↦ truncatedSimplex_subset_simplex α _ (hp_mem n h))
    (abs_sub_le_of_infDist_eq_dist hw0 hw1 hp_dist) h

/-- **Convergence of the proportions of pulls of C-tracking with projections.** If the targets
`w(s)` are allocations, and the rule follows the sums of projections `p(s)` of the `w(s)`, for the
sup norm, on the truncated simplex of level `cTrackingRate K s`, then almost surely, for every arm
`a` and every `l : ℝ`, if the targets `w_a(k)` of the histories of the run converge to `l`, then the
proportions of pulls `N_a(n) / n` converge to `l`. -/
theorem tendsto_pullCount_div_of_infDist_eq_dist
    (h : IsAlgEnvSeq O A Y (sumTracking p hp) env P) :
    ∀ᵐ ω ∂P, ∀ a (l : ℝ), Tendsto (fun k ↦ w k (history O A Y k ω) a) atTop (𝓝 l) →
      Tendsto (fun n ↦ (pullCount A a n ω : ℝ) / n) atTop (𝓝 l) :=
  SumTracking.tendsto_pullCount_div_of_abs_sub_le
    (fun n h ↦ truncatedSimplex_subset_simplex α _ (hp_mem n h))
    (abs_sub_le_of_infDist_eq_dist hw0 hw1 hp_dist) (tendsto_const_mul_cTrackingRate _ _) h

end Projection

end CTracking

/-! ### Concentration of the empirical means -/

namespace CTracking

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {w : (n : ℕ) → Hist Unit α ℝ n → α → ℝ}
  {hw : ∀ n, Measurable (w n)} {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ} {μ l u : α → ℝ}

/-- **Concentration of the empirical means under C-tracking** [GK16, Lemma 19], in the form used
in the proof of [GK16, Theorem 14]. In a run of C-tracking against the stochastic bandit
`Environment.bandit ν`, with targets that are allocations, let the rewards of each arm `a` be
dominated on `Set.univ` by the member of mean `μ a` of the exponential family of `ρ a` and `T a`,
and let `l a < μ a < u a` be means of the family. If the rounds `t₀ T` satisfy
`√(t₀ T) / log T → ∞`, then the probabilities that the empirical mean of some arm `a` is outside
`(l a, u a)` at some round `t ≥ t₀ T` have a finite sum over `T`. -/
theorem tsum_measure_exists_ge_empMean_notMem_Ioo_ne_top (hw0 : ∀ n h a, 0 ≤ w n h a)
    (hw1 : ∀ n h, ∑ a, w n h a = 1)
    (h : IsAlgEnvSeq O A R (cTracking w hw) (Environment.bandit ν) P)
    (hν : ∀ a, MGFDominatedOn id (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) (hl : ∀ a, l a ∈ (ρ a).expFamilyMeans (T a))
    (hu : ∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) (hlμ : ∀ a, l a < μ a) (hμu : ∀ a, μ a < u a)
    {t₀ : ℕ → ℕ} (ht₀ : Tendsto (fun T : ℕ ↦ √(t₀ T : ℝ) / Real.log T) atTop atTop) :
    ∑' T, P {ω | ∃ t ≥ t₀ T, ∃ a, empMean A R a t ω ∉ Set.Ioo (l a) (u a)} ≠ ∞ := by
  have h_forced (T : ℕ) :
      ∀ᵐ ω ∂P, ∀ a, ⌈√(t₀ T : ℝ) - 2 * Fintype.card α⌉₊ ≤ pullCount A a (t₀ T) ω := by
    filter_upwards [sqrt_add_sub_le_pullCount hw0 hw1 h] with ω hω a
    refine Nat.ceil_le.2 ?_
    have h_sqrt : √(t₀ T : ℝ) ≤ √((t₀ T : ℝ) + Fintype.card α ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    linarith [hω (t₀ T) a]
  -- Forced exploration is sufficient exploration on the sure event.
  simpa only [Set.univ_inter, id_eq] using
    Identification.tsum_measure_exists_ge_empMean_notMem_Ioo_ne_top
      h measurable_id hν hμ hl hu hlμ hμu (G := fun _ ↦ Set.univ)
      (fun T ↦ (h_forced T).mono fun _ hω _ ↦ hω) (Real.tendsto_natCeil_sub_div_log _ ht₀)

end CTracking

end LMLExplore.Identification
