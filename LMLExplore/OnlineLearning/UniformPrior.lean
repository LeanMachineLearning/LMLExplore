/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.AggregatingAlgorithm
public import LMLExplore.Probability.Distributions.Uniform.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Uniform priors on convex bodies

Let `V` be a nonempty compact convex set of a real normed space, whose affine span has a finite
dimension `d`, and take as prior the uniform law on `V` (`Set.uniformConvexMeasure`). No point of
`V` is an atom when `d > 0`, yet the mix loss of cumulative losses `F` exceeds the loss `F u` of
every `u ∈ V` only by about `d * log n` temperatures: shrinking `V` toward `u` by a factor `r`
gives a set of prior mass `r ^ d`, on which `F` is close to `F u` when `F` is regular. At a
temperature `lam > 0`,

* if `F` is `β`-exp-concave, the excess is at most
  `lam * (d * (1 + log ((β * lam * d)⁻¹ + 1)))`; a sum of `n` losses that are `lam⁻¹`-exp-concave
  is `(lam * n)⁻¹`-exp-concave, which gives `lam * (d * (1 + log (n / d + 1)))`;
* if `F` is `K`-Lipschitz on `V`, it is at most
  `lam * (d * (1 + log (max 1 (K * diam V / (lam * d)))))`.

With the bounds of the Weighted Average Algorithm and of the Aggregating Algorithm by the mix loss,
these give logarithmic regret against every point of `V`: at the constant temperature `α⁻¹`, at
most `(d / α) * (1 + log (n / d + 1))` for `α`-exp-concave losses [Ora, Theorem 11.5], and, at the
constant temperature `η⁻¹`, at most `(d / η) * (1 + log (max 1 (η * diam V * ∑ t < n, K t / d)))`
for `η`-mixable losses that are `K t`-Lipschitz [Ora, Theorem 11.12]. All bounds are `0` when `V`
is a point. The bounds hold for nondecreasing temperatures, with the last one in place of `α⁻¹` or
`η⁻¹`. The Aggregating Algorithm is treated with experts `θ ∈ V` that predict `γ t θ`, in a space of
predictions that need not be that of `V`, and losses Lipschitz in the parameter `θ`.

## Main statements

* `LMLExplore.ExpConcaveOn.mixLoss_uniformConvexMeasure_le`,
  `LipschitzOnWith.mixLoss_uniformConvexMeasure_le`: the mix loss of the uniform law on `V`.
* `LMLExplore.OnlineLearning.sum_apply_le_sum_apply_add_of_expConcaveOn_uniformConvexMeasure`,
  `OnlineLearner.hasRegretBound_weightedAverage_uniformConvexMeasure`: [Ora, Theorem 11.5] the
  Weighted Average Algorithm.
* `LMLExplore.OnlineLearning.sum_loss_le_sum_loss_add_of_isSubstitutionOn_uniformConvexMeasure`,
  `OnlineLearner.hasRegretBound_aggregating_uniformConvexMeasure`: [Ora, Theorem 11.12] the
  Aggregating Algorithm.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open MeasureTheory Module Real Set Finset
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : Set E} [FiniteDimensional ℝ (vectorSpan ℝ V)] {F : E → ℝ} {u : E} {lam : ℝ}

/-! ### The mix loss of a uniform law -/

/-- **The mix loss of the uniform law on a convex set, by shrinking**: let `V` be a compact convex
set whose affine span has a finite dimension `d`, let `F` be continuous on `V`, `u ∈ V`, and
`r ∈ [0, 1]`, with `r ≠ 0` unless `d = 0`. If `F` is at most `c` at every point
`(1 - r) • u + r • y` with `y ∈ V`, then the mix loss of `F` at a temperature `lam > 0` is at most
`c - lam * (d * log r)`. -/
theorem Convex.mixLoss_uniformConvexMeasure_le (hV : Convex ℝ V) (hVk : IsCompact V)
    (hF : ContinuousOn F V) (hu : u ∈ V) (hlam : 0 < lam) {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : r = 0 → finrank ℝ (vectorSpan ℝ V) = 0)
    (hc : ∀ y ∈ V, F (AffineMap.lineMap u y r) ≤ c) :
    V.uniformConvexMeasure.mixLoss F lam ≤
      c - lam * (finrank ℝ (vectorSpan ℝ V) * log r) := by
  have := hV.isProbabilityMeasure_uniformConvexMeasure ⟨u, hu⟩ hVk.isBounded
  have hvol := hV.uniformConvexMeasure_real_image_homothety hVk.isBounded hVk.measurableSet hu
    hr0 hr1
  rw [← log_pow, ← hvol]
  refine Measure.mixLoss_le_sub_mul_log_measureReal hlam
    ((hF.neg.div_const lam).rexp.integrable_uniformConvexMeasure hVk)
    (hVk.image (AffineMap.homothety_continuous u r)).measurableSet ?_
    (forall_mem_image.2 fun y hy ↦ by rw [AffineMap.homothety_eq_lineMap]; exact hc y hy)
  exact (measureReal_ne_zero_iff).1 (hvol.trans_ne fun h ↦
    (pow_eq_zero_iff'.1 h).2 (hr (pow_eq_zero_iff'.1 h).1))

/-- The excess for exp-concave losses, with the ratio `r = d / (a + d)`, so `1 - r = a / (a + d)`:
`a * log (1 / (1 - r)) + d * log (1 / r) ≤ d * (1 + log (a / d + 1))`. -/
private lemma neg_mul_log_sub_mul_log_le {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    -(a * log (a / (a + d))) - d * log (d / (a + d)) ≤ d * (1 + log (a / d + 1)) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [ha.ne']
  have h1 : a * -log (a / (a + d)) ≤ d := by
    rw [← log_inv, inv_div]
    calc a * log ((a + d) / a) ≤ a * ((a + d) / a - 1) := by
          gcongr
          exact log_le_sub_one_of_pos (by positivity)
      _ = d := by field_simp; ring
  have h2 : -log (d / (a + d)) = log (a / d + 1) := by
    rw [← log_inv, inv_div, add_div, div_self hd.ne']
  linear_combination h1 + d * h2

/-- **The mix loss of an exp-concave function under the uniform law** [Ora, proof of
Theorem 11.5]: let `V` be a compact set whose affine span has a finite dimension `d`, and let `F`
be `β`-exp-concave, for `β > 0`, and continuous on `V`. At a temperature `lam > 0`, the mix loss of
`F` under the uniform law on `V` exceeds its value at any `u ∈ V` by at most
`lam * (d * (1 + log ((β * lam * d)⁻¹ + 1)))`. -/
theorem LMLExplore.ExpConcaveOn.mixLoss_uniformConvexMeasure_le {β : ℝ} (hF : ExpConcaveOn V β F)
    (hβ : 0 < β) (hVk : IsCompact V) (hFc : ContinuousOn F V) (hu : u ∈ V) (hlam : 0 < lam) :
    V.uniformConvexMeasure.mixLoss F lam ≤ F u + lam * (finrank ℝ (vectorSpan ℝ V) *
      (1 + log ((β * lam * finrank ℝ (vectorSpan ℝ V))⁻¹ + 1))) := by
  set d := finrank ℝ (vectorSpan ℝ V) with hd
  set a : ℝ := (β * lam)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have had : a + d ≠ 0 := by positivity
  have hr0 : 0 ≤ (d : ℝ) / (a + d) := by positivity
  have hr1 : (d : ℝ) / (a + d) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hr : 1 - (d : ℝ) / (a + d) = a / (a + d) := by field_simp; ring
  have h := hF.convex.mixLoss_uniformConvexMeasure_le hVk hFc hu hlam (r := d / (a + d))
    hr0 hr1.le (fun h ↦ Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right had))
    (c := F u - β⁻¹ * log (1 - d / (a + d))) fun y hy ↦ hF.apply_lineMap_le hβ hu hy hr0 hr1
  have hexc := mul_le_mul_of_nonneg_left (neg_mul_log_sub_mul_log_le ha0 d.cast_nonneg) hlam.le
  have hβa : β⁻¹ = lam * a := by rw [ha]; field_simp
  rw [← hd, hr, hβa] at h
  rw [mul_inv, ← ha, ← div_eq_mul_inv]
  linarith

/-- **The mix loss of a Lipschitz function under the uniform law** [Ora, proof of
Theorem 11.12]: let `V` be a compact convex set whose affine span has a finite dimension `d`, and
let `F` be `K`-Lipschitz on `V`. At a temperature `lam > 0`, the mix loss of `F` under the uniform
law on `V` exceeds its value at any `u ∈ V` by at most
`lam * (d * (1 + log (max 1 (K * diam V / (lam * d)))))`. -/
theorem LipschitzOnWith.mixLoss_uniformConvexMeasure_le {K : ℝ≥0} (hF : LipschitzOnWith K F V)
    (hV : Convex ℝ V) (hVk : IsCompact V) (hu : u ∈ V) (hlam : 0 < lam) :
    V.uniformConvexMeasure.mixLoss F lam ≤ F u + lam * (finrank ℝ (vectorSpan ℝ V) *
      (1 + log (max 1 (K * Metric.diam V / (lam * finrank ℝ (vectorSpan ℝ V)))))) := by
  set d := finrank ℝ (vectorSpan ℝ V) with hd
  set x : ℝ := K * Metric.diam V / lam with hx
  have hx0 : 0 ≤ x := by positivity
  -- at a fraction `r` of the way from `u` to `y ∈ V`, `F` is at most `F u + r * (K * diam V)`
  have hle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
      ∀ y ∈ V, F (AffineMap.lineMap u y r) ≤ F u + lam * (r * x) := fun y hy ↦ by
    have h := hF.dist_le_mul _ (hV.lineMap_mem hu hy ⟨hr0, hr1⟩) _ hu
    rw [dist_lineMap_left, norm_of_nonneg hr0] at h
    have hdiam := Metric.dist_le_diam_of_mem hVk.isBounded hu hy
    calc F (AffineMap.lineMap u y r) ≤ F u + K * (r * dist u y) := by
          linarith [(le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans h)]
      _ ≤ F u + K * (r * Metric.diam V) := by gcongr
      _ = F u + lam * (r * x) := by rw [hx]; field_simp
  rw [← div_div, ← hx]
  rcases le_or_gt x d with hxd | hxd
  · -- the ratio `1`
    have h := hV.mixLoss_uniformConvexMeasure_le hVk hF.continuousOn hu hlam zero_le_one le_rfl
      (by simp) (hle zero_le_one le_rfl)
    rw [log_one, one_mul] at h
    have h1 := mul_le_mul_of_nonneg_left hxd hlam.le
    have h2 : 0 ≤ lam * (d * log (max 1 (x / d))) := by
      have := log_nonneg (le_max_left 1 (x / d))
      positivity
    linarith
  · -- the ratio `d / x`
    have hx0 : 0 < x := d.cast_nonneg.trans_lt hxd
    have hr0 : 0 ≤ (d : ℝ) / x := by positivity
    have hr1 : (d : ℝ) / x ≤ 1 := (div_le_one hx0).2 hxd.le
    have h := hV.mixLoss_uniformConvexMeasure_le hVk hF.continuousOn hu hlam hr0 hr1
      (fun h ↦ Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hx0.ne')) (hle hr0 hr1)
    rw [← hd, div_mul_cancel₀ _ hx0.ne', ← inv_div, log_inv] at h
    have hlog : log (x / d) ≤ log (max 1 (x / d)) := by
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h]
      · exact log_le_log (by positivity) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog d.cast_nonneg) hlam.le
    linarith

namespace LMLExplore.OnlineLearning

variable {lam : ℕ → ℝ} {n : ℕ}

/-! ### The Weighted Average Algorithm -/

section WeightedAverage

variable [CompleteSpace E] {α : ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E}

/-- **The Weighted Average Algorithm with a uniform prior** [Ora, Theorem 11.5]. Let `V` be a
compact set of a Banach space whose affine span has a finite dimension `d`, let the losses `ℓ t`
be `α`-exp-concave, for `α > 0`, and continuous on `V`, and let the temperatures `lam t` be
nondecreasing with `α⁻¹ ≤ lam t`. If each play `x t` is the mean of the Gibbs measure of the
cumulative losses `∑ s < t, ℓ s` at the temperature `lam t` for the uniform prior on `V`, then the
total loss of the plays exceeds that of every `u ∈ V` by at most
`lam (n - 1) * (d * (1 + log (n / d + 1)))`. -/
theorem sum_apply_le_sum_apply_add_of_expConcaveOn_uniformConvexMeasure (hVk : IsCompact V)
    (hα : 0 < α) (hlam : ∀ t, α⁻¹ ≤ lam t) (hmono : Monotone lam)
    (hℓ : ∀ t < n, ExpConcaveOn V α (ℓ t)) (hℓc : ∀ t < n, ContinuousOn (ℓ t) V)
    (hx : ∀ t < n, x t =
      ∫ y, y ∂(V.uniformConvexMeasure.tilted fun y ↦ -(∑ s ∈ range t, ℓ s) y / lam t))
    (hu : u ∈ V) :
    ∑ t ∈ range n, ℓ t (x t) ≤ ∑ t ∈ range n, ℓ t u + lam (n - 1) *
      (finrank ℝ (vectorSpan ℝ V) * (1 + log (n / finrank ℝ (vectorSpan ℝ V) + 1))) := by
  have hlam0 : 0 < lam (n - 1) := (inv_pos.2 hα).trans_le (hlam _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [range_zero, Finset.sum_empty, Nat.cast_zero, zero_div, zero_add, log_one]
    positivity
  have hV : Convex ℝ V := (hℓ 0 hn).convex
  have := hV.isProbabilityMeasure_uniformConvexMeasure ⟨u, hu⟩ hVk.isBounded
  have hmem : ∀ᵐ y ∂V.uniformConvexMeasure, y ∈ V := ae_mem_uniformConvexMeasure hVk.measurableSet
  refine (sum_apply_le_mixLoss_of_expConcaveOn hVk.isClosed hmem
    (continuousOn_id.integrable_uniformConvexMeasure hVk) hα hlam hmono hℓ hℓc
    (fun t ht ↦ ((hℓc t ht).integrable_uniformConvexMeasure hVk).aemeasurable)
    (fun t ht ↦ ?_) hx).trans ?_
  · obtain ⟨c, hc⟩ := hVk.bddBelow_image (hℓc t ht)
    exact ⟨c, hmem.mono fun y hy ↦ hc (mem_image_of_mem _ hy)⟩
  -- the cumulative loss is `(lam (n - 1) * n)⁻¹`-exp-concave
  have hsum : ExpConcaveOn V ((lam (n - 1))⁻¹ / n) (∑ t ∈ range n, ℓ t) := by
    have h := ExpConcaveOn.fun_sum_mul (s := range n) (c := fun _ ↦ 1) hV
      (fun t ht ↦ (hℓ t (mem_range.1 ht)).mono (inv_pos.2 hlam0).le
        (inv_le_of_inv_le₀ hα (hlam _))) (inv_pos.2 hlam0).le fun _ _ ↦ zero_le_one
    simpa [Finset.sum_fn] using h
  have h := hsum.mixLoss_uniformConvexMeasure_le (by positivity) hVk
    (by simpa only [Finset.sum_fn] using continuousOn_finsetSum _ fun t ht ↦ hℓc t (mem_range.1 ht))
    hu hlam0
  have hrate (d : ℝ) : ((lam (n - 1))⁻¹ / n * lam (n - 1) * d)⁻¹ = n / d := by field_simp
  rwa [hrate, Finset.sum_apply] at h

/-- **The regret guarantee of the Weighted Average Algorithm with a uniform prior**
[Ora, Theorem 11.5]: for a compact set `V` whose affine span has a finite dimension `d`, `α > 0`
and nondecreasing temperatures with `α⁻¹ ≤ lam t`, the learner has the regret bound
`lam (n - 1) * (d * (1 + log (n / d + 1)))` against every `u ∈ V`, for all losses that are
`α`-exp-concave and continuous on `V`. For the constant temperature `α⁻¹`, this is
`(d / α) * (1 + log (n / d + 1))`. -/
theorem OnlineLearner.hasRegretBound_weightedAverage_uniformConvexMeasure {C : Type*}
    (hVk : IsCompact V) (hα : 0 < α) (hlam : ∀ t, α⁻¹ ≤ lam t) (hmono : Monotone lam) :
    (weightedAverage V.uniformConvexMeasure lam : OnlineLearner C (E → ℝ) E).HasRegretBound
      (fun ℓ y ↦ ℓ y) (fun _ ℓ ↦ ExpConcaveOn V α ℓ ∧ ContinuousOn ℓ V) V
      (fun n _ _ _ ↦ lam (n - 1) *
        (finrank ℝ (vectorSpan ℝ V) * (1 + log (n / finrank ℝ (vectorSpan ℝ V) + 1)))) := by
  rw [hasRegretBound_iff]
  intro c ℓ n hadm u hu
  rw [regret_def, Finset.sum_sub_distrib, sub_le_iff_le_add']
  exact sum_apply_le_sum_apply_add_of_expConcaveOn_uniformConvexMeasure hVk hα hlam hmono
    (fun t ht ↦ (hadm t ht).1) (fun t ht ↦ (hadm t ht).2) (fun t _ ↦ run_weightedAverage c ℓ t) hu

end WeightedAverage

/-! ### The Aggregating Algorithm -/

section Aggregating

variable {Γ Ω : Type*} [MeasurableSpace Γ] {S : Set Γ} {η : ℝ}

/-- **The Aggregating Algorithm with a uniform prior on the parameters of the experts**, a
generalization of [Ora, Theorem 11.12]. Let `V` be a compact convex set of parameters whose affine
span has a finite dimension `d`, let `s` be a substitution function for the loss at a rate `η > 0`
on a measurable set `S` of predictions, and let the experts `θ ∈ V` have predictions `γ t θ ∈ S`
that are a.e.-measurable in `θ` for the uniform law on `V`, with losses `loss · (ω t)`
a.e.-measurable for the distribution of `γ t`. Let the loss `θ ↦ loss (γ t θ) (ω t)` be
`K t`-Lipschitz on `V`, and let the temperatures `lam t` be nondecreasing with `η⁻¹ ≤ lam t`. If
each prediction `x t` is that of the Aggregating Algorithm with the uniform prior on `V`, then the
total loss of the predictions exceeds that of every expert `u ∈ V` by at most
`lam (n - 1) * (d * (1 + log (max 1 ((∑ t < n, K t) * diam V / (lam (n - 1) * d)))))`. -/
theorem sum_loss_le_sum_loss_add_of_isSubstitutionOn_uniformConvexMeasure {loss : Γ → Ω → ℝ}
    {s : Measure Γ → Γ} {γ : ℕ → E → Γ} {ω : ℕ → Ω} {x : ℕ → Γ} {K : ℕ → ℝ≥0}
    (hV : Convex ℝ V) (hVk : IsCompact V) (hs : IsSubstitutionOn S η loss s) (hη : 0 < η)
    (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam) (hS : MeasurableSet S)
    (hγ : ∀ t < n, AEMeasurable (γ t) V.uniformConvexMeasure) (hγS : ∀ t < n, ∀ θ ∈ V, γ t θ ∈ S)
    (hm : ∀ t < n, AEMeasurable (fun g ↦ loss g (ω t)) (V.uniformConvexMeasure.map (γ t)))
    (hK : ∀ t < n, LipschitzOnWith (K t) (fun θ ↦ loss (γ t θ) (ω t)) V)
    (hx : ∀ t < n, x t = s ((V.uniformConvexMeasure.tilted
      fun θ ↦ -(∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) θ / lam t).map (γ t))) (hu : u ∈ V) :
    ∑ t ∈ range n, loss (x t) (ω t) ≤ ∑ t ∈ range n, loss (γ t u) (ω t) + lam (n - 1) *
      (finrank ℝ (vectorSpan ℝ V) * (1 + log (max 1 ((∑ t ∈ range n, (K t : ℝ)) * Metric.diam V /
        (lam (n - 1) * finrank ℝ (vectorSpan ℝ V)))))) := by
  have := hV.isProbabilityMeasure_uniformConvexMeasure ⟨u, hu⟩ hVk.isBounded
  refine (sum_loss_le_mixLoss_of_isSubstitutionOn hs hη hlam hmono hS hγ
    (fun t ht ↦ (ae_mem_uniformConvexMeasure hVk.measurableSet).mono (hγS t ht)) hm hx).trans ?_
  have hsum : LipschitzOnWith (∑ t ∈ range n, K t)
      (∑ t ∈ range n, fun θ ↦ loss (γ t θ) (ω t)) V :=
    LipschitzOnWith.of_dist_le_mul fun θ hθ θ' hθ' ↦ by
      simp only [Finset.sum_apply, NNReal.coe_sum, Finset.sum_mul]
      exact dist_sum_sum_le_of_le _ fun t ht ↦ (hK t (mem_range.1 ht)).dist_le_mul θ hθ θ' hθ'
  simpa using hsum.mixLoss_uniformConvexMeasure_le hV hVk hu ((inv_pos.2 hη).trans_le (hlam _))

/-- **The regret guarantee of the Aggregating Algorithm with a uniform prior**
[Ora, Theorem 11.12], in which the experts are the points of a compact convex set `V` whose affine
span has a finite dimension `d` and predict themselves. For a loss with a substitution function at a
rate `η > 0` on `V` that is `K ω`-Lipschitz on `V` for each outcome `ω`, and nondecreasing
temperatures with `η⁻¹ ≤ lam t`, the learner has the regret bound
`lam (n - 1) * (d * (1 + log (max 1 ((∑ t < n, K (ω t)) * diam V / (lam (n - 1) * d)))))` against
every `u ∈ V`. For the constant temperature `η⁻¹`, this is
`(d / η) * (1 + log (max 1 (η * diam V * (∑ t < n, K (ω t)) / d)))`. -/
theorem OnlineLearner.hasRegretBound_aggregating_uniformConvexMeasure {loss : E → Ω → ℝ}
    {s : Measure E → E} {K : Ω → ℝ≥0} (hV : Convex ℝ V) (hVk : IsCompact V)
    (hs : IsSubstitutionOn V η loss s) (hη : 0 < η) (hlam : ∀ t, η⁻¹ ≤ lam t)
    (hmono : Monotone lam) :
    (aggregating V.uniformConvexMeasure loss s lam).HasRegretBound (fun ω y ↦ loss y ω)
      (fun g ω ↦ g = id ∧ LipschitzOnWith (K ω) (fun y ↦ loss y ω) V) V
      (fun n _ ω _ ↦ lam (n - 1) * (finrank ℝ (vectorSpan ℝ V) *
        (1 + log (max 1 ((∑ t ∈ range n, (K (ω t) : ℝ)) * Metric.diam V /
          (lam (n - 1) * finrank ℝ (vectorSpan ℝ V))))))) := by
  rw [hasRegretBound_iff]
  intro g ω n hadm u hu
  rw [regret_def, Finset.sum_sub_distrib, sub_le_iff_le_add']
  have hγ (t : ℕ) (ht : t < n) : g t = id := (hadm t ht).1
  have h := sum_loss_le_sum_loss_add_of_isSubstitutionOn_uniformConvexMeasure (γ := g)
    (ω := ω) (n := n) hV hVk hs hη hlam hmono hVk.measurableSet
    (fun t ht ↦ by rw [hγ t ht]; exact aemeasurable_id) (fun t ht θ hθ ↦ by rwa [hγ t ht])
    (fun t ht ↦ by
      rw [hγ t ht, Measure.map_id]
      exact ((hadm t ht).2.continuousOn.integrable_uniformConvexMeasure hVk).aemeasurable)
    (fun t ht ↦ by simpa only [hγ t ht, id] using (hadm t ht).2)
    (fun t _ ↦ run_aggregating g ω t) hu
  have hsum : ∑ t ∈ range n, loss (g t u) (ω t) = ∑ t ∈ range n, loss u (ω t) :=
    Finset.sum_congr rfl fun t ht ↦ by rw [hγ t (mem_range.1 ht), id]
  rwa [hsum] at h

end Aggregating

end LMLExplore.OnlineLearning
