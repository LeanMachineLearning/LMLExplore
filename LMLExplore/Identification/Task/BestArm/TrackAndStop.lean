/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.BernoulliThreshold
public import LMLExplore.Identification.Task.BestArm.Recommendation
import LMLExplore.Identification.Task.BestArm.Gaussian.Basic

/-!
# Track-and-Stop on best arm identification

The sample complexity theorems of Track-and-Stop (`Identification/TrackAndStop.lean`) and its
asymptotic optimality (`Identification/AsymptoticOptimality.lean`) hold for every task, under
hypotheses on the task at the true model `μ`: the target map `w` is continuous at `μ`, the cost of
the alternatives `(μ', w') ↦ D(μ', w', ¬i)` is lower semicontinuous (for D-tracking) or continuous
(for C-tracking) at `μ`, the recommendation is locally constant at `μ` and, for the limit theorem,
the characteristic time `T*(μ)` is finite. This file discharges all of them on best arm
identification [GK16, Theorem 14, Proposition 6], so that its statements assume none of them.

The models are vectors of means `μ : α → ℝ` of finitely many arms. The arm `c` is in a nondegenerate
exponential family `(ρ c, T c)` with divergence `d_c`, the families have the same set `S` of means,
the task is `(baiTask ν id).restrict {μ | ∀ c, μ c ∈ S}`, and the admissible models are those with a
unique best arm `a`. One family for all the arms is the case in which `ρ` and `T` are constant, as
in [GK16]; Gaussian arms with known variances that depend on the arm are an example with several
families. That the arms are in the families means that, for all vectors of means `μ`, `μ'` in `S`,
`KL(ν_c(μ), ν_c(μ')) = d_c(μ c, μ' c)` and the rewards of the arm `c` of `μ` are dominated, in
moment generating function, by the member of mean `μ c` of its family. The targets, the
recommendation and the stopping rule are assumed to be measurable functions of the history.

* The recommendation `rec` of a best arm of every admissible model, typically the empirical best
  arm `rec(μ̂)`, is `a` near `μ`, since the models with unique best arm `a` form an open set
  (`eventually_eq_of_forall_mem_correct_baiTask_restrict`, in
  `Task/BestArm/Recommendation.lean`).
* Targets `w(μ') ∈ w*(μ', ¬a)` that are optimal allocations near `μ` are continuous at `μ`, since
  the optimal allocation is unique [GK16, Proposition 6]
  (`continuousAt_of_mem_optAlloc_baiTask_restrict`).
* The cost of the alternatives is continuous at `μ` in the model and the allocation
  (`continuousWithinAt_altCost_baiTask_restrict`).
* The characteristic time `T*(μ) = D(μ, ¬a)⁻¹` is finite (`charTime_baiTask_restrict_ne_top`).

With these, Track-and-Stop with D-tracking or with C-tracking, the empirical means as estimator,
such a recommendation, targets that are optimal allocations near `μ` and thresholds
`β δ n h ≤ log (r n / δ)` for `n ≥ n₀` and small `δ`, with `r n = O(n ^ p)`, satisfies
`limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*(μ)` at every admissible `μ`. With C-tracking, the
targets `w(μ')` are moreover assumed to be allocations (points of the simplex) at every
`μ' : α → ℝ`.

The `δ`-PAC property and the limit need one more assumption on the arms, since the empirical means
may be outside of `S`: for every vector of means `θ` in `S` and every `μ' : α → ℝ`, in `S` or not,
the relative entropy `KL(ν_c(μ'), ν_c(θ))` is at most the extended divergence `expFamilyRate` of the
family of the arm `c` at `(μ' c, θ c)`. Under this assumption, when the targets are optimal
allocations at every admissible model and, with C-tracking, allocations at every `μ' : α → ℝ`,
Track-and-Stop with the thresholds `K log (2 n (n + 1)) + x_δ` (`unionBoundThreshold`,
`unionBoundLevel`) is `δ`-PAC for every `δ ∈ (0, 1]` and `𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` at every
admissible `μ`, with D-tracking [GK16, Theorem 14] and with C-tracking [DK19, Theorem 7]. Two cases,
in which all the assumptions on the arms hold, are stated separately.

* For Gaussian arms with a common variance `σ2 ≠ 0`, every vector of means is a vector of means of
  the family of `𝒩(0, σ2)`, and the task is `baiTask (Bandits.gaussianBandit · σ2) id`. For two
  arms `a` and `b` with `μ b < μ a`, the limit is `8 σ2 / (μ a - μ b)²` [KCG16, Section 3].
* For Bernoulli arms, the means of the family are the reals of `(0, 1)`, and the task is
  `bernoulliBaiTask α`. The empirical means may be `0` or `1`, outside of the means of the family.

## Main statements

The assumptions on the arms, the targets and the recommendation are those described above.

* `limsup_expectedStoppingTime_trackAndStop_baiTask_restrict_div_log_le`,
  `limsup_expectedStoppingTime_cTrackAndStop_baiTask_restrict_div_log_le`:
  for arms in exponential families, `limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*(μ)` for
  Track-and-Stop with D-tracking [GK16, Theorem 14] and with C-tracking [DK19, Theorem 7].
* `isDeltaPAC_trackAndStop_baiTask_restrict`,
  `tendsto_expectedStoppingTime_trackAndStop_baiTask_restrict_div_log`:
  for arms in exponential families, with relative entropies from the models outside of `S` at most
  the extended divergences, Track-and-Stop with the union-bound thresholds is `δ`-PAC and
  `𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` [GK16, Theorem 14].
* `isDeltaPAC_cTrackAndStop_baiTask_restrict`,
  `tendsto_expectedStoppingTime_cTrackAndStop_baiTask_restrict_div_log`:
  the same for Track-and-Stop with C-tracking, for targets that are also allocations at every
  `μ' : α → ℝ` [DK19, Theorem 7].
* `isDeltaPAC_trackAndStop_baiTask_gaussianBandit`,
  `tendsto_expectedStoppingTime_trackAndStop_baiTask_gaussianBandit_div_log`,
  `isDeltaPAC_cTrackAndStop_baiTask_gaussianBandit`,
  `tendsto_expectedStoppingTime_cTrackAndStop_baiTask_gaussianBandit_div_log`:
  the case of Gaussian arms with a common variance.
* `tendsto_expectedStoppingTime_trackAndStop_baiTask_gaussianBandit_div_log_of_forall_eq_or_eq`:
  for two Gaussian arms `a`, `b` with `μ b < μ a`,
  `𝔼_μ[τ_δ] / log (1 / δ) → 8 σ2 / (μ a - μ b)²`.
* `isDeltaPAC_trackAndStop_bernoulliBaiTask`,
  `tendsto_expectedStoppingTime_trackAndStop_bernoulliBaiTask_div_log`,
  `isDeltaPAC_cTrackAndStop_bernoulliBaiTask`,
  `tendsto_expectedStoppingTime_cTrackAndStop_bernoulliBaiTask_div_log`:
  the case of Bernoulli arms with means in `(0, 1)`.

## References

* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, Theorem 7.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Lemma 3, Proposition 6 and Theorem 14.
* [KCG16] E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016), Section 3.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Real Filter Topology
open scoped ENNReal NNReal

namespace LMLExplore.Identification

/-! ### Arms in exponential families -/

section ExpFamily

variable {α 𝓧 : Type*} {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}
  {ν : (α → ℝ) → Kernel α ℝ} [∀ μ, IsMarkovKernel (ν μ)] {ρ : α → Measure 𝓧}
  {T : α → 𝓧 → ℝ} {S : Set ℝ} {μ θ v : α → ℝ} {a : α} {w : (α → ℝ) → α → ℝ}
  {rec : (α → ℝ) → α}

/-- The divergences of nondegenerate exponential families with the set of means `S` are
differentiable divergences on `S`. -/
private lemma isDifferentiableDivergenceOn_of_expFamilyMeans_eq
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S) (c : α) :
    IsDifferentiableDivergenceOn ((ρ c).expFamilyDiv (T c)) S :=
  hS c ▸ isDifferentiableDivergenceOn_expFamilyDiv (hT c)

/-- The set of means of an exponential family is an interval. -/
private lemma ordConnected_of_expFamilyMeans_eq (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S) (c : α) :
    S.OrdConnected :=
  hS c ▸ Measure.convex_expFamilyMeans.ordConnected

/-- The vectors of means in `S` form a neighbourhood of each of them, for `S` the set of means of
nondegenerate exponential families. -/
private lemma setOf_forall_mem_mem_nhds_of_expFamilyMeans_eq [Finite α]
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hμ : ∀ c, μ c ∈ S) :
    {μ' : α → ℝ | ∀ c, μ' c ∈ S} ∈ 𝓝 μ := by
  have h := Measure.setOf_forall_mem_expFamilyMeans_mem_nhds hT (μ := μ)
    (by simpa only [hS] using hμ)
  simpa only [hS] using h

/-- The means of an admissible model of best arm identification restricted to the vectors of means
in `S` are in `S`. -/
private lemma mem_of_mem_M_baiTask_restrict
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) (c : α) : θ c ∈ S := by
  rw [IdentTask.M_restrict] at hθ
  exact hθ.2 c

/-- The recommendation of the best arm of every admissible model is the single correct answer at
every admissible model. -/
private lemma correct_eq_singleton_rec_baiTask_restrict
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ = {rec θ} :=
  ((isSingleAnswer_baiTask ν id).restrict _).correct_eq_singleton_of_mem hθ (hrec_correct θ hθ)

/-- A recommendation of the best arm of every admissible model is locally constant at every
admissible model. -/
private lemma eventually_rec_eq_of_mem_M_baiTask_restrict [Finite α]
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    ∀ᶠ θ' in 𝓝 θ, rec θ' = rec θ :=
  eventually_eq_of_forall_mem_correct_baiTask_restrict ν continuous_apply
    (setOf_forall_mem_mem_nhds_of_expFamilyMeans_eq hT hS (mem_of_mem_M_baiTask_restrict hθ))
    hrec_correct (by simpa using hrec_correct θ hθ)

variable [Fintype α]

/-- Targets that are optimal allocations at every admissible model are, near an admissible model
`θ`, optimal allocations for the answer `rec θ`. -/
private lemma eventually_mem_optAlloc_rec_baiTask_restrict
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hw_opt : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      w θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ (rec θ))
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    ∀ᶠ θ' in 𝓝 θ, w θ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ' (rec θ) :=
  eventually_mem_optAlloc_baiTask_restrict ν continuous_apply
    (setOf_forall_mem_mem_nhds_of_expFamilyMeans_eq hT hS (mem_of_mem_M_baiTask_restrict hθ))
    hrec_correct hw_opt (by simpa using hrec_correct θ hθ)

/-- At an admissible model `θ`, `(μ', w') ↦ D(μ', w', ¬rec θ)` is continuous within
`univ ×ˢ simplex α` at `(θ, v)` for every allocation `v`. -/
private lemma continuousWithinAt_altCost_rec_baiTask_restrict
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) (hv : v ∈ simplex α) :
    ContinuousWithinAt (fun q : (α → ℝ) × (α → ℝ) ↦
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost q.1 q.2 (rec θ))
      (Set.univ ×ˢ simplex α) (θ, v) :=
  continuousWithinAt_altCost_baiTask_restrict ν
    (fun c ↦ (isDifferentiableDivergenceOn_of_expFamilyMeans_eq hT hS c).toIsDivergenceOn)
    (ordConnected_of_expFamilyMeans_eq hS (rec θ)) hν (mem_of_mem_M_baiTask_restrict hθ)
    (by simpa using hrec_correct θ hθ) hv

/-- At an admissible model `θ`, for targets that are optimal allocations at every admissible model,
`(μ', w') ↦ D(μ', w', ¬rec θ)` is lower semicontinuous within `univ ×ˢ simplex α` at `(θ, w θ)`. -/
private lemma lowerSemicontinuousWithinAt_altCost_rec_baiTask_restrict
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hw_opt : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      w θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ (rec θ))
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    LowerSemicontinuousWithinAt (fun q : (α → ℝ) × (α → ℝ) ↦
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost q.1 q.2 (rec θ))
      (Set.univ ×ˢ simplex α) (θ, w θ) :=
  (continuousWithinAt_altCost_rec_baiTask_restrict hT hS hν hrec_correct hθ
    ((IdentTask.mem_optAlloc_iff _).1 (hw_opt θ hθ)).1).lowerSemicontinuousWithinAt

/-- The characteristic time is finite at every admissible model. -/
private lemma charTime_ne_top_of_mem_M_baiTask_restrict
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime θ ≠ ∞ := by
  have hθS := mem_of_mem_M_baiTask_restrict hθ
  rw [IdentTask.M_restrict, M_baiTask] at hθ
  obtain ⟨⟨a, ha⟩, -⟩ := hθ
  exact charTime_baiTask_restrict_ne_top ν
    (fun c ↦ (isDifferentiableDivergenceOn_of_expFamilyMeans_eq hT hS c).toIsDivergenceOn)
    (ordConnected_of_expFamilyMeans_eq hS a) hθS (hν θ · hθS) ha

/-- Targets that are optimal allocations at every admissible model are continuous at every
admissible model. -/
private lemma continuousAt_of_forall_mem_optAlloc_baiTask_restrict
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hw_opt : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      w θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ (rec θ))
    (hθ : θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    ContinuousAt w θ :=
  continuousAt_of_mem_optAlloc_baiTask_restrict ν
    (isDifferentiableDivergenceOn_of_expFamilyMeans_eq hT hS)
    (ordConnected_of_expFamilyMeans_eq hS (rec θ)) hν (mem_of_mem_M_baiTask_restrict hθ)
    (by simpa using hrec_correct θ hθ)
    (eventually_mem_optAlloc_rec_baiTask_restrict hT hS hrec_correct hw_opt hθ)

variable [MeasurableSingletonClass α] [DecidableEq α] [Nonempty α]
  {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMean' n h)}
  {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}

section Limsup

variable {β : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet {h | β δ n h <
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).glr
      (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).plugInCost empMean') n h
      (rec (empMean' n h))}}
  {r : ℕ → ℝ} {p : ℝ} {n₀ : ℕ}

/-- **Sample complexity of Track-and-Stop on best arm identification** [GK16, Theorem 14], with no
continuity hypothesis. Let the arms `c` be in nondegenerate exponential families `(ρ c, T c)` with
the same set `S` of means and divergences `d_c`, in the sense that
`KL(ν_c(μ), ν_c(μ')) = d_c(μ c, μ' c)` for all vectors of means `μ`, `μ'` in `S`, let `μ` be a
vector of means in `S` with unique best arm `a`, whose arms have rewards dominated on `Set.univ` by
the members of the families of means `μ c`. Let the targets `w(μ')` be optimal allocations
`w*(μ', ¬a)` near `μ`, and let the recommendation answer a best arm of every admissible model. Then
for thresholds `β δ n h ≤ log (r n / δ)` (for `n ≥ n₀`) with `r n = O(n ^ p)`, Track-and-Stop with
the empirical means as estimator satisfies
`limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*(μ)`. -/
theorem limsup_expectedStoppingTime_trackAndStop_baiTask_restrict_div_log_le
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a)
    (hνμ : ∀ c, MGFDominatedOn id (ν μ c) (T c)
      ((ρ c).expFamily (T c) ((ρ c).natParam (T c) (μ c))) Set.univ)
    (hw_opt : ∀ᶠ μ' in 𝓝 μ, w μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ' a)
    (hrec_correct : ∀ μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct μ')
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).trackAndStop empMean' w hw (β δ) rec hrec
          (hstop δ)) (Environment.bandit (ν μ)) / ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime μ := by
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}
  have hνt : task.ν = ν := by rw [IdentTask.ν_restrict, ν_baiTask]
  have hcorrect : task.correct μ = {a} := by
    rw [IdentTask.correct_restrict, correct_baiTask_eq_singleton_iff]
    exact ha
  have hd := isDifferentiableDivergenceOn_of_expFamilyMeans_eq hT hS
  have hS_ord := ordConnected_of_expFamilyMeans_eq hS a
  refine limsup_expectedStoppingTime_div_log_le fun c hc ↦ ?_
  have h := task.eventually_expectedStoppingTime_trackAndStop_le_of_charTime_lt
    (mℐ := mα) (hw := hw) (hrec := hrec) (hstop := hstop) hT (fun c ↦ hS c ▸ hμ c) (hνt ▸ hνμ)
    hcorrect hw_opt.self_of_nhds
    (continuousAt_of_mem_optAlloc_baiTask_restrict ν hd hS_ord hν hμ ha hw_opt)
    (eventually_eq_of_forall_mem_correct_baiTask_restrict ν continuous_apply
      (setOf_forall_mem_mem_nhds_of_expFamilyMeans_eq hT hS hμ) hrec_correct ha)
    (continuousWithinAt_altCost_baiTask_restrict ν (fun c ↦ (hd c).toIsDivergenceOn) hS_ord hν hμ ha
      ((IdentTask.mem_optAlloc_iff _).1 hw_opt.self_of_nhds).1).lowerSemicontinuousWithinAt
    hc hr hβ
  simpa only [hνt] using h

/-- **Sample complexity of Track-and-Stop with C-tracking on best arm identification**
[DK19, Theorem 7], with no continuity hypothesis. Under the assumptions of
`limsup_expectedStoppingTime_trackAndStop_baiTask_restrict_div_log_le`, with targets that are
allocations everywhere, Track-and-Stop with C-tracking and the empirical means as estimator
satisfies `limsup_{δ → 0} 𝔼_μ[τ_δ] / log (1 / δ) ≤ T*(μ)`. -/
theorem limsup_expectedStoppingTime_cTrackAndStop_baiTask_restrict_div_log_le
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a)
    (hνμ : ∀ c, MGFDominatedOn id (ν μ c) (T c)
      ((ρ c).expFamily (T c) ((ρ c).natParam (T c) (μ c))) Set.univ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ᶠ μ' in 𝓝 μ, w μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ' a)
    (hrec_correct : ∀ μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct μ')
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p)
    (hβ : ∀ᶠ δ in 𝓝[>] 0, ∀ n ≥ n₀, ∀ h, β δ n h ≤ ENNReal.ofReal (log (r n / δ))) :
    limsup (fun δ ↦ expectedStoppingTime
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).cTrackAndStop empMean' w hw (β δ) rec hrec
          (hstop δ)) (Environment.bandit (ν μ)) / ENNReal.ofReal (log (1 / δ))) (𝓝[>] 0) ≤
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime μ := by
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}
  have hνt : task.ν = ν := by rw [IdentTask.ν_restrict, ν_baiTask]
  have hcorrect : task.correct μ = {a} := by
    rw [IdentTask.correct_restrict, correct_baiTask_eq_singleton_iff]
    exact ha
  have hd := isDifferentiableDivergenceOn_of_expFamilyMeans_eq hT hS
  have hS_ord := ordConnected_of_expFamilyMeans_eq hS a
  refine limsup_expectedStoppingTime_div_log_le fun c hc ↦ ?_
  have h := task.eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt
    (mℐ := mα) (hw := hw) (hrec := hrec) (hstop := hstop) hT (fun c ↦ hS c ▸ hμ c) (hνt ▸ hνμ)
    hcorrect hw_mem hw_opt
    (eventually_eq_of_forall_mem_correct_baiTask_restrict ν continuous_apply
      (setOf_forall_mem_mem_nhds_of_expFamilyMeans_eq hT hS hμ) hrec_correct ha)
    (fun _ ↦ continuousWithinAt_altCost_baiTask_restrict ν (fun c ↦ (hd c).toIsDivergenceOn) hS_ord
      hν hμ ha) hc hr hβ
  simpa only [hνt] using h

end Limsup

section UnionBound

variable {hstop : ∀ δ n, MeasurableSet {h | unionBoundThreshold (Fintype.card α)
    (unionBoundLevel (Fintype.card α) δ) n <
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).glr
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).plugInCost empMean') n h
        (rec (empMean' n h))}}

/-- **Track-and-Stop for best arm identification in exponential families is `δ`-PAC** for every
`δ ∈ (0, 1]`, with no continuity hypothesis. Let the arms `c` be in nondegenerate exponential
families `(ρ c, T c)` with the same set `S` of means and divergences `d_c`:
`KL(ν_c(μ), ν_c(μ')) = d_c(μ c, μ' c)` for all vectors of means `μ`, `μ'` in `S`, and for every
vector of means `θ` in `S`, the rewards of the arm `c` are dominated on `Set.univ` by the member of
mean `θ c` of its family, and the relative entropy from the arm `c` of any model `μ'` to that of `θ`
is at most the extended divergence of the family. Then Track-and-Stop with the thresholds
`K log (2 n (n + 1)) + x_δ`, the empirical means as estimator, targets that are optimal allocations
at every admissible model and a recommendation of the best arm of every admissible model is
`δ`-PAC on best arm identification on the vectors of means in `S`. -/
theorem isDeltaPAC_trackAndStop_baiTask_restrict
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hν_dom : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ c, MGFDominatedOn id (ν θ c) (T c)
      ((ρ c).expFamily (T c) ((ρ c).natParam (T c) (θ c))) Set.univ)
    (hkl : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ (μ' : α → ℝ) c,
      klDiv (ν μ' c) (ν θ c) ≤ (ρ c).expFamilyRate (T c) (μ' c) (θ c))
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hw_opt : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      w θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ (rec θ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).IsDeltaPAC
      (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).trackAndStop empMean' w hw
        (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
        rec hrec (hstop δ)) δ :=
  IdentTask.isDeltaPAC_trackAndStop_unionBoundThreshold_of_mem_optAlloc_of_klDiv_le hT
    (fun _ hθ c ↦ hS c ▸ mem_of_mem_M_baiTask_restrict hθ c)
    (fun θ hθ ↦ by simpa using hν_dom θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun θ hθ ↦ by simpa using hkl θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun _ ↦ correct_eq_singleton_rec_baiTask_restrict hrec_correct)
    hw_opt
    (fun _ ↦ continuousAt_of_forall_mem_optAlloc_baiTask_restrict hT hS hν hrec_correct hw_opt)
    (fun _ ↦ eventually_rec_eq_of_mem_M_baiTask_restrict hT hS hrec_correct)
    (fun _ ↦ lowerSemicontinuousWithinAt_altCost_rec_baiTask_restrict hT hS hν hrec_correct hw_opt)
    (fun _ ↦ charTime_ne_top_of_mem_M_baiTask_restrict hT hS hν)
    hδ hδ1

/-- **Asymptotic optimality of Track-and-Stop for best arm identification in exponential families**
[GK16, Theorem 14], with no continuity hypothesis. Under the assumptions of
`isDeltaPAC_trackAndStop_baiTask_restrict`, Track-and-Stop with the thresholds
`K log (2 n (n + 1)) + x_δ` has, at every vector of means `μ` in `S` with a unique best arm,
`𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` as `δ → 0`. -/
theorem tendsto_expectedStoppingTime_trackAndStop_baiTask_restrict_div_log
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hν_dom : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ c, MGFDominatedOn id (ν θ c) (T c)
      ((ρ c).expFamily (T c) ((ρ c).natParam (T c) (θ c))) Set.univ)
    (hkl : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ (μ' : α → ℝ) c,
      klDiv (ν μ' c) (ν θ c) ≤ (ρ c).expFamilyRate (T c) (μ' c) (θ c))
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hw_opt : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      w θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ (rec θ))
    (hμ : μ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    Tendsto (fun δ ↦ expectedStoppingTime
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).trackAndStop empMean' w hw
          (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
          rec hrec (hstop δ)) (Environment.bandit (ν μ)) / ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) (𝓝 (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime μ)) := by
  simpa only [IdentTask.ν_restrict, ν_baiTask] using
    IdentTask.tendsto_expectedStoppingTime_trackAndStop_unionBoundThreshold_div_log_of_klDiv_le
    (hw := hw) (hrec := hrec) (hstop := hstop) hT
    (fun _ hθ c ↦ hS c ▸ mem_of_mem_M_baiTask_restrict hθ c)
    (fun θ hθ ↦ by simpa using hν_dom θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun θ hθ ↦ by simpa using hkl θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun _ ↦ correct_eq_singleton_rec_baiTask_restrict hrec_correct)
    hw_opt
    (fun _ ↦ continuousAt_of_forall_mem_optAlloc_baiTask_restrict hT hS hν hrec_correct hw_opt)
    (fun _ ↦ eventually_rec_eq_of_mem_M_baiTask_restrict hT hS hrec_correct)
    (fun _ ↦ lowerSemicontinuousWithinAt_altCost_rec_baiTask_restrict hT hS hν hrec_correct hw_opt)
    (fun _ ↦ charTime_ne_top_of_mem_M_baiTask_restrict hT hS hν)
    hμ

/-- **Track-and-Stop with C-tracking for best arm identification in exponential families is
`δ`-PAC** for every `δ ∈ (0, 1]`, with no continuity hypothesis, under the assumptions of
`isDeltaPAC_trackAndStop_baiTask_restrict` and for targets that are allocations everywhere. -/
theorem isDeltaPAC_cTrackAndStop_baiTask_restrict
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hν_dom : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ c, MGFDominatedOn id (ν θ c) (T c)
      ((ρ c).expFamily (T c) ((ρ c).natParam (T c) (θ c))) Set.univ)
    (hkl : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ (μ' : α → ℝ) c,
      klDiv (ν μ' c) (ν θ c) ≤ (ρ c).expFamilyRate (T c) (μ' c) (θ c))
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      w θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ (rec θ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).IsDeltaPAC
      (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).cTrackAndStop empMean' w hw
        (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
        rec hrec (hstop δ)) δ :=
  IdentTask.isDeltaPAC_cTrackAndStop_unionBoundThreshold_of_mem_optAlloc_of_klDiv_le hT
    (fun _ hθ c ↦ hS c ▸ mem_of_mem_M_baiTask_restrict hθ c)
    (fun θ hθ ↦ by simpa using hν_dom θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun θ hθ ↦ by simpa using hkl θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun _ ↦ correct_eq_singleton_rec_baiTask_restrict hrec_correct)
    hw_mem (fun _ ↦ eventually_mem_optAlloc_rec_baiTask_restrict hT hS hrec_correct hw_opt)
    (fun _ ↦ eventually_rec_eq_of_mem_M_baiTask_restrict hT hS hrec_correct)
    (fun _ hθ _ ↦ continuousWithinAt_altCost_rec_baiTask_restrict hT hS hν hrec_correct hθ)
    (fun _ ↦ charTime_ne_top_of_mem_M_baiTask_restrict hT hS hν)
    hδ hδ1

/-- **Asymptotic optimality of Track-and-Stop with C-tracking for best arm identification in
exponential families** [DK19, Theorem 7], with no continuity hypothesis. Under the assumptions of
`isDeltaPAC_cTrackAndStop_baiTask_restrict`, Track-and-Stop with C-tracking and the thresholds
`K log (2 n (n + 1)) + x_δ` has, at every vector of means `μ` in `S` with a unique best arm,
`𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` as `δ → 0`. -/
theorem tendsto_expectedStoppingTime_cTrackAndStop_baiTask_restrict_div_log
    (hT : ∀ c x, ¬ T c =ᵐ[ρ c] fun _ ↦ x) (hS : ∀ c, (ρ c).expFamilyMeans (T c) = S)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hν_dom : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ c, MGFDominatedOn id (ν θ c) (T c)
      ((ρ c).expFamily (T c) ((ρ c).natParam (T c) (θ c))) Set.univ)
    (hkl : ∀ θ : α → ℝ, (∀ c, θ c ∈ S) → ∀ (μ' : α → ℝ) c,
      klDiv (ν μ' c) (ν θ c) ≤ (ρ c).expFamilyRate (T c) (μ' c) (θ c))
    (hrec_correct : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      rec θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).correct θ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M,
      w θ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc θ (rec θ))
    (hμ : μ ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).M) :
    Tendsto (fun δ ↦ expectedStoppingTime
        (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).cTrackAndStop empMean' w hw
          (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
          rec hrec (hstop δ)) (Environment.bandit (ν μ)) / ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) (𝓝 (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime μ)) := by
  simpa only [IdentTask.ν_restrict, ν_baiTask] using
    IdentTask.tendsto_expectedStoppingTime_cTrackAndStop_unionBoundThreshold_div_log_of_klDiv_le
    (hw := hw) (hrec := hrec) (hstop := hstop) hT
    (fun _ hθ c ↦ hS c ▸ mem_of_mem_M_baiTask_restrict hθ c)
    (fun θ hθ ↦ by simpa using hν_dom θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun θ hθ ↦ by simpa using hkl θ (mem_of_mem_M_baiTask_restrict hθ))
    (fun _ ↦ correct_eq_singleton_rec_baiTask_restrict hrec_correct)
    hw_mem (fun _ ↦ eventually_mem_optAlloc_rec_baiTask_restrict hT hS hrec_correct hw_opt)
    (fun _ ↦ eventually_rec_eq_of_mem_M_baiTask_restrict hT hS hrec_correct)
    (fun _ hθ _ ↦ continuousWithinAt_altCost_rec_baiTask_restrict hT hS hν hrec_correct hθ)
    (fun _ ↦ charTime_ne_top_of_mem_M_baiTask_restrict hT hS hν)
    hμ

end UnionBound

end ExpFamily

/-! ### Gaussian arms -/

section Gaussian

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {σ2 : ℝ≥0} {μ : α → ℝ} {a : α} {w : (α → ℝ) → α → ℝ}
  {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMean' n h)} {rec : (α → ℝ) → α}
  {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
  {hstop : ∀ δ n, MeasurableSet {h | unionBoundThreshold (Fintype.card α)
    (unionBoundLevel (Fintype.card α) δ) n <
      (baiTask (Bandits.gaussianBandit · σ2) id).glr
        ((baiTask (Bandits.gaussianBandit · σ2) id).plugInCost empMean') n h (rec (empMean' n h))}}

/-- **Track-and-Stop for Gaussian best arm identification is `δ`-PAC** for every `δ ∈ (0, 1]`, with
the thresholds `K log (2 n (n + 1)) + x_δ`, the empirical means as estimator, targets that are
optimal allocations at every admissible model and a recommendation of the best arm of every
admissible model. -/
theorem isDeltaPAC_trackAndStop_baiTask_gaussianBandit (hσ2 : σ2 ≠ 0)
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hw_opt : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      w θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).optAlloc θ (rec θ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (baiTask (Bandits.gaussianBandit · σ2) id).IsDeltaPAC
      ((baiTask (Bandits.gaussianBandit · σ2) id).trackAndStop empMean' w hw
        (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
        rec hrec (hstop δ)) δ := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt
  rw [← restrict_baiTask_gaussianBandit hσ2]
  intro hstop hrec_correct hw_opt
  exact isDeltaPAC_trackAndStop_baiTask_restrict
    (fun _ ↦ not_ae_eq_const_gaussianReal 0 hσ2) (fun _ ↦ rfl)
    (fun μ μ' _ _ ↦ Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2 μ μ')
    (fun θ _ ↦ Bandits.mgfDominatedOn_gaussianBandit hσ2 θ)
    (fun θ _ μ' c ↦ (Bandits.klDiv_gaussianBandit_eq_expFamilyRate hσ2 μ' θ c).le)
    hrec_correct hw_opt hδ hδ1

/-- **Asymptotic optimality of Track-and-Stop for Gaussian best arm identification**
[GK16, Theorem 14]. Under the assumptions of `isDeltaPAC_trackAndStop_baiTask_gaussianBandit`,
Track-and-Stop with the thresholds `K log (2 n (n + 1)) + x_δ` has, at every vector of means `μ`
with a unique best arm, `𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` as `δ → 0`. -/
theorem tendsto_expectedStoppingTime_trackAndStop_baiTask_gaussianBandit_div_log (hσ2 : σ2 ≠ 0)
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hw_opt : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      w θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).optAlloc θ (rec θ))
    (hμ : μ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M) :
    Tendsto (fun δ ↦ expectedStoppingTime
        ((baiTask (Bandits.gaussianBandit · σ2) id).trackAndStop empMean' w hw
          (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
          rec hrec (hstop δ)) (Environment.bandit (Bandits.gaussianBandit μ σ2)) /
        ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) (𝓝 ((baiTask (Bandits.gaussianBandit · σ2) id).charTime μ)) := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt hμ
  rw [← restrict_baiTask_gaussianBandit hσ2]
  intro hstop hrec_correct hw_opt hμ
  exact tendsto_expectedStoppingTime_trackAndStop_baiTask_restrict_div_log
    (fun _ ↦ not_ae_eq_const_gaussianReal 0 hσ2) (fun _ ↦ rfl)
    (fun μ μ' _ _ ↦ Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2 μ μ')
    (fun θ _ ↦ Bandits.mgfDominatedOn_gaussianBandit hσ2 θ)
    (fun θ _ μ' c ↦ (Bandits.klDiv_gaussianBandit_eq_expFamilyRate hσ2 μ' θ c).le)
    hrec_correct hw_opt hμ

/-- **Asymptotic optimality of Track-and-Stop for two Gaussian arms** [GK16, Theorem 14;
KCG16, Section 3]. For two Gaussian arms `a` and `b` with a common variance `σ2 ≠ 0` and
`μ b < μ a`, under the assumptions of `isDeltaPAC_trackAndStop_baiTask_gaussianBandit`,
Track-and-Stop with the thresholds `K log (2 n (n + 1)) + x_δ` has
`𝔼_μ[τ_δ] / log (1 / δ) → 8 σ2 / (μ a - μ b)²` as `δ → 0`. -/
theorem tendsto_expectedStoppingTime_trackAndStop_baiTask_gaussianBandit_div_log_of_forall_eq_or_eq
    {b : α} (hσ2 : σ2 ≠ 0) (hba : b ≠ a) (hα : ∀ c, c = a ∨ c = b) (hμ : μ b < μ a)
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hw_opt : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      w θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).optAlloc θ (rec θ)) :
    Tendsto (fun δ ↦ expectedStoppingTime
        ((baiTask (Bandits.gaussianBandit · σ2) id).trackAndStop empMean' w hw
          (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
          rec hrec (hstop δ)) (Environment.bandit (Bandits.gaussianBandit μ σ2)) /
        ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (8 * σ2 / (μ a - μ b) ^ 2))) := by
  have ha : ∀ c ≠ a, μ c < μ a := fun c hc ↦ (hα c).resolve_left hc ▸ hμ
  rw [← charTime_baiTask_gaussianBandit_of_forall_eq_or_eq hσ2 hba hα hμ]
  exact tendsto_expectedStoppingTime_trackAndStop_baiTask_gaussianBandit_div_log hσ2 hrec_correct
    hw_opt (by rw [M_baiTask]; exact ⟨a, ha⟩)

/-- **Track-and-Stop with C-tracking for Gaussian best arm identification is `δ`-PAC** for every
`δ ∈ (0, 1]`, with the thresholds `K log (2 n (n + 1)) + x_δ`, the empirical means as estimator,
targets that are allocations everywhere and optimal allocations at every admissible model, and a
recommendation of the best arm of every admissible model. -/
theorem isDeltaPAC_cTrackAndStop_baiTask_gaussianBandit (hσ2 : σ2 ≠ 0)
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      w θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).optAlloc θ (rec θ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (baiTask (Bandits.gaussianBandit · σ2) id).IsDeltaPAC
      ((baiTask (Bandits.gaussianBandit · σ2) id).cTrackAndStop empMean' w hw
        (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
        rec hrec (hstop δ)) δ := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt
  rw [← restrict_baiTask_gaussianBandit hσ2]
  intro hstop hrec_correct hw_opt
  exact isDeltaPAC_cTrackAndStop_baiTask_restrict
    (fun _ ↦ not_ae_eq_const_gaussianReal 0 hσ2) (fun _ ↦ rfl)
    (fun μ μ' _ _ ↦ Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2 μ μ')
    (fun θ _ ↦ Bandits.mgfDominatedOn_gaussianBandit hσ2 θ)
    (fun θ _ μ' c ↦ (Bandits.klDiv_gaussianBandit_eq_expFamilyRate hσ2 μ' θ c).le)
    hrec_correct hw_mem hw_opt hδ hδ1

/-- **Asymptotic optimality of Track-and-Stop with C-tracking for Gaussian best arm
identification** [DK19, Theorem 7]. Under the assumptions of
`isDeltaPAC_cTrackAndStop_baiTask_gaussianBandit`, Track-and-Stop with C-tracking and the
thresholds `K log (2 n (n + 1)) + x_δ` has, at every vector of means `μ` with a unique best arm,
`𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` as `δ → 0`. -/
theorem tendsto_expectedStoppingTime_cTrackAndStop_baiTask_gaussianBandit_div_log (hσ2 : σ2 ≠ 0)
    (hrec_correct : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      rec θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).correct θ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M,
      w θ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).optAlloc θ (rec θ))
    (hμ : μ ∈ (baiTask (Bandits.gaussianBandit · σ2) id).M) :
    Tendsto (fun δ ↦ expectedStoppingTime
        ((baiTask (Bandits.gaussianBandit · σ2) id).cTrackAndStop empMean' w hw
          (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
          rec hrec (hstop δ)) (Environment.bandit (Bandits.gaussianBandit μ σ2)) /
        ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) (𝓝 ((baiTask (Bandits.gaussianBandit · σ2) id).charTime μ)) := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt hμ
  rw [← restrict_baiTask_gaussianBandit hσ2]
  intro hstop hrec_correct hw_opt hμ
  exact tendsto_expectedStoppingTime_cTrackAndStop_baiTask_restrict_div_log
    (fun _ ↦ not_ae_eq_const_gaussianReal 0 hσ2) (fun _ ↦ rfl)
    (fun μ μ' _ _ ↦ Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2 μ μ')
    (fun θ _ ↦ Bandits.mgfDominatedOn_gaussianBandit hσ2 θ)
    (fun θ _ μ' c ↦ (Bandits.klDiv_gaussianBandit_eq_expFamilyRate hσ2 μ' θ c).le)
    hrec_correct hw_mem hw_opt hμ

end Gaussian

/-! ### Bernoulli arms -/

section Bernoulli

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {μ : α → ℝ} {w : (α → ℝ) → α → ℝ}
  {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMean' n h)} {rec : (α → ℝ) → α}
  {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMean' n h)}
  {hstop : ∀ δ n, MeasurableSet {h | unionBoundThreshold (Fintype.card α)
    (unionBoundLevel (Fintype.card α) δ) n <
      (bernoulliBaiTask α).glr ((bernoulliBaiTask α).plugInCost empMean') n h (rec (empMean' n h))}}

/-- **Track-and-Stop for Bernoulli best arm identification is `δ`-PAC** for every `δ ∈ (0, 1]`, with
the thresholds `K log (2 n (n + 1)) + x_δ`, the empirical means as estimator, targets that are
optimal allocations at every admissible model and a recommendation of the best arm of every
admissible model. The admissible models are the vectors of means in `(0, 1)` with a unique best
arm. -/
theorem isDeltaPAC_trackAndStop_bernoulliBaiTask
    (hrec_correct : ∀ θ ∈ (bernoulliBaiTask α).M, rec θ ∈ (bernoulliBaiTask α).correct θ)
    (hw_opt : ∀ θ ∈ (bernoulliBaiTask α).M, w θ ∈ (bernoulliBaiTask α).optAlloc θ (rec θ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (bernoulliBaiTask α).IsDeltaPAC
      ((bernoulliBaiTask α).trackAndStop empMean' w hw
        (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
        rec hrec (hstop δ)) δ := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt
  rw [bernoulliBaiTask_def]
  intro hstop hrec_correct hw_opt
  exact isDeltaPAC_trackAndStop_baiTask_restrict
    (fun _ ↦ not_ae_eq_const_bernoulliMeasure_sigmoid 0)
    (fun _ ↦ expFamilyMeans_bernoulliMeasure_sigmoid 0)
    (fun _ _ h h' c ↦ Bandits.klDiv_bernoulliBandit_projIcc_eq_ofReal_expFamilyDiv 0 (h c) (h' c))
    (fun _ hθ c ↦ Bandits.mgfDominatedOn_bernoulliBandit_projIcc 0 (hθ c))
    (fun _ hθ _ c ↦ Bandits.klDiv_bernoulliBandit_projIcc_le_expFamilyRate 0 (hθ c))
    hrec_correct hw_opt hδ hδ1

/-- **Asymptotic optimality of Track-and-Stop for Bernoulli best arm identification**
[GK16, Theorem 14]. Under the assumptions of `isDeltaPAC_trackAndStop_bernoulliBaiTask`,
Track-and-Stop with the thresholds `K log (2 n (n + 1)) + x_δ` has, at every vector of means `μ` in
`(0, 1)` with a unique best arm, `𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` as `δ → 0`. -/
theorem tendsto_expectedStoppingTime_trackAndStop_bernoulliBaiTask_div_log
    (hrec_correct : ∀ θ ∈ (bernoulliBaiTask α).M, rec θ ∈ (bernoulliBaiTask α).correct θ)
    (hw_opt : ∀ θ ∈ (bernoulliBaiTask α).M, w θ ∈ (bernoulliBaiTask α).optAlloc θ (rec θ))
    (hμ : μ ∈ (bernoulliBaiTask α).M) :
    Tendsto (fun δ ↦ expectedStoppingTime
        ((bernoulliBaiTask α).trackAndStop empMean' w hw
          (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
          rec hrec (hstop δ)) (Environment.bandit ((bernoulliBaiTask α).ν μ)) /
        ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) (𝓝 ((bernoulliBaiTask α).charTime μ)) := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt hμ
  rw [bernoulliBaiTask_def]
  intro hstop hrec_correct hw_opt hμ
  simpa only [IdentTask.ν_restrict, ν_baiTask] using
    tendsto_expectedStoppingTime_trackAndStop_baiTask_restrict_div_log
      (fun _ ↦ not_ae_eq_const_bernoulliMeasure_sigmoid 0)
      (fun _ ↦ expFamilyMeans_bernoulliMeasure_sigmoid 0)
      (fun _ _ h h' c ↦ Bandits.klDiv_bernoulliBandit_projIcc_eq_ofReal_expFamilyDiv 0 (h c) (h' c))
      (fun _ hθ c ↦ Bandits.mgfDominatedOn_bernoulliBandit_projIcc 0 (hθ c))
      (fun _ hθ _ c ↦ Bandits.klDiv_bernoulliBandit_projIcc_le_expFamilyRate 0 (hθ c))
      hrec_correct hw_opt hμ

/-- **Track-and-Stop with C-tracking for Bernoulli best arm identification is `δ`-PAC** for every
`δ ∈ (0, 1]`, under the assumptions of `isDeltaPAC_trackAndStop_bernoulliBaiTask` and for targets
that are allocations everywhere. -/
theorem isDeltaPAC_cTrackAndStop_bernoulliBaiTask
    (hrec_correct : ∀ θ ∈ (bernoulliBaiTask α).M, rec θ ∈ (bernoulliBaiTask α).correct θ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ θ ∈ (bernoulliBaiTask α).M, w θ ∈ (bernoulliBaiTask α).optAlloc θ (rec θ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (bernoulliBaiTask α).IsDeltaPAC
      ((bernoulliBaiTask α).cTrackAndStop empMean' w hw
        (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
        rec hrec (hstop δ)) δ := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt
  rw [bernoulliBaiTask_def]
  intro hstop hrec_correct hw_opt
  exact isDeltaPAC_cTrackAndStop_baiTask_restrict
    (fun _ ↦ not_ae_eq_const_bernoulliMeasure_sigmoid 0)
    (fun _ ↦ expFamilyMeans_bernoulliMeasure_sigmoid 0)
    (fun _ _ h h' c ↦ Bandits.klDiv_bernoulliBandit_projIcc_eq_ofReal_expFamilyDiv 0 (h c) (h' c))
    (fun _ hθ c ↦ Bandits.mgfDominatedOn_bernoulliBandit_projIcc 0 (hθ c))
    (fun _ hθ _ c ↦ Bandits.klDiv_bernoulliBandit_projIcc_le_expFamilyRate 0 (hθ c))
    hrec_correct hw_mem hw_opt hδ hδ1

/-- **Asymptotic optimality of Track-and-Stop with C-tracking for Bernoulli best arm
identification** [DK19, Theorem 7]. Under the assumptions of
`isDeltaPAC_cTrackAndStop_bernoulliBaiTask`, Track-and-Stop with C-tracking and the thresholds
`K log (2 n (n + 1)) + x_δ` has, at every vector of means `μ` in `(0, 1)` with a unique best arm,
`𝔼_μ[τ_δ] / log (1 / δ) → T*(μ)` as `δ → 0`. -/
theorem tendsto_expectedStoppingTime_cTrackAndStop_bernoulliBaiTask_div_log
    (hrec_correct : ∀ θ ∈ (bernoulliBaiTask α).M, rec θ ∈ (bernoulliBaiTask α).correct θ)
    (hw_mem : ∀ μ', w μ' ∈ simplex α)
    (hw_opt : ∀ θ ∈ (bernoulliBaiTask α).M, w θ ∈ (bernoulliBaiTask α).optAlloc θ (rec θ))
    (hμ : μ ∈ (bernoulliBaiTask α).M) :
    Tendsto (fun δ ↦ expectedStoppingTime
        ((bernoulliBaiTask α).cTrackAndStop empMean' w hw
          (fun n _ ↦ unionBoundThreshold (Fintype.card α) (unionBoundLevel (Fintype.card α) δ) n)
          rec hrec (hstop δ)) (Environment.bandit ((bernoulliBaiTask α).ν μ)) /
        ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) (𝓝 ((bernoulliBaiTask α).charTime μ)) := by
  -- The type of `hstop` mentions the task: it is rewritten together with the goal.
  revert hstop hrec_correct hw_opt hμ
  rw [bernoulliBaiTask_def]
  intro hstop hrec_correct hw_opt hμ
  simpa only [IdentTask.ν_restrict, ν_baiTask] using
    tendsto_expectedStoppingTime_cTrackAndStop_baiTask_restrict_div_log
      (fun _ ↦ not_ae_eq_const_bernoulliMeasure_sigmoid 0)
      (fun _ ↦ expFamilyMeans_bernoulliMeasure_sigmoid 0)
      (fun _ _ h h' c ↦ Bandits.klDiv_bernoulliBandit_projIcc_eq_ofReal_expFamilyDiv 0 (h c) (h' c))
      (fun _ hθ c ↦ Bandits.mgfDominatedOn_bernoulliBandit_projIcc 0 (hθ c))
      (fun _ hθ _ c ↦ Bandits.klDiv_bernoulliBandit_projIcc_le_expFamilyRate 0 (hθ c))
      hrec_correct hw_mem hw_opt hμ

end Bernoulli

end LMLExplore.Identification
