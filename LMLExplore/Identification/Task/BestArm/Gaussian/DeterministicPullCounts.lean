/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Gaussian.ClosestAlternative
import LMLExplore.LinearAlgebra.Matrix.DotProduct
import LMLExplore.SequentialLearning.GaussianLogLikelihoodRatio

/-!
# Gaussian best arm identification with deterministic numbers of pulls

Consider best arm identification with at least two Gaussian arms `𝒩(μ c, v c)` of known variances
`v c ≠ 0` and with unique best arm `a`. Let `w = gaussianBaiAlloc v μ a` be the optimal allocation,
`D* = gaussianBaiValue v μ a` the value of the game, `l_j = gaussianBaiAlt v μ a j` the closest
alternative of the rival `j ≠ a`, and `C_j(n) = ∑ c, n c (μ c - l_j c)² / (2 v c)` its cost for the
numbers of pulls `n`. Pull each arm `c` a deterministic number of times `n c`. The log-likelihood
ratio of the observations between `μ` and a vector of means `l` is
`L_l(n) = ∑ c, (n c (μ c - l c)² / (2 v c) + (μ c - l c) / v c √(n c v c) G_c)`, for independent
standard Gaussian variables `G_c`. It is the value of `Learning.gaussianLLR` at `n` and at the
noises `√(n c v c) G_c`.

After `T = ∑ c, n c` pulls in the proportions `w`, the mean of each `L_{l_j}(n)` is `D* T` and its
standard deviation is `√(2 D* T)`. This file bounds the probability that the log-likelihood ratios
against the alternatives are all at least `D* T - u √(2 D* T)`, uniformly in `n`:

* For `n` close to `T w`, the noises of the `L_{l_j}(n)` are close to those of the optimal
  proportions. Up to the sign of `G_a`, they are `-√(2 D* T) Y_j`, for the noises `Y_j` of the
  rivals (`rivalNoise`) and the ratios `w c / v c`. The event is close to
  `∀ j ≠ a, Y_j ≤ u + x_j`, with `x_j = (C_j(n) - D* T) / √(2 D* T)`.
* For `n` far from `T w`, some alternative has a cost smaller than `D* T` by a multiple of `T`, and
  the probability of the event tends to zero.

If `∑ c, n c = T`, then the average of `x` with the dual weights `gaussianBaiDualWeight v μ a` is
zero. So for all numbers of pulls, in the limit `T → ∞`, the probability is at most the supremum of
`P(∀ j ≠ a, Y_j ≤ u' + x_j)` over the vectors `x` with this average zero, for every `u' > u`. This
is the function `Π` of [EVR26, Note 67, Theorem 2], given by `ProbabilityTheory.shiftedMaxCDF`.

## Main statements

The standing assumptions are those of the first paragraph. The numbers of pulls and `T` are real
numbers, and `u < u'` and `ε > 0` are fixed.

* `LMLExplore.Identification.exists_forall_measureReal_gaussianLLR_gaussianBaiAlt_le`: there is
  `η > 0` such that for all `T > 0`, all `n` with `|n c - T w c| ≤ η T` for every arm `c`, and all
  thresholds `y`, the probability that `L_{l_j}(n) ≥ y j - u √(2 D* T)` for all `j ≠ a` is at most
  `P(∀ j ≠ a, Y_j ≤ u' + (C_j(n) - y j) / √(2 D* T)) + ε`.
* `LMLExplore.Identification.exists_forall_measureReal_gaussianLLR_gaussianBaiAlt_le_of_abs_sub_le`:
  there is `η > 0` such that for all `T ≥ 1` and all `n` with `|n c - T w c| ≤ η √T` for every arm
  `c`, the probability that `L_{l_j}(n) ≥ D* T - u √(2 D* T)` for all `j ≠ a` is at most
  `P(∀ j ≠ a, Y_j ≤ u') + ε`.
* `LMLExplore.Identification.exists_finset_eventually_measureReal_gaussianLLR_le_of_mul_le_abs_sub`:
  for every `η > 0` there are finitely many alternatives `l` and `D < D*` such that, for all large
  `T` and all nonnegative `n` of sum `T` with `|n c - T w c| ≥ η T` for some arm `c`, the
  probability that `L_l(n) ≥ D T` for all these `l` is at most `ε`.
* `LMLExplore.Identification.exists_finset_eventually_measureReal_gaussianLLR_le_shiftedMaxCDF`:
  there are finitely many vectors `l`, in which `a` is not the unique best arm, such that for all
  large `T` and all nonnegative `n` of sum `T`, the probability that `L_l(n) ≥ D* T - u √(2 D* T)`
  for all these `l` is at most `ε` plus the value at `u'` of `shiftedMaxCDF`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/GaussianCounts.lean` and
`EValuesResearch/Results/SecondOrderIdentification/DataIndependentLogLR.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the arms have variance one and the numbers
of pulls are natural numbers.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 3.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter

open scoped NNReal Topology

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {v : α → ℝ≥0} {μ : α → ℝ} {a : α}

/-! ### Numbers of pulls close to the optimal proportions -/

/-- **Numbers of pulls close to the optimal proportions** [EVR26, Note 67, Section 3]. Consider at
least two Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0` and unique best arm `a`, and let
`w`, `D*` and `l_j` be the optimal allocation, the value and the closest alternative of `j`. For
`u < u'` and `ε > 0`, there is `η > 0` such that for all `T > 0`, all numbers of pulls `n` with
`|n c - T w c| ≤ η T` for every arm `c`, and all thresholds `y`, the probability that the
log-likelihood ratio between `μ` and `l_j` is at least `y j - u √(2 D* T)` for all `j ≠ a` is at
most `P(∀ j ≠ a, Y_j ≤ u' + (∑ c, n c (μ c - l_j c)² / (2 v c) - y j) / √(2 D* T)) + ε`, where `Y_j`
is the noise `rivalNoise` of the rival `j` for the ratios `w c / v c`. In the log-likelihood ratios,
the noise of the arm `c` is `√(n c v c) * g c`, for a vector `g` with independent standard Gaussian
coordinates. -/
theorem exists_forall_measureReal_gaussianLLR_gaussianBaiAlt_le (hv : ∀ c, v c ≠ 0)
    (ha : ∀ b ≠ a, μ b < μ a) {u u' ε : ℝ} (hu : u < u') (hε : 0 < ε) :
    ∃ η > 0, ∀ T > 0, ∀ n : α → ℝ, (∀ c, |n c - T * gaussianBaiAlloc v μ a c| ≤ η * T) →
      ∀ y : α → ℝ,
        (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
            {g | ∀ j ≠ a, y j - u * √(2 * gaussianBaiValue v μ a * T) ≤
              gaussianLLR v μ (gaussianBaiAlt v μ a j) n fun c ↦ √(n c * v c) * g c} ≤
          (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
            {g | ∀ j ≠ a, rivalNoise (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j g ≤
              u' + (∑ c, n c * ((μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) - y j) /
                √(2 * gaussianBaiValue v μ a * T)} + ε := by
  have hD := gaussianBaiValue_pos hv fun b hb ↦ (ha b hb).ne
  obtain ⟨η, hη, h⟩ := exists_forall_measureReal_forall_le_gaussianLLR_le v μ
    (fun j : {j // j ≠ a} ↦ gaussianBaiAlt v μ a j) (gaussianBaiAlloc v μ a)
    (neg_lt_neg (mul_lt_mul_of_pos_right hu (by positivity : 0 < √(2 * gaussianBaiValue v μ a)))) hε
  refine ⟨η, hη, fun T hT n hn y ↦ ?_⟩
  have hs : √(2 * gaussianBaiValue v μ a * T) = √(2 * gaussianBaiValue v μ a) * √T :=
    Real.sqrt_mul (by positivity) _
  have hs0 : 0 < √(2 * gaussianBaiValue v μ a * T) := by positivity
  -- the noise of the best arm has opposite signs in the log-likelihood ratios and in `rivalNoise`
  rw [measureReal_forall_rivalNoise_le]
  refine le_trans (measureReal_mono ?_)
    ((h T hT n hn fun j ↦ y j).trans (add_le_add_left (measureReal_mono ?_) ε))
  · refine fun g hg i ↦ le_of_eq_of_le ?_ (hg i i.property)
    rw [hs]
    ring
  · intro g hg j hj
    have hgj := hg ⟨j, hj⟩
    rw [gaussianLLR_gaussianBaiAlt_sqrt_mul hv ha hj, neg_mul, mul_assoc, ← hs] at hgj
    rw [← sub_le_iff_le_add', le_div_iff₀ hs0]
    linarith

/-- **Numbers of pulls in the optimal proportions, up to a small multiple of `√T`.** Consider at
least two Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0` and unique best arm `a`, and let
`w`, `D*` and `l_j` be the optimal allocation, the value and the closest alternative of `j`. For
`u < u'` and `ε > 0`, there is `η > 0` such that for all `T ≥ 1` and all numbers of pulls `n` with
`|n c - T w c| ≤ η √T` for every arm `c`, the probability that the log-likelihood ratio between `μ`
and `l_j` is at least `D* T - u √(2 D* T)` for all `j ≠ a` is at most `P(∀ j ≠ a, Y_j ≤ u') + ε`,
where `Y_j` is the noise `rivalNoise` of the rival `j` for the ratios `w c / v c`. In the
log-likelihood ratios, the noise of the arm `c` is `√(n c v c) * g c`, for a vector `g` with
independent standard Gaussian coordinates. -/
theorem exists_forall_measureReal_gaussianLLR_gaussianBaiAlt_le_of_abs_sub_le
    (hv : ∀ c, v c ≠ 0) (ha : ∀ b ≠ a, μ b < μ a) {u u' ε : ℝ} (hu : u < u') (hε : 0 < ε) :
    ∃ η > 0, ∀ T ≥ 1, ∀ n : α → ℝ, (∀ c, |n c - T * gaussianBaiAlloc v μ a c| ≤ η * √T) →
      (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
          {g | ∀ j ≠ a, gaussianBaiValue v μ a * T - u * √(2 * gaussianBaiValue v μ a * T) ≤
            gaussianLLR v μ (gaussianBaiAlt v μ a j) n fun c ↦ √(n c * v c) * g c} ≤
        (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
          {g | ∀ j ≠ a, rivalNoise (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j g ≤ u'} + ε := by
  have hμ (b : α) (hb : b ≠ a) : μ b ≠ μ a := (ha b hb).ne
  have hD := gaussianBaiValue_pos hv hμ
  obtain ⟨m, hum, hmu⟩ := exists_between hu
  obtain ⟨η₀, hη₀, h⟩ := exists_forall_measureReal_gaussianLLR_gaussianBaiAlt_le hv ha hum hε
  obtain ⟨C, hC⟩ := (Set.finite_range fun j ↦
    ∑ c, |(μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)|).bddAbove
  -- for a small `η`, the change of the means is at most `(u' - m) √(2 D* T)`
  obtain ⟨η, hηC, hη, hη0⟩ : ∃ η, C * η < (u' - m) * √(2 * gaussianBaiValue v μ a) ∧ η < η₀ ∧
      η ∈ Set.Ioi 0 := by
    have h_lim : Tendsto (fun η : ℝ ↦ C * η) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h_pos : 0 < (u' - m) * √(2 * gaussianBaiValue v μ a) :=
      mul_pos (sub_pos.2 hmu) (by positivity)
    exact ((h_lim.eventually_lt_const h_pos).and
      (((eventually_lt_nhds hη₀).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  rw [Set.mem_Ioi] at hη0
  refine ⟨η, hη0, fun T hT n hn ↦ ?_⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  have hs0 : 0 < √(2 * gaussianBaiValue v μ a * T) := by positivity
  refine (h T hT0 n (fun c ↦ (hn c).trans ?_) fun _ ↦ gaussianBaiValue v μ a * T).trans
    (add_le_add_left (measureReal_mono ?_) ε)
  · gcongr
    exact Real.sqrt_le_self_iff.2 (.inr hT)
  refine fun g hg j hj ↦ (hg j hj).trans ?_
  rw [← le_sub_iff_add_le', div_le_iff₀ hs0]
  calc ∑ c, n c * ((μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) - gaussianBaiValue v μ a * T
  _ = (fun c ↦ (μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) ⬝ᵥ
        fun c ↦ n c - T * gaussianBaiAlloc v μ a c := by
      rw [← sum_gaussianBaiAlloc_mul_sq_sub_gaussianBaiAlt hv hμ hj, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
  _ ≤ (∑ c, |(μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)|) * (η * √T) :=
      (le_abs_self _).trans (abs_dotProduct_le_sum_abs_mul _ hn)
  _ ≤ C * η * √T := by
      rw [← mul_assoc]
      gcongr
      exact hC (Set.mem_range_self j)
  _ ≤ (u' - m) * √(2 * gaussianBaiValue v μ a * T) := by
      rw [Real.sqrt_mul (by positivity), ← mul_assoc]
      gcongr

/-! ### Numbers of pulls far from the optimal proportions -/

/-- **Numbers of pulls far from the optimal proportions** [EVR26, Note 67, Section 3]. Consider at
least two Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0` and unique best arm `a`, and let `w`
and `D*` be the optimal allocation and the value. For every `η > 0`, there are a finite set `𝓢` of
vectors of means with a unique best arm `b ≠ a` and `D < D*` such that, for every `ε > 0`, for all
large `T` and all nonnegative numbers of pulls `n` of sum `T` with `|n c - T w c| ≥ η T` for some
arm `c`, the log-likelihood ratios between `μ` and the `l ∈ 𝓢` are all at least `D T` with
probability at most `ε`. In the log-likelihood ratios, the noise of the arm `c` is
`√(n c v c) * g c`, for a vector `g` with independent standard Gaussian coordinates. -/
theorem exists_finset_eventually_measureReal_gaussianLLR_le_of_mul_le_abs_sub (hv : ∀ c, v c ≠ 0)
    (ha : ∀ b ≠ a, μ b < μ a) {η : ℝ} (hη : 0 < η) :
    ∃ 𝓢 : Finset (α → ℝ), (∀ l ∈ 𝓢, ∃ b ≠ a, ∀ c ≠ b, l c < l b) ∧
      ∃ D < gaussianBaiValue v μ a, ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∀ n : α → ℝ, 0 ≤ n →
        ∑ c, n c = T → (∃ c, η * T ≤ |n c - T * gaussianBaiAlloc v μ a c|) →
          (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
            {g | ∀ l ∈ 𝓢, D * T ≤ gaussianLLR v μ l n fun c ↦ √(n c * v c) * g c} ≤ ε := by
  have h_compact : IsCompact (simplex α ∩ {w | ∃ c, η ≤ |w c - gaussianBaiAlloc v μ a c|}) := by
    refine (isCompact_simplex α).inter_right ?_
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun c ↦ isClosed_le continuous_const (by fun_prop)
  obtain ⟨𝓢, h𝓢, D, hD, h⟩ := exists_finset_eventually_measureReal_forall_le_gaussianLLR_le v μ
    (𝓐 := {l | ∃ b ≠ a, ∀ c ≠ b, l c < l b}) h_compact fun w ⟨hw, c, hc⟩ ↦
      exists_sum_mul_sq_sub_lt_gaussianBaiValue hv ha hw fun h_eq ↦ by
        simp only [h_eq, sub_self, abs_zero] at hc
        exact hη.not_ge hc
  refine ⟨𝓢, h𝓢, D, hD, fun ε hε ↦ ?_⟩
  filter_upwards [h ε hε, eventually_gt_atTop 0] with T hT hT0 n hn h_sum ⟨c, hc⟩
  have hnT (c : α) : T * (n c / T) = n c := mul_div_cancel₀ _ hT0.ne'
  have h_mem : (fun c ↦ n c / T) ∈
      simplex α ∩ {w | ∃ c, η ≤ |w c - gaussianBaiAlloc v μ a c|} := by
    refine ⟨mem_simplex_iff.2 ⟨fun c ↦ div_nonneg (hn c) hT0.le, ?_⟩, c, ?_⟩
    · rw [← Finset.sum_div, h_sum, div_self hT0.ne']
    · rw [← mul_le_mul_iff_left₀ hT0]
      refine hc.trans_eq ?_
      nth_rw 3 [← abs_of_pos hT0]
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hT0.ne', mul_comm _ T]
  simpa only [hnT] using hT _ h_mem

/-! ### All the numbers of pulls -/

omit [Nontrivial α] in
/-- The probability that the noises `Y_j` of all the rivals are at most `u + x j`, where the average
of `x` with the dual weights is zero, is at most `shiftedMaxCDF`. -/
private lemma measureReal_rivalNoise_le_add_le_shiftedMaxCDF {x : α → ℝ}
    (hx : ∑ j ∈ Finset.univ.erase a, gaussianBaiDualWeight v μ a j * x j = 0) (w : α → ℝ) (u : ℝ) :
    (Measure.pi fun _ : α ↦ gaussianReal 0 1).real {g | ∀ j ≠ a, rivalNoise w a j g ≤ u + x j} ≤
      shiftedMaxCDF (fun j : {j // j ≠ a} ↦ rivalNoise w a j)
        (fun j ↦ gaussianBaiDualWeight v μ a j) (Measure.pi fun _ : α ↦ gaussianReal 0 1) u := by
  refine le_of_eq_of_le ?_ (measureReal_le_shiftedMaxCDF (x := fun j : {j // j ≠ a} ↦ x j) ?_ u)
  · simp
  · rw [← hx]
    exact (Finset.sum_subtype _ (by simp) fun j ↦ gaussianBaiDualWeight v μ a j * x j).symm

/-- **All the numbers of pulls** [EVR26, Note 67, Section 3]. Consider at least two Gaussian arms
`𝒩(μ c, v c)` with variances `v c ≠ 0` and unique best arm `a`, and let `w` and `D*` be the optimal
allocation and the value. For `u < u'` and `ε > 0`, there is a finite set `𝓢` of vectors of means,
in which `a` is not the unique best arm, such that for all large `T` and all nonnegative numbers of
pulls `n` of sum `T`, the probability that the log-likelihood ratios between `μ` and the `l ∈ 𝓢` are
all at least `D* T - u √(2 D* T)` is at most `ε` plus the supremum of `P(∀ j ≠ a, Y_j ≤ u' + x_j)`
over the vectors `x` of average zero for the dual weights `gaussianBaiDualWeight`. Here `Y_j` is the
noise `rivalNoise` of the rival `j` for the ratios `w c / v c`. In the log-likelihood ratios, the
noise of the arm `c` is `√(n c v c) * g c`, for a vector `g` with independent standard Gaussian
coordinates. -/
theorem exists_finset_eventually_measureReal_gaussianLLR_le_shiftedMaxCDF (hv : ∀ c, v c ≠ 0)
    (ha : ∀ b ≠ a, μ b < μ a) {u u' ε : ℝ} (hu : u < u') (hε : 0 < ε) :
    ∃ 𝓢 : Finset (α → ℝ), (∀ l ∈ 𝓢, ∃ b ≠ a, l a ≤ l b) ∧
      ∀ᶠ T : ℝ in atTop, ∀ n : α → ℝ, 0 ≤ n → ∑ c, n c = T →
        (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
            {g | ∀ l ∈ 𝓢, gaussianBaiValue v μ a * T - u * √(2 * gaussianBaiValue v μ a * T) ≤
              gaussianLLR v μ l n fun c ↦ √(n c * v c) * g c} ≤
          shiftedMaxCDF
            (fun j : {j // j ≠ a} ↦ rivalNoise (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j)
            (fun j ↦ gaussianBaiDualWeight v μ a j)
            (Measure.pi fun _ : α ↦ gaussianReal 0 1) u' + ε := by
  have hμ (b : α) (hb : b ≠ a) : μ b ≠ μ a := (ha b hb).ne
  have hD0 := gaussianBaiValue_pos hv hμ
  obtain ⟨η, hη, h_near⟩ := exists_forall_measureReal_gaussianLLR_gaussianBaiAlt_le hv ha hu hε
  obtain ⟨𝓢, h𝓢, D, hD, h_far⟩ :=
    exists_finset_eventually_measureReal_gaussianLLR_le_of_mul_le_abs_sub hv ha hη
  refine ⟨𝓢 ∪ (Finset.univ.erase a).image (gaussianBaiAlt v μ a), fun l hl ↦ ?_, ?_⟩
  · rcases Finset.mem_union.1 hl with hl | hl
    · obtain ⟨b, hb, hlt⟩ := h𝓢 l hl
      exact ⟨b, hb, (hlt a hb.symm).le⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨j, Finset.ne_of_mem_erase hj, gaussianBaiAlt_rival.ge⟩
  filter_upwards [h_far ε hε, eventually_gt_atTop 0, (Real.tendsto_sqrt_atTop.const_mul_atTop
    (sub_pos.2 hD)).eventually_ge_atTop (u * √(2 * gaussianBaiValue v μ a))]
    with T h_far hT hT' n hn h_sum
  by_cases h_case : ∀ c, |n c - T * gaussianBaiAlloc v μ a c| ≤ η * T
  · -- close to the optimal proportions, the closest alternatives are enough
    refine le_trans (measureReal_mono ?_)
      ((h_near T hT n h_case fun _ ↦ gaussianBaiValue v μ a * T).trans
        (add_le_add_left (measureReal_rivalNoise_le_add_le_shiftedMaxCDF ?_ _ u') ε))
    · exact fun g hg j hj ↦ hg _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)))
    rw [Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm, ← Finset.sum_div]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sum_gaussianBaiDualWeight_mul_sum_mul_sq_sub_gaussianBaiAlt hv hμ, ← Finset.sum_mul,
      sum_gaussianBaiDualWeight hv hμ, h_sum, one_mul, sub_self, zero_div]
  · -- far from them, the threshold is at least `D T` for a large `T`
    push Not at h_case
    obtain ⟨c, hc⟩ := h_case
    have h_le : D * T ≤ gaussianBaiValue v μ a * T - u * √(2 * gaussianBaiValue v μ a * T) := by
      rw [Real.sqrt_mul (by positivity)]
      linear_combination mul_le_mul_of_nonneg_right hT' (Real.sqrt_nonneg T) +
        (gaussianBaiValue v μ a - D) * Real.mul_self_sqrt hT.le
    refine le_trans (measureReal_mono ?_)
      ((h_far n hn h_sum ⟨c, hc.le⟩).trans (le_add_of_nonneg_left ?_))
    · exact fun g hg l hl ↦ h_le.trans (hg l (Finset.mem_union_left _ hl))
    exact measureReal_nonneg.trans (measureReal_le_shiftedMaxCDF (x := 0) (by simp) u')

end LMLExplore.Identification
