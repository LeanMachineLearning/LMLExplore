/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Data.Nat.Sqrt
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.Pi.Basic
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Products of empirical measures

The i.i.d. law of `n` draws from the empirical measure of a finite population `y : κ → α`
(Tau Ceti's `TauCeti.Probability.empiricalMeasureOfFintype`) is the law of `y ∘ i` for an
index map `i : ι → κ` drawn uniformly: it is the empirical measure of the family of the tuples
`y ∘ i`. So the expectation of a function `H` of the `n` draws is the V-statistic
`(card κ)⁻ⁿ ∑_{i : ι → κ} H (y ∘ i)` of `H`.

Let now the population be an i.i.d. sample of size `N` of a probability measure `Q`, with empirical
measure `U`. The mean of `U` is `Q`, and the variance of `∫ f ∂U` is that of `f` under `Q` divided
by `N`. For a function `H` of `n` observations, the V-statistic `∫ H ∂U ^ n` estimates
`θ = ∫ H ∂Q ^ n`. The index maps that are injective contribute terms of mean `θ`, and a uniform
index map is not injective with probability at most `(n choose 2) / N`. If the values of `H` are at
distance at most `D` of `θ`, then

* the mean of `∫ H ∂U ^ n` is at distance at most `D (n choose 2) / N` of `θ`, for `H` with values
  in a Banach space;
* the mean of `‖∫ H ∂U ^ n - θ‖ ^ 2` is at most `D ^ 2 (2 n choose 2) / N`, for `H` with values in
  a Hilbert space.

For a bounded `H` with values in a Banach space, `∫ H ∂U ^ n` tends almost surely to `θ` along
samples whose sizes `N` have summable inverses, whatever the dependence between the samples, and
along the first terms of one infinite i.i.d. sample. In particular `U ^ n (A)` tends almost surely
to `Q ^ n (A)` for every measurable set `A` of `n`-tuples. The null set depends on `A`: for `n = 1`
and a law `Q` without atoms on a space with measurable singletons, the convergence fails for the set
of the terms of the sample.

## Main statements

* `TauCeti.Probability.ae_empiricalMeasureOfFintype_iff`: the properties that hold almost everywhere
  for the empirical measure are those that hold for every point of the population.
* `TauCeti.Probability.pi_empiricalMeasureOfFintype`: the i.i.d. law of the empirical measure is the
  empirical measure of the tuples of points of the population.
* `TauCeti.Probability.lintegral_pi_empiricalMeasureOfFintype`,
  `TauCeti.Probability.integral_pi_empiricalMeasureOfFintype`: the expectation of `H` under the
  i.i.d. law of the empirical measure is the V-statistic of `H`.
* `TauCeti.Probability.bind_empiricalMeasureOfFintype`: the mean of the empirical measure of a
  random population is the average of the laws of its points. For an i.i.d. sample of law `Q`, it is
  `Q` (`TauCeti.Probability.bind_pi_empiricalMeasureOfFintype`).
* `TauCeti.Probability.integral_integral_empiricalMeasureOfFintype`,
  `TauCeti.Probability.variance_integral_empiricalMeasureOfFintype`: the mean and the variance of
  the empirical mean of a function on an i.i.d. sample.
* `TauCeti.Probability.norm_integral_integral_pi_empiricalMeasureOfFintype_sub_le`: the bound on the
  bias of a V-statistic.
* `TauCeti.Probability.integral_norm_integral_pi_empiricalMeasureOfFintype_sub_sq_le`: the bound on
  the mean square error of a V-statistic.
* `TauCeti.Probability.ae_tendsto_integral_pi_empiricalMeasureOfFintype`: almost sure convergence of
  the V-statistics of samples whose sizes have summable inverses.
* `TauCeti.Probability.ae_tendsto_integral_pi_empiricalMeasure`: the strong law of large numbers for
  the V-statistics of a bounded function, along the first terms of an i.i.d. sequence.
* `TauCeti.Probability.ae_tendsto_measureReal_pi_empiricalMeasure`: the case of a set of tuples, and
  `TauCeti.Probability.ae_tendsto_measure_pi_empiricalMeasure_infinitePi`: its form in `ℝ≥0∞` for
  the coordinates of the product of countably many copies of `Q`.
* `TauCeti.Probability.pi_empiricalMeasureOfFintype_le_pi_sum_smul_add`: the comparison of the
  products of the empirical measure and of a mixture of laws near the points of the population, and
  `TauCeti.Probability.liminf_pi_empiricalMeasureOfFintype_le_liminf_pi_sum_smul`: its limit for
  populations whose sizes tend to infinity.

## Implementation notes

The mean square error is the bias of the V-statistic of the function
`w ↦ ⟪H (w ∘ inl) - θ, H (w ∘ inr) - θ⟫` of `2 n` observations. The limits for functions with values
in a Banach space follow from the limits for the indicators of sets, by
`MeasureTheory.ae_tendsto_integral_of_forall_ae_tendsto_measure`. The limit along all the sample
sizes follows from the one along the sizes `k ^ 2 + 1`: the empirical measures of the first `m + 1`
and `n + 1` terms are at total variation distance at most `2 (1 - (m + 1) / (n + 1))`.

The sections on i.i.d. samples and on mixtures are adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/EmpiricalMeasure.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the statements are for indicators of sets
and for the sample sizes `k ^ 2 + 1`. The almost sure limit is a step of the proof of
[EVR26, Note 71, Proposition 4].

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
* R. von Mises, *On the asymptotic distribution of differentiable statistical functions*, Annals of
  Mathematical Statistics 18 (1947), 309–348.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace TauCeti.Probability

variable {α ι κ E F : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-! ### V-statistics of a finite population -/

section Population

/-- A property holds almost everywhere for the empirical measure of a finite population exactly when
it holds for every point of the population. -/
theorem ae_empiricalMeasureOfFintype_iff [MeasurableSingletonClass α] {y : κ → α} {p : α → Prop} :
    (∀ᵐ x ∂(empiricalMeasureOfFintype y : Measure α), p x) ↔ ∀ i, p (y i) := by
  simp [ae_dirac_eq]

variable [Fintype ι]

/-- **Products of the empirical measure.** The i.i.d. law of the empirical measure of a finite
population `y : κ → α` is the empirical measure of the family of the tuples `y ∘ i`, for
`i : ι → κ`. -/
theorem pi_empiricalMeasureOfFintype [DecidableEq ι] (y : κ → α) :
    (Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α)) =
      (empiricalMeasureOfFintype fun i : ι → κ ↦ y ∘ i : Measure (ι → α)) := by
  let _ : MeasurableSpace κ := ⊤
  have : DiscreteMeasurableSpace κ := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [empiricalMeasureOfFintype_eq_map_uniformOn (κ := ι → κ)]
  exact pi_empiricalMeasureOfFintype_eq_map_uniformOn y

/-- The expectation of `H` under the i.i.d. law of the empirical measure of a finite population
`y : κ → α` is the V-statistic `(card κ)⁻ⁿ ∑_{i : ι → κ} H (y ∘ i)`. -/
theorem lintegral_pi_empiricalMeasureOfFintype [DecidableEq ι] (y : κ → α) {H : (ι → α) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ x, H x ∂(Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α)) =
      (Fintype.card κ : ℝ≥0∞)⁻¹ ^ Fintype.card ι * ∑ i : ι → κ, H (y ∘ i) := by
  rw [pi_empiricalMeasureOfFintype, lintegral_empiricalMeasureOfFintype hH]
  simp [ENNReal.inv_pow]

/-- The expectation of a strongly measurable function `H` with values in a Banach space, under the
i.i.d. law of the empirical measure of a finite population `y : κ → α`, is the V-statistic
`(card κ)⁻ⁿ ∑_{i : ι → κ} H (y ∘ i)`. -/
theorem integral_pi_empiricalMeasureOfFintype [DecidableEq ι] (y : κ → α) {H : (ι → α) → E}
    (hH : StronglyMeasurable H) :
    ∫ x, H x ∂(Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α)) =
      (Fintype.card κ : ℝ)⁻¹ ^ Fintype.card ι • ∑ i : ι → κ, H (y ∘ i) := by
  rw [pi_empiricalMeasureOfFintype, integral_empiricalMeasureOfFintype hH]
  simp

/-- The empirical measure, as a measure, is a measurable function of the population. -/
theorem measurable_toMeasure_empiricalMeasureOfFintype :
    Measurable fun y : κ → α ↦ (empiricalMeasureOfFintype y : Measure α) :=
  measurable_subtypeVal.comp measurable_empiricalMeasureOfFintype

/-- The i.i.d. law of the empirical measure is a measurable function of the population. -/
theorem measurable_pi_empiricalMeasureOfFintype :
    Measurable fun y : κ → α ↦
      Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α) := by
  classical
  simp only [pi_empiricalMeasureOfFintype]
  exact measurable_toMeasure_empiricalMeasureOfFintype.comp
    (f := fun (y : κ → α) (i : ι → κ) ↦ y ∘ i) (by fun_prop)

/-- The V-statistic of a strongly measurable function is a strongly measurable function of the
population. -/
theorem stronglyMeasurable_integral_pi_empiricalMeasureOfFintype {H : (ι → α) → E}
    (hH : StronglyMeasurable H) :
    StronglyMeasurable fun y : κ → α ↦
      ∫ x, H x ∂(Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α)) := by
  classical
  simp only [integral_pi_empiricalMeasureOfFintype _ hH]
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    hH.comp_measurable (g := fun y : κ → α ↦ y ∘ i) (by fun_prop)).const_smul _

end Population

/-! ### The empirical mean of a function on an i.i.d. sample -/

section OneDraw

/-- **The mean of the empirical measure** of a random population of law `ρ` is the average of the
laws of its points. -/
theorem bind_empiricalMeasureOfFintype (ρ : Measure (κ → α)) :
    ρ.bind (fun y ↦ (empiricalMeasureOfFintype y : Measure α)) =
      (Fintype.card κ : ℝ≥0∞)⁻¹ • ∑ j, ρ.map fun y ↦ y j := by
  ext s hs
  have hm (j : κ) : Measurable fun y : κ → α ↦ s.indicator (1 : α → ℝ≥0∞) (y j) :=
    (measurable_one.indicator hs).comp (measurable_pi_apply j)
  rw [Measure.bind_apply hs measurable_toMeasure_empiricalMeasureOfFintype.aemeasurable]
  simp only [empiricalMeasureOfFintype_apply hs, smul_apply, _root_.sum_apply, smul_eq_mul]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ hm j),
    lintegral_finsetSum _ fun j _ ↦ hm j]
  congr! 2 with j
  rw [← lintegral_map (measurable_one.indicator hs) (measurable_pi_apply j),
    lintegral_indicator_one hs]

variable {Q : Measure α} [IsProbabilityMeasure Q]

variable (Q) in
/-- **The mean of the empirical measure of an i.i.d. sample** is the law of the observations. -/
theorem bind_pi_empiricalMeasureOfFintype :
    (Measure.pi fun _ : κ ↦ Q).bind (fun y ↦ (empiricalMeasureOfFintype y : Measure α)) = Q := by
  have h (j : κ) : (Measure.pi fun _ : κ ↦ Q).map (fun y ↦ y j) = Q :=
    (measurePreserving_eval (fun _ : κ ↦ Q) j).map_eq
  rw [bind_empiricalMeasureOfFintype]
  simp only [h, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]

/-- For almost every i.i.d. sample of law `Q`, the integral of a function against the empirical
measure is its mean over the sample, for a function that is only almost everywhere strongly
measurable for `Q`. -/
lemma ae_integral_empiricalMeasureOfFintype_eq {f : α → E} (hf : AEStronglyMeasurable f Q) :
    ∀ᵐ y ∂Measure.pi (fun _ : κ ↦ Q), ∫ a, f a ∂(empiricalMeasureOfFintype y : Measure α) =
      (Fintype.card κ : ℝ)⁻¹ • ∑ j, f (y j) := by
  have h1 : ∀ᵐ y ∂Measure.pi (fun _ : κ ↦ Q),
      f =ᵐ[(empiricalMeasureOfFintype y : Measure α)] hf.mk f := by
    refine Measure.ae_ae_of_ae_bind measurable_toMeasure_empiricalMeasureOfFintype.aemeasurable ?_
    rw [bind_pi_empiricalMeasureOfFintype]
    exact hf.ae_eq_mk
  have h2 (j : κ) : ∀ᵐ y ∂Measure.pi (fun _ : κ ↦ Q), f (y j) = hf.mk f (y j) :=
    (measurePreserving_eval (fun _ : κ ↦ Q) j).quasiMeasurePreserving.ae hf.ae_eq_mk
  filter_upwards [h1, ae_all_iff.2 h2] with y hy hy'
  rw [integral_congr_ae hy, integral_empiricalMeasureOfFintype hf.stronglyMeasurable_mk]
  simp only [hy']

/-- The empirical mean of an integrable function on an i.i.d. sample has the mean of the
function. -/
theorem integral_integral_empiricalMeasureOfFintype {f : α → E} (hf : Integrable f Q) :
    ∫ y, ∫ a, f a ∂(empiricalMeasureOfFintype y : Measure α) ∂Measure.pi (fun _ : κ ↦ Q) =
      ∫ a, f a ∂Q := by
  rw [integral_congr_ae (ae_integral_empiricalMeasureOfFintype_eq hf.aestronglyMeasurable),
    integral_smul, integral_finsetSum _ fun j _ ↦ integrable_comp_eval hf]
  simp only [integral_comp_eval (μ := fun _ : κ ↦ Q) hf.aestronglyMeasurable, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by simp)]

/-- The variance of the empirical mean of a square integrable function on an i.i.d. sample is the
variance of the function divided by the size of the sample. -/
theorem variance_integral_empiricalMeasureOfFintype {f : α → ℝ} (hf : MemLp f 2 Q) :
    Var[fun y ↦ ∫ a, f a ∂(empiricalMeasureOfFintype y : Measure α); Measure.pi fun _ : κ ↦ Q] =
      Var[f; Q] / Fintype.card κ := by
  have h : ∀ᵐ y ∂Measure.pi (fun _ : κ ↦ Q),
      ∫ a, f a ∂(empiricalMeasureOfFintype y : Measure α) =
        (Fintype.card κ : ℝ)⁻¹ * (∑ j, fun y : κ → α ↦ f (y j)) y := by
    simpa only [Finset.sum_apply, smul_eq_mul] using
      ae_integral_empiricalMeasureOfFintype_eq (κ := κ) hf.aestronglyMeasurable
  rw [variance_congr h, variance_const_mul, variance_sum_pi fun _ ↦ hf]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

end OneDraw

/-! ### The mean and the mean square error of a V-statistic -/

section Moments

variable [Fintype ι] {Q : Measure α} [IsProbabilityMeasure Q]

/-- The proportion of the index maps `ι → κ` that are not injective is at most the number of pairs
of elements of `ι` divided by the size of `κ`. The proportion is multiplied by a constant `D`. -/
private lemma inv_pow_mul_sum_indicator_not_injective_le [DecidableEq ι] {D : ℝ} (hD : 0 ≤ D) :
    (Fintype.card κ : ℝ)⁻¹ ^ Fintype.card ι *
        ∑ i : ι → κ, {i : ι → κ | ¬ Function.Injective i}.indicator (fun _ ↦ D) i ≤
      D * ((Fintype.card ι).choose 2 / Fintype.card κ) := by
  let _ : MeasurableSpace κ := ⊤
  have : DiscreteMeasurableSpace κ := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  -- the left-hand side is an integral for the uniform law on the index maps
  have h := integral_empiricalMeasureOfFintype (x := (id : (ι → κ) → ι → κ))
    (f := {i : ι → κ | ¬ Function.Injective i}.indicator fun _ ↦ D) .of_discrete
  rw [empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_id,
    integral_indicator_const _ .of_discrete, smul_eq_mul] at h
  calc _ = (uniformOn (Set.univ : Set (ι → κ))).real {i | ¬ Function.Injective i} * D := by
        rw [h, Fintype.card_fun, Nat.cast_pow, inv_pow]
        simp only [id, smul_eq_mul]
    _ ≤ _ := by
        rw [mul_comm]
        gcongr
        exact uniformOn_real_not_injective_le

/-- **The bias of a V-statistic.** Let `U` be the empirical measure of an i.i.d. sample of size `N`
of law `Q`, and `H` a strongly measurable function of `n` observations with values in a Banach
space, at distance at most `D` of its integral under `Q ^ n`. The mean of `∫ H ∂U ^ n` is at
distance at most `D (n choose 2) / N` of `∫ H ∂Q ^ n`. The indicator of a measurable set satisfies
the hypothesis with `D = 1`. -/
theorem norm_integral_integral_pi_empiricalMeasureOfFintype_sub_le {H : (ι → α) → E}
    (hH : StronglyMeasurable H) {D : ℝ}
    (hD : ∀ x, ‖H x - ∫ z, H z ∂Measure.pi (fun _ : ι ↦ Q)‖ ≤ D) :
    ‖∫ y, ∫ x, H x ∂(Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α))
        ∂Measure.pi (fun _ : κ ↦ Q) - ∫ x, H x ∂Measure.pi (fun _ : ι ↦ Q)‖ ≤
      D * ((Fintype.card ι).choose 2 / Fintype.card κ) := by
  classical
  have hD0 : 0 ≤ D := by
    obtain ⟨x⟩ := (Measure.pi fun _ : ι ↦ Q).nonempty_of_neZero
    exact (norm_nonneg _).trans (hD x)
  set θ := ∫ z, H z ∂Measure.pi (fun _ : ι ↦ Q)
  set S : Set (ι → κ) := {i | ¬ Function.Injective i}
  set c : ℝ := (Fintype.card κ : ℝ)⁻¹ ^ Fintype.card ι with hc
  have hHi (i : ι → κ) : StronglyMeasurable fun y : κ → α ↦ H (y ∘ i) :=
    hH.comp_measurable (g := fun y : κ → α ↦ y ∘ i) (by fun_prop)
  -- the terms of the injective index maps have mean `θ`
  have hterm (i : ι → κ) : ‖∫ y : κ → α, H (y ∘ i) ∂Measure.pi (fun _ ↦ Q) - θ‖ ≤
      S.indicator (fun _ ↦ D) i := by
    by_cases hi : Function.Injective i
    · have h : ∫ y : κ → α, H (y ∘ i) ∂Measure.pi (fun _ ↦ Q) = θ :=
        integral_pi_comp_embedding (fun _ : κ ↦ Q) ⟨i, hi⟩ hH.aestronglyMeasurable
      simp [S, h, hi]
    · simpa [S, hi] using norm_integral_sub_le_of_norm_sub_le_const
        (P := Measure.pi fun _ : κ ↦ Q) (hHi i).aestronglyMeasurable (.of_forall fun y ↦ hD (y ∘ i))
  have hθ : c • ∑ _i : ι → κ, θ = θ := by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [hc]
  simp only [integral_pi_empiricalMeasureOfFintype _ hH]
  rw [integral_smul, integral_finsetSum _ fun i _ ↦
    integrable_of_norm_sub_le (hHi i).aestronglyMeasurable (integrable_const θ) (integrable_const D)
      (.of_forall fun y ↦ by rw [norm_sub_rev]; exact hD (y ∘ i))]
  calc ‖c • ∑ i : ι → κ, ∫ y : κ → α, H (y ∘ i) ∂Measure.pi (fun _ ↦ Q) - θ‖
      = ‖c • ∑ i : ι → κ, (∫ y : κ → α, H (y ∘ i) ∂Measure.pi (fun _ ↦ Q) - θ)‖ := by
        rw [sum_sub_distrib, smul_sub, hθ]
    _ ≤ c * ∑ i : ι → κ, S.indicator (fun _ ↦ D) i := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hterm i)
    _ ≤ D * ((Fintype.card ι).choose 2 / Fintype.card κ) :=
        inv_pow_mul_sum_indicator_not_injective_le hD0

/-- **The mean square error of a V-statistic.** Let `U` be the empirical measure of an i.i.d. sample
of size `N` of law `Q`, and `H` a strongly measurable function of `n` observations with values in a
Hilbert space, at distance at most `D` of its integral under `Q ^ n`. The mean square of the
distance between `∫ H ∂U ^ n` and `∫ H ∂Q ^ n` is at most `D ^ 2 (2 n choose 2) / N`. The indicator
of a measurable set satisfies the hypothesis with `D = 1`. -/
theorem integral_norm_integral_pi_empiricalMeasureOfFintype_sub_sq_le {H : (ι → α) → F}
    (hH : StronglyMeasurable H) {D : ℝ}
    (hD : ∀ x, ‖H x - ∫ z, H z ∂Measure.pi (fun _ : ι ↦ Q)‖ ≤ D) :
    ∫ y, ‖∫ x, H x ∂(Measure.pi fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α)) -
        ∫ x, H x ∂Measure.pi (fun _ : ι ↦ Q)‖ ^ 2 ∂Measure.pi (fun _ : κ ↦ Q) ≤
      D ^ 2 * ((2 * Fintype.card ι).choose 2 / Fintype.card κ) := by
  set θ := ∫ z, H z ∂Measure.pi (fun _ : ι ↦ Q) with hθ
  have hG : StronglyMeasurable fun x ↦ H x - θ := hH.sub stronglyMeasurable_const
  -- the squared error is the V-statistic of a function `K` of `2 n` observations, of mean `0`
  set K : (ι ⊕ ι → α) → ℝ := fun w ↦ ⟪H (w ∘ Sum.inl) - θ, H (w ∘ Sum.inr) - θ⟫ with hK
  have hKm : StronglyMeasurable K :=
    (hG.comp_measurable (by fun_prop)).inner (hG.comp_measurable (by fun_prop))
  have hKP (P : Measure α) [IsProbabilityMeasure P] :
      ∫ w, K w ∂Measure.pi (fun _ ↦ P) = ‖∫ x, H x ∂Measure.pi (fun _ : ι ↦ P) - θ‖ ^ 2 := by
    have hi : Integrable H (Measure.pi fun _ : ι ↦ P) :=
      integrable_of_norm_sub_le hH.aestronglyMeasurable (integrable_const θ) (integrable_const D)
        (.of_forall fun x ↦ by rw [norm_sub_rev]; exact hD x)
    have hiG : Integrable (fun x ↦ H x - θ) (Measure.pi fun _ : ι ↦ P) :=
      hi.sub (integrable_const θ)
    rw [hK, integral_inner_comp_inl_comp_inr (fun _ ↦ P) hiG hiG, real_inner_self_eq_norm_sq,
      integral_sub_const hi]
  have hK0 : ∫ w, K w ∂Measure.pi (fun _ ↦ Q) = 0 := by
    rw [hKP Q, hθ, sub_self, norm_zero, zero_pow two_ne_zero]
  have hKD (w : ι ⊕ ι → α) : ‖K w - ∫ w, K w ∂Measure.pi (fun _ ↦ Q)‖ ≤ D ^ 2 := by
    rw [hK0, sub_zero, sq]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hD _) (hD _) (norm_nonneg _)
      ((norm_nonneg _).trans (hD (w ∘ Sum.inl))))
  have h := norm_integral_integral_pi_empiricalMeasureOfFintype_sub_le (κ := κ) hKm hKD
  simp only [hK0, sub_zero, hKP, Fintype.card_sum, ← two_mul] at h
  exact (Real.le_norm_self _).trans h

end Moments

/-! ### Almost sure limits -/

section Limits

variable [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Q : Measure α}

/-- The case of functions with values in a Hilbert space of
`ae_tendsto_integral_pi_empiricalMeasureOfFintype`. -/
private lemma ae_tendsto_integral_pi_of_summable [IsProbabilityMeasure Q] {κ : ℕ → Type*}
    [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] {X : ∀ k, Ω → κ k → α}
    (hX : ∀ k, HasLaw (X k) (Measure.pi fun _ ↦ Q) P)
    (hκ : Summable fun k ↦ (Fintype.card (κ k) : ℝ)⁻¹) {H : (ι → α) → F} (hH : StronglyMeasurable H)
    {D : ℝ} (hD : ∀ x, ‖H x - ∫ z, H z ∂Measure.pi (fun _ : ι ↦ Q)‖ ≤ D) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ x, H x ∂(Measure.pi fun _ : ι ↦
      (empiricalMeasureOfFintype (X k ω) : Measure α))) atTop
        (𝓝 (∫ x, H x ∂Measure.pi fun _ : ι ↦ Q)) := by
  set θ := ∫ z, H z ∂Measure.pi (fun _ : ι ↦ Q)
  set c : ℝ := D ^ 2 * (2 * Fintype.card ι).choose 2
  set f : (k : ℕ) → (κ k → α) → ℝ := fun k y ↦ ‖∫ x, H x ∂(Measure.pi fun _ : ι ↦
    (empiricalMeasureOfFintype y : Measure α)) - θ‖ ^ 2
  have hf (k : ℕ) : StronglyMeasurable (f k) :=
    ((stronglyMeasurable_integral_pi_empiricalMeasureOfFintype hH).sub
      stronglyMeasurable_const).norm.pow 2
  have hfD (k : ℕ) (y : κ k → α) : ‖f k y‖ ≤ D ^ 2 := by
    rw [norm_pow, norm_norm]
    gcongr
    exact norm_integral_sub_le_of_norm_sub_le_const hH.aestronglyMeasurable (.of_forall hD)
  -- the mean square errors are summable
  have hle (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (f k (X k ω)) ∂P ≤
      ENNReal.ofReal (c * (Fintype.card (κ k) : ℝ)⁻¹) := by
    rw [(hX k).lintegral_comp (hf k).measurable.ennreal_ofReal.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal
        (.of_bound (hf k).aestronglyMeasurable _ (.of_forall (hfD k)))
        (.of_forall fun y ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal
      ((integral_norm_integral_pi_empiricalMeasureOfFintype_sub_sq_le hH hD).trans_eq ?_)
    rw [mul_assoc, div_eq_mul_inv]
  have hsum : ∑' k, ∫⁻ ω, ENNReal.ofReal (f k (X k ω)) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hκ.mul_left c)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_tendsto_zero_of_tsum_lintegral_ne_top (fun k ↦ (hf k).measurable.ennreal_ofReal
    |>.comp_aemeasurable (hX k).aemeasurable) hsum] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h := (Real.continuous_sqrt.tendsto _).comp
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω)
  simpa [Function.comp_def, f, ENNReal.toReal_ofReal, sq_nonneg, Real.sqrt_sq] using h

/-- **Almost sure convergence of the V-statistics of samples of increasing sizes.** For every `k`,
let `X k` be an i.i.d. sample of law `Q`, and let the inverses of the sizes of these samples be
summable. The samples may have any dependence between them. For every bounded strongly measurable
function `H` of `n` observations with values in a Banach space, almost surely, the integral of `H`
under the `n`-th power of the empirical measure of `X k` tends to its integral under `Q ^ n`. -/
theorem ae_tendsto_integral_pi_empiricalMeasureOfFintype [IsProbabilityMeasure Q] {κ : ℕ → Type*}
    [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] {X : ∀ k, Ω → κ k → α}
    (hX : ∀ k, HasLaw (X k) (Measure.pi fun _ ↦ Q) P)
    (hκ : Summable fun k ↦ (Fintype.card (κ k) : ℝ)⁻¹) {H : (ι → α) → E} (hH : StronglyMeasurable H)
    {C : ℝ} (hC : ∀ x, ‖H x‖ ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ x, H x ∂(Measure.pi fun _ : ι ↦
      (empiricalMeasureOfFintype (X k ω) : Measure α))) atTop
        (𝓝 (∫ x, H x ∂Measure.pi fun _ : ι ↦ Q)) := by
  refine ae_tendsto_integral_of_forall_ae_tendsto_measure (fun A hA ↦ ?_) hH hC
  have h1 (x : ι → α) : ‖A.indicator (1 : (ι → α) → ℝ) x‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans (by simp)
  have h := ae_tendsto_integral_pi_of_summable hX hκ (H := A.indicator (1 : (ι → α) → ℝ))
    (stronglyMeasurable_one.indicator hA) fun x ↦ norm_sub_le_of_le (h1 x) le_rfl
  simp only [integral_indicator_one hA] at h
  filter_upwards [h] with ω hω
  exact (ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)).1 hω

/-- The empirical measure of the first `n + 1` terms of a sequence is that of the family of these
terms, indexed by `Fin (n + 1)`. -/
lemma empiricalMeasure_eq_empiricalMeasureOfFintype (x : ℕ → α) (n : ℕ) :
    empiricalMeasure x n = empiricalMeasureOfFintype fun i : Fin (n + 1) ↦ x i := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)]

/-- **Empirical measures at two sample sizes.** For `m ≤ n`, the empirical measures of the first
`m + 1` and of the first `n + 1` terms of a sequence are at total variation distance at most
`2 (1 - (m + 1) / (n + 1))`. -/
theorem tvDist_empiricalMeasure_le (x : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    tvDist (empiricalMeasure x m : Measure α) (empiricalMeasure x n) ≤
      2 * (1 - (m + 1) / (n + 1)) := by
  refine tvDist_le_two_mul_of_forall_measureReal_le_add (by simp only [measure_univ])
    fun A hA ↦ ?_
  have hr : ((m : ℝ) + 1) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    gcongr
  -- among the first `n + 1` terms, at least as many are in `A` as among the first `m + 1` terms
  have h : ((m : ℝ) + 1) / (n + 1) * (empiricalMeasure x m : Measure α).real A ≤
      (empiricalMeasure x n : Measure α).real A := by
    have h1 : ∑ i ∈ range (m + 1), A.indicator (1 : α → ℝ) (x i) ≤
        ∑ i ∈ range (n + 1), A.indicator (1 : α → ℝ) (x i) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by gcongr)) fun i _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    simp only [measureReal_def, empiricalMeasure_apply_toReal hA]
    push_cast
    field_simp
    exact h1
  have h2 : (1 - ((m : ℝ) + 1) / (n + 1)) * (empiricalMeasure x m : Measure α).real A ≤
      1 - ((m : ℝ) + 1) / (n + 1) :=
    mul_le_of_le_one_right (sub_nonneg.2 hr) measureReal_le_one
  linarith

/-- The total variation distance between the empirical measures of the first `n + 1` and of the
first `(Nat.sqrt n) ^ 2 + 1` terms of a sequence tends to `0`. -/
private lemma tendsto_tvDist_empiricalMeasure_sqrt (x : ℕ → α) :
    Tendsto (fun n ↦ tvDist (empiricalMeasure x (Nat.sqrt n ^ 2) : Measure α)
      (empiricalMeasure x n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n ^ 2 : ℕ) + 1 : ℝ) / (n + 1)) atTop (𝓝 1) := by
    have h := (LMLExplore.tendsto_sqrt_sq_div_atTop.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_one, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    field_simp
  have h2 := (h1.const_sub 1).const_mul 2
  rw [sub_self, mul_zero] at h2
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (fun n ↦ tvDist_empiricalMeasure_le x (Nat.sqrt_le' n)) h2

/-- **The strong law of large numbers for V-statistics.** Let `X` be a sequence of independent
observations of law `Q`, and `H` a bounded strongly measurable function of `n` observations with
values in a Banach space. Almost surely, the integral of `H` under the `n`-th power of the empirical
measure of the first observations tends to its integral under `Q ^ n`. -/
theorem ae_tendsto_integral_pi_empiricalMeasure {X : ℕ → Ω → α} (hX : iIndepFun X P)
    (hXQ : ∀ i, HasLaw (X i) Q P) {H : (ι → α) → E} (hH : StronglyMeasurable H) {C : ℝ}
    (hC : ∀ x, ‖H x‖ ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ x, H x ∂(Measure.pi fun _ : ι ↦
      (empiricalMeasure (fun i ↦ X i ω) n : Measure α))) atTop
        (𝓝 (∫ x, H x ∂Measure.pi fun _ : ι ↦ Q)) := by
  have := hX.isProbabilityMeasure
  have : IsProbabilityMeasure Q := (hXQ 0).isProbabilityMeasure_iff.1 ‹_›
  have hsum : Summable fun k : ℕ ↦ (Fintype.card (Fin (k ^ 2 + 1)) : ℝ)⁻¹ := by
    refine (Real.summable_nat_pow_inv.2 one_lt_two).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    rw [Real.norm_of_nonneg (by positivity), Fintype.card_fin]
    gcongr
    simp
  -- the limit along the sample sizes `k ^ 2 + 1`
  have h : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ x, H x ∂(Measure.pi fun _ : ι ↦
      (empiricalMeasure (fun i ↦ X i ω) (k ^ 2) : Measure α))) atTop
        (𝓝 (∫ x, H x ∂Measure.pi fun _ : ι ↦ Q)) := by
    simpa only [empiricalMeasure_eq_empiricalMeasureOfFintype] using
      ae_tendsto_integral_pi_empiricalMeasureOfFintype (κ := fun k ↦ Fin (k ^ 2 + 1))
        (X := fun k ω i ↦ X i ω)
        (fun k ↦ (hX.precomp Fin.val_injective).hasLaw_pi fun i ↦ hXQ i) hsum hH hC
  filter_upwards [h] with ω hω
  -- the integrals at the sample sizes `n + 1` and `(Nat.sqrt n) ^ 2 + 1` are close
  have h1 : Tendsto (fun n ↦ C * (Fintype.card ι * tvDist
      (empiricalMeasure (fun i ↦ X i ω) (Nat.sqrt n ^ 2) : Measure α)
        (empiricalMeasure (fun i ↦ X i ω) n))) atTop (𝓝 0) := by
    simpa using ((tendsto_tvDist_empiricalMeasure_sqrt fun i ↦ X i ω).const_mul
      (Fintype.card ι : ℝ)).const_mul C
  refine (tendsto_iff_of_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h1)).1
    (hω.comp Nat.tendsto_sqrt_atTop)
  have h2 := norm_integral_pi_sub_integral_pi_le
    (fun _ : ι ↦ (empiricalMeasure (fun i ↦ X i ω) (Nat.sqrt n ^ 2) : Measure α))
    (fun _ ↦ (empiricalMeasure (fun i ↦ X i ω) n : Measure α)) hH.aestronglyMeasurable
    hH.aestronglyMeasurable hC
  simpa only [Function.comp_def, dist_eq_norm, sum_const, card_univ, nsmul_eq_mul] using h2

/-- **Convergence of the products of the empirical measures on a set.** Let `X` be a sequence of
independent observations of law `Q`, and `A` a measurable set of `n`-tuples. Almost surely, the mass
of `A` under the `n`-th power of the empirical measure of the first observations tends to its mass
under `Q ^ n`. -/
theorem ae_tendsto_measureReal_pi_empiricalMeasure {X : ℕ → Ω → α} (hX : iIndepFun X P)
    (hXQ : ∀ i, HasLaw (X i) Q P) {A : Set (ι → α)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Measure.pi fun _ : ι ↦
      (empiricalMeasure (fun i ↦ X i ω) n : Measure α)).real A) atTop
        (𝓝 ((Measure.pi fun _ : ι ↦ Q).real A)) := by
  simpa only [integral_indicator_one hA] using ae_tendsto_integral_pi_empiricalMeasure hX hXQ
    (H := A.indicator (1 : (ι → α) → ℝ)) (stronglyMeasurable_one.indicator hA) (C := 1)
    fun x ↦ (norm_indicator_le_norm_self _ _).trans (by simp)

/-- **Products of the empirical measures of a sequence drawn from an infinite product.** Let `Q` be
a probability measure and `A` a measurable set of `n`-tuples. For almost every sequence `x` under
the product of the copies of `Q` indexed by `ℕ`, the mass of `A` under the `n`-th power of the
empirical measure of the first terms of `x` tends to its mass under `Q ^ n`. -/
theorem ae_tendsto_measure_pi_empiricalMeasure_infinitePi [IsProbabilityMeasure Q]
    {A : Set (ι → α)} (hA : MeasurableSet A) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n ↦
      Measure.pi (fun _ : ι ↦ (empiricalMeasure x n : Measure α)) A) atTop
        (𝓝 (Measure.pi (fun _ : ι ↦ Q) A)) :=
  (ae_tendsto_measureReal_pi_empiricalMeasure
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
    (hasLaw_eval_infinitePi fun _ ↦ Q) hA).mono fun _ hx ↦
      (ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)).1 hx

end Limits

/-! ### Mixtures of laws near the points of a population -/

section Mixture

variable [Fintype ι]

/-- **From an empirical measure to a mixture of laws near its points.** Let `R j` be probability
measures and `A` a measurable set of `n`-tuples such that, for every injective choice `e` of `n`
indices of a population `y` of size `N` with `y ∘ e ∈ A`, the product of the laws `R (e i)` gives
mass at most `δ` to the complement of `A`. Then the mass of `A` under the `n`-th power of the
empirical measure of `y` is at most its mass under the `n`-th power of the average of the `R j`,
plus `δ + (n choose 2) / N`. -/
theorem pi_empiricalMeasureOfFintype_le_pi_sum_smul_add (y : κ → α) {R : κ → Measure α}
    [∀ j, IsProbabilityMeasure (R j)] {A : Set (ι → α)} (hA : MeasurableSet A) {δ : ℝ≥0∞}
    (h : ∀ e : ι → κ, Function.Injective e → y ∘ e ∈ A → Measure.pi (fun i ↦ R (e i)) Aᶜ ≤ δ) :
    Measure.pi (fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α)) A ≤
      Measure.pi (fun _ : ι ↦ ∑ j, (Fintype.card κ : ℝ≥0∞)⁻¹ • R j) A + δ +
        (Fintype.card ι).choose 2 / Fintype.card κ := by
  classical
  let _ : MeasurableSpace κ := ⊤
  have : DiscreteMeasurableSpace κ := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have (j : κ) : IsFiniteMeasure ((Fintype.card κ : ℝ≥0∞)⁻¹ • R j) :=
    Measure.smul_finite _ (by simp)
  set u := uniformOn (Set.univ : Set (ι → κ))
  have : IsProbabilityMeasure u := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set S : Set (ι → κ) := {e | ¬ Function.Injective e}
  -- the two products are averages over the choices `e` of indices of the population
  have h1 : Measure.pi (fun _ : ι ↦ (empiricalMeasureOfFintype y : Measure α)) A =
      ∫⁻ e, A.indicator 1 (y ∘ e) ∂u := by
    have h := pi_empiricalMeasureOfFintype_eq_map_uniformOn (ι := ι) y
    rw [ProbabilityMeasure.toMeasure_pi] at h
    rw [h, ← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) .of_discrete]
    simp only [Function.comp_def, u]
  have h2 : Measure.pi (fun _ : ι ↦ ∑ j, (Fintype.card κ : ℝ≥0∞)⁻¹ • R j) A =
      ∫⁻ e, Measure.pi (fun i ↦ R (e i)) A ∂u := by
    rw [Measure.pi_sum_smul (fun _ _ ↦ (Fintype.card κ : ℝ≥0∞)⁻¹) (fun _ ↦ R), lintegral_fintype]
    simp [u, uniformOn_univ, ENNReal.inv_pow, mul_comm]
  -- the inequality for each choice, from the hypothesis for the injective ones
  have hle (e : ι → κ) : A.indicator (1 : (ι → α) → ℝ≥0∞) (y ∘ e) ≤
      Measure.pi (fun i ↦ R (e i)) A + δ + S.indicator 1 e := by
    by_cases he : Function.Injective e
    · by_cases hy : y ∘ e ∈ A
      · calc A.indicator (1 : (ι → α) → ℝ≥0∞) (y ∘ e)
            = Measure.pi (fun i ↦ R (e i)) A + Measure.pi (fun i ↦ R (e i)) Aᶜ := by
              rw [measure_add_measure_compl hA, measure_univ, Set.indicator_of_mem hy, Pi.one_apply]
          _ ≤ _ := le_add_right (by gcongr; exact h e he hy)
      · simp [hy]
    · rw [Set.indicator_of_mem (s := S) he]
      exact (Set.indicator_le_self' (fun _ _ ↦ zero_le) _).trans le_add_self
  rw [h1, h2]
  calc ∫⁻ e, A.indicator 1 (y ∘ e) ∂u
      ≤ ∫⁻ e, (Measure.pi (fun i ↦ R (e i)) A + δ + S.indicator 1 e) ∂u := lintegral_mono hle
    _ = ∫⁻ e, Measure.pi (fun i ↦ R (e i)) A ∂u + δ + u S := by
      rw [lintegral_add_right _ .of_discrete, lintegral_add_right _ measurable_const,
        lintegral_indicator_one .of_discrete]
      simp
    _ ≤ _ := by gcongr; exact uniformOn_not_injective_le

/-- **Lower limits, from empirical measures to mixtures of laws near their points.** Along a filter,
let `y b` be populations whose sizes tend to infinity, `R b j` probability measures, `δ b` numbers
that tend to `0` and `A` a measurable set of tuples. Suppose that eventually, for every injective
choice `e` of indices of `y b` with `y b ∘ e ∈ A`, the product of the laws `R b (e i)` gives mass at
most `δ b` to the complement of `A`. Then the lower limit of the masses of `A` under the products of
the empirical measures of `y b` is at most that of its masses under the products of the averages of
the `R b j`. -/
theorem liminf_pi_empiricalMeasureOfFintype_le_liminf_pi_sum_smul {β : Type*} {l : Filter β}
    {κ : β → Type*} [∀ b, Fintype (κ b)] [∀ b, Nonempty (κ b)]
    (hκ : Tendsto (fun b ↦ Fintype.card (κ b)) l atTop) (y : ∀ b, κ b → α)
    {R : ∀ b, κ b → Measure α} [∀ b j, IsProbabilityMeasure (R b j)] {A : Set (ι → α)}
    (hA : MeasurableSet A) {δ : β → ℝ≥0∞} (hδ : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ b in l, ∀ e : ι → κ b, Function.Injective e → y b ∘ e ∈ A →
      Measure.pi (fun i ↦ R b (e i)) Aᶜ ≤ δ b) :
    liminf (fun b ↦ Measure.pi (fun _ : ι ↦ (empiricalMeasureOfFintype (y b) : Measure α)) A) l ≤
      liminf (fun b ↦
        Measure.pi (fun _ : ι ↦ ∑ j, (Fintype.card (κ b) : ℝ≥0∞)⁻¹ • R b j) A) l := by
  have hchoose : Tendsto (fun b ↦ ((Fintype.card ι).choose 2 / Fintype.card (κ b) : ℝ≥0∞)) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div (a := (Fintype.card ι).choose 2)
      (ENNReal.tendsto_nat_nhds_top.comp hκ) (.inr (by simp))
  have h0 := hδ.add hchoose
  rw [add_zero] at h0
  refine (liminf_le_liminf (h.mono fun b hb ↦ ?_)).trans_eq
    (ENNReal.liminf_add_of_right_tendsto_zero h0 _)
  rw [Pi.add_apply, ← add_assoc]
  exact pi_empiricalMeasureOfFintype_le_pi_sum_smul_add (y b) hA hb

end Mixture

end TauCeti.Probability
