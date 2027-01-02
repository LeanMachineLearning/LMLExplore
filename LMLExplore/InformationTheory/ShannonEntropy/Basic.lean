/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import LMLExplore.InformationTheory.KullbackLeibler.Countable
import LMLExplore.InformationTheory.KullbackLeibler.KLFun
import LMLExplore.MeasureTheory.Measure.Singletons
import Statlib.ForMathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Kernel.Sub

/-!
# Shannon entropy and cross-entropy

The Shannon entropy of a law `μ` on a countable space is `H(μ) = ∑' x, μ {x} * log (1 / μ {x})`, and
its cross-entropy with respect to a law `ν` is `∑' x, μ {x} * log (1 / ν {x})`. Both are in
`[0, ∞]`, and the logarithm is the natural one. The entropy is finite on a finite space, where it is
at most the logarithm of the number of points; it can be `∞` on an infinite one.

The relative entropy `KL(μ, ν)` plus the entropy of `μ` is the cross-entropy, with no condition of
absolute continuity or of finite entropy. Since the relative entropy is nonnegative, this contains
Gibbs' inequality, `H(μ)` is at most the cross-entropy, from which the other inequalities on
entropies follow, here and in `LMLExplore/InformationTheory/ShannonEntropy/Conditional.lean`.

## Main definitions

* `InformationTheory.shannonEntropy μ`: the Shannon entropy of `μ`, in `ℝ≥0∞`.
* `InformationTheory.crossEntropy μ ν`: the cross-entropy of `μ` with respect to `ν`, in `ℝ≥0∞`.

## Main statements

Countable and finite spaces are assumed to have measurable singletons.

* `InformationTheory.shannonEntropy_eq_tsum`, `InformationTheory.crossEntropy_eq_tsum`: on a
  countable space, the formulas above; `InformationTheory.shannonEntropy_eq_tsum_ofReal_negMulLog`
  and, for a probability measure on a finite space,
  `InformationTheory.toReal_shannonEntropy_eq_sum_negMulLog`: the entropy as a sum with Mathlib's
  `Real.negMulLog`, of positive parts for a general measure.
* `InformationTheory.shannonEntropy_bernoulliMeasure`: the entropy of a Bernoulli law on two
  distinct points is Mathlib's `Real.binEntropy`.
* `InformationTheory.shannonEntropy_map_le`: the entropy does not increase under a map, between any
  measurable spaces, and `MeasurableEmbedding.shannonEntropy_map`: it is invariant under measurable
  embeddings.
* `InformationTheory.klDiv_add_shannonEntropy`: `KL(μ, ν) + H(μ)` is the cross-entropy of `μ` with
  respect to `ν`, for probability measures on a countable space;
  `InformationTheory.klDiv_add_shannonEntropy_add_measure_univ`: its form for finite measures whose
  points have masses at most `1`.
* `InformationTheory.shannonEntropy_le_crossEntropy`: Gibbs' inequality, for a probability measure
  `μ` and a measure `ν` of mass at most `1` on a countable space.
* `InformationTheory.shannonEntropy_le_log_card`: the entropy of a probability measure on a finite
  space is at most the logarithm of the number of points;
  `InformationTheory.neg_log_card_le_integral_log_measureReal_singleton`: the same bound for the
  mean of `log (μ {x})`, a real integral.
* `InformationTheory.shannonEntropy_le_liminf_of_tendsto_measure_singleton`: on a countable space,
  the entropy is lower semicontinuous for the convergence of the masses of the points;
  `InformationTheory.tendsto_shannonEntropy_of_tendsto_measure_singleton`: on a finite space, it is
  continuous.

## Implementation notes

The entropy and the cross-entropy are defined as Lebesgue integrals under `μ`, which makes sense on
every measurable space. On a countable space with measurable singletons they are the sums above. The
entropy of a nonzero measure that gives mass `0` to every point is `∞`: this is not the differential
entropy.

The logarithm of `1 / μ {x}` is written `(ENNReal.log (μ {x})⁻¹).toENNReal`: it is replaced by its
positive part. It is `∞` when `μ {x} = 0`, the logarithm itself when `μ {x} ≤ 1`, and `0` when
`μ {x} ≥ 1`. For probability measures the positive part changes nothing. For other measures, the
points of mass above `1` contribute `0` to the entropy, and those of mass above `1` under `ν`
contribute `0` to the cross-entropy with respect to `ν`. The docstrings write `(log (1 / μ {x}))⁺`
for this positive part when the measure is arbitrary.

The definition of the entropy, its behaviour under maps and the bound by `log |A|` are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/ShannonEntropy.lean`, and the identity with the
relative entropy, there for a finite space, from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/CrossEntropy.lean`, in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [CT] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal unitInterval

namespace InformationTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- The **cross-entropy** of a measure `μ` with respect to a measure `ν`: the mean of
the positive part `(log (1 / ν {x}))⁺` under `μ`, in `[0, ∞]`. The positive part is the logarithm
itself where `ν {x} ≤ 1`, in particular if `ν` is a probability measure, and `0` where `ν {x} ≥ 1`.
On a countable space with measurable singletons the cross-entropy is
`∑' x, μ {x} * (log (1 / ν {x}))⁺` (`InformationTheory.crossEntropy_eq_tsum`). -/
noncomputable def crossEntropy (μ ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.log (ν {x})⁻¹).toENNReal ∂μ

/-- The **Shannon entropy** of a measure `μ`: the mean of the positive part `(log (1 / μ {x}))⁺`
under `μ`, in `[0, ∞]`. The positive part is the logarithm itself where `μ {x} ≤ 1`, in particular
if `μ` is a probability measure, and `0` where `μ {x} ≥ 1`. On a countable space with measurable
singletons the entropy is `∑' x, μ {x} * (log (1 / μ {x}))⁺`
(`InformationTheory.shannonEntropy_eq_tsum`). -/
noncomputable def shannonEntropy (μ : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.log (μ {x})⁻¹).toENNReal ∂μ

lemma crossEntropy_def (μ ν : Measure α) :
    crossEntropy μ ν = ∫⁻ x, (ENNReal.log (ν {x})⁻¹).toENNReal ∂μ := (rfl)

lemma shannonEntropy_def (μ : Measure α) :
    shannonEntropy μ = ∫⁻ x, (ENNReal.log (μ {x})⁻¹).toENNReal ∂μ := (rfl)

/-- The entropy of the measure `κ a` is a measurable function of `a`, for an s-finite kernel `κ` to
a space with a measurable diagonal, for example a standard Borel space. -/
lemma _root_.ProbabilityTheory.Kernel.measurable_shannonEntropy [MeasurableEq β]
    (κ : Kernel α β) [IsSFiniteKernel κ] : Measurable fun a ↦ shannonEntropy (κ a) := by
  simp_rw [shannonEntropy_def]
  exact (ENNReal.continuous_toENNReal_log_inv.measurable.comp
    ((κ.comap Prod.fst measurable_fst).measurable_apply_singleton
      measurable_snd)).lintegral_kernel_prod_right'

/-- The cross-entropy of a measure with respect to itself is its entropy. -/
@[simp]
lemma crossEntropy_self (μ : Measure α) : crossEntropy μ μ = shannonEntropy μ := (rfl)

/-- A point mass has entropy `0`. -/
@[simp]
lemma shannonEntropy_dirac (x : α) : shannonEntropy (Measure.dirac x) = 0 := by
  -- the singleton `{x}` need not be measurable: write the point mass as the law of a constant
  have h := lintegral_map_le (μ := Measure.dirac x)
    (fun y ↦ (ENNReal.log (Measure.dirac x {y})⁻¹).toENNReal) (aemeasurable_const (b := x))
  simpa [shannonEntropy_def, Measure.map_const] using h

/-- The entropy of the Bernoulli law on two distinct points is the binary entropy of its
parameter. -/
lemma shannonEntropy_bernoulliMeasure [MeasurableSingletonClass α] {x y : α} (hxy : x ≠ y)
    (p : I) : shannonEntropy Ber(x, y, p) = ENNReal.ofReal (binEntropy p) := by
  have hp : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  rw [shannonEntropy_def, lintegral_bernoulliMeasure, bernoulliMeasure_apply_singleton_left p hxy,
    bernoulliMeasure_apply_singleton_right p hxy, unitInterval.coe_toNNReal_eq_ofReal,
    unitInterval.coe_toNNReal_symm_eq_ofReal]
  simp_rw [ENNReal.mul_toENNReal_log_inv, ENNReal.toReal_ofReal p.property.1,
    ENNReal.toReal_ofReal hp]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ENNReal.ofReal_add]
  · exact negMulLog_nonneg p.property.1 p.property.2
  · exact negMulLog_nonneg hp (sub_le_self _ p.property.1)

/-! ### Maps -/

/-- The entropy of the law of a random variable `X` with values in a countable space with measurable
singletons is the mean of `(log (1 / p (X)))⁺`, with `p x` the mass of `{x}` under the law of `X`.
-/
lemma shannonEntropy_map_eq_lintegral [Countable β] [MeasurableSingletonClass β] {μ : Measure α}
    {X : α → β} (hX : AEMeasurable X μ) :
    shannonEntropy (μ.map X) = ∫⁻ ω, (ENNReal.log (μ.map X {X ω})⁻¹).toENNReal ∂μ := by
  rw [shannonEntropy_def, lintegral_map' (measurable_of_countable _).aemeasurable hX]

/-- The entropy does not increase under a map: `H(f(X)) ≤ H(X)`, for any measurable spaces. The map
need not be measurable: the image of a nonzero measure by a map that is not almost everywhere
measurable is a point mass. -/
theorem shannonEntropy_map_le (μ : Measure α) (f : α → β) :
    shannonEntropy (μ.map f) ≤ shannonEntropy μ := by
  by_cases hf : AEMeasurable f μ
  · rw [shannonEntropy_def, shannonEntropy_def]
    refine (lintegral_map_le _ hf).trans (lintegral_mono fun x ↦
      ENNReal.antitone_toENNReal_log_inv ?_)
    exact (measure_mono (by simp)).trans (Measure.le_map_apply hf {f x})
  · -- the image is a point mass
    have hμ : μ ≠ 0 := by
      rintro rfl
      exact hf aemeasurable_zero_measure
    simp [Measure.map_of_not_aemeasurable_of_ne_zero hf hμ]

/-- The entropy is invariant under measurable embeddings, in particular under injective maps between
countable spaces with measurable singletons. -/
theorem _root_.MeasurableEmbedding.shannonEntropy_map {f : α → β} (hf : MeasurableEmbedding f)
    (μ : Measure α) : shannonEntropy (μ.map f) = shannonEntropy μ := by
  rw [shannonEntropy_def, hf.lintegral_map, shannonEntropy_def]
  refine lintegral_congr fun x ↦ ?_
  rw [hf.map_apply, ← Set.image_singleton, hf.injective.preimage_image]

section Countable

variable [Countable α] [MeasurableSingletonClass α]

/-! ### Entropy and cross-entropy as sums -/

/-- On a countable space with measurable singletons, the cross-entropy is the sum
`∑' x, μ {x} * (log (1 / ν {x}))⁺`. The positive part changes nothing if `ν {x} ≤ 1`. -/
lemma crossEntropy_eq_tsum (μ ν : Measure α) :
    crossEntropy μ ν = ∑' x, μ {x} * (ENNReal.log (ν {x})⁻¹).toENNReal := by
  simp_rw [crossEntropy_def, lintegral_countable', mul_comm]

/-- On a countable space with measurable singletons, the Shannon entropy is the sum
`∑' x, μ {x} * (log (1 / μ {x}))⁺`. The positive part changes nothing if `μ {x} ≤ 1`. -/
lemma shannonEntropy_eq_tsum (μ : Measure α) :
    shannonEntropy μ = ∑' x, μ {x} * (ENNReal.log (μ {x})⁻¹).toENNReal := by
  rw [← crossEntropy_self, crossEntropy_eq_tsum]

/-- On a countable space with measurable singletons, the Shannon entropy is the sum of the positive
parts of the values of `negMulLog` at the masses of the points, which are the values themselves for
the masses at most `1`. -/
lemma shannonEntropy_eq_tsum_ofReal_negMulLog (μ : Measure α) :
    shannonEntropy μ = ∑' x, ENNReal.ofReal (negMulLog (μ.real {x})) := by
  simp_rw [shannonEntropy_eq_tsum, ENNReal.mul_toENNReal_log_inv, measureReal_def]

omit [Countable α] in
/-- A measure on a finite space with measurable singletons has finite entropy. -/
lemma shannonEntropy_ne_top [Finite α] (μ : Measure α) : shannonEntropy μ ≠ ∞ := by
  have := Fintype.ofFinite α
  simp [shannonEntropy_eq_tsum_ofReal_negMulLog, tsum_fintype]

omit [Countable α] in
/-- On a finite space with measurable singletons, the entropy of a probability measure is the
finite sum of the values of `negMulLog` at the masses of the points. -/
lemma toReal_shannonEntropy_eq_sum_negMulLog [Fintype α] (μ : Measure α) [IsProbabilityMeasure μ] :
    (shannonEntropy μ).toReal = ∑ x, negMulLog (μ.real {x}) := by
  have h (x : α) : 0 ≤ negMulLog (μ.real {x}) :=
    negMulLog_nonneg measureReal_nonneg measureReal_le_one
  rw [shannonEntropy_eq_tsum_ofReal_negMulLog, tsum_fintype, ENNReal.toReal_sum (by simp)]
  simp [h]

/-! ### Cross-entropy and relative entropy -/

/-- The identity between the relative entropy, the entropy and the cross-entropy at one point, for
masses `a` and `b` in `[0, 1]` with `a = 0` when `b = 0`. -/
private lemma mul_ofReal_klFun_div_add {a b : ℝ≥0∞} (hab : b = 0 → a = 0) (ha : a ≤ 1)
    (hb : b ≤ 1) :
    b * ENNReal.ofReal (klFun (a.toReal / b.toReal)) + a * (ENNReal.log a⁻¹).toENNReal + a =
      a * (ENNReal.log b⁻¹).toENNReal + b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [hab rfl]
  have h01 {c : ℝ≥0∞} (hc : c ≤ 1) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ c = ENNReal.ofReal x :=
    ⟨c.toReal, ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc,
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hc)).symm⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := h01 ha
  obtain ⟨y, hy0, hy1, rfl⟩ := h01 hb
  have hy : y ≠ 0 := fun h ↦ hb0 (by simp [h])
  have hreal : y * klFun (x / y) + negMulLog x + x = x * -log y + y := by
    rw [mul_klFun_div hy, negMulLog]
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx]
    · rw [log_div hx hy]
      ring
  have h1 : 0 ≤ y * klFun (x / y) := mul_nonneg hy0 (klFun_nonneg (by positivity))
  have h2 : 0 ≤ negMulLog x := negMulLog_nonneg hx0 hx1
  have h3 : 0 ≤ x * -log y := mul_nonneg hx0 (neg_nonneg.2 (log_nonpos hy0 hy1))
  rw [ENNReal.mul_toENNReal_log_inv, ENNReal.toENNReal_log_inv_of_ne_zero hb0,
    ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal hy0]
  -- both sides are the images in `ℝ≥0∞` of the two sides of `hreal`
  rw [← ENNReal.ofReal_mul hy0, ← ENNReal.ofReal_mul hx0]
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) hx0,
    ← ENNReal.ofReal_add h3 hy0, hreal]

/-- For finite measures `μ` and `ν` on a countable space with measurable singletons, whose points
have masses at most `1`, the relative entropy `KL(μ, ν)` plus the entropy of `μ` plus the mass of
`μ` is the cross-entropy of `μ` with respect to `ν` plus the mass of `ν`, in `[0, ∞]`. The masses
come from the correction `ν univ - μ univ` in the relative entropy of finite measures. -/
theorem klDiv_add_shannonEntropy_add_measure_univ {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ x, μ {x} ≤ 1) (hν : ∀ x, ν {x} ≤ 1) :
    klDiv μ ν + shannonEntropy μ + μ Set.univ = crossEntropy μ ν + ν Set.univ := by
  by_cases hac : μ ≪ ν
  · rw [klDiv_eq_tsum_klFun hac, shannonEntropy_eq_tsum, crossEntropy_eq_tsum]
    simp_rw [← Measure.tsum_measure_singleton, ← tsum_add]
    exact tsum_congr fun x ↦ mul_ofReal_klFun_div_add (fun h ↦ hac h) (hμ x) (hν x)
  · -- some point has mass `0` under `ν` but not under `μ`, so both sides are infinite
    obtain ⟨x, hνx, hμx⟩ : ∃ x, ν {x} = 0 ∧ μ {x} ≠ 0 := by
      simpa [Measure.absolutelyContinuous_iff_forall_singleton] using hac
    have hC : crossEntropy μ ν = ∞ := by
      rw [crossEntropy_eq_tsum]
      exact tsum_eq_top_of_eq_top ⟨x, by simp [hνx, hμx]⟩
    simp [klDiv_of_not_ac hac, hC]

/-- **The relative entropy plus the entropy is the cross-entropy**: for probability measures `μ` and
`ν` on a countable space with measurable singletons,
`KL(μ, ν) + ∑' x, μ {x} * log (1 / μ {x}) = ∑' x, μ {x} * log (1 / ν {x})`, in `[0, ∞]`. -/
theorem klDiv_add_shannonEntropy (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : klDiv μ ν + shannonEntropy μ = crossEntropy μ ν := by
  have h := klDiv_add_shannonEntropy_add_measure_univ (μ := μ) (ν := ν) (fun _ ↦ prob_le_one)
    fun _ ↦ prob_le_one
  rwa [measure_univ, measure_univ, ENNReal.add_left_inj ENNReal.one_ne_top] at h

/-- **Gibbs' inequality**: on a countable space with measurable singletons, the entropy of a
probability measure is at most its cross-entropy with respect to a measure of mass at most `1`. -/
theorem shannonEntropy_le_crossEntropy (μ : Measure α) [IsProbabilityMeasure μ] {ν : Measure α}
    (hν : ν Set.univ ≤ 1) : shannonEntropy μ ≤ crossEntropy μ ν := by
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have h := klDiv_add_shannonEntropy_add_measure_univ (μ := μ) (fun _ ↦ prob_le_one)
    fun x ↦ (measure_mono (Set.subset_univ {x})).trans hν
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
  calc shannonEntropy μ + 1 ≤ klDiv μ ν + shannonEntropy μ + μ Set.univ := by
        rw [measure_univ]
        gcongr
        exact le_add_self
    _ = crossEntropy μ ν + ν Set.univ := h
    _ ≤ crossEntropy μ ν + 1 := by gcongr

end Countable

/-- **The entropy is at most `log |A|`** for a probability measure on a finite space `A` with
measurable singletons. This is the inequality of [CT, Theorem 2.6.4]. -/
theorem shannonEntropy_le_log_card [Finite α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] : shannonEntropy μ ≤ ENNReal.ofReal (log (Nat.card α)) := by
  have := Fintype.ofFinite α
  have : Nonempty α := μ.nonempty_of_neZero
  -- the cross-entropy with respect to the uniform law is constant
  refine (shannonEntropy_le_crossEntropy μ (ν := uniformOn Set.univ) prob_le_one).trans_eq ?_
  have h (x : α) : (uniformOn Set.univ : Measure α) {x} = (Nat.card α : ℝ≥0∞)⁻¹ := by
    simp [uniformOn_univ]
  simp only [crossEntropy_def, h, inv_inv, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by exact_mod_cast Nat.card_pos),
    EReal.real_coe_toENNReal]

/-- **The mean of the logarithm of the mass of the observed point is at least `-log |A|`**, for a
probability measure on a finite space `A` with measurable singletons: this mean is the opposite of
the entropy. -/
theorem neg_log_card_le_integral_log_measureReal_singleton [Finite α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    -log (Nat.card α) ≤ ∫ x, log (μ.real {x}) ∂μ := by
  have := Fintype.ofFinite α
  have h := ENNReal.toReal_le_of_le_ofReal (log_natCast_nonneg _) (shannonEntropy_le_log_card μ)
  rw [toReal_shannonEntropy_eq_sum_negMulLog] at h
  rw [integral_fintype .of_finite, neg_le, ← Finset.sum_neg_distrib]
  simpa [negMulLog_def] using h

/-! ### Semicontinuity -/

/-- **The entropy is lower semicontinuous for the pointwise convergence of the masses**, on a
countable space with measurable singletons: if `μs i {x} → μ {x}` for every point `x`, along any
filter, then `H(μ) ≤ liminf H(μs i)`. -/
theorem shannonEntropy_le_liminf_of_tendsto_measure_singleton [Countable α]
    [MeasurableSingletonClass α] {ι : Type*} {l : Filter ι} {μs : ι → Measure α} {μ : Measure α}
    (h : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x}))) :
    shannonEntropy μ ≤ liminf (fun i ↦ shannonEntropy (μs i)) l := by
  have hsc : LowerSemicontinuous fun p : α → ℝ≥0∞ ↦ ∑' x, p x * (ENNReal.log (p x)⁻¹).toENNReal :=
    lowerSemicontinuous_tsum fun x ↦
      (ENNReal.continuous_mul_toENNReal_log_inv.comp (continuous_apply x)).lowerSemicontinuous
  simp_rw [shannonEntropy_eq_tsum]
  exact (hsc.le_liminf _).trans (liminf_le_liminf_of_le (tendsto_pi_nhds.2 h))

/-- **The entropy is continuous on a finite space** with measurable singletons: if
`μs i {x} → μ {x}` for every point `x`, then `H(μs i) → H(μ)`. -/
theorem tendsto_shannonEntropy_of_tendsto_measure_singleton [Finite α]
    [MeasurableSingletonClass α] {ι : Type*} {l : Filter ι} {μs : ι → Measure α} {μ : Measure α}
    (h : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x}))) :
    Tendsto (fun i ↦ shannonEntropy (μs i)) l (𝓝 (shannonEntropy μ)) := by
  have := Fintype.ofFinite α
  simp_rw [shannonEntropy_eq_tsum, tsum_fintype]
  exact tendsto_finsetSum _ fun x _ ↦
    (ENNReal.continuous_mul_toENNReal_log_inv.tendsto _).comp (h x)

end InformationTheory
