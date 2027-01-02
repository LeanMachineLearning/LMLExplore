/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.MinSampleSize
import LMLExplore.Analysis.Convex.ENNReal
import LMLExplore.EValues.BipolarRate.Union
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.Probability.ProductMeasure.UncorrelatedDensities
import Mathlib.Analysis.SpecialFunctions.Arcosh
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Second-order terms of every order below the number of observations

Let `a n = maxLogGrowth Q S n` be the largest expected logarithm of an e-variable of `n` i.i.d.
observations of law `Q`, for a null `S` of probability measures against which the bipolar rate of
`Q` is `d`. Then `a n ≤ n * d` and `a n / n → d`. This file shows that the difference `n * d - a n`
can be at least `n * ε n` for large `n`, for every sequence `ε n → 0`, even if all the laws of the
null are at the same relative entropy from `Q`, with log-likelihood ratios that are uniformly
bounded and tend uniformly to a constant [EVR26, Note 60, Theorem 12]. The same null has the
corresponding property for the smallest expected number of observations of the sequential tests of
level `exp (-b)`, which is `(b / d) * (1 + o(1))`: it is at least `(b / d) * (1 + ε ⌈b / d⌉)` for
large `b`.

**The null.** Let `Q` be a probability measure without atoms on a standard Borel space, and `x₀` a
point. The space carries independent fair signs `w j`, with values in `{1, -1}`. The laws of the
null have the density `exp (η * w j - d)` with respect to `Q`, and the rest of their mass is at
`x₀`, which `Q` does not charge. The log-likelihood ratio of `Q` is `d - η * w j`, of mean `d`.
The mass of the density is `exp (-d) * cosh η`, which is a little more than `exp (-d)`.

**The averages.** The product of `t` of these densities has the mean `(exp (-d) * cosh η) ^ t`, and
it is typically much smaller. But the average of these products over sufficiently many independent
signs is close to this mean, outside an event of small probability
(`MeasureTheory.Measure.exists_restrict_pi_le_smul_sum_pi`). So `Q^t` is at most
`2 * (exp d / cosh η) ^ t` times a member of the effective null of `t` observations. This replaces
`d` by `d - δ`, with `δ = log (cosh η)`, in the bounds on `a t` and on the number of observations
of a test. With `16 ^ n` signs for the parameter `η n`, this holds for all `t ≤ 2 * n`. It remains
to choose `η n → 0` so slowly that `n * δ n - n * ε n → ∞`.

## Main statements

* `ProbabilityTheory.exists_countable_null_maxLogGrowth_le_mul_sub`: for every probability measure
  `Q` without atoms on a standard Borel space, every `d > 0` and every sequence `ε n → 0`, there is
  a countable null of laws at relative entropy `d` from `Q`, with uniformly bounded log-likelihood
  ratios that tend uniformly to `d`, such that the bipolar rate is `d`, `a n ≤ n * (d - ε n)` for
  large `n`, and the tests of level `exp (-b)` make at least `(b / d) * (1 + ε ⌈b / d⌉)`
  observations in expectation for large `b`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderRate/General.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`, where the theorem is for one law `Q` on
`[0, 1]`. The laws of the null are indexed by `j : ℕ`, and the parameter of the law `j` is
`η (Nat.log 16 j)`, so that the `16 ^ n` laws `16 ^ n + l` with `l < 16 ^ n` have the parameter
`η n`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open Filter InformationTheory MeasureTheory Set
open Real (arcosh cosh exp log sinh)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {x₀ : 𝓧} {d η : ℝ} {w w' : 𝓧 → ℝ}

/-! ### Fair signs -/

/-- A fair sign under the probability measure `Q`: a measurable function with values in `{1, -1}`
and mean `0`. -/
private structure IsFairSign (Q : Measure 𝓧) (w : 𝓧 → ℝ) : Prop where
  /-- A fair sign is measurable. -/
  measurable : Measurable w
  /-- A fair sign is `1` or `-1`. -/
  eq_one_or_eq_neg_one (x : 𝓧) : w x = 1 ∨ w x = -1
  /-- A fair sign has mean `0`. -/
  integral_eq_zero : ∫ x, w x ∂Q = 0

namespace IsFairSign

/-- A fair sign is at most `1` in absolute value. -/
private lemma abs_le_one (hw : IsFairSign Q w) (x : 𝓧) : |w x| ≤ 1 := by
  rcases hw.eq_one_or_eq_neg_one x with h | h <;> simp [h]

/-- A fair sign is integrable. -/
private lemma integrable [IsFiniteMeasure Q] (hw : IsFairSign Q w) : Integrable w Q :=
  .of_bound hw.measurable.aestronglyMeasurable 1 (ae_of_all _ hw.abs_le_one)

/-- The function `exp (η * w - d)` of a sign `w` is affine in `w`. -/
private lemma exp_mul_sub (hw : IsFairSign Q w) (d η : ℝ) (x : 𝓧) :
    exp (η * w x - d) = exp (-d) * (cosh η + sinh η * w x) := by
  rw [sub_eq_neg_add, Real.exp_add]
  rcases hw.eq_one_or_eq_neg_one x with h | h
  · rw [h, mul_one, mul_one, Real.cosh_add_sinh]
  · rw [h, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- For a fair sign `w`, the function `exp (η * w - d)` is square integrable. -/
private lemma memLp_exp_mul_sub [IsFiniteMeasure Q] (hw : IsFairSign Q w) (d η : ℝ) :
    MemLp (fun x ↦ exp (η * w x - d)) 2 Q := by
  have := hw.measurable
  refine .of_bound (by fun_prop) (exp (|η| - d)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  gcongr
  calc η * w x ≤ |η| * |w x| := (le_abs_self _).trans_eq (abs_mul _ _)
  _ ≤ |η| := mul_le_of_le_one_right (abs_nonneg _) (hw.abs_le_one x)

/-- For a fair sign `w`, the mean of `exp (η * w - d)` is `exp (-d) * cosh η`. -/
private lemma integral_exp_mul_sub [IsProbabilityMeasure Q] (hw : IsFairSign Q w) (d η : ℝ) :
    ∫ x, exp (η * w x - d) ∂Q = exp (-d) * cosh η := by
  simp_rw [hw.exp_mul_sub]
  rw [integral_const_mul, integral_add (integrable_const _) (hw.integrable.const_mul _),
    integral_const_mul, hw.integral_eq_zero]
  simp

/-- For two uncorrelated fair signs `w` and `w'`, the functions `exp (η * w - d)` and
`exp (η * w' - d)` are uncorrelated. -/
private lemma integral_exp_mul_sub_mul [IsProbabilityMeasure Q] (hw : IsFairSign Q w)
    (hw' : IsFairSign Q w') (h : ∫ x, w x * w' x ∂Q = 0) (d η : ℝ) :
    ∫ x, exp (η * w x - d) * exp (η * w' x - d) ∂Q = (exp (-d) * cosh η) ^ 2 := by
  have hint : Integrable (fun x ↦ w x * w' x) Q :=
    hw'.integrable.bdd_mul hw.measurable.aestronglyMeasurable (ae_of_all _ hw.abs_le_one)
  have hx (x : 𝓧) : exp (η * w x - d) * exp (η * w' x - d) = (exp (-d) * cosh η) ^ 2 +
      exp (-d) ^ 2 * (cosh η * sinh η * (w x + w' x) + sinh η ^ 2 * (w x * w' x)) := by
    rw [hw.exp_mul_sub, hw'.exp_mul_sub]
    ring
  simp_rw [hx]
  have hsum : Integrable (fun x ↦ cosh η * sinh η * (w x + w' x)) Q :=
    (hw.integrable.add hw'.integrable).const_mul _
  rw [integral_add (integrable_const _) ((hsum.fun_add (hint.const_mul _)).const_mul _),
    integral_const_mul, integral_add hsum (hint.const_mul _), integral_const_mul,
    integral_const_mul, h, integral_add hw.integrable hw'.integrable, hw.integral_eq_zero,
    hw'.integral_eq_zero]
  simp

/-- For a fair sign `w`, the second moment of `exp (η * w - d)` is at most twice the square of its
mean. -/
private lemma integral_exp_mul_sub_sq_le [IsProbabilityMeasure Q] (hw : IsFairSign Q w)
    (d η : ℝ) : ∫ x, exp (η * w x - d) ^ 2 ∂Q ≤ 2 * (exp (-d) * cosh η) ^ 2 := by
  have hx (x : 𝓧) : exp (η * w x - d) ^ 2 = exp (2 * η * w x - 2 * d) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hx]
  rw [hw.integral_exp_mul_sub, Real.cosh_two_mul, Real.cosh_sq, mul_pow, Real.cosh_sq,
    ← Real.exp_natCast_mul]
  push_cast
  rw [mul_neg]
  nlinarith [Real.exp_pos (-(2 * d))]

end IsFairSign

/-- On a standard Borel space, a probability measure without atoms has a sequence of uncorrelated
fair signs: the coordinates of a map that transports it to the law of a sequence of fair bits. -/
private lemma exists_isFairSign [StandardBorelSpace 𝓧] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] : ∃ w : ℕ → 𝓧 → ℝ, (∀ j, IsFairSign Q (w j)) ∧
      ∀ i j, i ≠ j → ∫ x, w i x * w j x ∂Q = 0 := by
  set μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ uniformOn univ
  obtain ⟨T, hT⟩ := Measure.exists_measurePreserving_of_nullSingleton Q μ
  set s : Bool → ℝ := fun b ↦ bif b then 1 else -1
  have hs : Measurable s := measurable_of_finite s
  have hsj (j : ℕ) : Measurable fun z : ℕ → Bool ↦ s (z j) := hs.comp (measurable_pi_apply j)
  have hμ (j : ℕ) : ∫ z, s (z j) ∂μ = 0 := by
    rw [← integral_map (φ := fun z : ℕ → Bool ↦ z j)
      (measurable_pi_apply j).aemeasurable hs.aestronglyMeasurable,
      Measure.infinitePi_map_eval, integral_fintype .of_finite]
    simp [s, measureReal_def, uniformOn, cond_apply]
  refine ⟨fun j x ↦ s (T x j), fun j ↦ ⟨(hsj j).comp hT.measurable, fun x ↦ ?_, ?_⟩,
    fun i j hij ↦ ?_⟩
  · cases h : T x j <;> simp [s, h]
  · rw [← hμ j, ← hT.map_eq, integral_map hT.measurable.aemeasurable
      (hsj j).aestronglyMeasurable]
  · have hindep := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformOn (univ : Set Bool))
      (X := fun _ ↦ s) fun _ ↦ hs).indepFun hij
    rw [← integral_map (μ := Q) (φ := T) (f := fun z ↦ s (z i) * s (z j))
      hT.measurable.aemeasurable ((hsj i).mul (hsj j)).aestronglyMeasurable, hT.map_eq,
      hindep.integral_fun_mul_eq_mul_integral (hsj i).aestronglyMeasurable
        (hsj j).aestronglyMeasurable, hμ, zero_mul]

/-! ### The laws of the null -/

/-- The law of the null with the sign `w` and the parameter `η`: its density with respect to `Q` is
`exp (η * w - d)`, and the rest of its mass is at the point `x₀`. If `w` is a fair sign and
`exp (-d) * cosh η ≤ 1`, it is a probability measure. -/
private noncomputable def signLaw (Q : Measure 𝓧) (x₀ : 𝓧) (d η : ℝ) (w : 𝓧 → ℝ) : Measure 𝓧 :=
  Q.withDensity (fun x ↦ ENNReal.ofReal (exp (η * w x - d))) +
    ENNReal.ofReal (1 - exp (-d) * cosh η) • Measure.dirac x₀

/-- The law `signLaw Q x₀ d η w` is at least its part with a density. -/
private lemma withDensity_le_signLaw (Q : Measure 𝓧) (x₀ : 𝓧) (d η : ℝ) (w : 𝓧 → ℝ) :
    Q.withDensity (fun x ↦ ENNReal.ofReal (exp (η * w x - d))) ≤ signLaw Q x₀ d η w :=
  Measure.le_add_right le_rfl

/-- The mass of the part with a density of `signLaw Q x₀ d η w`, for a fair sign `w`. -/
private lemma withDensity_univ [IsProbabilityMeasure Q] (hw : IsFairSign Q w) (d η : ℝ) :
    Q.withDensity (fun x ↦ ENNReal.ofReal (exp (η * w x - d))) univ =
      ENNReal.ofReal (exp (-d) * cosh η) := by
  have := hw.measurable
  rw [withDensity_apply _ .univ, Measure.restrict_univ, ← hw.integral_exp_mul_sub,
    ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun x ↦ (Real.exp_nonneg _))]
  simp_rw [hw.exp_mul_sub]
  exact ((integrable_const _).add (hw.integrable.const_mul _)).const_mul _

/-- For a fair sign `w` and `exp (-d) * cosh η ≤ 1`, `signLaw Q x₀ d η w` is a probability
measure. -/
private lemma isProbabilityMeasure_signLaw [IsProbabilityMeasure Q] (x₀ : 𝓧) (hw : IsFairSign Q w)
    (hη : exp (-d) * cosh η ≤ 1) : IsProbabilityMeasure (signLaw Q x₀ d η w) := by
  refine ⟨?_⟩
  rw [signLaw, _root_.add_apply, withDensity_univ hw, _root_.smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add (by positivity) (by linarith)]
  simp

/-- The mass of `signLaw Q x₀ d η w` outside the point `x₀`, for a fair sign `w`. -/
private lemma signLaw_compl_singleton_le [MeasurableSingletonClass 𝓧] [IsProbabilityMeasure Q]
    (x₀ : 𝓧) (hw : IsFairSign Q w) (d η : ℝ) :
    signLaw Q x₀ d η w {x₀}ᶜ ≤ ENNReal.ofReal (exp (-d) * cosh η) := by
  rw [← withDensity_univ hw, signLaw, _root_.add_apply, _root_.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton x₀).compl]
  simpa using measure_mono (μ := Q.withDensity _) (subset_univ {x₀}ᶜ)

/-- For a point `x₀` that `Q` does not charge, `Q` is absolutely continuous with respect to
`signLaw Q x₀ d η w`, with the log-likelihood ratio `d - η * w`. -/
private lemma ac_signLaw_and_llr_ae_eq [MeasurableSingletonClass 𝓧] [IsProbabilityMeasure Q]
    (hx₀ : Q {x₀} = 0) (hw : IsFairSign Q w) (d η : ℝ) :
    Q ≪ signLaw Q x₀ d η w ∧ llr Q (signLaw Q x₀ d η w) =ᵐ[Q] fun x ↦ d - η * w x := by
  have hm := hw.measurable
  have hac : Q ≪ Q.withDensity (fun x ↦ ENNReal.ofReal (exp (η * w x - d))) :=
    withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x ↦ by simp [Real.exp_pos])
  have hfin : IsFiniteMeasure (Q.withDensity fun x ↦ ENNReal.ofReal (exp (η * w x - d))) :=
    ⟨by simp [withDensity_univ hw]⟩
  have hsing : Q ⟂ₘ ENNReal.ofReal (1 - exp (-d) * cosh η) • Measure.dirac x₀ :=
    ⟨{x₀}, measurableSet_singleton _, hx₀, by simp⟩
  have := Measure.smul_finite (Measure.dirac x₀) (c := ENNReal.ofReal (1 - exp (-d) * cosh η))
    ENNReal.ofReal_ne_top
  refine ⟨hac.trans (Measure.absolutelyContinuous_of_le (withDensity_le_signLaw Q x₀ d η w)), ?_⟩
  filter_upwards [llr_add_right_of_mutuallySingular hac hsing,
    llr_withDensity_ae_eq (by fun_prop) hac, llr_self Q] with x h1 h2 h3
  rw [signLaw, h1, h2, h3, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  simp

/-- All the laws `signLaw Q x₀ d η w` are at relative entropy `d` from `Q`. -/
private lemma klDiv_signLaw [MeasurableSingletonClass 𝓧] [IsProbabilityMeasure Q]
    (hx₀ : Q {x₀} = 0) (hw : IsFairSign Q w) (hη : exp (-d) * cosh η ≤ 1) :
    klDiv Q (signLaw Q x₀ d η w) = ENNReal.ofReal d := by
  obtain ⟨hac, hllr⟩ := ac_signLaw_and_llr_ae_eq hx₀ hw d η
  have := isProbabilityMeasure_signLaw x₀ hw hη
  have hi := hw.integrable.const_mul η
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).2 ((integrable_const d).sub hi)),
    integral_congr_ae hllr, integral_sub (integrable_const d) hi, integral_const_mul,
    hw.integral_eq_zero]
  simp

/-- If a null contains the laws `signLaw Q x₀ d η (w l)` of `N` uncorrelated fair signs, then `Q^t`
is at most `2 / (exp (-d) * cosh η) ^ t` times a member of the effective null of `t` observations,
outside an event of probability at most `4 * 2 ^ t / N`. -/
private lemma exists_restrict_pi_le_smul [IsProbabilityMeasure Q]
    {S : Set (Measure 𝓧)} {N : ℕ} [NeZero N] {w : Fin N → 𝓧 → ℝ} (hw : ∀ l, IsFairSign Q (w l))
    (hww : ∀ l k, l ≠ k → ∫ x, w l x * w k x ∂Q = 0) (hS : ∀ l, signLaw Q x₀ d η (w l) ∈ S)
    (hη : exp (-d) * cosh η ≤ 1) (t : ℕ) :
    ∃ B : Set (Fin t → 𝓧), MeasurableSet B ∧
      Measure.pi (fun _ ↦ Q) Bᶜ ≤ ENNReal.ofReal (4 * 2 ^ t / N) ∧
      ∃ R ∈ effectiveSet (sampleNull S t), (Measure.pi fun _ ↦ Q).restrict B ≤
        ENNReal.ofReal (2 / (exp (-d) * cosh η) ^ t) • R := by
  have hP := fun l ↦ isProbabilityMeasure_signLaw x₀ (hw l) hη
  have hm := fun l ↦ (hw l).measurable
  obtain ⟨B, hB, h1, h2⟩ := Measure.exists_restrict_pi_le_smul_sum_pi (ι := Fin N) (κ := Fin t)
    (μ := fun _ ↦ Q) (f := fun l _ x ↦ exp (η * w l x - d)) (p := fun _ ↦ exp (-d) * cosh η)
    (v := fun _ ↦ 2) (ν := fun l _ ↦ signLaw Q x₀ d η (w l)) (fun l _ ↦ by fun_prop)
    (fun l _ ↦ (hw l).memLp_exp_mul_sub d η)
    (fun l _ ↦ ae_of_all _ fun x ↦ (Real.exp_nonneg _))
    (fun _ ↦ mul_pos (Real.exp_pos _) (Real.cosh_pos _))
    (fun l _ ↦ (hw l).integral_exp_mul_sub d η)
    (fun l k hlk _ ↦ ((hw l).integral_exp_mul_sub_mul (hw k) (hww l k hlk) d η).le)
    (fun l _ ↦ (hw l).integral_exp_mul_sub_sq_le d η)
    (fun l _ ↦ withDensity_le_signLaw Q x₀ d η (w l))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1 h2
  refine ⟨B, hB, h1, _, ?_, h2⟩
  rw [Finset.smul_sum]
  exact convex_effectiveSet.sum_ennreal_smul_mem
    (by simp [ENNReal.mul_inv_cancel, NeZero.ne]) fun l _ ↦ subset_effectiveSet
      (pi_mem_sampleNull (hS l))

/-! ### The consequences of domination -/

/-- For every number `t` of observations, `Q^t` is at most `2 * exp (t * r)` times a member of the
effective null, outside an event of probability at most `4 * 2 ^ t / 16 ^ n`. This is a useful bound
for the numbers of observations `t ≤ 2 * n`. -/
private def IsDominatedAtScale (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (r : ℝ) : Prop :=
  ∀ t : ℕ, ∃ B : Set (Fin t → 𝓧), MeasurableSet B ∧
    Measure.pi (fun _ ↦ Q) Bᶜ ≤ ENNReal.ofReal (4 * 2 ^ t / 16 ^ n) ∧
    ∃ R ∈ effectiveSet (sampleNull S t),
      (Measure.pi fun _ ↦ Q).restrict B ≤ ENNReal.ofReal (2 * exp (t * r)) • R

/-- The domination at the scale `n` bounds the largest e-power of `n` observations by `n * r` plus a
constant that does not depend on `n`, if `Q` is at most `exp C` times a member of the null. -/
private lemma IsDominatedAtScale.maxLogGrowth_le [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)}
    {r C : ℝ} {n : ℕ} (h : IsDominatedAtScale Q S n r) (hr : 0 ≤ r) (hC : 0 ≤ C) {P : Measure 𝓧}
    (hP : P ∈ S) (hPQ : Q ≤ ENNReal.ofReal (exp C) • P) :
    maxLogGrowth Q S n ≤ ((n * r + (2 * log 2 + 4 * C) : ℝ) : EReal) := by
  obtain ⟨B, hB, hBc, R, hR, hle⟩ := h n
  have h' : (Measure.pi fun _ : Fin n ↦ Q).restrict Bᶜ ≤
      ENNReal.ofReal (exp (n * C)) • Measure.pi fun _ ↦ P := by
    refine Measure.restrict_le_self.trans ((Measure.pi_mono fun _ ↦ hPQ).trans_eq ?_)
    rw [Measure.pi_smul_of_ne_top fun _ ↦ ENNReal.ofReal_ne_top, Real.exp_natCast_mul,
      ENNReal.ofReal_pow (Real.exp_nonneg _)]
    simp
  rw [← Real.exp_log two_pos, ← Real.exp_add] at hle
  rw [maxLogGrowth_def]
  refine (maxEPower_le_of_restrict_le hB hR (subset_effectiveSet (pi_mem_sampleNull hP)) hle
    h').trans (EReal.coe_le_coe ?_)
  have h1 : (Measure.pi fun _ : Fin n ↦ Q).real B ≤ 1 := measureReal_le_one
  have h2 : (Measure.pi fun _ : Fin n ↦ Q).real Bᶜ ≤ 4 * 2 ^ n / 16 ^ n :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hBc
  have h3 : n * (4 * 2 ^ n / 16 ^ n : ℝ) ≤ 4 := by
    have h4 : (n : ℝ) ≤ 8 ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
    have h5 : (16 : ℝ) ^ n = 2 ^ n * 8 ^ n := by rw [← mul_pow]; norm_num
    rw [h5, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) n]
  have h6 : (log 2 + n * r) * (Measure.pi fun _ : Fin n ↦ Q).real B ≤ (log 2 + n * r) * 1 := by
    gcongr
  have h7 : n * C * (Measure.pi fun _ : Fin n ↦ Q).real Bᶜ ≤ n * C * (4 * 2 ^ n / 16 ^ n) := by
    gcongr
  nlinarith

/-- The sum of two geometric sums over the integers `t < b / r` is at most a constant that depends
only on `r`, if `b / r ≤ 2 * n`. -/
private lemma sum_mul_exp_add_le {r b : ℝ} {n : ℕ} (hr : 0 < r) (hb : 0 ≤ b)
    (hbn : ⌈b / r⌉₊ ≤ 2 * n) :
    ∑ t ∈ Finset.range ⌈b / r⌉₊, (2 * exp (t * r) * exp (-b) + 4 * 2 ^ t / 16 ^ n) ≤
      2 * (1 + 1 / r) + 4 := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.mul_sum]
  refine add_le_add ?_ ?_
  · -- the sum of the powers of `exp r`
    have h1 : r ≤ exp r - 1 := by linarith [Real.add_one_le_exp r]
    have h2 : exp (⌈b / r⌉₊ * r) * exp (-b) ≤ exp r := by
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg, sub_le_iff_le_add]
      calc ⌈b / r⌉₊ * r ≤ (b / r + 1) * r := by
            gcongr
            exact (Nat.ceil_lt_add_one (div_nonneg hb hr.le)).le
      _ = r + b := by field_simp; ring
    simp_rw [Real.exp_natCast_mul] at h2 ⊢
    rw [geom_sum_eq (by linarith), mul_assoc]
    gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h3 : 1 ≤ 1 / r * (exp r - 1) := by rwa [one_div_mul_eq_div, one_le_div hr]
    linarith [Real.exp_pos (-b)]
  · -- the sum of the powers of `2`
    rw [geom_sum_eq (by norm_num), div_le_iff₀ (by positivity)]
    have h : (2 : ℝ) ^ ⌈b / r⌉₊ ≤ 16 ^ n := by
      calc (2 : ℝ) ^ ⌈b / r⌉₊ ≤ 2 ^ (4 * n) := by gcongr <;> linarith
      _ = 16 ^ n := by rw [pow_mul]; norm_num
    linarith

/-- The domination at the scale `n` shows that the tests of level `exp (-b)` make at least `b / r`
observations in expectation, up to a constant that depends only on `r`, if `b / r ≤ 2 * n`. -/
private lemma IsDominatedAtScale.ofReal_le_minRandSampleSize [IsProbabilityMeasure Q]
    {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, IsProbabilityMeasure P) {r b : ℝ} {n : ℕ}
    (h : IsDominatedAtScale Q S n r) (hr : 0 < r) (hb : 0 ≤ b) (hbn : ⌈b / r⌉₊ ≤ 2 * n) :
    ENNReal.ofReal (b / r - (2 * (1 + 1 / r) + 4)) ≤
      minRandSampleSize Q S (ENNReal.ofReal (exp (-b))) := by
  choose B hB hBc R hR hle using h
  set x : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (2 * exp (t * r)) * ENNReal.ofReal (exp (-b)) +
    Measure.pi (fun _ : Fin t ↦ Q) (B t)ᶜ with hx
  have hsum : ∑ t ∈ Finset.range ⌈b / r⌉₊, x t ≤ ENNReal.ofReal (2 * (1 + 1 / r) + 4) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (sum_mul_exp_add_le hr hb hbn))
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by positivity]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simp only [hx]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2 * exp (t * r)) (by positivity)]
    gcongr
    exact hBc t
  calc ENNReal.ofReal (b / r - (2 * (1 + 1 / r) + 4))
  _ ≤ (⌈b / r⌉₊ : ℝ≥0∞) - ∑ t ∈ Finset.range ⌈b / r⌉₊, x t := by
    rw [ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_natCast]
    gcongr
    exact Nat.le_ceil _
  _ ≤ ∑ t ∈ Finset.range ⌈b / r⌉₊, (1 - x t) := by
    rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
    calc (⌈b / r⌉₊ : ℝ≥0∞) = ∑ t ∈ Finset.range ⌈b / r⌉₊, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun t _ ↦ le_tsub_add
  _ ≤ ∑' t, (1 - x t) := sum_le_tsum _
  _ ≤ _ := tsum_one_sub_le_minRandSampleSize_of_restrict_le hS _ hB hR hle

/-! ### The rate -/

/-- Let `P j` be probability measures at relative entropy `d` from the probability measure `Q`, and
`N` a set that carries `Q`. If `P j N ≤ exp (δ j - d)` with `δ j → 0`, then the bipolar rate of `Q`
against the null `{P j | j}` is `d`. -/
private lemma bipolarRate_range_eq [IsProbabilityMeasure Q] {P : ℕ → Measure 𝓧}
    (hP : ∀ j, IsProbabilityMeasure (P j)) (hd : 0 ≤ d)
    (hkl : ∀ j, klDiv Q (P j) = ENNReal.ofReal d) {N : Set 𝓧} (hN : Q Nᶜ = 0) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hPN : ∀ j, P j N ≤ ENNReal.ofReal (exp (δ j - d))) :
    bipolarRate Q (range P) = d := by
  have hkl' (j : ℕ) : klIntegral Q (P j) = d := by
    rw [klIntegral_eq_klDiv (by simp), hkl, EReal.coe_ennreal_ofReal, max_eq_left hd]
  have hP' (s : Set ℕ) : ∀ R ∈ P '' s, IsProbabilityMeasure R := by
    rintro _ ⟨j, -, rfl⟩
    exact hP j
  refine le_antisymm ((bipolarRate_le_klIntegral Q (mem_range_self 0)).trans_eq (hkl' 0))
    (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hδ.eventually_le_const (sub_pos.2 (EReal.coe_lt_coe_iff.1 hr)))
  refine hcr.le.trans ?_
  rw [← image_univ, ← Iio_union_Ici (a := J), image_union, bipolarRate_union Q (hP' _) (hP' _)]
  refine le_min ?_ ?_
  · rw [bipolarRate_eq_klInf_of_setFinite ((finite_Iio J).image P) Q (hP' _), le_klInf_iff]
    rintro _ ⟨j, -, rfl⟩
    exact hr.le.trans_eq (hkl' j).symm
  · refine le_trans ?_ (maxLogGrowth_one_le_bipolarRate Q _)
    rw [maxLogGrowth_one, ← Real.log_exp r, ← ENNReal.log_ofReal_of_pos (Real.exp_pos r)]
    refine log_le_maxEPower_of_forall_measure_le hN ?_
    rintro _ ⟨j, hj, rfl⟩
    refine (hPN j).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos r), ← Real.exp_neg]
    gcongr
    linarith [hJ j hj]

/-! ### The null -/

/-- If `0 ≤ δ n → 0`, the numbers `η n ≥ 0` with `cosh (η n) = exp (δ n)` tend to `0`. -/
private lemma tendsto_arcosh_exp {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ arcosh (exp (δ n))) atTop (𝓝 0) := by
  have h := (Real.continuousOn_arcosh 1 self_mem_Ici).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨by simpa using hδ.rexp, .of_forall fun n ↦ Real.one_le_exp (hδ0 n)⟩)
  rwa [Real.arcosh_zero] at h

/-- **The null.** Let `0 ≤ δ n ≤ d` with `δ n → 0`. There are laws `P j` at relative entropy `d`
from `Q`, with uniformly bounded log-likelihood ratios that tend uniformly to `d`, such that the
bipolar rate against the null `{P j | j}` is `d` and, for every `n`, this null dominates `Q` at the
scale `n` with the exponent `d - δ n`. -/
private lemma exists_null [StandardBorelSpace 𝓧] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] (hd : 0 ≤ d) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n) (hδd : ∀ n, δ n ≤ d)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ P : ℕ → Measure 𝓧, (∀ j, IsProbabilityMeasure (P j)) ∧
      (∀ j, klDiv Q (P j) = ENNReal.ofReal d) ∧ bipolarRate Q (range P) = d ∧
      (∃ C : ℝ, ∀ j, ∀ᵐ x ∂Q, |llr Q (P j) x| ≤ C) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ᵐ x ∂Q, |llr Q (P j) x - d| ≤ ε) ∧
      ∀ n, IsDominatedAtScale Q (range P) n (d - δ n) := by
  obtain ⟨w, hw, hww⟩ := exists_isFairSign Q
  obtain ⟨x₀⟩ := Q.nonempty_of_neZero
  have hx₀ : Q {x₀} = 0 := measure_singleton x₀
  have hδ1 (n : ℕ) : 1 ≤ exp (δ n) := Real.one_le_exp (hδ0 n)
  -- the law `j` has the parameter of the scale `Nat.log 16 j`
  set η : ℕ → ℝ := fun n ↦ arcosh (exp (δ n))
  have hη0 (n : ℕ) : 0 ≤ η n := Real.arcosh_nonneg (hδ1 n)
  have hη (n : ℕ) : exp (-d) * cosh (η n) = exp (δ n - d) := by
    rw [Real.cosh_arcosh (hδ1 n), ← Real.exp_add, neg_add_eq_sub]
  have hη1 (n : ℕ) : exp (-d) * cosh (η n) ≤ 1 := by
    rw [hη, Real.exp_le_one_iff]
    linarith [hδd n]
  have hlog : Tendsto (Nat.log 16) atTop atTop := tendsto_atTop.2 fun n ↦
    (eventually_ge_atTop (16 ^ n)).mono fun j hj ↦ Nat.le_log_of_pow_le (by norm_num) hj
  set P : ℕ → Measure 𝓧 := fun j ↦ signLaw Q x₀ d (η (Nat.log 16 j)) (w j)
  have hP (j : ℕ) : IsProbabilityMeasure (P j) := isProbabilityMeasure_signLaw x₀ (hw j) (hη1 _)
  have hkl (j : ℕ) : klDiv Q (P j) = ENNReal.ofReal d := klDiv_signLaw hx₀ (hw j) (hη1 _)
  have hllr (j : ℕ) : ∀ᵐ x ∂Q, |llr Q (P j) x - d| ≤ η (Nat.log 16 j) := by
    filter_upwards [(ac_signLaw_and_llr_ae_eq hx₀ (hw j) d (η (Nat.log 16 j))).2] with x hx
    rw [hx, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (hη0 _)]
    exact mul_le_of_le_one_right (hη0 _) ((hw j).abs_le_one x)
  refine ⟨P, hP, hkl, ?_, ⟨arcosh (exp d) + d, fun j ↦ ?_⟩, fun ε hε ↦ ?_, fun n t ↦ ?_⟩
  · refine bipolarRate_range_eq hP hd hkl (N := {x₀}ᶜ) (by rwa [compl_compl]) (hδ.comp hlog)
      fun j ↦ ?_
    exact (signLaw_compl_singleton_le x₀ (hw j) d _).trans_eq (by rw [hη, Function.comp_apply])
  · filter_upwards [hllr j] with x hx
    have h := abs_sub_abs_le_abs_sub (llr Q (P j) x) d
    have h' : η (Nat.log 16 j) ≤ arcosh (exp d) :=
      (Real.arcosh_le_arcosh (Real.exp_pos _) (Real.exp_pos _)).2 (Real.exp_le_exp.2 (hδd _))
    rw [abs_of_nonneg hd] at h
    linarith
  · filter_upwards [((tendsto_arcosh_exp hδ0 hδ).comp hlog).eventually_le_const hε] with j hj
    filter_upwards [hllr j] with x hx using hx.trans hj
  · -- the laws `16 ^ n + l`, for `l < 16 ^ n`, have the same parameter
    have hl (l : Fin (16 ^ n)) : Nat.log 16 (16 ^ n + l) = n :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by have := l.isLt; rw [pow_succ]; omega)
    obtain ⟨B, hB, hBc, R, hR, hle⟩ := exists_restrict_pi_le_smul (Q := Q) (S := range P)
      (x₀ := x₀) (d := d) (η := η n) (w := fun l : Fin (16 ^ n) ↦ w (16 ^ n + l))
      (fun l ↦ hw _) (fun l k hlk ↦ hww _ _ (by simpa [Fin.ext_iff] using hlk))
      (fun l ↦ ⟨16 ^ n + l, by simp only [P, hl]⟩) (hη1 n) t
    refine ⟨B, hB, by simpa using hBc, R, hR, hle.trans_eq ?_⟩
    rw [hη, ← Real.exp_natCast_mul, div_eq_mul_inv, ← Real.exp_neg, ← mul_neg, neg_sub]

/-! ### The choice of the parameters -/

/-- `√n → ∞` along the natural numbers. -/
private lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- For `ε n → 0` and `d > 0`, some sequence `δ n ∈ [0, d / 2]` tends to `0` and is such that both
`δ n` and `δ n / d` exceed `ε n` by at least `1 / √n`, for large `n`. -/
private lemma exists_inv_sqrt_le_sub (hd : 0 < d) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ (∀ n, δ n ≤ d / 2) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ ≤ δ n - ε n ∧ (√(n : ℝ))⁻¹ ≤ δ n / d - ε n := by
  set u : ℕ → ℝ := fun n ↦ |ε n| + (√(n : ℝ))⁻¹
  have hu0 (n : ℕ) : 0 ≤ u n := by positivity
  have hu : Tendsto (fun n ↦ (1 + d) * u n) atTop (𝓝 0) := by
    simpa using (hε.abs.add (tendsto_sqrt_natCast_atTop.inv_tendsto_atTop)).const_mul (1 + d)
  refine ⟨fun n ↦ min (d / 2) ((1 + d) * u n), fun n ↦ le_min (by positivity) ?_,
    fun n ↦ min_le_left _ _, ?_, ?_⟩
  · have := hu0 n
    positivity
  · simpa [(half_pos hd).le] using (tendsto_const_nhds (x := d / 2)).min hu
  · filter_upwards [hu.eventually_le_const (half_pos hd)] with n hn
    have h1 : (√(n : ℝ))⁻¹ ≤ u n - ε n := by linarith [le_abs_self (ε n)]
    have h2 : (1 + d) * u n / d = u n + u n / d := by field_simp; ring
    rw [min_eq_right hn, h2]
    exact ⟨by linarith [mul_nonneg hd.le (hu0 n)], by linarith [div_nonneg (hu0 n) hd.le]⟩

/-- If `s ≤ δ / d - ε` and `K ≤ (b / d) * s`, then `(b / d) * (1 + ε) ≤ b / (d - δ) - K`. -/
private lemma div_mul_one_add_le {b δ ε s K : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (hδd : δ < d)
    (hs : s ≤ δ / d - ε) (hK : K ≤ b / d * s) : b / d * (1 + ε) ≤ b / (d - δ) - K := by
  have h1 : b / d * (1 + δ / d) ≤ b / (d - δ) := by
    rw [le_div_iff₀ (sub_pos.2 hδd)]
    calc b / d * (1 + δ / d) * (d - δ) = b * (1 - (δ / d) ^ 2) := by field_simp; ring
    _ ≤ b := mul_le_of_le_one_right hb (by linarith [sq_nonneg (δ / d)])
  have h2 : b / d * s ≤ b / d * (δ / d - ε) := by gcongr
  linarith

/-- The domination at every scale `n` with the exponent `d - δ n` bounds the largest e-power of `n`
observations by `n * (d - ε n)`, if `δ n` exceeds `ε n` by at least `1 / √n`. -/
private lemma eventually_maxLogGrowth_le [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)}
    {δ ε : ℕ → ℝ} (h : ∀ n, IsDominatedAtScale Q S n (d - δ n)) (hδd : ∀ n, δ n ≤ d)
    (hδε : ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ ≤ δ n - ε n) {P : Measure 𝓧}
    (hP : P ∈ S) {C : ℝ} (hPQ : Q ≤ ENNReal.ofReal (exp C) • P) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, maxLogGrowth Q S n ≤ ((n * (d - ε n) : ℝ) : EReal) := by
  filter_upwards [hδε, tendsto_sqrt_natCast_atTop.eventually_ge_atTop (2 * log 2 + 4 * C)]
    with n hn hn'
  refine ((h n).maxLogGrowth_le (sub_nonneg.2 (hδd n)) hC hP hPQ).trans (EReal.coe_le_coe ?_)
  have h1 : √(n : ℝ) ≤ n * (δ n - ε n) := by
    calc √(n : ℝ) = n * (√(n : ℝ))⁻¹ := by rw [← div_eq_mul_inv, Real.div_sqrt]
    _ ≤ n * (δ n - ε n) := by gcongr
  linarith

/-- The domination at every scale `n` with the exponent `d - δ n ≥ d / 2` shows that the tests of
level `exp (-b)` make at least `(b / d) * (1 + ε ⌈b / d⌉)` observations in expectation, if `δ n / d`
exceeds `ε n` by at least `1 / √n`. -/
private lemma eventually_le_minRandSampleSize [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hd : 0 < d) {δ ε : ℕ → ℝ}
    (h : ∀ n, IsDominatedAtScale Q S n (d - δ n)) (hδd : ∀ n, δ n ≤ d / 2)
    (hδε : ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ ≤ δ n / d - ε n) :
    ∀ᶠ b : ℝ in atTop, ENNReal.ofReal (b / d * (1 + ε ⌈b / d⌉₊)) ≤
      minRandSampleSize Q S (ENNReal.ofReal (exp (-b))) := by
  have hceil : Tendsto (fun b : ℝ ↦ ⌈b / d⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_div_const hd)
  filter_upwards [hceil.eventually hδε, eventually_ge_atTop d, (tendsto_sqrt_natCast_atTop.comp
    hceil).eventually_ge_atTop (2 * (2 * (1 + 2 / d) + 4))] with b hb hbd hb'
  have hb0 : 0 ≤ b := hd.le.trans hbd
  set n := ⌈b / d⌉₊
  have hr : d / 2 ≤ d - δ n := by linarith [hδd n]
  have hr0 : 0 < d - δ n := (half_pos hd).trans_le hr
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    ((h n).ofReal_le_minRandSampleSize hS hr0 hb0 (Nat.ceil_le.2 ?_))
  · refine div_mul_one_add_le hd hb0 (sub_pos.1 hr0) hb ?_
    have hn : n / 2 ≤ b / d := by
      linarith [Nat.ceil_lt_add_one (div_nonneg hb0 hd.le), (one_le_div hd).2 hbd]
    have h1 : 1 / (d - δ n) ≤ 2 / d := by rw [div_le_div_iff₀ hr0 hd]; linarith
    have h2 : √(n : ℝ) / 2 ≤ b / d * (√(n : ℝ))⁻¹ := by
      calc √(n : ℝ) / 2 = n / 2 * (√(n : ℝ))⁻¹ := by
            rw [div_mul_eq_mul_div, ← div_eq_mul_inv, Real.div_sqrt]
      _ ≤ b / d * (√(n : ℝ))⁻¹ := by gcongr ?_ * _
    rw [Function.comp_apply] at hb'
    linarith
  · calc b / (d - δ n) ≤ b / (d / 2) := by gcongr
    _ = 2 * (b / d) := by field_simp
    _ ≤ 2 * n := by gcongr; exact Nat.le_ceil _
    _ = (2 * n : ℕ) := by push_cast; rfl

/-! ### The example -/

/-- **Second-order terms of every order below `n`** [EVR26, Note 60, Theorem 12]. Let `Q` be a
probability measure without atoms on a standard Borel space, for instance the uniform law on
`[0, 1]`, let `d > 0`, and let `ε n → 0`, at any speed. There is a null `{P j | j : ℕ}` of
probability measures, all at relative entropy `d` from `Q`, such that:
* the bipolar rate of `Q` against the null is `d`;
* the log-likelihood ratios `llr Q (P j)` are `Q`-almost surely bounded by one constant, and tend to
  `d` as `j → ∞`, uniformly outside `Q`-null sets;
* for large `n`, the largest expected logarithm `a n = maxLogGrowth Q {P j | j} n` of an e-variable
  of `n` observations is at most `n * (d - ε n)`, that is, `n * d - a n ≥ n * ε n`;
* for large `b`, the sequential tests of level `exp (-b)` make at least
  `(b / d) * (1 + ε ⌈b / d⌉)` observations in expectation, also if they read a uniform variable
  known at the start. By `minRandSampleSize_le_minSampleSize`, this bounds `minSampleSize` too.

For every null of probability measures against which the bipolar rate is `d`, `n * d - a n = o(n)`
and the smallest expected number of observations at the level `exp (-b)` is `(b / d) * (1 + o(1))`.
So no speed of convergence holds for all nulls, even at a constant relative entropy. -/
theorem exists_countable_null_maxLogGrowth_le_mul_sub [StandardBorelSpace 𝓧] (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] [NullSingletonClass Q] (hd : 0 < d) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ P : ℕ → Measure 𝓧, (∀ j, IsProbabilityMeasure (P j)) ∧
      (∀ j, klDiv Q (P j) = ENNReal.ofReal d) ∧ bipolarRate Q (range P) = d ∧
      (∃ C : ℝ, ∀ j, ∀ᵐ x ∂Q, |llr Q (P j) x| ≤ C) ∧
      (∀ δ > 0, ∀ᶠ j in atTop, ∀ᵐ x ∂Q, |llr Q (P j) x - d| ≤ δ) ∧
      (∀ᶠ n : ℕ in atTop, maxLogGrowth Q (range P) n ≤ ((n * (d - ε n) : ℝ) : EReal)) ∧
      ∀ᶠ b : ℝ in atTop, ENNReal.ofReal (b / d * (1 + ε ⌈b / d⌉₊)) ≤
        minRandSampleSize Q (range P) (ENNReal.ofReal (exp (-b))) := by
  obtain ⟨δ, hδ0, hδd, hδ, hδε⟩ := exists_inv_sqrt_le_sub hd hε
  have hδd' (n : ℕ) : δ n ≤ d := (hδd n).trans (half_le_self hd.le)
  obtain ⟨P, hP, hkl, hrate, ⟨C, hC⟩, hlim, hdom⟩ := exists_null Q hd.le hδ0 hδd' hδ
  have hPQ : Q ≤ ENNReal.ofReal (exp |C|) • P 0 := by
    have hac : Q ≪ P 0 := by
      by_contra h
      simpa [klDiv_of_not_ac h] using hkl 0
    refine le_of_eq_of_le (Measure.restrict_eq_self_of_ae_mem ?_).symm
      (restrict_setOf_llr_le_le_smul hac |C|)
    filter_upwards [hC 0] with x hx using (le_abs_self _).trans (hx.trans (le_abs_self C))
  exact ⟨P, hP, hkl, hrate, ⟨C, hC⟩, hlim, eventually_maxLogGrowth_le hdom hδd'
    (hδε.mono fun _ ↦ And.left) (mem_range_self 0) hPQ (abs_nonneg C),
    eventually_le_minRandSampleSize (by rintro _ ⟨j, rfl⟩; exact hP j) hd hdom hδd
      (hδε.mono fun _ ↦ And.right)⟩

end ProbabilityTheory
