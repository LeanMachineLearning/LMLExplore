/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Cond
public import LMLExplore.InformationTheory.KullbackLeibler.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.Moments.Variance
public import Statlib.Divergence.KullbackLeibler.Basic
public import Statlib.EValues.RIPr
public import Statlib.ForMathlib.MeasureTheory.Integral.Pi
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.Real
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.StrongLaw

/-!
# Empirical averages of functions under product laws

For measurable functions `f i` on `𝓧` and `m` observations `x : Fin m → 𝓧`, this file bounds the
probability, under an i.i.d. law `P ^ m`, that the empirical averages `(∑ j, f i (x j)) / m` lie
within `ε` of given values `a i`, from both sides.

* From above, for countably many `f i`, neither bounded nor `P`-integrable in general, by a
  Sanov-type bound with blocks of length one: if every probability measure `R` that integrates the
  `f i` with `|∫ f i dR - a i| ≤ ε` is at relative entropy at least `c` from `P`, the probability
  is at most `exp (- m c)`. This is Csiszár's argument for Sanov's upper bound on a convex set
  [Csi84]: condition `P ^ m` on the event, whose relative entropy to `P ^ m` is at most
  `log (1 / P ^ m (A))` (`InformationTheory.klDiv_cond_le`), and bound it from below by the
  superadditivity of the relative entropy over the coordinates
  (`InformationTheory.sum_klDiv_map_eval_le`) and its convexity, at the average of the marginals
  of the conditioned law. That average has to integrate the `f i`: the argument is applied to the
  part of the event on which the vectors `(f i (x j))_i` are in a compact set, and the rest of the
  event has an arbitrarily small probability.
* From below, by the weak law of large numbers: for square-integrable `f i` whose means under `P`
  are the `a i`, with Chebyshev's rate; for finitely many integrable `f i` with
  `|∫ f i dQ - a i| < ε`, in the limit, from the strong law.

## Main statements

* `ProbabilityTheory.ofReal_exp_mul_measure_pi_le_one`: the Sanov-type bound for countably many
  measurable functions, `exp (m c) * P ^ m (A) ≤ 1` for a real `c`;
  `ProbabilityTheory.measure_pi_forall_abs_sum_div_sub_le_le_exp`: the bound
  `P ^ m (A) ≤ exp (- m c)` for an extended real `c`;
  `ProbabilityTheory.ofReal_exp_mul_measure_pi_le_one_of_le_klIntegral`: the first bound for a
  finite measure `P`, with the relative entropy `klIntegral`.
* `ProbabilityTheory.mul_klDiv_sum_smul_map_eval_le`: `m` times the relative entropy from the
  average of the marginals of a law on `Fin m → 𝓧` is at most the sum of the relative entropies
  of the marginals.
* `ProbabilityTheory.measure_pi_lt_abs_sum_div_sub_le`: the weak law of large numbers for a
  square-integrable function `g`, `P ^ m (|(∑ j, g (x j)) / m - mean| > ε) ≤ Var[g] / (m ε ^ 2)`.
* `ProbabilityTheory.one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le`: the weak law of
  large numbers for finitely many square-integrable functions at once.
* `ProbabilityTheory.one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le_of_abs_sub_le`: the
  same around values within `δ' < δ` of the means.
* `ProbabilityTheory.tendsto_measure_pi_forall_abs_sum_div_sub_le`: the weak law of large numbers
  for finitely many integrable functions at once.
* `ProbabilityTheory.tendsto_measure_pi_lt_abs_sum_div_sub`: the weak law of large numbers for an
  integrable function; `ProbabilityTheory.tendsto_measure_pi_mul_lt_sum` is its one-sided form,
  `Q ^ m (∑ j, g (x j) > m r) → 0` for `r > ∫ g dQ`.

## Implementation notes

The Sanov-type bound and the weak law for an integrable function are adapted from
`EValuesResearch/Results/DesignTestFunctionsAux.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. There the functions are
`P`-integrable.

The bound for a finite measure `P ≠ 0` is the one for the probability measure `P' = P / p`, where
`p = P univ`: the level `c` becomes `c + log p`, since `klIntegral R P = klDiv R P' - log p`, and
the factor `p ^ m` of `P ^ m = p ^ m • P' ^ m` cancels the shift.

## References

* [Csi84] I. Csiszár, *Sanov property, generalized I-projection and a conditional limit theorem*,
  Ann. Probab. 12 (1984), 768–793.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Proposition 8.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- The tuples whose empirical averages of countably many measurable functions `f i` are within
`ε` of the `a i` form a measurable set. -/
lemma measurableSet_setOf_forall_abs_sum_div_sub_le {ι : Type*} [Countable ι]
    {f : ι → 𝓧 → ℝ} (hf : ∀ i, Measurable (f i)) (a : ι → ℝ) (ε : ℝ) (m : ℕ) :
    MeasurableSet {x : Fin m → 𝓧 | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (continuous_abs.measurable.comp
    (((Finset.measurable_sum _ fun j _ ↦ (hf i).comp (measurable_pi_apply j)).div_const _).sub_const
      _)) measurable_const

/-- A measurable function `g` bounded by `C` in absolute value, evaluated at one coordinate, is
integrable against every finite measure on `ι → 𝓧`. -/
lemma integrable_comp_eval_of_abs_le {g : 𝓧 → ℝ} (hg : Measurable g) {C : ℝ}
    (hgC : ∀ x, |g x| ≤ C) {ι : Type*} (μ : Measure (ι → 𝓧)) [IsFiniteMeasure μ] (j : ι) :
    Integrable (fun x ↦ g (x j)) μ :=
  .of_bound (hg.comp (measurable_pi_apply j)).aestronglyMeasurable C (.of_forall fun _ ↦ hgC _)

/-! ### The average of the marginals -/

/-- The average of the marginals of a probability measure on `Fin m → 𝓧`, for `m ≠ 0`, is a
probability measure. -/
lemma isProbabilityMeasure_sum_smul_map_eval {m : ℕ} (hm : m ≠ 0) (μ : Measure (Fin m → 𝓧))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j) :=
  ⟨by simp [ENNReal.coe_inv, hm, ENNReal.mul_inv_cancel]⟩

/-- A measurable function that is integrable along every coordinate under a measure `μ` on
`Fin m → 𝓧` is integrable under the average of the marginals of `μ`. -/
lemma integrable_sum_smul_map_eval {m : ℕ} (μ : Measure (Fin m → 𝓧)) {g : 𝓧 → ℝ}
    (hg : Measurable g) (hgμ : ∀ j, Integrable (fun x ↦ g (x j)) μ) :
    Integrable g (∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j) :=
  integrable_finsetSum_measure.2 fun j _ ↦ ((integrable_map_measure hg.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).2 (hgμ j)).smul_measure ENNReal.coe_ne_top

/-- The integral of a measurable function `g`, integrable along every coordinate under `μ`, against
the average of the marginals of `μ` is the integral of the empirical average of `g` against `μ`. -/
lemma integral_sum_smul_map_eval {m : ℕ} (μ : Measure (Fin m → 𝓧)) {g : 𝓧 → ℝ}
    (hg : Measurable g) (hgμ : ∀ j, Integrable (fun x ↦ g (x j)) μ) :
    ∫ x, g x ∂(∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j) =
      ∫ x, (∑ j, g (x j)) / m ∂μ := by
  rw [integral_finsetSum_measure fun j _ ↦ ((integrable_map_measure hg.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).2 (hgμ j)).smul_measure ENNReal.coe_ne_top]
  have hj (j : Fin m) : ∫ x, g x ∂(μ.map fun x ↦ x j) = ∫ x, g (x j) ∂μ :=
    integral_map (measurable_pi_apply j).aemeasurable hg.aestronglyMeasurable
  simp_rw [integral_smul_measure, hj]
  rw [integral_div, integral_finsetSum _ fun j _ ↦ hgμ j]
  simp [div_eq_inv_mul, Finset.mul_sum]

/-- If the empirical average of a measurable `g`, integrable along every coordinate, is almost
surely within `ε` of `a` under a probability measure `μ` on `Fin m → 𝓧`, then so is the integral
of `g` against the average of the marginals of `μ`. -/
lemma abs_integral_sum_smul_map_eval_sub_le {m : ℕ} (μ : Measure (Fin m → 𝓧))
    [IsProbabilityMeasure μ] {g : 𝓧 → ℝ} (hg : Measurable g)
    (hgμ : ∀ j, Integrable (fun x ↦ g (x j)) μ) {a ε : ℝ}
    (hμ : ∀ᵐ x ∂μ, |(∑ j, g (x j)) / m - a| ≤ ε) :
    |∫ x, g x ∂(∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j) - a| ≤ ε := by
  rw [integral_sum_smul_map_eval μ hg hgμ]
  have hint : Integrable (fun x : Fin m → 𝓧 ↦ (∑ j, g (x j)) / m) μ :=
    (integrable_finsetSum _ fun j _ ↦ hgμ j).div_const _
  have heq : ∫ x, (∑ j, g (x j)) / m ∂μ - a = ∫ x, ((∑ j, g (x j)) / m - a) ∂μ := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans (by simp)
  simpa only [Real.norm_eq_abs] using hμ

/-- **Convexity over the coordinates.** For a finite measure `μ` on `Fin m → 𝓧` and a finite
measure `P` on `𝓧`, `m` times the relative entropy from the average of the marginals of `μ` to `P`
is at most the sum of the relative entropies of the marginals to `P`. -/
lemma mul_klDiv_sum_smul_map_eval_le {m : ℕ} (μ : Measure (Fin m → 𝓧)) [IsFiniteMeasure μ]
    (P : Measure 𝓧) [IsFiniteMeasure P] :
    (m : ℝ≥0∞) * klDiv (∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j) P ≤
      ∑ j, klDiv (μ.map fun x ↦ x j) P := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hw : ∑ _j : Fin m, ((m : ℝ≥0)⁻¹ : ℝ≥0) = 1 := by
    simp [hm]
  calc (m : ℝ≥0∞) * klDiv (∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j) P
  _ ≤ m * ∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (μ.map fun x ↦ x j) P := by
    gcongr
    exact klDiv_sum_smul_left_le hw
  _ = ∑ j, klDiv (μ.map fun x ↦ x j) P := by
    simp [Finset.mul_sum, ← mul_assoc, ENNReal.coe_inv, hm, ENNReal.mul_inv_cancel]

/-! ### The Sanov-type bound -/

/-- The Sanov-type bound for an event `s` on which the empirical averages of the `f i` are within
`ε` of the `a i`, when `P ^ m` conditioned on `s` integrates the `f i` along every coordinate. -/
private lemma ofReal_exp_mul_measure_pi_le_one_of_integrable_cond {ι : Type*} {f : ι → 𝓧 → ℝ}
    (hf : ∀ i, Measurable (f i)) {P : Measure 𝓧} [IsProbabilityMeasure P] {a : ι → ℝ} {ε c : ℝ}
    (hU : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      (∀ i, Integrable (f i) R ∧ |∫ x, f i x ∂R - a i| ≤ ε) → ENNReal.ofReal c ≤ klDiv R P)
    {m : ℕ} (hm : m ≠ 0) {s : Set (Fin m → 𝓧)} (hs : MeasurableSet s)
    (hsa : ∀ x ∈ s, ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε)
    (hsf : ∀ i j, Integrable (fun x ↦ f i (x j)) (Measure.pi fun _ : Fin m ↦ P)[|s]) :
    ENNReal.ofReal (Real.exp (m * c)) * (Measure.pi fun _ : Fin m ↦ P) s ≤ 1 := by
  set Pm := Measure.pi fun _ : Fin m ↦ P
  rcases eq_or_ne (Pm s) 0 with h0 | h0
  · simp [h0]
  -- the law `μ` of `m` observations conditioned on the event, and the average `R` of its marginals
  set μ := Pm[|s]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure h0
  set R := ∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_sum_smul_map_eval hm μ
  have hRU (i : ι) : Integrable (f i) R ∧ |∫ x, f i x ∂R - a i| ≤ ε := by
    refine ⟨integrable_sum_smul_map_eval μ (hf i) (hsf i),
      abs_integral_sum_smul_map_eval_sub_le μ (hf i) (hsf i) ?_⟩
    filter_upwards [ae_cond_mem hs] with x hx
    exact hsa x hx i
  -- `R` satisfies the constraints, so by convexity and superadditivity over the coordinates the
  -- relative entropy from `μ` to `P ^ m` is at least `m c`
  refine ofReal_exp_mul_le_one_of_ofReal_le_klDiv_cond h0 ?_
  calc ENNReal.ofReal (m * c)
  _ ≤ m * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  _ ≤ m * klDiv R P := by
    gcongr
    exact hU R hR hRU
  _ ≤ ∑ j, klDiv (μ.map fun x ↦ x j) P := mul_klDiv_sum_smul_map_eval_le μ P
  _ ≤ klDiv μ Pm := sum_klDiv_map_eval_le (fun _ ↦ P) μ

/-- **Sanov-type bound** [Csi84]. Let `f i`, for `i` in a countable type, be measurable functions.
If every probability measure `R` that integrates the `f i` with `|∫ f i dR - a i| ≤ ε` for every `i`
is at relative entropy at least `c` from `P`, then the probability under `P ^ m` that the empirical
averages of all the `f i` are within `ε` of the `a i` is at most `exp (- m c)`. The functions need
be neither bounded nor `P`-integrable. -/
theorem ofReal_exp_mul_measure_pi_le_one {ι : Type*} [Countable ι]
    {f : ι → 𝓧 → ℝ} (hf : ∀ i, Measurable (f i)) {P : Measure 𝓧} [IsProbabilityMeasure P]
    {a : ι → ℝ} {ε c : ℝ}
    (hU : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      (∀ i, Integrable (f i) R ∧ |∫ x, f i x ∂R - a i| ≤ ε) → ENNReal.ofReal c ≤ klDiv R P)
    (m : ℕ) :
    ENNReal.ofReal (Real.exp (m * c)) *
      (Measure.pi fun _ : Fin m ↦ P) {x | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε} ≤ 1 := by
  set A := {x : Fin m → 𝓧 | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε}
  set Pm := Measure.pi fun _ : Fin m ↦ P
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using prob_le_one
  have hm' : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hA : MeasurableSet A := measurableSet_setOf_forall_abs_sum_div_sub_le hf a ε m
  have hF : Measurable fun x i ↦ f i x := .of_eval hf
  rw [mul_comm, ← ENNReal.le_inv_iff_mul_le]
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  -- the vector of the `f i` leaves a compact set `K` with probability at most `η / m` under `P`
  obtain ⟨K, hK, hKP⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := P.map fun x i ↦ f i x)) (η / m)
    (ENNReal.div_pos (ENNReal.coe_pos.2 hη).ne' (ENNReal.natCast_ne_top m))
  replace hKP := hKP _ rfl
  rw [Measure.map_apply hF hK.measurableSet.compl] at hKP
  -- the part of the event on which the observations are in `K`, where the `f i` are bounded
  set B := {x : Fin m → 𝓧 | ∀ j, (fun i ↦ f i (x j)) ∈ K}
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_forall]
    exact .iInter fun j ↦ (hF.comp (measurable_pi_apply j)) hK.measurableSet
  have hsf (i : ι) (j : Fin m) : Integrable (fun x ↦ f i (x j)) Pm[|A ∩ B] := by
    obtain ⟨C, hC⟩ := (hK.image (continuous_apply i)).isBounded.exists_norm_le
    refine .of_bound ((hf i).comp (measurable_pi_apply j)).aestronglyMeasurable C ?_
    filter_upwards [ae_cond_mem (hA.inter hB)] with x hx
    exact hC _ (Set.mem_image_of_mem _ (hx.2 j))
  have hAB := ofReal_exp_mul_measure_pi_le_one_of_integrable_cond hf hU hm (hA.inter hB)
    (fun x hx ↦ hx.1) hsf
  have hBc : Pm Bᶜ ≤ η := by
    calc Pm Bᶜ
    _ = Pm (⋃ j, (fun x ↦ x j) ⁻¹' ((fun x i ↦ f i x) ⁻¹' Kᶜ)) := by
      congr 1 with x
      simp [B]
    _ ≤ ∑ j, Pm ((fun x ↦ x j) ⁻¹' ((fun x i ↦ f i x) ⁻¹' Kᶜ)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin m, (η : ℝ≥0∞) / m := Finset.sum_le_sum fun j _ ↦
      (Measure.pi_eval_preimage (fun _ ↦ P) j _).trans_le hKP
    _ = η := by simp [ENNReal.mul_div_cancel hm' (ENNReal.natCast_ne_top m)]
  calc Pm A
  _ ≤ Pm (A ∩ B) + Pm Bᶜ := by
    refine (measure_le_inter_add_sdiff Pm A B).trans ?_
    gcongr
    exact Set.sdiff_subset_compl A B
  _ ≤ (ENNReal.ofReal (Real.exp (m * c)))⁻¹ + η := by
    gcongr
    rwa [ENNReal.le_inv_iff_mul_le, mul_comm]

/-- **Sanov-type bound, with an extended exponent** [Csi84]. Let `f i`, for `i` in a countable type,
be measurable functions, and `c : EReal`. If every probability measure `R` that integrates the
`f i` with `|∫ f i dR - a i| ≤ ε` for every `i` is at relative entropy at least `c` from `P`, then
the probability under `P ^ m` that the empirical averages of all the `f i` are within `ε` of the
`a i` is at most `exp (- m c)`: it vanishes for `c = ⊤` and `m ≠ 0`. -/
theorem measure_pi_forall_abs_sum_div_sub_le_le_exp {ι : Type*} [Countable ι]
    {f : ι → 𝓧 → ℝ} (hf : ∀ i, Measurable (f i)) {P : Measure 𝓧} [IsProbabilityMeasure P]
    {a : ι → ℝ} {ε : ℝ} {c : EReal}
    (hU : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      (∀ i, Integrable (f i) R ∧ |∫ x, f i x ∂R - a i| ≤ ε) → c ≤ klDiv R P) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ P) {x | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε} ≤
      EReal.exp (-(m * c)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using prob_le_one
  have hm' : (0 : EReal) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  -- in logarithmic form, `c ≤ log (1 / P ^ m (A)) / m`, which is proved at every real `b < c`
  rw [← ENNReal.log_le_log_iff, EReal.log_exp, EReal.le_neg, mul_comm,
    ← EReal.le_div_iff_mul_le hm' (EReal.natCast_ne_top m)]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun b hb ↦ ?_
  have h := ofReal_exp_mul_measure_pi_le_one hf (P := P) (a := a) (ε := ε) (c := b)
    (fun R hR hRf ↦ ?_) m
  · rw [← ENNReal.le_inv_iff_mul_le, ← ENNReal.log_le_log_iff, ENNReal.log_ofReal_exp,
      ENNReal.log_inv] at h
    rw [EReal.le_div_iff_mul_le hm' (EReal.natCast_ne_top m)]
    simpa [mul_comm] using h
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
    exact max_le (hb.le.trans (hU R hR hRf)) (EReal.coe_ennreal_nonneg _)

/-- **Sanov-type bound for a finite measure** [Csi84]. Let `f i`, for `i` in a countable type, be
measurable functions, and `P` a finite measure. If every probability measure `R` that integrates the
`f i` with `|∫ f i dR - a i| ≤ ε` for every `i` has `c ≤ klIntegral R P`, then the measure under
`P ^ m` of the event that the empirical averages of all the `f i` are within `ε` of the `a i` is at
most `exp (- m c)`. The functions need be neither bounded nor `P`-integrable. -/
theorem ofReal_exp_mul_measure_pi_le_one_of_le_klIntegral {ι : Type*} [Countable ι]
    {f : ι → 𝓧 → ℝ} (hf : ∀ i, Measurable (f i)) {P : Measure 𝓧} [IsFiniteMeasure P]
    {a : ι → ℝ} {ε c : ℝ}
    (hU : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      (∀ i, Integrable (f i) R ∧ |∫ x, f i x ∂R - a i| ≤ ε) → (c : EReal) ≤ klIntegral R P)
    (m : ℕ) :
    ENNReal.ofReal (Real.exp (m * c)) *
      (Measure.pi fun _ : Fin m ↦ P) {x | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε} ≤ 1 := by
  rcases eq_or_ne P 0 with rfl | hP0
  · rcases m.eq_zero_or_pos with rfl | hm
    · simp [prob_le_one]
    · rw [Measure.pi_eq_zero_of_eq_zero (k := (⟨0, hm⟩ : Fin m)) rfl]
      simp
  have : NeZero P := ⟨hP0⟩
  -- `P = p • P'` for a probability measure `P'`, and `klIntegral R P = klDiv R P' - log p`
  set p := P.real Set.univ
  have hp : 0 < p := measureReal_univ_pos
  set P' := (P Set.univ)⁻¹ • P
  have hP' : IsProbabilityMeasure P' := isProbabilityMeasureSMul
  have hPP' : P = ENNReal.ofReal p • P' := by
    rw [ofReal_measureReal, smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _),
      one_smul]
  have hkl (R : Measure 𝓧) (hR : IsProbabilityMeasure R) :
      klIntegral R P = klDiv R P' - (Real.log p : EReal) := by
    rw [hPP', klIntegral_smul_right (by simpa using hp) ENNReal.ofReal_ne_top,
      klIntegral_eq_klDiv (by simp)]
    simp [hp.le]
  -- the bound for `P'` at the level `c + log p`
  have h := ofReal_exp_mul_measure_pi_le_one (P := P') (a := a) (ε := ε) (c := c + Real.log p) hf
    (fun R hR hRf ↦ ?_) m
  · have hpi : (Measure.pi fun _ : Fin m ↦ P) =
        ENNReal.ofReal (p ^ m) • Measure.pi fun _ : Fin m ↦ P' := by
      rw [hPP', Measure.pi_smul_of_ne_top fun _ ↦ ENNReal.ofReal_ne_top]
      simp [ENNReal.ofReal_pow hp.le]
    have hexp : Real.exp (m * (c + Real.log p)) = Real.exp (m * c) * p ^ m := by
      simp [mul_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hp]
    simpa [hpi, hexp, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc] using h
  · have h := hU R hR hRf
    rw [hkl R hR, EReal.le_sub_iff_add_le (by simp) (by simp), ← EReal.coe_add] at h
    simpa [-EReal.coe_add] using EReal.toENNReal_le_toENNReal h

/-! ### The weak law of large numbers -/

/-- **Weak law of large numbers**, by Chebyshev's inequality: the probability that the empirical
average of a square-integrable function `g` deviates by more than `ε` from its mean is at most
`Var[g; Q] / (m ε ^ 2)`. -/
lemma measure_pi_lt_abs_sum_div_sub_le {g : 𝓧 → ℝ} {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hg : MemLp g 2 Q) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : m ≠ 0) :
    (Measure.pi fun _ : Fin m ↦ Q) {x | ε < |(∑ j, g (x j)) / m - ∫ y, g y ∂Q|} ≤
      ENNReal.ofReal (Var[g; Q] / (m * ε ^ 2)) := by
  set Qm := Measure.pi fun _ : Fin m ↦ Q
  set X : (Fin m → 𝓧) → ℝ := ∑ j : Fin m, fun x ↦ g (x j) with hX_def
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hgL (j : Fin m) : MemLp (fun x : Fin m → 𝓧 ↦ g (x j)) 2 Qm :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ Q) j)
  have hXL : MemLp X 2 Qm := memLp_finsetSum' _ fun j _ ↦ hgL j
  have hEX : ∫ x, X x ∂Qm = m * ∫ y, g y ∂Q := by
    have hj (j : Fin m) : ∫ x, g (x j) ∂Qm = ∫ y, g y ∂Q := by
      have h := (measurePreserving_eval (fun _ : Fin m ↦ Q) j).map_eq
      rw [← integral_map (measurable_pi_apply j).aemeasurable (h ▸ hg.aestronglyMeasurable), h]
    simp [X, integral_finsetSum _ fun j _ ↦ (hgL j).integrable one_le_two, hj]
  have hVar : Var[X; Qm] = m * Var[g; Q] := by
    rw [hX_def, variance_sum_pi (μ := fun _ : Fin m ↦ Q) (X := fun _ ↦ g) fun _ ↦ hg]
    simp
  calc Qm {x | ε < |(∑ j, g (x j)) / m - ∫ y, g y ∂Q|}
  _ ≤ Qm {x | m * ε ≤ |X x - ∫ x, X x ∂Qm|} := by
    refine measure_mono fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have h : (∑ j, g (x j)) / m - ∫ y, g y ∂Q = (X x - ∫ x, X x ∂Qm) / m := by
      rw [hEX, hX_def, Finset.sum_apply]
      field_simp
    rw [h, abs_div, abs_of_pos hm', lt_div_iff₀ hm'] at hx
    linarith
  _ ≤ ENNReal.ofReal (Var[X; Qm] / (m * ε) ^ 2) :=
    meas_ge_le_variance_div_sq hXL (by positivity)
  _ = ENNReal.ofReal (Var[g; Q] / (m * ε ^ 2)) := by
    rw [hVar]
    congr 1
    field_simp

/-- **Weak law of large numbers** for finitely many square-integrable functions `f i`: with
probability at least `1 - (∑ i, Var[f i; Q] / ε ^ 2) / m` under `Q ^ m`, the empirical averages of
all the `f i` are within `ε` of their means. -/
lemma one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le {k : ℕ} {f : Fin k → 𝓧 → ℝ}
    {Q : Measure 𝓧} [IsProbabilityMeasure Q] (hf : ∀ i, MemLp (f i) 2 Q) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : m ≠ 0) :
    1 - (∑ i, Var[f i; Q] / ε ^ 2) / m ≤
      (Measure.pi fun _ : Fin m ↦ Q).real
        {x | ∀ i, |(∑ j, f i (x j)) / m - ∫ y, f i y ∂Q| ≤ ε} := by
  set Qm := Measure.pi fun _ : Fin m ↦ Q
  set A := {x : Fin m → 𝓧 | ∀ i, |(∑ j, f i (x j)) / m - ∫ y, f i y ∂Q| ≤ ε}
  have hcompl : Aᶜ = ⋃ i, {x : Fin m → 𝓧 | ε < |(∑ j, f i (x j)) / m - ∫ y, f i y ∂Q|} := by
    ext x
    simp [A]
  have hle : Qm Aᶜ ≤ ENNReal.ofReal ((∑ i, Var[f i; Q] / ε ^ 2) / m) := by
    rw [hcompl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ i, Qm {x : Fin m → 𝓧 | ε < |(∑ j, f i (x j)) / m - ∫ y, f i y ∂Q|}
    _ ≤ ∑ i, ENNReal.ofReal (Var[f i; Q] / (m * ε ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ measure_pi_lt_abs_sum_div_sub_le (hf i) hε hm
    _ = ENNReal.ofReal ((∑ i, Var[f i; Q] / ε ^ 2) / m) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        div_nonneg (variance_nonneg _ _) (by positivity)]
      congr 1
      simp only [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
  exact LMLExplore.one_sub_le_measureReal_of_measure_compl_le
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ div_nonneg (variance_nonneg _ _) (by positivity))
      (Nat.cast_nonneg _)) hle

/-- **Weak law of large numbers around nearby means.** If the means under `Q` of finitely many
square-integrable functions `f i` are within `δ'` of the `a i`, with `δ' < δ`, then with
probability at least `1 - (∑ i, Var[f i; Q] / (δ - δ') ^ 2) / m` under `Q ^ m`, the empirical
averages of all the `f i` are within `δ` of the `a i`. -/
lemma one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le_of_abs_sub_le {k : ℕ}
    {f : Fin k → 𝓧 → ℝ} {Q : Measure 𝓧} [IsProbabilityMeasure Q] (hf : ∀ i, MemLp (f i) 2 Q)
    {a : Fin k → ℝ} {δ δ' : ℝ} (hδ' : δ' < δ) (ha : ∀ i, |∫ y, f i y ∂Q - a i| ≤ δ') {m : ℕ}
    (hm : m ≠ 0) :
    1 - (∑ i, Var[f i; Q] / (δ - δ') ^ 2) / m ≤
      (Measure.pi fun _ : Fin m ↦ Q).real {x | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ δ} := by
  refine (one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le hf (sub_pos.2 hδ') hm).trans
    (measureReal_mono (fun x hx i ↦ ?_))
  calc |(∑ j, f i (x j)) / m - a i|
  _ ≤ |(∑ j, f i (x j)) / m - ∫ y, f i y ∂Q| + |∫ y, f i y ∂Q - a i| := abs_sub_le _ _ _
  _ ≤ (δ - δ') + δ' := add_le_add (hx i) (ha i)
  _ = δ := by ring

/-- **Weak law of large numbers** for finitely many integrable functions `f i`: if
`|∫ f i dQ - a i| < ε` for every `i`, the probability under `Q ^ m` that the empirical averages of
all the `f i` are within `ε` of the `a i` tends to `1`. -/
theorem tendsto_measure_pi_forall_abs_sum_div_sub_le {ι : Type*} [Finite ι] {f : ι → 𝓧 → ℝ}
    {Q : Measure 𝓧} [IsProbabilityMeasure Q] (hf : ∀ i, Measurable (f i))
    (hfQ : ∀ i, Integrable (f i) Q) {a : ι → ℝ} {ε : ℝ} (ha : ∀ i, |∫ y, f i y ∂Q - a i| < ε) :
    Tendsto (fun m : ℕ ↦
      (Measure.pi fun _ : Fin m ↦ Q) {x | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε}) atTop (𝓝 1) := by
  -- by the strong law, almost surely, all but finitely many of the events occur
  refine tendsto_measure_pi_one_of_ae_eventually_mem Q
    (measurableSet_setOf_forall_abs_sum_div_sub_le hf a ε) ?_
  have hopen (i : ι) : IsOpen {y : ℝ | |y - a i| < ε} :=
    isOpen_lt (continuous_abs.comp (continuous_sub_right (a i))) continuous_const
  filter_upwards [ae_all_iff.2 fun i ↦ TauCeti.Probability.strong_law_ae_infinitePi Q (hfQ i)]
    with ω hω
  filter_upwards [eventually_all.2 fun i ↦ (hω i).eventually ((hopen i).mem_nhds (ha i))]
    with m hm
  simp only [initSeg_def, smul_eq_mul] at hm ⊢
  intro i
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f i (ω j)) m, div_eq_inv_mul]
  exact (hm i).le

/-- **Weak law of large numbers** for an integrable function: if `|∫ g dQ - q| < ε`, the probability
under `Q ^ m` that the empirical average of `g` is more than `ε` away from `q` tends to `0`. -/
theorem tendsto_measure_pi_lt_abs_sum_div_sub {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    {g : 𝓧 → ℝ} (hg : Measurable g) (hgQ : Integrable g Q) {q ε : ℝ}
    (hq : |∫ y, g y ∂Q - q| < ε) :
    Tendsto (fun m : ℕ ↦ (Measure.pi fun _ : Fin m ↦ Q) {x | ε < |(∑ j, g (x j)) / m - q|})
      atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.sub (a := 1) tendsto_const_nhds
    (tendsto_measure_pi_forall_abs_sum_div_sub_le (fun _ : Unit ↦ hg) (fun _ ↦ hgQ) fun _ ↦ hq)
    (.inl ENNReal.one_ne_top)
  rw [tsub_self] at h
  refine h.congr fun m ↦ ?_
  rw [← prob_compl_eq_one_sub (measurableSet_setOf_forall_abs_sum_div_sub_le (fun _ ↦ hg) _ ε m)]
  congr 1 with x
  simp

/-- **One-sided weak law of large numbers** for an integrable function: if `∫ g dQ < r`, the
probability under `Q ^ m` that the sum of the `g (x j)` exceeds `m r` tends to `0`. -/
theorem tendsto_measure_pi_mul_lt_sum {Q : Measure 𝓧} [IsProbabilityMeasure Q] {g : 𝓧 → ℝ}
    (hg : Measurable g) (hgQ : Integrable g Q) {r : ℝ} (hr : ∫ y, g y ∂Q < r) :
    Tendsto (fun m : ℕ ↦ (Measure.pi fun _ : Fin m ↦ Q) {x | m * r < ∑ j, g (x j)}) atTop
      (𝓝 0) := by
  have h := tendsto_measure_pi_lt_abs_sum_div_sub hg hgQ (q := ∫ y, g y ∂Q)
    (ε := r - ∫ y, g y ∂Q) (by simpa using hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine measure_mono (Set.ofPred_subset_ofPred.2 fun x hx ↦ lt_of_lt_of_le ?_ (le_abs_self _))
  rwa [sub_lt_sub_iff_right, lt_div_iff₀' (Nat.cast_pos.2 hm)]

end ProbabilityTheory
