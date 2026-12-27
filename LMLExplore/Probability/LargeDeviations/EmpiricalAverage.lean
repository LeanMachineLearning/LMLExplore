/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Cond
public import LMLExplore.InformationTheory.KullbackLeibler.Pi
public import Mathlib.Probability.Moments.Variance
public import Statlib.Divergence.KullbackLeibler.Basic
public import Statlib.ForMathlib.MeasureTheory.Integral.Pi
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.ProductMeasure
import TauCeti.Probability.StrongLaw

/-!
# Empirical averages of functions under product laws

For measurable functions `f i` on `𝓧` and `m` observations `x : Fin m → 𝓧`, this file bounds the
probability, under an i.i.d. law `P ^ m`, that the empirical averages `(∑ j, f i (x j)) / m` lie
within `ε` of given values `a i`, from both sides.

* From above, for countably many `P`-integrable `f i`, possibly unbounded, by a Sanov-type bound
  with blocks of length one: if every probability measure `R` that integrates the `f i` with
  `|∫ f i dR - a i| ≤ ε` is at relative entropy at least `c` from `P`, the probability is at most
  `exp (- m c)`. This is Csiszár's argument for Sanov's upper bound on a convex set [Csi84]:
  condition `P ^ m` on the event, whose relative entropy to `P ^ m` is at most
  `log (1 / P ^ m (A))` (`InformationTheory.klDiv_cond_le`), and bound it from below by the
  superadditivity of the relative entropy over the coordinates
  (`InformationTheory.sum_klDiv_map_eval_le`) and its convexity, at the average of the marginals
  of the conditioned law. That average integrates the `f i`, since each marginal of the
  conditioned law is at most `P / P ^ m (A)`, so it satisfies the constraints.
* From below, by the weak law of large numbers: for square-integrable `f i` whose means under `P`
  are the `a i`, with Chebyshev's rate; for an integrable `g` with `|∫ g dQ - q| < ε`, in the limit,
  from the strong law.

## Main statements

* `ProbabilityTheory.ofReal_exp_mul_measure_pi_le_one_of_integrable`: the Sanov-type bound for
  countably many integrable functions.
* `ProbabilityTheory.ofReal_exp_mul_measure_pi_le_one`: the Sanov-type bound for finitely many
  bounded functions, whose constraints need no integrability condition.
* `ProbabilityTheory.mul_klDiv_sum_smul_map_eval_le`: `m` times the relative entropy from the
  average of the marginals of a law on `Fin m → 𝓧` is at most the sum of the relative entropies
  of the marginals.
* `ProbabilityTheory.measure_pi_lt_abs_sum_div_sub_le`: the weak law of large numbers for a
  square-integrable function `g`, `P ^ m (|(∑ j, g (x j)) / m - mean| > ε) ≤ Var[g] / (m ε ^ 2)`.
* `ProbabilityTheory.one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le`: the weak law of
  large numbers for finitely many square-integrable functions at once.
* `ProbabilityTheory.one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le_of_abs_sub_le`: the
  same around values within `δ' < δ` of the means.
* `ProbabilityTheory.tendsto_measure_pi_lt_abs_sum_div_sub`: the weak law of large numbers for an
  integrable function; `ProbabilityTheory.tendsto_measure_pi_mul_lt_sum` is its one-sided form,
  `Q ^ m (∑ j, g (x j) > m r) → 0` for `r > ∫ g dQ`.

## Implementation notes

The bound for integrable functions and the weak law for an integrable function are adapted from
`EValuesResearch/Results/DesignTestFunctionsAux.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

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

/-- **Sanov-type bound** [Csi84]. Let `f i`, for `i` in a countable type, be measurable and
`P`-integrable functions. If every probability measure `R` that integrates the `f i` with
`|∫ f i dR - a i| ≤ ε` for every `i` is at relative entropy at least `c` from `P`, then the
probability under `P ^ m` that the empirical averages of all the `f i` are within `ε` of the `a i`
is at most `exp (- m c)`. The functions need not be bounded. -/
theorem ofReal_exp_mul_measure_pi_le_one_of_integrable {ι : Type*} [Countable ι]
    {f : ι → 𝓧 → ℝ} (hf : ∀ i, Measurable (f i)) {P : Measure 𝓧} [IsProbabilityMeasure P]
    (hfP : ∀ i, Integrable (f i) P) {a : ι → ℝ} {ε c : ℝ}
    (hU : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      (∀ i, Integrable (f i) R ∧ |∫ x, f i x ∂R - a i| ≤ ε) → ENNReal.ofReal c ≤ klDiv R P)
    (m : ℕ) :
    ENNReal.ofReal (Real.exp (m * c)) *
      (Measure.pi fun _ : Fin m ↦ P) {x | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε} ≤ 1 := by
  set A := {x : Fin m → 𝓧 | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε}
  set Pm := Measure.pi fun _ : Fin m ↦ P
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using prob_le_one
  rcases eq_or_ne (Pm A) 0 with h0 | h0
  · simp [h0]
  have hA : MeasurableSet A := measurableSet_setOf_forall_abs_sum_div_sub_le hf a ε m
  -- the law `μ` of `m` observations conditioned on the event, and the average `R` of its marginals
  set μ := Pm[|A]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure h0
  have hfμ (i : ι) (j : Fin m) : Integrable (fun x ↦ f i (x j)) μ :=
    ((measurePreserving_eval (fun _ : Fin m ↦ P) j).integrable_comp_of_integrable (hfP i)).cond A
  set R := ∑ j : Fin m, (((m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map fun x ↦ x j
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_sum_smul_map_eval hm μ
  have hRU (i : ι) : Integrable (f i) R ∧ |∫ x, f i x ∂R - a i| ≤ ε := by
    refine ⟨integrable_sum_smul_map_eval μ (hf i) (hfμ i),
      abs_integral_sum_smul_map_eval_sub_le μ (hf i) (hfμ i) ?_⟩
    filter_upwards [ae_cond_mem hA] with x hx
    exact hx i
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

/-- **Sanov-type bound for bounded functions** [Csi84]. If every law `R` whose integrals of the
bounded measurable functions `f i` are within `ε` of `a i` is at relative entropy at least `c`
from `P`, then the probability under `P ^ m` that the empirical averages of the `f i` are within
`ε` of the `a i` is at most `exp (- m c)`. Bounded functions are integrable under every law, so
this is `ProbabilityTheory.ofReal_exp_mul_measure_pi_le_one_of_integrable`. -/
lemma ofReal_exp_mul_measure_pi_le_one {k : ℕ} {f : Fin k → 𝓧 → ℝ} (hf : ∀ i, Measurable (f i))
    {C : Fin k → ℝ} (hfC : ∀ i x, |f i x| ≤ C i) {a : Fin k → ℝ} {ε c : ℝ}
    {P : Measure 𝓧} [IsProbabilityMeasure P]
    (hU : ∀ R : Measure 𝓧, IsProbabilityMeasure R → (∀ i, |∫ x, f i x ∂R - a i| ≤ ε) →
      ENNReal.ofReal c ≤ klDiv R P) (m : ℕ) :
    ENNReal.ofReal (Real.exp (m * c)) *
      (Measure.pi fun _ : Fin m ↦ P) {x | ∀ i, |(∑ j, f i (x j)) / m - a i| ≤ ε} ≤ 1 :=
  ofReal_exp_mul_measure_pi_le_one_of_integrable hf
    (fun i ↦ .of_bound (hf i).aestronglyMeasurable (C i) (.of_forall (hfC i)))
    (fun R hR hRf ↦ hU R hR fun i ↦ (hRf i).2) m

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
  have h := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ div_nonneg (variance_nonneg _ _) (by positivity))
      (Nat.cast_nonneg _)) hle
  rw [← measureReal_def] at h
  have hu : 1 ≤ Qm.real A + Qm.real Aᶜ := by
    simpa using measureReal_union_le (μ := Qm) A Aᶜ
  linarith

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

/-- **Weak law of large numbers** for an integrable function, from the strong law: if
`|∫ g dQ - q| < ε`, the probability under `Q ^ m` that the empirical average of `g` is more than
`ε` away from `q` tends to `0`. -/
theorem tendsto_measure_pi_lt_abs_sum_div_sub {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    {g : 𝓧 → ℝ} (hg : Measurable g) (hgQ : Integrable g Q) {q ε : ℝ}
    (hq : |∫ y, g y ∂Q - q| < ε) :
    Tendsto (fun m : ℕ ↦ (Measure.pi fun _ : Fin m ↦ Q) {x | ε < |(∑ j, g (x j)) / m - q|})
      atTop (𝓝 0) := by
  refine tendsto_measure_pi_zero_of_ae_eventually_notMem Q
    (fun m ↦ measurableSet_lt measurable_const (by fun_prop)) ?_
  have hopen : IsOpen {y : ℝ | |y - q| < ε} :=
    isOpen_lt (continuous_abs.comp (continuous_sub_right q)) continuous_const
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi Q hgQ] with ω hω
  filter_upwards [hω.eventually (hopen.mem_nhds hq)] with m hm
  simp only [initSeg_def, not_lt, smul_eq_mul] at hm ⊢
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g (ω i)) m, div_eq_inv_mul]
  exact hm.le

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
