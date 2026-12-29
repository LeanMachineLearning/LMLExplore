/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.ConstraintNull.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.EValues.BipolarRate.Convex
import LMLExplore.MeasureTheory.Constructions.Polish.EmbeddingReal
import LMLExplore.MeasureTheory.Measure.Card
import LMLExplore.MeasureTheory.Measure.Regular
import Mathlib.Probability.ConditionalProbability

/-!
# The dual formula fails for uncountably many constraints

For finitely many measurable constraints, bounded by `1`, the smallest relative entropy `klInf Q` to
the null that they generate is the largest e-power
(`ProbabilityTheory.klInf_constraintNull_eq_maxEPower`). This file shows that the formula fails for
uncountably many constraints on a standard Borel space, and for countably many constraints on a set
of reals with the trace of the Borel σ-algebra [EVR26, Note 72, Counterexamples 7 and 9].

## The constraints

A measurable set `V` is null for the alternative `Q`. For `q ≤ 1 / 2` and measurable sets `C γ` and
`T γ`, the null is the set of the probability measures `P` with `P V ≥ q` and `P (T γ) ≤ P (C γ)`
for every `γ`. The predicate `IsPairing Q V C T x v` asks for the following.

* The sets `T γ` are in `V`. The points `v a ∈ V` and `x a ∉ V` are paired: `x a ∈ C γ` whenever
  `v a ∈ T γ`. So the laws `(1 - q) δ_{x a} + q δ_{v a}` are in the null. The points `x a` meet
  every measurable set charged by `Q`, so every e-variable is at most `1 / (1 - q)` almost surely
  under `Q`: the largest e-power is `log (1 / (1 - q))`.
* A finite measure `P` with `P (T γ) ≤ P (C γ)` for every `γ` has `P V ≤ P N` for some `Q`-null set
  `N` disjoint from `V`. So a law of the null has mass at least `2 * q` on a `Q`-null set, and
  `klInf Q` is `log (1 / (1 - 2 * q))`.

For `q = 1 / 4` the two values are `log (4 / 3)` and `log 2`. For `q = 1 / 2` they are `log 2` and
`∞`: every law of the null is singular to `Q`, and so is every mixture of them.

## The points

The points and the sets exist in ZFC. Take points `x a` of the line, indexed by a well-order, that
do not form a Lebesgue null set while the initial segments do
(`MeasureTheory.exists_injective_measure_range_ne_zero_forall_measure_image_Iio_eq_zero`). Let `v a`
be the code, in the Cantor space, of a Borel null set that contains the `x b` for `b ≤ a`
(`MeasureTheory.Measure.exists_measurableSet_prod_forall_measure_eq_zero_subset`). Let `T b` be
the set of the codes of the null sets that do not contain `x b`, and `C b` a Borel null set that
contains the `x a` for `a < b`. If `v a ∈ T b`, then `a < b` and `x a ∈ C b`. By Fubini's theorem,
for a finite measure `μ` on the Cantor space, almost every point `y` of the line is outside of the
null set coded by `μ`-almost every code. As the `x b` do not form a null set, some `x b` is such a
point, and `μ` is carried by `T b`.

## Main definitions

* `ProbabilityTheory.pairingConstraint q V C T`: the constraints `q - 𝟙_V` and
  `𝟙_{T γ} - 𝟙_{C γ}`.
* `ProbabilityTheory.IsPairing Q V C T x v`: the conditions above on the points and the sets.

## Main statements

* `ProbabilityTheory.IsPairing.maxEPower_constraintNull`,
  `ProbabilityTheory.IsPairing.bipolarRate_constraintNull`,
  `ProbabilityTheory.IsPairing.klInf_constraintNull`: the values for these constraints, for
  `q ≤ 1 / 2` and a probability measure `Q`.
* `ProbabilityTheory.exists_isPairing`: such points and sets exist on every uncountable standard
  Borel space.
* `ProbabilityTheory.exists_countable_isPairing`: with countably many sets, they exist on a set of
  reals with the trace of the Borel σ-algebra.
* `ProbabilityTheory.exists_constraintNull_maxEPower_eq_and_klInf_eq`: for `q ≤ 1 / 2`, on every
  uncountable standard Borel space, a set of measurable constraints bounded by `1`, with means at
  most `-(1 - 2 * q) / 4` under one law of their null, for which the largest e-power and the bipolar
  rate are `log (1 / (1 - q))` and `klInf Q` is `log (1 / (1 - 2 * q))`.
* `ProbabilityTheory.exists_countable_constraintNull_maxEPower_eq_and_klInf_eq`: the same values for
  countably many measurable constraints bounded by `1`, on a set of reals.
* `ProbabilityTheory.exists_maxEPower_eq_log_two_forall_mutuallySingular_bind`: on every
  uncountable standard Borel space, a null of largest e-power `log 2` whose mixtures are all
  singular to the alternative.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/InfiniteConstraints/Uncountable.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has them for `q = 1 / 4` on a disjoint
union of two spaces, and builds the last null separately.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {𝓧 A Γ : Type*} {m𝓧 : MeasurableSpace 𝓧} {q : ℝ≥0} {V : Set 𝓧} {C T : Γ → Set 𝓧}
  {x v : A → 𝓧} {P Q R : Measure 𝓧}

/-! ### The constraints -/

/-- The constraints of [EVR26, Note 72, Counterexample 7]: the set `V` has probability at least `q`,
and `T γ` has at most the probability of `C γ`, for every index `γ`. -/
noncomputable def pairingConstraint (q : ℝ≥0) (V : Set 𝓧) (C T : Γ → Set 𝓧) : Option Γ → 𝓧 → ℝ
  | none => fun y ↦ q - V.indicator 1 y
  | some γ => fun y ↦ (T γ).indicator 1 y - (C γ).indicator 1 y

@[simp]
theorem pairingConstraint_none (y : 𝓧) :
    pairingConstraint q V C T none y = q - V.indicator 1 y :=
  (rfl)

@[simp]
theorem pairingConstraint_some (γ : Γ) (y : 𝓧) :
    pairingConstraint q V C T (some γ) y = (T γ).indicator 1 y - (C γ).indicator 1 y :=
  (rfl)

/-- The constraints are measurable when the sets are. -/
theorem measurable_pairingConstraint (hV : MeasurableSet V) (hC : ∀ γ, MeasurableSet (C γ))
    (hT : ∀ γ, MeasurableSet (T γ)) (i : Option Γ) : Measurable (pairingConstraint q V C T i) := by
  cases i with
  | none => exact measurable_const.sub (measurable_one.indicator hV)
  | some γ => exact (measurable_one.indicator (hT γ)).sub (measurable_one.indicator (hC γ))

/-- The constraints are integrable under a finite measure when the sets are measurable. -/
theorem integrable_pairingConstraint [IsFiniteMeasure P] (hV : MeasurableSet V)
    (hC : ∀ γ, MeasurableSet (C γ)) (hT : ∀ γ, MeasurableSet (T γ)) (i : Option Γ) :
    Integrable (pairingConstraint q V C T i) P := by
  have h1 : Integrable (1 : 𝓧 → ℝ) P := integrable_const 1
  cases i with
  | none => exact (integrable_const (q : ℝ)).sub (h1.indicator hV)
  | some γ => exact (h1.indicator (hT γ)).sub (h1.indicator (hC γ))

/-- The constraints are at least `-1`. -/
theorem neg_one_le_pairingConstraint (i : Option Γ) (y : 𝓧) :
    -1 ≤ pairingConstraint q V C T i y := by
  cases i with
  | none =>
    have h : V.indicator (1 : 𝓧 → ℝ) y ≤ 1 := indicator_le_self' (by simp) y
    rw [pairingConstraint_none]
    linarith [q.coe_nonneg]
  | some γ => by_cases h1 : y ∈ T γ <;> by_cases h2 : y ∈ C γ <;> norm_num [h1, h2]

/-- The constraints are bounded by `1` when `q ≤ 1`. -/
theorem abs_pairingConstraint_le_one (hq : q ≤ 1) (i : Option Γ) (y : 𝓧) :
    |pairingConstraint q V C T i y| ≤ 1 := by
  refine abs_le.2 ⟨neg_one_le_pairingConstraint i y, ?_⟩
  cases i with
  | none =>
    rw [pairingConstraint_none]
    exact (sub_le_self _ (indicator_nonneg (by simp) y)).trans (mod_cast hq)
  | some γ => by_cases h1 : y ∈ T γ <;> by_cases h2 : y ∈ C γ <;> norm_num [h1, h2]

/-- The mean of the first constraint under a probability measure, when `V` is measurable. -/
theorem integral_pairingConstraint_none [IsProbabilityMeasure P] (hV : MeasurableSet V) :
    ∫ y, pairingConstraint q V C T none y ∂P = q - P.real V := by
  have hi : Integrable (V.indicator (1 : 𝓧 → ℝ)) P := (integrable_const 1).indicator hV
  simp only [pairingConstraint_none]
  rw [integral_sub (integrable_const _) hi, integral_indicator_one hV]
  simp

/-- The mean of the constraint of index `γ` under a finite measure, when `C γ` and `T γ` are
measurable. -/
theorem integral_pairingConstraint_some [IsFiniteMeasure P] {γ : Γ} (hC : MeasurableSet (C γ))
    (hT : MeasurableSet (T γ)) :
    ∫ y, pairingConstraint q V C T (some γ) y ∂P = P.real (T γ) - P.real (C γ) := by
  have hi : Integrable ((T γ).indicator (1 : 𝓧 → ℝ)) P := (integrable_const 1).indicator hT
  have hj : Integrable ((C γ).indicator (1 : 𝓧 → ℝ)) P := (integrable_const 1).indicator hC
  simp only [pairingConstraint_some]
  rw [integral_sub hi hj, integral_indicator_one hT, integral_indicator_one hC]

/-- **The null of the constraints**, when the sets are measurable: the probability measures `P` with
`P V ≥ q` and `P (T γ) ≤ P (C γ)` for every `γ`. -/
theorem mem_constraintNull_range_pairingConstraint_iff (hV : MeasurableSet V)
    (hC : ∀ γ, MeasurableSet (C γ)) (hT : ∀ γ, MeasurableSet (T γ)) :
    P ∈ constraintNull (range (pairingConstraint q V C T)) ↔
      IsProbabilityMeasure P ∧ q ≤ P V ∧ ∀ γ, P (T γ) ≤ P (C γ) := by
  rw [mem_constraintNull_range_iff]
  refine and_congr_right fun hP ↦ ?_
  simp only [integrable_pairingConstraint hV hC hT, true_and, Option.forall,
    integral_pairingConstraint_none hV, integral_pairingConstraint_some (hC _) (hT _), sub_nonpos,
    measureReal_def, ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)]
  rw [← ENNReal.coe_toReal, ENNReal.toReal_le_toReal ENNReal.coe_ne_top (measure_ne_top P _)]

/-! ### The values for points and sets that are paired -/

/-- Points `x a` and `v a` and sets `V`, `C γ`, `T γ` for which the constraints `pairingConstraint`
have, for `0 < q ≤ 1 / 2`, a gap between the largest e-power and the smallest relative entropy
[EVR26, Note 72, Counterexamples 7 and 9]. -/
structure IsPairing (Q : Measure 𝓧) (V : Set 𝓧) (C T : Γ → Set 𝓧) (x v : A → 𝓧) : Prop where
  /-- The set `V` is measurable. -/
  measurableSet : MeasurableSet V
  /-- The set `V` is null for the alternative. -/
  measure_eq_zero : Q V = 0
  /-- The sets `C γ` are measurable. -/
  measurableSet_left (γ : Γ) : MeasurableSet (C γ)
  /-- The sets `T γ` are measurable. -/
  measurableSet_right (γ : Γ) : MeasurableSet (T γ)
  /-- The sets `T γ` are in `V`. -/
  subset (γ : Γ) : T γ ⊆ V
  /-- The points `v a` are in `V`. -/
  mem (a : A) : v a ∈ V
  /-- The points `x a` are not in `V`. -/
  notMem (a : A) : x a ∉ V
  /-- The point `x a` is in `C γ` whenever `v a` is in `T γ`. -/
  mem_of_mem (γ : Γ) (a : A) : v a ∈ T γ → x a ∈ C γ
  /-- The points `x a` meet every measurable set charged by the alternative. -/
  exists_mem (B : Set 𝓧) : MeasurableSet B → Q B ≠ 0 → ∃ a, x a ∈ B
  /-- A finite measure that satisfies the constraints of indices `γ` gives to `V` at most the mass
  of a set that is null for the alternative and disjoint from `V`. -/
  exists_null (P : Measure 𝓧) : IsFiniteMeasure P → (∀ γ, P (T γ) ≤ P (C γ)) →
    ∃ N, MeasurableSet N ∧ Disjoint V N ∧ Q N = 0 ∧ P V ≤ P N

namespace IsPairing

/-- Laws of the null: a mass `s ≥ q` at each of two paired points, and the rest outside of `V`. -/
private lemma smul_add_smul_dirac_add_smul_dirac_mem (h : IsPairing Q V C T x v)
    [IsProbabilityMeasure R] (hR : R V = 0) {r s : ℝ≥0∞} (hrs : r + s + s = 1) (hqs : q ≤ s)
    (a : A) :
    r • R + s • Measure.dirac (x a) + s • Measure.dirac (v a) ∈
      constraintNull (range (pairingConstraint q V C T)) := by
  refine (mem_constraintNull_range_pairingConstraint_iff h.measurableSet h.measurableSet_left
    h.measurableSet_right).2 ⟨⟨by simpa using hrs⟩, ?_, fun γ ↦ ?_⟩
  · simp [hR, Measure.dirac_apply' _ h.measurableSet, h.mem, h.notMem, hqs]
  · have hγ : R (T γ) = 0 := measure_mono_null (h.subset γ) hR
    have hx : x a ∉ T γ := fun hx ↦ h.notMem a (h.subset γ hx)
    simp only [add_apply, smul_apply, hγ, smul_eq_mul, mul_zero, zero_add,
      Measure.dirac_apply' _ (h.measurableSet_right γ),
      Measure.dirac_apply' _ (h.measurableSet_left γ), indicator_of_notMem hx]
    by_cases hv : v a ∈ T γ
    · simp only [indicator_of_mem hv, indicator_of_mem (h.mem_of_mem γ a hv), Pi.one_apply]
      exact le_add_right le_add_self
    · simp [indicator_of_notMem hv]

/-- Every law of the null has mass at most `1 - 2 * q` on some set that carries the alternative. -/
theorem exists_measure_le (h : IsPairing Q V C T x v)
    (hP : P ∈ constraintNull (range (pairingConstraint q V C T))) :
    ∃ N, Q Nᶜ = 0 ∧ P N ≤ 1 - 2 * q := by
  obtain ⟨hP1, hPV, hPT⟩ := (mem_constraintNull_range_pairingConstraint_iff h.measurableSet
    h.measurableSet_left h.measurableSet_right).1 hP
  obtain ⟨N, hN, hVN, hQN, hPN⟩ := h.exists_null P inferInstance hPT
  refine ⟨(V ∪ N)ᶜ, by rw [compl_compl, measure_union_null_iff]; exact ⟨h.measure_eq_zero, hQN⟩, ?_⟩
  rw [prob_compl_eq_one_sub (h.measurableSet.union hN), measure_union hVN hN, two_mul]
  gcongr
  exact hPV.trans hPN

/-- **The largest e-power** is `log (1 / (1 - q))`, for `q ≤ 1 / 2` and an alternative that is a
probability measure. -/
theorem maxEPower_constraintNull [IsProbabilityMeasure Q] (h : IsPairing Q V C T x v)
    (hq : 2 * q ≤ 1) :
    maxEPower Q (constraintNull (range (pairingConstraint q V C T))) =
      ENNReal.log (1 - q : ℝ≥0∞)⁻¹ := by
  have hq' : (2 * q : ℝ≥0∞) ≤ 1 := mod_cast hq
  refine le_antisymm (maxEPower_le_log_of_forall_inv_le_iSup_measure fun B hB hQB ↦ ?_)
    (log_le_maxEPower_of_forall_measure_le (N := Vᶜ) (by simpa using h.measure_eq_zero)
      fun P hP ↦ ?_)
  · -- the law with masses `1 - q` and `q` at two paired points
    obtain ⟨a, ha⟩ := h.exists_mem B hB hQB
    have hrs : (1 - 2 * q : ℝ≥0∞) + q + q = 1 := by
      rw [add_assoc, ← two_mul, tsub_add_cancel_of_le hq']
    have hP := h.smul_add_smul_dirac_add_smul_dirac_mem (R := Measure.dirac (x a))
      (by simp [Measure.dirac_apply' _ h.measurableSet, h.notMem]) hrs le_rfl a
    refine le_trans ?_ (le_iSup₂ (f := fun P _ ↦ P B) _ hP)
    rw [inv_inv, ← ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hrs]
    simp [Measure.dirac_apply' _ hB, ha]
  · obtain ⟨hP1, hPV, -⟩ := (mem_constraintNull_range_pairingConstraint_iff h.measurableSet
      h.measurableSet_left h.measurableSet_right).1 hP
    rw [inv_inv, prob_compl_eq_one_sub h.measurableSet]
    gcongr

/-- **The bipolar rate** is `log (1 / (1 - q))`, for `q ≤ 1 / 2` and an alternative that is a
probability measure. -/
theorem bipolarRate_constraintNull [IsProbabilityMeasure Q] (h : IsPairing Q V C T x v)
    (hq : 2 * q ≤ 1) :
    bipolarRate Q (constraintNull (range (pairingConstraint q V C T))) =
      ENNReal.log (1 - q : ℝ≥0∞)⁻¹ := by
  rw [bipolarRate_eq_maxEPower_of_convex Q
    (fun P hP ↦ (isProbabilityMeasure_of_mem_constraintNull hP).measure_univ.le)
    (convex_constraintNull _), h.maxEPower_constraintNull hq]

/-- **The smallest relative entropy** is `log (1 / (1 - 2 * q))`, for `q ≤ 1 / 2` and an alternative
that is a probability measure. It is infinite for `q = 1 / 2`. -/
theorem klInf_constraintNull [IsProbabilityMeasure Q] (h : IsPairing Q V C T x v)
    (hq : 2 * q ≤ 1) :
    klInf Q (constraintNull (range (pairingConstraint q V C T))) =
      ENNReal.log (1 - 2 * q : ℝ≥0∞)⁻¹ := by
  have hq' : (2 * q : ℝ≥0∞) ≤ 1 := mod_cast hq
  refine le_antisymm ?_ (log_le_klInf_of_forall_exists_measure_le
    (fun P hP ↦ isFiniteMeasure_of_mem_constraintNull hP) fun P hP ↦ ?_)
  · -- the law `(1 - 2 * q) Q + q δ_{x a} + q δ_{v a}`
    obtain ⟨a, -⟩ := h.exists_mem univ .univ (by simp)
    have hP := h.smul_add_smul_dirac_add_smul_dirac_mem (r := 1 - 2 * q) h.measure_eq_zero
      (by rw [add_assoc, ← two_mul, tsub_add_cancel_of_le hq']) le_rfl a
    have := isFiniteMeasure_of_mem_constraintNull hP
    refine klInf_le_log_of_smul_le hP ?_
    rw [inv_inv, add_assoc]
    exact Measure.le_add_right le_rfl
  · rw [inv_inv]
    exact h.exists_measure_le hP

/-- For `q ≥ 1 / 2`, every law of the null is singular to the alternative. -/
theorem mutuallySingular_of_mem_constraintNull (h : IsPairing Q V C T x v) (hq : 1 ≤ 2 * q)
    (hP : P ∈ constraintNull (range (pairingConstraint q V C T))) : P ⟂ₘ Q := by
  obtain ⟨N, hQN, hPN⟩ := h.exists_measure_le hP
  rw [tsub_eq_zero_of_le (mod_cast hq)] at hPN
  exact .mk (s := N) (t := Nᶜ) (nonpos_iff_eq_zero.1 hPN) hQN (union_compl_self N).ge

/-- For `q ≥ 1 / 2`, every mixture of the laws of the null is singular to the alternative. -/
theorem mutuallySingular_bind (h : IsPairing Q V C T x v) (hq : 1 ≤ 2 * q) {S : Type*}
    {mS : MeasurableSpace S} {κ : S → Measure 𝓧} {π : Measure S} [IsProbabilityMeasure π]
    (hκ : AEMeasurable κ π)
    (hκP : ∀ᵐ t ∂π, κ t ∈ constraintNull (range (pairingConstraint q V C T))) :
    π.bind κ ⟂ₘ Q := by
  refine h.mutuallySingular_of_mem_constraintNull hq (bind_mem_constraintNull hκ
    (forall_mem_range.2 (measurable_pairingConstraint h.measurableSet h.measurableSet_left
      h.measurableSet_right)) (forall_mem_range.2 fun i ↦ ?_) hκP)
  exact ⟨-1, forall_mem_range.2 (neg_one_le_pairingConstraint i)⟩

/-- For `q ≤ 1 / 2`, if one of the points `x a` is in all the sets `C γ`, the constraints have means
at most `-(1 - 2 * q) / 4` under one law of their null. -/
theorem exists_mem_constraintNull_integral_le (h : IsPairing Q V C T x v) (hq : 2 * q ≤ 1) {a : A}
    (ha : ∀ γ, x a ∈ C γ) :
    ∃ P ∈ constraintNull (range (pairingConstraint q V C T)),
      ∀ i, ∫ y, pairingConstraint q V C T i y ∂P ≤ -((1 - 2 * q) / 4) := by
  obtain ⟨r, hr⟩ := exists_add_of_le hq
  have hr' : (1 : ℝ) = 2 * q + r := mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  -- masses `1 - s` and `s` at two paired points, with `s` between `q` and `1 / 2`
  set s : ℝ≥0 := q + r / 4 with hs
  have hs' : (s : ℝ) = q + r / 4 := by simp [hs]
  have hrs : (r / 2 + s + s : ℝ≥0) = 1 := by
    rw [← NNReal.coe_inj]
    push_cast
    linarith
  have hP := h.smul_add_smul_dirac_add_smul_dirac_mem (R := Measure.dirac (x a))
    (r := (r / 2 : ℝ≥0)) (s := s) (by simp [Measure.dirac_apply' _ h.measurableSet, h.notMem])
    (mod_cast hrs) (mod_cast le_self_add) a
  set P := ((r / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x a) + (s : ℝ≥0∞) • Measure.dirac (x a) +
    (s : ℝ≥0∞) • Measure.dirac (v a) with hP_def
  have := isProbabilityMeasure_of_mem_constraintNull hP
  have hP_apply {B : Set 𝓧} (hB : MeasurableSet B) :
      P B = ((r / 2 : ℝ≥0) + s) * B.indicator 1 (x a) + s * B.indicator 1 (v a) := by
    simp only [hP_def, add_apply, smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul, add_mul]
  refine ⟨P, hP, fun i ↦ ?_⟩
  cases i with
  | none =>
    have h1 : P.real V = s := by
      simp [measureReal_def, hP_apply h.measurableSet, h.mem, h.notMem]
    rw [integral_pairingConstraint_none h.measurableSet, h1]
    linarith
  | some γ =>
    have hx : x a ∉ T γ := fun hx ↦ h.notMem a (h.subset γ hx)
    have h1 : P.real (T γ) ≤ s := by
      refine ENNReal.toReal_le_coe_of_le_coe ?_
      rw [hP_apply (h.measurableSet_right γ), indicator_of_notMem hx, mul_zero, zero_add]
      exact mul_le_of_le_one_right' (indicator_le_self' (by simp) _)
    have h2 : (r / 2 + s : ℝ) ≤ P.real (C γ) := by
      have h3 : ((r / 2 + s : ℝ≥0) : ℝ≥0∞) ≤ P (C γ) := by
        rw [hP_apply (h.measurableSet_left γ), indicator_of_mem (ha γ)]
        simp
      rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)]
      refine le_of_eq_of_le ?_ h3
      rw [← ENNReal.ofReal_coe_nnreal]
      simp
    rw [integral_pairingConstraint_some (h.measurableSet_left γ) (h.measurableSet_right γ)]
    linarith

end IsPairing

/-! ### Points and sets that are paired, in ZFC -/

/-- Points of the line and of the Cantor space, and sets indexed by the same type, for the predicate
`IsPairing`. -/
private lemma exists_pairing_real :
    ∃ (Q : Measure ℝ) (A : Type) (a₀ : A) (x : A → ℝ) (v : A → ℕ → Bool) (C : A → Set ℝ)
      (T : A → Set (ℕ → Bool)), IsProbabilityMeasure Q ∧ (∀ b, MeasurableSet (C b)) ∧
      (∀ b, MeasurableSet (T b)) ∧ (∀ b a, v a ∈ T b → x a ∈ C b) ∧ (∀ b, x a₀ ∈ C b) ∧
      (∀ b, Q (C b) = 0) ∧ (∀ μ : Measure (ℕ → Bool), IsFiniteMeasure μ → ∃ b, μ (T b)ᶜ = 0) ∧
      ∀ B, MeasurableSet B → Q B ≠ 0 → ∃ a, x a ∈ B := by
  obtain ⟨A, _, _, x, -, hxI, hx0, hxlt⟩ :=
    exists_injective_measure_range_ne_zero_forall_measure_image_Iio_eq_zero
      (μ := (volume : Measure ℝ)) (s := Icc 0 1) (by simp)
  obtain ⟨H, hH, hH0, hcode⟩ :=
    Measure.exists_measurableSet_prod_forall_measure_eq_zero_subset (volume : Measure ℝ)
  replace hH : MeasurableSet H := OpensMeasurableSpace.borel_le _ hH
  obtain ⟨a₀⟩ : Nonempty A := range_nonempty_iff_nonempty.1 (nonempty_of_measure_ne_zero hx0)
  have hinsert (a b : A) : volume (insert (x a) (x '' Iio b)) = 0 := by
    rw [measure_congr (insert_ae_eq_self _ _)]
    exact hxlt b
  -- the points up to `a` form a null set, and `v a` codes a null set that contains them
  choose v hv using fun a ↦ hcode _ (hinsert a a)
  have hxtop : volume (range x) ≠ ∞ := measure_ne_top_of_subset hxI (by simp)
  let B₀ : Set ℝ := toMeasurable volume (range x)
  have hB₀ : MeasurableSet B₀ := measurableSet_toMeasurable _ _
  refine ⟨volume[|B₀], A, a₀, x, v,
    fun b ↦ toMeasurable volume (insert (x a₀) (x '' Iio b)), fun b ↦ (Prod.mk · (x b)) ⁻¹' Hᶜ,
    cond_isProbabilityMeasure_of_finite (by rwa [measure_toMeasurable])
      (by rwa [measure_toMeasurable]),
    fun b ↦ measurableSet_toMeasurable _ _, fun b ↦ measurable_prodMk_right hH.compl,
    fun b a hab ↦ ?_, fun b ↦ subset_toMeasurable _ _ (mem_insert _ _),
    fun b ↦ cond_absolutelyContinuous (by rw [measure_toMeasurable, hinsert]), fun μ hμ ↦ ?_,
    fun B hB hQB ↦ ?_⟩
  · have hba : a < b := by
      by_contra! h
      refine hab (hv a ?_)
      rcases h.eq_or_lt with rfl | h
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨b, h, rfl⟩
    exact subset_toMeasurable _ _ (mem_insert_of_mem _ ⟨a, hba, rfl⟩)
  · -- Fubini's theorem: almost every `y` is outside of the null set coded by almost every `c`
    have hH1 : ∀ᵐ y : ℝ, ∀ᵐ c ∂μ, (c, y) ∉ H :=
      (Measure.ae_ae_comm (p := fun c y ↦ (c, y) ∉ H) hH.compl).1
        (ae_of_all _ fun c ↦ measure_eq_zero_iff_ae_notMem.1 (hH0 c))
    by_contra! h
    refine hx0 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hH1] with y hy
    rintro ⟨a, rfl⟩
    exact h a (by simpa [measure_eq_zero_iff_ae_notMem] using hy)
  · rw [cond_apply hB₀] at hQB
    have h := right_ne_zero_of_mul hQB
    rw [Measure.measure_toMeasurable_inter hB hxtop] at h
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := nonempty_of_measure_ne_zero h
    exact ⟨a, ha⟩

/-- **Paired points and sets exist on every uncountable standard Borel space**
[EVR26, Note 72, Counterexample 7], in ZFC, and one of the points `x a` can be in all the sets
`C b`. -/
theorem exists_isPairing (𝓧 : Type*) [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Uncountable 𝓧] :
    ∃ (Q : Measure 𝓧) (V : Set 𝓧) (A : Type) (C T : A → Set 𝓧) (x v : A → 𝓧) (a₀ : A),
      IsProbabilityMeasure Q ∧ IsPairing Q V C T x v ∧ ∀ b, x a₀ ∈ C b := by
  obtain ⟨Q, A, a₀, x, v, C, T, hQ, hC, hT, hvx, ha₀, hQC, hTμ, hxQ⟩ := exists_pairing_real
  obtain ⟨i, j, hi, hj, hij⟩ := exists_measurableEmbedding_disjoint_range 𝓧 ℝ (ℕ → Bool)
  refine ⟨Q.map i, range j, A, fun b ↦ i '' C b, fun b ↦ j '' T b, i ∘ x, j ∘ v, a₀,
    (Measure.isProbabilityMeasure_map_iff hi.measurable.aemeasurable).2 hQ, ?_,
    fun b ↦ mem_image_of_mem i (ha₀ b)⟩
  exact {
    measurableSet := hj.measurableSet_range
    measure_eq_zero := by rw [hi.map_apply, preimage_eq_empty hij.symm, measure_empty]
    measurableSet_left b := hi.measurableSet_image.2 (hC b)
    measurableSet_right b := hj.measurableSet_image.2 (hT b)
    subset b := image_subset_range _ _
    mem a := mem_range_self _
    notMem a h := disjoint_left.1 hij (mem_range_self _) h
    mem_of_mem b a h := mem_image_of_mem i (hvx b a (hj.injective.mem_set_image.1 h))
    exists_mem B hB hQB := hxQ _ (hi.measurable hB) (by rwa [hi.map_apply] at hQB)
    exists_null P hP hPT := by
      obtain ⟨b, hb⟩ := hTμ (P.comap j) inferInstance
      rw [hj.comap_apply] at hb
      refine ⟨i '' C b, hi.measurableSet_image.2 (hC b),
        hij.symm.mono_right (image_subset_range _ _),
        by rw [hi.map_apply, preimage_image_eq _ hi.injective, hQC], ?_⟩
      calc P (range j) = P (j '' T b ∪ j '' (T b)ᶜ) := by
            rw [← image_union, union_compl_self, image_univ]
        _ ≤ P (j '' T b) + P (j '' (T b)ᶜ) := measure_union_le _ _
        _ ≤ P (i '' C b) := by rw [hb, add_zero]; exact hPT b }

/-- For the points and the sets of `exists_pairing_real`: if a finite measure `ρ` gives mass zero to
the measurable sets that contain no pair `(x a, v a)`, and its first marginal is at most `ν`, then
some `C b` has mass at least `ρ univ` under `ν`. -/
private lemma exists_measure_univ_le {α β ι : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {x : A → α} {v : A → β} {C : ι → Set α} {T : ι → Set β}
    (hC : ∀ b, MeasurableSet (C b)) (hT : ∀ b, MeasurableSet (T b))
    (hvx : ∀ b a, v a ∈ T b → x a ∈ C b)
    (hTμ : ∀ μ : Measure β, IsFiniteMeasure μ → ∃ b, μ (T b)ᶜ = 0) {ρ : Measure (α × β)}
    [IsFiniteMeasure ρ] {ν : Measure α} (hρν : ρ.map Prod.fst ≤ ν)
    (hρ : ∀ B, MeasurableSet B → (∀ a, (x a, v a) ∉ B) → ρ B = 0) : ∃ b, ρ univ ≤ ν (C b) := by
  -- the second marginal is carried by some `T b`, so that the first one is carried by `C b`
  obtain ⟨b, hb⟩ := hTμ (ρ.map Prod.snd) inferInstance
  rw [Measure.map_apply measurable_snd (hT b).compl] at hb
  have hC0 : ρ (Prod.fst ⁻¹' C b)ᶜ = 0 := by
    refine measure_mono_null (t := Prod.snd ⁻¹' (T b)ᶜ ∪ (C b)ᶜ ×ˢ T b) (fun p hp ↦ ?_)
      (measure_union_null hb (hρ _ ((hC b).compl.prod (hT b)) fun a ha ↦ ha.1 (hvx b a ha.2)))
    by_cases h : p.2 ∈ T b
    · exact .inr ⟨hp, h⟩
    · exact .inl h
  refine ⟨b, ?_⟩
  calc ρ univ = ρ (Prod.fst ⁻¹' C b) := (measure_congr (Filter.eventuallyEqSet_univ.2 hC0)).symm
    _ = ρ.map Prod.fst (C b) := (Measure.map_apply measurable_fst (hC b)).symm
    _ ≤ ν (C b) := hρν _

/-- **Paired points and countably many sets exist on a subset of a standard Borel space**
[EVR26, Note 72, Counterexample 9]: on a subset `Y` of any uncountable standard Borel space, with
the trace of the σ-algebra. -/
theorem exists_countable_isPairing (𝓧 : Type*) [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [Uncountable 𝓧] :
    ∃ (Y : Set 𝓧) (Q : Measure Y) (V : Set Y) (Γ A : Type) (C T : Γ → Set Y) (x v : A → Y),
      Countable Γ ∧ IsProbabilityMeasure Q ∧ IsPairing Q V C T x v := by
  obtain ⟨Q, A, a₀, x, v, C, T, hQ, hC, hT, hvx, ha₀, hQC, hTμ, hxQ⟩ := exists_pairing_real
  obtain ⟨i, j, hi, hj, hij⟩ :=
    exists_measurableEmbedding_disjoint_range 𝓧 ℝ (ℝ × (ℕ → Bool))
  obtain ⟨𝒰, h𝒰c, h𝒰o, h𝒰⟩ := Measure.exists_countable_isOpen_forall_measure_le_imp_le ℝ
  -- the space is the union of a copy of the line and of the pairs `(x a, v a)`
  let Y : Set 𝓧 := range i ∪ range fun a ↦ j (x a, v a)
  let i' : ℝ → Y := fun r ↦ ⟨i r, .inl (mem_range_self r)⟩
  have hi' : Measurable i' := hi.measurable.subtype_mk
  -- by definition, the coercion of `i' r` is `i r`
  have hi'_preimage (s : Set 𝓧) : i' ⁻¹' ((↑) ⁻¹' s) = i ⁻¹' s := rfl
  have hval {s : Set 𝓧} (hs : MeasurableSet s) : MeasurableSet ((↑) ⁻¹' s : Set Y) :=
    measurable_subtypeVal hs
  refine ⟨Y, Q.map i', (↑) ⁻¹' range j, 𝒰, A, fun U ↦ (↑) ⁻¹' (i '' U),
    fun U ↦ (↑) ⁻¹' (j '' (Prod.fst ⁻¹' U)), fun a ↦ i' (x a),
    fun a ↦ ⟨j (x a, v a), .inr ⟨a, rfl⟩⟩, h𝒰c.to_subtype,
    (Measure.isProbabilityMeasure_map_iff hi'.aemeasurable).2 hQ, ?_⟩
  have hU (U : 𝒰) : MeasurableSet (U : Set ℝ) := (h𝒰o U U.prop).measurableSet
  exact {
    measurableSet := hval hj.measurableSet_range
    measure_eq_zero := by
      rw [Measure.map_apply hi' (hval hj.measurableSet_range), hi'_preimage,
        preimage_eq_empty hij.symm, measure_empty]
    measurableSet_left U := hval (hi.measurableSet_image.2 (hU U))
    measurableSet_right U := hval (hj.measurableSet_image.2 (measurable_fst (hU U)))
    subset U := preimage_mono (image_subset_range _ _)
    mem a := mem_range_self _
    notMem a h := disjoint_left.1 hij (mem_range_self _) h
    mem_of_mem U a h := mem_image_of_mem i (hj.injective.mem_set_image.1 h)
    exists_mem B hB hQB := hxQ _ (hi' hB) (by rwa [Measure.map_apply hi' hB] at hQB)
    exists_null P hP hPT := by
      have hP_comap {α : Type} [MeasurableSpace α] {k : α → 𝓧} (hk : MeasurableEmbedding k)
          {s : Set α} (hs : MeasurableSet s) : (P.map (↑)).comap k s = P ((↑) ⁻¹' (k '' s)) := by
        rw [hk.comap_apply, Measure.map_apply measurable_subtypeVal (hk.measurableSet_image.2 hs)]
      -- the first marginal of `P` on the pairs is below `P` on the line
      have hle : ((P.map (↑)).comap j).map Prod.fst ≤ (P.map (↑)).comap i := by
        refine h𝒰 _ _ fun U hU𝒰 ↦ ?_
        have hU' := hU ⟨U, hU𝒰⟩
        rw [Measure.map_apply measurable_fst hU', hP_comap hj (measurable_fst hU'), hP_comap hi hU']
        exact hPT ⟨U, hU𝒰⟩
      obtain ⟨b, hb⟩ := exists_measure_univ_le hC hT hvx hTμ hle fun B hB hBxv ↦ by
        rw [hP_comap hj hB, ← measure_empty (μ := P)]
        congr 1
        refine eq_empty_of_forall_notMem ?_
        rintro ⟨_, ⟨r, rfl⟩ | ⟨a, rfl⟩⟩ hy
        · exact disjoint_left.1 hij (mem_range_self r) (image_subset_range _ _ hy)
        · exact hBxv a (hj.injective.mem_set_image.1 hy)
      refine ⟨(↑) ⁻¹' (i '' C b), hval (hi.measurableSet_image.2 (hC b)),
        (hij.symm.mono_right (image_subset_range _ _)).preimage _, ?_, ?_⟩
      · rw [Measure.map_apply hi' (hval (hi.measurableSet_image.2 (hC b))), hi'_preimage,
          preimage_image_eq _ hi.injective, hQC]
      · rwa [hP_comap hj .univ, hP_comap hi (hC b), image_univ] at hb }

/-! ### The examples -/

/-- **The dual formula fails for uncountably many constraints** [EVR26, Note 72, Counterexample 7].
For `q ≤ 1 / 2`, on every uncountable standard Borel space, there are a probability measure `Q` and
a set of measurable constraints, bounded by `1` and with means at most `-(1 - 2 * q) / 4` under one
law of their null, for which the largest e-power and the bipolar rate are `log (1 / (1 - q))` while
the smallest relative entropy is `log (1 / (1 - 2 * q))`. The two values differ exactly when
`0 < q`.

For `q = 1 / 4` the two values are `log (4 / 3)` and `log 2`, and the means are at most `-1 / 8`.
For `q = 1 / 2` they are `log 2` and `∞`. -/
theorem exists_constraintNull_maxEPower_eq_and_klInf_eq (𝓧 : Type*) [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Uncountable 𝓧] (hq : 2 * q ≤ 1) :
    ∃ (Q : Measure 𝓧) (Φ : Set (𝓧 → ℝ)), IsProbabilityMeasure Q ∧ (∀ g ∈ Φ, Measurable g) ∧
      (∀ g ∈ Φ, ∀ y, |g y| ≤ 1) ∧
      (∃ P ∈ constraintNull Φ, ∀ g ∈ Φ, ∫ y, g y ∂P ≤ -((1 - 2 * q) / 4)) ∧
      maxEPower Q (constraintNull Φ) = ENNReal.log (1 - q : ℝ≥0∞)⁻¹ ∧
      bipolarRate Q (constraintNull Φ) = ENNReal.log (1 - q : ℝ≥0∞)⁻¹ ∧
      klInf Q (constraintNull Φ) = ENNReal.log (1 - 2 * q : ℝ≥0∞)⁻¹ := by
  obtain ⟨Q, V, A, C, T, x, v, a₀, hQ, h, ha₀⟩ := exists_isPairing 𝓧
  have hq1 : q ≤ 1 := (le_mul_of_one_le_left' one_le_two).trans hq
  obtain ⟨P, hP, hPi⟩ := h.exists_mem_constraintNull_integral_le hq ha₀
  exact ⟨Q, range (pairingConstraint q V C T), hQ,
    forall_mem_range.2 (measurable_pairingConstraint h.measurableSet h.measurableSet_left
      h.measurableSet_right), forall_mem_range.2 (abs_pairingConstraint_le_one hq1),
    ⟨P, hP, forall_mem_range.2 hPi⟩, h.maxEPower_constraintNull hq, h.bipolarRate_constraintNull hq,
    h.klInf_constraintNull hq⟩

/-- **The dual formula fails for countably many constraints on a set of reals**
[EVR26, Note 72, Counterexample 9]. For `q ≤ 1 / 2`, there are a set `Y` of reals, with the trace of
the Borel σ-algebra, a probability measure `Q` on `Y`, and countably many measurable constraints
bounded by `1`, for which the largest e-power and the bipolar rate are `log (1 / (1 - q))` while the
smallest relative entropy is `log (1 / (1 - 2 * q))`. The two values differ exactly when `0 < q`. -/
theorem exists_countable_constraintNull_maxEPower_eq_and_klInf_eq (hq : 2 * q ≤ 1) :
    ∃ (Y : Set ℝ) (Q : Measure Y) (Φ : Set (Y → ℝ)), IsProbabilityMeasure Q ∧ Φ.Countable ∧
      (∀ g ∈ Φ, Measurable g) ∧ (∀ g ∈ Φ, ∀ y, |g y| ≤ 1) ∧
      maxEPower Q (constraintNull Φ) = ENNReal.log (1 - q : ℝ≥0∞)⁻¹ ∧
      bipolarRate Q (constraintNull Φ) = ENNReal.log (1 - q : ℝ≥0∞)⁻¹ ∧
      klInf Q (constraintNull Φ) = ENNReal.log (1 - 2 * q : ℝ≥0∞)⁻¹ := by
  obtain ⟨Y, Q, V, Γ, A, C, T, x, v, hΓ, hQ, h⟩ := exists_countable_isPairing ℝ
  have hq1 : q ≤ 1 := (le_mul_of_one_le_left' one_le_two).trans hq
  exact ⟨Y, Q, range (pairingConstraint q V C T), hQ, countable_range _,
    forall_mem_range.2 (measurable_pairingConstraint h.measurableSet h.measurableSet_left
      h.measurableSet_right), forall_mem_range.2 (abs_pairingConstraint_le_one hq1),
    h.maxEPower_constraintNull hq, h.bipolarRate_constraintNull hq, h.klInf_constraintNull hq⟩

/-- **A null whose mixtures are all singular to the alternative** [EVR26, Note 72, Example B]. On
every uncountable standard Borel space, there are a probability measure `Q` and a null `S` of
probability measures with largest e-power `log 2`, such that every mixture of the members of `S`,
for a mixing law on `S` with the trace of the σ-algebra, is singular to `Q`. -/
theorem exists_maxEPower_eq_log_two_forall_mutuallySingular_bind (𝓧 : Type*) [MeasurableSpace 𝓧]
    [StandardBorelSpace 𝓧] [Uncountable 𝓧] :
    ∃ (Q : Measure 𝓧) (S : Set (Measure 𝓧)), IsProbabilityMeasure Q ∧
      (∀ P ∈ S, IsProbabilityMeasure P) ∧ maxEPower Q S = ENNReal.log 2 ∧
      ∀ π : Measure S, IsProbabilityMeasure π → π.bind (↑) ⟂ₘ Q := by
  obtain ⟨Q, V, A, C, T, x, v, a₀, hQ, h, -⟩ := exists_isPairing 𝓧
  have hq : (2 * 2⁻¹ : ℝ≥0) = 1 := mul_inv_cancel₀ two_ne_zero
  refine ⟨Q, constraintNull (range (pairingConstraint 2⁻¹ V C T)), hQ,
    fun P hP ↦ isProbabilityMeasure_of_mem_constraintNull hP, ?_, fun π hπ ↦
      h.mutuallySingular_bind hq.ge measurable_subtypeVal.aemeasurable (ae_of_all _ Subtype.prop)⟩
  rw [h.maxEPower_constraintNull hq.le]
  simp [ENNReal.coe_inv]

end ProbabilityTheory
