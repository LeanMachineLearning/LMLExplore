/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Admissible
public import LMLExplore.EValues.ConstraintNull.Finitary.Basic
public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Mass escaping to infinity: e-variables and `klInf` are not limits along finite sub-nulls

Two properties fail when finite subfamilies of the constraints grow to a countable family: the
e-variables of the null are not limits of e-variables of the finite sub-nulls, and the smallest
relative entropy to the null is not the limit of the smallest relative entropies to them.

On `ℕ`, consider the constraints `𝟙{0} - 𝟙(Ioi n) - 1 / 4`, for `n : ℕ`
(`ProbabilityTheory.massEscapeConstraint n`) [EVR26, Note 56, Counterexample 11]. They are bounded,
and every point is charged by a finitely supported law of the null that they generate: (C) holds.
The null is the set of probability measures with `μ {0} ≤ 1 / 4`, since `μ (Ioi n)` tends to `0`,
and `4 * 𝟙{0}` is an admissible e-variable for it. But the finite sub-null of the constraints
indexed by a finite set `F ⊆ {0, …, N}` contains the law `5 / 8 * δ 0 + 3 / 8 * δ (N + 1)`, so that
every e-variable of every finite sub-null is at most `8 / 5` at `0`, and so is every pointwise
limit of such e-variables. As the finite set of constraints grows, the mass `3 / 8` placed beyond
the last constraint escapes to infinity: the finite sub-nulls are not tight, and the conclusion of
`ProbabilityTheory.IsEVar.exists_monotone_tendsto_isEVar_constraintNull_image`
(`LMLExplore.EValues.ConstraintNull.FiniteSubIntersection`) fails for `4 * 𝟙{0}`.

For the same reason the smallest relative entropy is not continuous along the finite subfamilies of
a countable family of constraints [EVR26, Note 72, Counterexample 8]. From the point mass at `0`,
the smallest relative entropy is `log 4` to the null of all the constraints, and `log (8 / 5)` to
the null of any nonempty finite subfamily. The largest e-powers have the same values. The
nonnegative bets `1 + ∑ n ∈ F, a n * massEscapeConstraint n`, for `F` finite, are at most `8 / 5` at
`0`, so the finite combinations of the constraints do not give the largest e-power either.

## Main definitions

* `ProbabilityTheory.massEscapeConstraint n`: the constraint `𝟙{0} - 𝟙(Ioi n) - 1 / 4` on `ℕ`.

## Main statements

* `ProbabilityTheory.exists_mem_finSuppConstraintLaws_range_massEscapeConstraint_pos`: every
  point is charged by a finitely supported law of the null, (C).
* `ProbabilityTheory.constraintNull_range_massEscapeConstraint`: the null is the set of probability
  measures with `μ {0} ≤ 1 / 4`.
* `ProbabilityTheory.isAdmissibleEVar_indicator_massEscapeConstraint`: `4 * 𝟙{0}` is an admissible
  e-variable for the null.
* `ProbabilityTheory.IsEVar.apply_zero_le_of_constraintNull_image_massEscapeConstraint`: every
  e-variable of a finite sub-null is at most `8 / 5` at `0`.
* `ProbabilityTheory.iSup_measure_singleton_zero_constraintNull_range_massEscapeConstraint`,
  `ProbabilityTheory.iSup_measure_singleton_zero_constraintNull_image_massEscapeConstraint`: the
  largest mass of `0` under the laws of the null is `1 / 4` for all the constraints and `5 / 8` for
  a nonempty finite set of them.
* `ProbabilityTheory.klInf_dirac_constraintNull_range_massEscapeConstraint`,
  `ProbabilityTheory.klInf_dirac_constraintNull_image_massEscapeConstraint`: the smallest relative
  entropy from the point mass at `0` is `log 4` for all the constraints and `log (8 / 5)` for a
  nonempty finite set of them. The largest e-powers have the same values
  (`ProbabilityTheory.maxEPower_dirac_constraintNull_range_massEscapeConstraint`,
  `ProbabilityTheory.maxEPower_dirac_constraintNull_image_massEscapeConstraint`).
* `ProbabilityTheory.one_add_sum_mul_massEscapeConstraint_zero_le`: a nonnegative bet on finitely
  many constraints is at most `8 / 5` at `0`.

## Implementation notes

The values of the smallest relative entropy and of the bets are adapted from
`EValuesResearch/Results/InfiniteConstraints/Finitary.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 56, *Finitary complete classes for constraint nulls*, §9, and Note 72,
  *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set Filter Topology LMLExplore
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### The constraints -/

/-- The constraint `𝟙{0} - 𝟙(Ioi n) - 1 / 4` on `ℕ` of [EVR26, Note 56, Counterexample 11]. -/
noncomputable def massEscapeConstraint (n x : ℕ) : ℝ :=
  ({0} : Set ℕ).indicator 1 x - (Ioi n).indicator 1 x - 1 / 4

@[simp]
theorem massEscapeConstraint_zero (n : ℕ) : massEscapeConstraint n 0 = 3 / 4 := by
  norm_num [massEscapeConstraint]

theorem massEscapeConstraint_of_ne_zero_of_le {n x : ℕ} (hx : x ≠ 0) (hxn : x ≤ n) :
    massEscapeConstraint n x = -(1 / 4) := by
  simp [massEscapeConstraint, hx, hxn]

theorem massEscapeConstraint_of_lt {n x : ℕ} (hnx : n < x) :
    massEscapeConstraint n x = -(5 / 4) := by
  norm_num [massEscapeConstraint, hnx, (n.zero_le.trans_lt hnx).ne']

/-- Away from `0`, the constraints are at most `-1 / 4`. -/
theorem massEscapeConstraint_le_of_ne_zero (n : ℕ) {x : ℕ} (hx : x ≠ 0) :
    massEscapeConstraint n x ≤ -(1 / 4) := by
  rcases le_or_gt x n with hxn | hnx
  · rw [massEscapeConstraint_of_ne_zero_of_le hx hxn]
  · rw [massEscapeConstraint_of_lt hnx]
    norm_num

/-- The constraints of a finite set of indices are `-5 / 4` just after the largest index. -/
private lemma massEscapeConstraint_sup_add_one {F : Finset ℕ} {n : ℕ} (hn : n ∈ F) :
    massEscapeConstraint n (F.sup id + 1) = -(5 / 4) :=
  massEscapeConstraint_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))

/-- The constraints are integrable under every finite measure. -/
theorem integrable_massEscapeConstraint (n : ℕ) (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Integrable (massEscapeConstraint n) μ :=
  (((integrable_const 1).indicator (measurableSet_singleton 0)).sub
    ((integrable_const 1).indicator measurableSet_Ioi)).sub (integrable_const _)

/-- The mean of a constraint under a probability measure. -/
theorem integral_massEscapeConstraint (n : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∫ x, massEscapeConstraint n x ∂μ = μ.real {0} - μ.real (Ioi n) - 1 / 4 := by
  have h0 : Integrable (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) μ :=
    (integrable_const 1).indicator (measurableSet_singleton 0)
  have h1 : Integrable ((Ioi n).indicator (1 : ℕ → ℝ)) μ :=
    (integrable_const 1).indicator measurableSet_Ioi
  have h : Integrable (fun x ↦ ({0} : Set ℕ).indicator (1 : ℕ → ℝ) x -
      (Ioi n).indicator 1 x) μ := h0.sub h1
  simp only [massEscapeConstraint]
  rw [integral_sub h (integrable_const _), integral_sub h0 h1,
    integral_indicator_one (measurableSet_singleton 0), integral_indicator_one measurableSet_Ioi]
  simp

/-! ### The null and its e-variables -/

/-- Every point of `ℕ` is charged by a finitely supported law of the null generated by the
constraints `massEscapeConstraint n`: (C) holds [EVR26, Note 56, Counterexample 11]. -/
theorem exists_mem_finSuppConstraintLaws_range_massEscapeConstraint_pos (x : ℕ) :
    ∃ q ∈ finSuppConstraintLaws (range massEscapeConstraint), 0 < q x := by
  classical
  -- the law `δ 0 / 4 + 3 * δ y / 4` with `y = max x 1`
  set y := max x 1
  have hy : y ≠ 0 := (zero_lt_one.trans_le (le_max_right x 1)).ne'
  set w : ℕ → ℝ := fun z ↦ if z = 0 then 1 / 4 else 3 / 4
  have hw0 : w 0 = 1 / 4 := by simp [w]
  have hwy : w y = 3 / 4 := by simp [w, hy]
  obtain ⟨q, hq, hqw, -⟩ := exists_mem_finSuppConstraintLaws_of_sum
    (G := range massEscapeConstraint) (A := {0, y}) (w := w)
    (fun z _ ↦ by simp only [w]; split_ifs <;> norm_num)
    (by rw [Finset.sum_pair hy.symm, hw0, hwy]; norm_num)
    (by
      rintro _ ⟨n, rfl⟩
      rw [Finset.sum_pair hy.symm, hw0, hwy, massEscapeConstraint_zero]
      linarith [massEscapeConstraint_le_of_ne_zero n hy])
  have hx : x ∈ ({0, y} : Finset ℕ) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp [y, max_eq_left (Nat.one_le_iff_ne_zero.2 hx)]
  refine ⟨q, hq, ?_⟩
  rw [hqw x hx]
  simp only [w]
  split_ifs <;> norm_num

/-- **The null of the constraints `massEscapeConstraint n`** [EVR26, Note 56, Counterexample 11]:
the probability measures on `ℕ` with `μ {0} ≤ 1 / 4`. -/
theorem constraintNull_range_massEscapeConstraint :
    constraintNull (range massEscapeConstraint) =
      {μ : Measure ℕ | IsProbabilityMeasure μ ∧ μ {0} ≤ 1 / 4} := by
  ext μ
  simp only [mem_constraintNull_range_iff, mem_ofPred_eq]
  refine and_congr_right fun hμ ↦ ?_
  simp only [integrable_massEscapeConstraint, integral_massEscapeConstraint, true_and]
  have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [h4, ← ENNReal.ofReal_toReal (measure_ne_top μ {0}),
    ENNReal.ofReal_le_ofReal_iff (by norm_num), ← measureReal_def]
  refine ⟨fun h ↦ ?_, fun h n ↦ by linarith [measureReal_nonneg (μ := μ) (s := Ioi n)]⟩
  -- the measures of the tails `Ioi n` tend to `0`
  have htail : Tendsto (fun n : ℕ ↦ μ.real (Ioi n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_Ioi_atTop μ)
  have := le_of_tendsto' ((tendsto_const_nhds.sub htail).sub tendsto_const_nhds) h
  linarith

/-- The law `a * δ 0 + b * δ y` belongs to the null of the constraints `massEscapeConstraint n`,
`n ∈ I`, when these constraints have nonpositive means under it. -/
private lemma smul_dirac_add_smul_dirac_mem_constraintNull_image {I : Set ℕ} {a b : ℝ≥0}
    (hab : a + b = 1) {y : ℕ} (h : ∀ n ∈ I, a * (3 / 4) + b * massEscapeConstraint n y ≤ 0) :
    (a : ℝ≥0∞) • Measure.dirac 0 + (b : ℝ≥0∞) • Measure.dirac y ∈
      constraintNull (massEscapeConstraint '' I) := by
  have h1 := (sum_smul_dirac_mem_constraintNull_iff (Φ := massEscapeConstraint '' I)
    (fun _ _ ↦ measurable_from_nat) (x := ![0, y]) (w := ![a, b])
    (Fin.forall_fin_two.2 ⟨a.coe_nonneg, b.coe_nonneg⟩)).2
    ⟨by simpa using mod_cast hab, forall_mem_image.2 fun n hn ↦ by simpa using h n hn⟩
  simpa using h1

/-- For `y ≠ 0`, the law `δ 0 / 4 + 3 * δ y / 4` belongs to the null of all the constraints. -/
private lemma smul_dirac_add_smul_dirac_mem_constraintNull_range {y : ℕ} (hy : y ≠ 0) :
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac y ∈
      constraintNull (range massEscapeConstraint) := by
  have h := smul_dirac_add_smul_dirac_mem_constraintNull_image (I := univ) (a := 4⁻¹)
    (b := 3 / 4) (y := y) (by field_simp; norm_num) fun n _ ↦ by
      push_cast; linarith [massEscapeConstraint_le_of_ne_zero n hy]
  simpa [ENNReal.coe_div] using h

/-- The law `5 / 8 * δ 0 + 3 / 8 * δ (N + 1)`, with `N` the largest index in `F`, belongs to the
null of the constraints `massEscapeConstraint n`, `n ∈ F`. -/
private lemma smul_dirac_add_smul_dirac_sup_mem_constraintNull_image (F : Finset ℕ) :
    (5 / 8 : ℝ≥0∞) • Measure.dirac 0 + (3 / 8 : ℝ≥0∞) • Measure.dirac (F.sup id + 1) ∈
      constraintNull (massEscapeConstraint '' F) := by
  have h := smul_dirac_add_smul_dirac_mem_constraintNull_image (I := F) (a := 5 / 8)
    (b := 3 / 8) (y := F.sup id + 1) (by field_simp; norm_num) fun n hn ↦ by
      norm_num [massEscapeConstraint_sup_add_one hn]
  simpa [ENNReal.coe_div] using h

/-- **`4 * 𝟙{0}` is an admissible e-variable** for the null of the constraints
`massEscapeConstraint n` [EVR26, Note 56, Counterexample 11]. -/
theorem isAdmissibleEVar_indicator_massEscapeConstraint :
    IsAdmissibleEVar (({0} : Set ℕ).indicator fun _ ↦ 4)
      (constraintNull (range massEscapeConstraint)) := by
  -- for `y ≠ 0`, the law `δ 0 / 4 + 3 * δ y / 4` is a member of the null
  have hlaw {E : ℕ → ℝ≥0∞} (hE : IsEVar E (constraintNull (range massEscapeConstraint))) {y : ℕ}
      (hy : y ≠ 0) : 4⁻¹ * E 0 + 3 / 4 * E y ≤ 1 := by
    simpa using hE.lintegral_le_one (smul_dirac_add_smul_dirac_mem_constraintNull_range hy)
  have hE : IsEVar (({0} : Set ℕ).indicator fun _ ↦ 4)
      (constraintNull (range massEscapeConstraint)) := by
    rw [isEVar_indicator_const_iff (measurableSet_singleton 0),
      constraintNull_range_massEscapeConstraint]
    exact fun μ hμ ↦ by simpa using hμ.2
  refine isAdmissibleEVar_iff_forall_le.2 ⟨hE, fun E hE' hle ↦ .of_forall fun x ↦ ?_⟩
  have h0 : 4 ≤ E 0 := by simpa using hle 0
  -- `E 0 ≤ 4`, from the law with `y = 1`
  have hE0 : E 0 = 4 := by
    refine le_antisymm ?_ h0
    have h := (le_add_right le_rfl).trans (hlaw hE' one_ne_zero)
    rwa [ENNReal.inv_mul_le_iff (by norm_num) (by norm_num), mul_one] at h
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hE0]
  · -- the law with `y = x` leaves no room for `E x`
    have h := hlaw hE' hx
    rw [hE0, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at h
    have h3 : 3 / 4 * E x = 0 := nonpos_iff_eq_zero.1
      ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (h.trans_eq (add_zero 1).symm))
    simp [hx, (mul_eq_zero.1 h3).resolve_left (by norm_num)]

/-- **Every e-variable of a finite sub-null is at most `8 / 5` at `0`**
[EVR26, Note 56, Counterexample 11]: for a finite set `F` of indices, every e-variable for the
null of the constraints `massEscapeConstraint n`, `n ∈ F`, is at most `8 / 5` at `0`. -/
theorem IsEVar.apply_zero_le_of_constraintNull_image_massEscapeConstraint {E : ℕ → ℝ≥0∞}
    {F : Finset ℕ} (hE : IsEVar E (constraintNull (massEscapeConstraint '' F))) :
    E 0 ≤ 8 / 5 := by
  -- the law `5 / 8 * δ 0 + 3 / 8 * δ (N + 1)`, with `N` the largest index, is in the sub-null
  have h : 5 / 8 * E 0 + 3 / 8 * E (F.sup id + 1) ≤ 1 := by
    simpa using hE.lintegral_le_one (smul_dirac_add_smul_dirac_sup_mem_constraintNull_image F)
  have h58 : E 0 * (5 / 8) ≤ 1 := by
    rw [mul_comm]
    exact (le_add_right le_rfl).trans h
  simpa [ENNReal.inv_div] using ENNReal.le_inv_iff_mul_le.2 h58

/-! ### The smallest relative entropy from the point mass at `0` -/

/-- The largest mass of `0` under the laws of the null of all the constraints
`massEscapeConstraint n` is `1 / 4`. -/
theorem iSup_measure_singleton_zero_constraintNull_range_massEscapeConstraint :
    ⨆ P ∈ constraintNull (range massEscapeConstraint), P {0} = 4⁻¹ := by
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (le_iSup₂_of_le _
    (smul_dirac_add_smul_dirac_mem_constraintNull_range one_ne_zero) (by simp))
  rw [constraintNull_range_massEscapeConstraint] at hP
  simpa using hP.2

/-- A law of the null of the constraints `massEscapeConstraint n`, `n ∈ I`, with `I` nonempty, gives
mass at most `5 / 8` to `0`. -/
theorem measure_singleton_zero_le_of_mem_constraintNull_image_massEscapeConstraint {I : Set ℕ}
    (hI : I.Nonempty) {P : Measure ℕ} (hP : P ∈ constraintNull (massEscapeConstraint '' I)) :
    P {0} ≤ (8 / 5)⁻¹ := by
  have := isProbabilityMeasure_of_mem_constraintNull hP
  obtain ⟨n, hn⟩ := hI
  have h := integral_nonpos_of_mem_constraintNull hP (mem_image_of_mem _ hn)
  rw [integral_massEscapeConstraint] at h
  -- the sets `{0}` and `Ioi n` are disjoint
  have h1 : P.real {0} + P.real (Ioi n) ≤ 1 := by
    rw [← measureReal_union (by simp) measurableSet_Ioi]
    exact measureReal_le_one
  have h2 : P.real {0} ≤ 5 / 8 := by linarith
  rw [← ofReal_measureReal]
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [ENNReal.inv_div (by simp) (by simp), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- The largest mass of `0` under the laws of the null of the constraints `massEscapeConstraint n`,
`n ∈ F`, for a nonempty finite set `F`, is `5 / 8`. -/
theorem iSup_measure_singleton_zero_constraintNull_image_massEscapeConstraint {F : Finset ℕ}
    (hF : F.Nonempty) :
    ⨆ P ∈ constraintNull (massEscapeConstraint '' F), P {0} = (8 / 5)⁻¹ := by
  refine le_antisymm
    (iSup₂_le fun P hP ↦ measure_singleton_zero_le_of_mem_constraintNull_image_massEscapeConstraint
      hF hP)
    (le_iSup₂_of_le _ (smul_dirac_add_smul_dirac_sup_mem_constraintNull_image F) ?_)
  simp [ENNReal.inv_div]

/-- **The smallest relative entropy to the null of all the constraints** `massEscapeConstraint n`,
from the point mass at `0`, is `log 4` [EVR26, Note 72, Counterexample 8]. -/
theorem klInf_dirac_constraintNull_range_massEscapeConstraint :
    klInf (Measure.dirac 0) (constraintNull (range massEscapeConstraint)) = ENNReal.log 4 := by
  rw [klInf_dirac fun P hP ↦ have := isProbabilityMeasure_of_mem_constraintNull hP; inferInstance,
    iSup_measure_singleton_zero_constraintNull_range_massEscapeConstraint, ENNReal.log_inv, neg_neg]

/-- The largest e-power of the null of all the constraints `massEscapeConstraint n`, at the point
mass at `0`, is `log 4`. -/
theorem maxEPower_dirac_constraintNull_range_massEscapeConstraint :
    maxEPower (Measure.dirac 0) (constraintNull (range massEscapeConstraint)) = ENNReal.log 4 := by
  rw [maxEPower_dirac, iSup_measure_singleton_zero_constraintNull_range_massEscapeConstraint,
    inv_inv]

/-- **The smallest relative entropy to the null of finitely many constraints**
`massEscapeConstraint n`, `n ∈ F`, for a nonempty finite set `F`, from the point mass at `0`, is
`log (8 / 5)` [EVR26, Note 72, Counterexample 8]. The smallest relative entropy is not continuous
along the finite subfamilies of a countable family of constraints
(`klInf_dirac_constraintNull_range_massEscapeConstraint`). -/
theorem klInf_dirac_constraintNull_image_massEscapeConstraint {F : Finset ℕ} (hF : F.Nonempty) :
    klInf (Measure.dirac 0) (constraintNull (massEscapeConstraint '' F)) =
      ENNReal.log (8 / 5) := by
  rw [klInf_dirac fun P hP ↦ have := isProbabilityMeasure_of_mem_constraintNull hP; inferInstance,
    iSup_measure_singleton_zero_constraintNull_image_massEscapeConstraint hF, ENNReal.log_inv,
    neg_neg]

/-- The largest e-power of the null of the constraints `massEscapeConstraint n`, `n ∈ F`, for a
nonempty finite set `F`, at the point mass at `0`, is `log (8 / 5)`. -/
theorem maxEPower_dirac_constraintNull_image_massEscapeConstraint {F : Finset ℕ}
    (hF : F.Nonempty) :
    maxEPower (Measure.dirac 0) (constraintNull (massEscapeConstraint '' F)) =
      ENNReal.log (8 / 5) := by
  rw [maxEPower_dirac, iSup_measure_singleton_zero_constraintNull_image_massEscapeConstraint hF,
    inv_inv]

/-- **Finite combinations of the constraints do not give the largest e-power**
[EVR26, Note 72, Counterexample 8]: a nonnegative bet `1 + ∑ n ∈ F, a n * massEscapeConstraint n` is
at most `8 / 5` at `0`, where the largest e-variable for the null of all the constraints is `4`
(`isAdmissibleEVar_indicator_massEscapeConstraint`). -/
theorem one_add_sum_mul_massEscapeConstraint_zero_le {F : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ x, 0 ≤ 1 + ∑ n ∈ F, a n * massEscapeConstraint n x) :
    1 + ∑ n ∈ F, a n * massEscapeConstraint n 0 ≤ 8 / 5 := by
  have h := ha (F.sup id + 1)
  have h1 : ∑ n ∈ F, a n * massEscapeConstraint n (F.sup id + 1) = (∑ n ∈ F, a n) * -(5 / 4) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [massEscapeConstraint_sup_add_one hn]
  simp only [massEscapeConstraint_zero, ← Finset.sum_mul]
  linarith

end ProbabilityTheory
