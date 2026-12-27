/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.ConstraintNull.Basic
import LMLExplore.EValues.BipolarRate.Convex

/-!
# Countably many bounded constraints with an infinite smallest relative entropy

For finitely many measurable constraints whose positive parts have `Q`-integrable logarithms, the
smallest relative entropy `klInf Q` to the null that they generate is the largest e-power
(`ProbabilityTheory.klInf_constraintNull_eq_maxEPower`). This file gives countably many constraints,
each bounded by `1` almost surely under `Q`, for which the largest e-power and the bipolar rate are
`log 2` while `klInf Q` is infinite [EVR26, Note 72, Counterexample 10].

The space is `ℕ × Fin 3`, three copies of `ℕ`, and `Q` is carried by the first copy. For a function
`c : ℕ → ℝ`, the constraints `compensatedConstraint c i`, for `i : Option ℕ`, are
`𝟙{(n, 0)} - 𝟙{(n, 1)}` for every `n`, and `∑ n, c n * 𝟙{(n, 1)} - ∑ n, n * 𝟙{(n, 2)}`.

* Under a law of the null, the point `(n, 0)` has at most the mass of `(n, 1)`. So the first copy
  has mass at most `1 / 2`, and twice its indicator is an e-variable. For `a < 1 / 2` the law
  `a δ_{(n, 0)} + a δ_{(n, 1)} + (1 - 2 a) δ_{(k, 2)}` is in the null for `k` large, so that every
  e-variable is at most `2` on the first copy.
* A law of the null integrates the last constraint, hence the function `(n, 0) ↦ c n`. When its
  relative entropy from `Q` is finite, `log⁺ (c n)` is integrable under `Q`. If `Q` has infinitely
  many atoms `(n, 0)`, of masses `q n`, this fails for `c n = exp (1 / q n)`.

Each constraint is bounded under `Q`, but together they make every law of the null integrate a
function whose logarithm is not integrable under `Q`. So the logarithmic integrability of the
constraints, which is enough for finitely many of them, is not enough for countably many.

## Main definitions

* `ProbabilityTheory.compensatedConstraint c i`: the constraints, for `i : Option ℕ`.

## Main statements

* `ProbabilityTheory.abs_compensatedConstraint_le_one`: the constraints are bounded by `1` on the
  first copy of `ℕ`.
* `ProbabilityTheory.maxEPower_constraintNull_range_compensatedConstraint`,
  `ProbabilityTheory.bipolarRate_constraintNull_range_compensatedConstraint`: for every probability
  measure carried by the first copy of `ℕ`, the largest e-power and the bipolar rate are `log 2`.
* `ProbabilityTheory.klInf_constraintNull_range_compensatedConstraint_eq_top`: the smallest relative
  entropy is infinite when `log⁺ (c n)` is not integrable under the alternative.
* `ProbabilityTheory.klInf_constraintNull_range_compensatedConstraint_exp_inv_eq_top`: this holds
  for every alternative with infinitely many atoms in the first copy of `ℕ`, of masses `q n`, and
  the function `c n = exp (1 / q n)`.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/InfiniteConstraints/Finitary.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has them for one function `c` and a
geometric alternative.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {c : ℕ → ℝ} {P Q : Measure (ℕ × Fin 3)}

/-! ### The constraints -/

/-- The constraints on three copies of `ℕ` [EVR26, Note 72, Counterexample 10]: for every `n`,
`compensatedConstraint c (some n)` is `𝟙{(n, 0)} - 𝟙{(n, 1)}`, and `compensatedConstraint c none` is
`∑ n, c n * 𝟙{(n, 1)} - ∑ n, n * 𝟙{(n, 2)}`. -/
noncomputable def compensatedConstraint (c : ℕ → ℝ) : Option ℕ → ℕ × Fin 3 → ℝ
  | none => fun x ↦ ![0, c x.1, -x.1] x.2
  | some n => fun x ↦ if x.1 = n then ![1, -1, 0] x.2 else 0

/-- The last constraint is `0`, `c n` and `-n` at the three copies of `n`. -/
@[simp]
theorem compensatedConstraint_none (c : ℕ → ℝ) (x : ℕ × Fin 3) :
    compensatedConstraint c none x = ![0, c x.1, -x.1] x.2 :=
  (rfl)

/-- The constraint of index `n` is `1`, `-1` and `0` at the three copies of `n`, and `0`
elsewhere. -/
@[simp]
theorem compensatedConstraint_some (c : ℕ → ℝ) (n : ℕ) (x : ℕ × Fin 3) :
    compensatedConstraint c (some n) x = if x.1 = n then ![1, -1, 0] x.2 else 0 :=
  (rfl)

/-- Every constraint is bounded by `1` on the first copy of `ℕ`. -/
theorem abs_compensatedConstraint_le_one (c : ℕ → ℝ) (i : Option ℕ) (n : ℕ) :
    |compensatedConstraint c i (n, 0)| ≤ 1 := by
  cases i with
  | none => simp
  | some m =>
    rw [compensatedConstraint_some]
    split_ifs <;> simp

/-! ### The laws of the null -/

/-- The null contains laws with a mass `a` at `(n, 0)`, for every `a < 1 / 2`. -/
private lemma exists_mem_constraintNull_compensatedConstraint (c : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (ha2 : 2 * a < 1) (n : ℕ) :
    ∃ P ∈ constraintNull (range (compensatedConstraint c)), ENNReal.ofReal a ≤ P {(n, 0)} := by
  -- the rest of the mass is at a point `(k, 2)` that compensates `c n`
  obtain ⟨k, hk⟩ := exists_nat_ge (a * c n / (1 - 2 * a))
  rw [div_le_iff₀ (by linarith)] at hk
  refine ⟨_, (sum_smul_dirac_mem_constraintNull_iff (fun _ _ ↦ .of_discrete)
    (x := ![(n, 0), (n, 1), (k, 2)]) (w := ![a, a, 1 - 2 * a]) ?_).2 ⟨?_, ?_⟩, ?_⟩
  · simp [Fin.forall_fin_succ, ha, ha2.le]
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    ring
  · rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      simp only [Fin.sum_univ_three, compensatedConstraint_none, Matrix.cons_val]
      linarith
    | some m =>
      simp only [Fin.sum_univ_three, compensatedConstraint_some, Matrix.cons_val]
      by_cases hn : n = m <;> by_cases hk : k = m <;> simp [hn, hk]
  · simp [Fin.sum_univ_three]

/-- Under a law of the null, the point `(n, 0)` has at most the mass of the point `(n, 1)`. -/
theorem measure_singleton_le_of_mem_constraintNull_compensatedConstraint
    (hP : P ∈ constraintNull (range (compensatedConstraint c))) (n : ℕ) :
    P {(n, 0)} ≤ P {(n, 1)} := by
  have := isProbabilityMeasure_of_mem_constraintNull hP
  have h := integral_nonpos_of_mem_constraintNull hP (mem_range_self (some n))
  have h1 : compensatedConstraint c (some n) =
      fun x ↦ ({(n, 0)} : Set (ℕ × Fin 3)).indicator 1 x -
        ({(n, 1)} : Set (ℕ × Fin 3)).indicator 1 x := by
    ext ⟨m, i⟩
    by_cases hm : m = n <;> fin_cases i <;> simp [hm]
  have hi (y : ℕ × Fin 3) :
      Integrable (({y} : Set (ℕ × Fin 3)).indicator (1 : ℕ × Fin 3 → ℝ)) P :=
    (integrable_const 1).indicator .of_discrete
  rwa [h1, integral_sub (hi _) (hi _), integral_indicator_one .of_discrete,
    integral_indicator_one .of_discrete, sub_nonpos, measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)] at h

/-- The integral of a function on three copies of `ℕ`. -/
private lemma lintegral_nat_prod_fin_three (P : Measure (ℕ × Fin 3)) (f : ℕ × Fin 3 → ℝ≥0∞) :
    ∫⁻ x, f x ∂P =
      ∑' n, (f (n, 0) * P {(n, 0)} + f (n, 1) * P {(n, 1)} + f (n, 2) * P {(n, 2)}) := by
  rw [lintegral_countable', tsum_prod']
  simp [Fin.sum_univ_three]

/-- A law of the null gives mass at most `1 / 2` to the first copy of `ℕ`. -/
theorem measure_preimage_snd_le_of_mem_constraintNull_compensatedConstraint
    (hP : P ∈ constraintNull (range (compensatedConstraint c))) :
    P (Prod.snd ⁻¹' {0}) ≤ 2⁻¹ := by
  have := isProbabilityMeasure_of_mem_constraintNull hP
  rw [← one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp), ← measure_univ (μ := P),
    ← lintegral_indicator_one .of_discrete, ← lintegral_one, lintegral_nat_prod_fin_three,
    lintegral_nat_prod_fin_three, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n ↦ ?_
  have h := measure_singleton_le_of_mem_constraintNull_compensatedConstraint hP n
  calc _ = P {(n, 0)} + P {(n, 0)} := by simp [mul_two]
    _ ≤ P {(n, 0)} + P {(n, 1)} + P {(n, 2)} := (by gcongr : _ ≤ _).trans le_self_add
    _ = _ := by simp

/-! ### The largest e-power and the bipolar rate -/

/-- **The largest e-power is `log 2`** [EVR26, Note 72, Counterexample 10], for every function `c`
and every probability measure carried by the first copy of `ℕ`. -/
theorem maxEPower_constraintNull_range_compensatedConstraint (c : ℕ → ℝ) [IsProbabilityMeasure Q]
    (hQ : Q (Prod.snd ⁻¹' {0})ᶜ = 0) :
    maxEPower Q (constraintNull (range (compensatedConstraint c))) = ENNReal.log 2 := by
  refine le_antisymm (maxEPower_le_log_of_forall_inv_le_iSup_measure fun B _ hB ↦ ?_)
    (log_le_maxEPower_of_forall_measure_le hQ fun P hP ↦
      measure_preimage_snd_le_of_mem_constraintNull_compensatedConstraint hP)
  -- `B` contains a point `(n, 0)`, whose mass is arbitrarily close to `1 / 2` under the null
  obtain ⟨⟨n, i⟩, hnB, hi⟩ : (B ∩ Prod.snd ⁻¹' {0}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := Q) ?_
    rwa [measure_inter_conull hQ]
  obtain rfl : i = 0 := hi
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨a, hba, ha⟩ := exists_between hb
  have ha_top : a ≠ ∞ := (ha.trans (by simp)).ne
  obtain ⟨P, hP, hPa⟩ := exists_mem_constraintNull_compensatedConstraint c (a := a.toReal)
    ENNReal.toReal_nonneg (by
      have := (ENNReal.toReal_lt_toReal ha_top (by simp)).2 ha
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
      linarith) n
  rw [ENNReal.ofReal_toReal ha_top] at hPa
  exact hba.trans_le ((hPa.trans (measure_mono (singleton_subset_iff.2 hnB))).trans
    (le_iSup₂ (f := fun P _ ↦ P B) P hP))

/-- **The bipolar rate is `log 2`**, for every function `c` and every probability measure carried by
the first copy of `ℕ`. -/
theorem bipolarRate_constraintNull_range_compensatedConstraint (c : ℕ → ℝ)
    [IsProbabilityMeasure Q] (hQ : Q (Prod.snd ⁻¹' {0})ᶜ = 0) :
    bipolarRate Q (constraintNull (range (compensatedConstraint c))) = ENNReal.log 2 := by
  rw [bipolarRate_eq_maxEPower_of_convex Q
    (fun P hP ↦ (isProbabilityMeasure_of_mem_constraintNull hP).measure_univ.le)
    (convex_constraintNull _), maxEPower_constraintNull_range_compensatedConstraint c hQ]

/-! ### The smallest relative entropy -/

/-- A law of the null integrates the function equal to `c n` at `(n, 0)` and to `0` on the two other
copies of `ℕ`. -/
theorem integrable_of_mem_constraintNull_compensatedConstraint
    (hP : P ∈ constraintNull (range (compensatedConstraint c))) :
    Integrable (fun x ↦ ![c x.1, 0, 0] x.2) P := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  have h := (integrable_of_mem_constraintNull hP (mem_range_self none)).2
  rw [HasFiniteIntegral, lintegral_nat_prod_fin_three] at h ⊢
  refine (tsum_le_tsum fun n ↦ ?_).trans_lt h
  simp only [compensatedConstraint_none, Matrix.cons_val, eNorm_zero, zero_mul, add_zero, zero_add]
  exact (mul_le_mul_right
    (measure_singleton_le_of_mem_constraintNull_compensatedConstraint hP n) _).trans le_self_add

/-- **The smallest relative entropy is infinite** when the alternative, the image of a finite
measure `ν` on the first copy of `ℕ`, does not integrate `log⁺ (c n)`
[EVR26, Note 72, Counterexample 10]. -/
theorem klInf_constraintNull_range_compensatedConstraint_eq_top {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hc : ¬ Integrable (fun n ↦ Real.posLog (c n)) ν) :
    klInf (ν.map (·, 0)) (constraintNull (range (compensatedConstraint c))) = ⊤ := by
  by_contra h
  obtain ⟨P, hP, hνP⟩ := klInf_lt_top_iff.1 (Ne.lt_top h)
  have := isProbabilityMeasure_of_mem_constraintNull hP
  have h1 := integrable_posLog_of_klIntegral_ne_top
    (integrable_of_mem_constraintNull_compensatedConstraint hP) hνP.ne
  rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable (by fun_prop)] at h1
  exact hc (by simpa [Function.comp_def] using h1)

/-- A measure on `ℕ` with infinitely many atoms does not integrate the inverse of the masses of its
atoms. -/
private lemma not_integrable_inv_measureReal_singleton {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hν : {n | ν {n} ≠ 0}.Infinite) : ¬ Integrable (fun n ↦ (ν.real {n})⁻¹) ν := by
  intro h
  refine h.2.ne ?_
  rw [lintegral_countable']
  have h1 (n : ℕ) : ‖(ν.real {n})⁻¹‖ₑ * ν {n} = {n | ν {n} ≠ 0}.indicator 1 n := by
    by_cases hn : ν {n} = 0
    · simp [hn]
    · rw [indicator_of_mem (by simpa using hn), Real.eNorm_eq_ofReal (by positivity),
        measureReal_def, ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (by simpa using hn),
        ENNReal.inv_mul_cancel hn (measure_ne_top ν _), Pi.one_apply]
  simp_rw [h1]
  rw [← tsum_subtype {n | ν {n} ≠ 0} (1 : ℕ → ℝ≥0∞)]
  simp only [Pi.one_apply, ENNReal.tsum_set_one, hν.encard_eq, ENat.toENNReal_top]

/-- **Countably many bounded constraints with an infinite smallest relative entropy**
[EVR26, Note 72, Counterexample 10]. Let the alternative be carried by the first copy of `ℕ`, with
infinitely many atoms `(n, 0)`, of masses `q n`. For the function `c n = exp (1 / q n)`, the
smallest relative entropy to the null is infinite, although every constraint is bounded by `1` on
this copy of `ℕ` and the largest e-power is `log 2`. -/
theorem klInf_constraintNull_range_compensatedConstraint_exp_inv_eq_top {ν : Measure ℕ}
    [IsFiniteMeasure ν] (hν : {n | ν {n} ≠ 0}.Infinite) :
    klInf (ν.map (·, 0)) (constraintNull (range
      (compensatedConstraint fun n ↦ Real.exp (ν.real {n})⁻¹))) = ⊤ := by
  refine klInf_constraintNull_range_compensatedConstraint_eq_top fun h ↦
    not_integrable_inv_measureReal_singleton hν (h.congr (.of_forall fun n ↦ ?_))
  simp [Real.posLog, measureReal_nonneg]

end ProbabilityTheory
