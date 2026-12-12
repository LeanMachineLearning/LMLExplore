/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Calibrator
public import LMLExplore.EValues.MultipleTesting.Truncation
public import Mathlib.NumberTheory.Harmonic.Defs
import LMLExplore.NumberTheory.Harmonic.Basic

/-!
# The Benjamini–Yekutieli procedure

For `K` hypotheses with p-values `p i`, the procedure of Benjamini and Yekutieli at level `α`
[BY01] is the procedure of Benjamini and Hochberg at the smaller level `α / ℓ_K`, with
`ℓ_K = 1 + 1 / 2 + ⋯ + 1 / K` the harmonic number. This correction of the level makes the false
discovery rate at most `α * #N / K`, with `N` the true nulls, whatever the dependence of the
p-values. As elsewhere in this directory, the procedure of Benjamini and Hochberg is e-BH applied to
the inverse p-values `(p i)⁻¹`.

The procedure is also e-BH applied to calibrated p-values at the uncorrected level `α` [RW,
Proposition 9.16], so that its validity is an instance of that of e-BH for e-variables. The
**Benjamini–Yekutieli calibrator** (`ProbabilityTheory.byCalibrator K α`) is
`x ↦ T (α / (ℓ_K * x)) / α`, with `T` the truncation `ProbabilityTheory.eBHTruncation K` to the
grid `{K / j | 1 ≤ j ≤ K} ∪ {0}`. For `α ≠ 0` and `1 ≤ j ≤ K`, it is at least `K / (α * j)` exactly
on `[0, α * j / (K * ℓ_K)]`. The harmonic number is written `ENNReal.ofReal (harmonic K)`, with
Mathlib's rational `harmonic`.

## Main definitions

* `ProbabilityTheory.byCalibrator K α`: the Benjamini–Yekutieli calibrator for `K` hypotheses at
  level `α`.

## Main statements

* `ProbabilityTheory.div_le_byCalibrator_iff`: for `1 ≤ j ≤ K` and `α ≠ 0`,
  `K / (α * j) ≤ byCalibrator K α x` exactly when `x ≤ α * j / (K * ℓ_K)`.
* `ProbabilityTheory.IsPVar.isEVar_byCalibrator`: the calibrator turns p-variables into
  e-variables, for every null and at every level.
* `ProbabilityTheory.IsExactPVar.lintegral_byCalibrator_eq_one`: for `0 < α ≤ ℓ_K`, the
  calibrated exact p-variables have expectation `1`.
* `ProbabilityTheory.isPToECalibrator_byCalibrator`: for `α ≤ ℓ_K`, `byCalibrator K α` is a p-to-e
  calibrator [RW, Proposition 9.16 (i)].
* `ProbabilityTheory.isSelfConsistent_byCalibrator_iff`: for `α ≠ ∞`, the sets self-consistent at
  level `α` for the calibrated p-values are those self-consistent at level `α / ℓ_K` for the inverse
  p-values.
* `ProbabilityTheory.eBH_byCalibrator`: for `α ≠ ∞`, e-BH of the calibrated p-values at level `α`
  is the Benjamini–Yekutieli procedure [RW, Proposition 9.16 (ii)].
* `ProbabilityTheory.lintegral_fdp_le_of_isSelfConsistent_inv_div_harmonic`: every rejection
  procedure self-consistent at level `α / ℓ_K` for the inverse p-values has false discovery rate at
  most `α * #N / K`, with no assumption on the dependence of the p-variables.
* `ProbabilityTheory.lintegral_fdp_eBH_inv_div_harmonic_le`: in particular, the
  Benjamini–Yekutieli procedure has false discovery rate at most `α * #N / K`, with no assumption on
  the dependence of the p-variables [BY01, Theorem 1.3].

## Implementation notes

Adapted from `DeHeide2026Dynamic/ForLMLExplore/EValues/MultipleTesting/BenjaminiYekutieli.lean` in
`RemyDegenne/DeHeide2026Dynamic` at commit `b5cd2f2f89fb46165e042083722aeddb2c013ada` (Apache 2.0).

## References

* [BY01] Y. Benjamini and D. Yekutieli, *The control of the false discovery rate in multiple
  testing under dependency*, Ann. Statist. 29 (2001), 1165–1188.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {K j : ℕ} {α x : ℝ≥0∞} {S : Set (Measure Ω)}
  {P : Measure Ω} {p : Ω → ℝ≥0∞}

/-! ### The calibrator -/

/-- The **Benjamini–Yekutieli calibrator** for `K` hypotheses at level `α`
[RW, Proposition 9.16 (i)]: `x ↦ T (α / (ℓ_K * x)) / α`, with `ℓ_K` the harmonic number and `T` the
truncation to the grid `{K / j | 1 ≤ j ≤ K} ∪ {0}` of e-BH. -/
noncomputable def byCalibrator (K : ℕ) (α x : ℝ≥0∞) : ℝ≥0∞ :=
  eBHTruncation K (α / (ENNReal.ofReal (harmonic K) * x)) / α

theorem byCalibrator_def (K : ℕ) (α x : ℝ≥0∞) :
    byCalibrator K α x = eBHTruncation K (α / (ENNReal.ofReal (harmonic K) * x)) / α :=
  (rfl)

/-- For no hypothesis, the calibrator is `0`. -/
@[simp]
theorem byCalibrator_zero_left (α x : ℝ≥0∞) : byCalibrator 0 α x = 0 := by
  simp [byCalibrator_def]

/-- At level `0`, the calibrator is `0`. -/
@[simp]
theorem byCalibrator_zero_level (K : ℕ) (x : ℝ≥0∞) : byCalibrator K 0 x = 0 := by
  simp [byCalibrator_def]

/-- At level `∞`, the calibrator is `0`. -/
@[simp]
theorem byCalibrator_top_level (K : ℕ) (x : ℝ≥0∞) : byCalibrator K ∞ x = 0 := by
  simp [byCalibrator_def]

/-- The calibrated value of the p-value `0` is `K / α`, at a level `α ≠ 0`. -/
@[simp]
theorem byCalibrator_zero_right (K : ℕ) (hα₀ : α ≠ 0) : byCalibrator K α 0 = K / α := by
  simp [byCalibrator_def, ENNReal.div_zero hα₀]

/-- The calibrated value of the p-value `∞` is `0`. -/
@[simp]
theorem byCalibrator_top_right (K : ℕ) (α : ℝ≥0∞) : byCalibrator K α ∞ = 0 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · simp [byCalibrator_def, ENNReal.mul_top (ENNReal.ofReal_harmonic_ne_zero hK)]

/-- The calibrator is antitone: smaller p-values have larger calibrated values. -/
theorem antitone_byCalibrator (K : ℕ) (α : ℝ≥0∞) : Antitone (byCalibrator K α) := fun x y hxy ↦ by
  simp only [byCalibrator_def]
  gcongr
  exact monotone_eBHTruncation K (by gcongr)

@[fun_prop]
theorem measurable_byCalibrator (K : ℕ) (α : ℝ≥0∞) : Measurable (byCalibrator K α) :=
  (antitone_byCalibrator K α).measurable

/-- The grid point `K / j` is at most `α / (ℓ_K * x)`, the value that the calibrator truncates,
exactly when `x ≤ α * j / (K * ℓ_K)`. -/
private lemma div_le_div_harmonic_mul_iff (hj : 1 ≤ j) (hjK : j ≤ K) (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    (K : ℝ≥0∞) / j ≤ α / (ENNReal.ofReal (harmonic K) * x) ↔
      x ≤ α * j / (K * ENNReal.ofReal (harmonic K)) := by
  have hj₀ : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hK₀ : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hℓ := ENNReal.ofReal_harmonic_ne_zero (K := K) (by omega)
  -- both sides say that `K * ℓ_K * x ≤ α * j`
  calc (K : ℝ≥0∞) / j ≤ α / (ENNReal.ofReal (harmonic K) * x)
      ↔ K * (ENNReal.ofReal (harmonic K) * x) ≤ α * j := by
        rw [ENNReal.le_div_iff_mul_le (Or.inr hα₀) (Or.inr hα), ← ENNReal.mul_div_right_comm,
          ENNReal.div_le_iff hj₀ (by finiteness)]
    _ ↔ x * (K * ENNReal.ofReal (harmonic K)) ≤ α * j := by rw [← mul_assoc, mul_comm x]
    _ ↔ x ≤ α * j / (K * ENNReal.ofReal (harmonic K)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hK₀ hℓ)) (Or.inl (by finiteness))).symm

/-- **The superlevel sets of the calibrator**: for `1 ≤ j ≤ K` and a level `α ≠ 0`, the calibrated
value of `x` is at least `K / (α * j)` exactly when `x ≤ α * j / (K * ℓ_K)`. -/
theorem div_le_byCalibrator_iff (hj : 1 ≤ j) (hjK : j ≤ K) (hα₀ : α ≠ 0) :
    (K : ℝ≥0∞) / (α * j) ≤ byCalibrator K α x ↔
      x ≤ α * j / (K * ENNReal.ofReal (harmonic K)) := by
  rcases eq_or_ne α ∞ with rfl | hα
  · have hj₀ : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h : (K : ℝ≥0∞) * ENNReal.ofReal (harmonic K) ≠ ∞ := by finiteness
    simp [ENNReal.top_mul hj₀, ENNReal.top_div_of_ne_top h]
  have h : (K : ℝ≥0∞) / (α * j) * α = K / j := by
    rw [← ENNReal.mul_div_right_comm, mul_comm α, ENNReal.mul_div_mul_right _ _ hα₀ hα]
  rw [byCalibrator_def, ENNReal.le_div_iff_mul_le (Or.inl hα₀) (Or.inl hα), h,
    div_le_eBHTruncation_iff hj hjK, div_le_div_harmonic_mul_iff hj hjK hα₀ hα]

/-- The calibrated value of `x` is `0` when `α < ℓ_K * x`. -/
theorem byCalibrator_eq_zero_of_lt (h : α < ENNReal.ofReal (harmonic K) * x) :
    byCalibrator K α x = 0 := by
  rw [byCalibrator_def, eBHTruncation_of_lt_one, ENNReal.zero_div]
  exact ENNReal.div_lt_of_lt_mul (by rwa [one_mul])

/-! ### The calibrated p-variables are e-variables -/

/-- The weights of the layer-cake formula of the truncation, applied to the thresholds
`α * j / (K * ℓ_K)` of the calibrator, sum to the level `α`. -/
private lemma div_harmonic_add_sum_Ico_eq (hK : K ≠ 0) (α : ℝ≥0∞) :
    α / ENNReal.ofReal (harmonic K) + ∑ j ∈ Ico 1 K, (K : ℝ≥0∞) / (j * (j + 1)) *
      (α * j / (K * ENNReal.ofReal (harmonic K))) = α := by
  have hK₀ : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hℓ := ENNReal.ofReal_harmonic_ne_zero hK
  -- the term of index `j` is `(α / ℓ_K) / (j + 1)`
  have hterm (j : ℕ) (hj : j ∈ Ico 1 K) : (K : ℝ≥0∞) / (j * (j + 1)) *
      (α * j / (K * ENNReal.ofReal (harmonic K))) =
        α / ENNReal.ofReal (harmonic K) * ((j : ℝ≥0∞) + 1)⁻¹ := by
    have hj₀ : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by grind)
    calc _ = (K * j * α) / (K * j * ((j + 1) * ENNReal.ofReal (harmonic K))) := by
          rw [← ENNReal.mul_div_mul_comm (Or.inr (by finiteness)) (Or.inl (by finiteness))]
          ring_nf
      _ = α / ((j + 1) * ENNReal.ofReal (harmonic K)) :=
          ENNReal.mul_div_mul_left _ _ (mul_ne_zero hK₀ hj₀) (by finiteness)
      _ = _ := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inr hℓ), div_eq_mul_inv]
          ring
  have hsum : 1 + ∑ j ∈ Ico 1 K, ((j : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (harmonic K) := by
    rw [ENNReal.ofReal_harmonic_eq_sum_range, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hK)]
    simp
  rw [sum_congr rfl hterm, ← mul_sum, ← mul_one_add, hsum,
    ENNReal.div_mul_cancel hℓ (by finiteness)]

/-- **The layer-cake formula for the calibrator**: the expectation of the calibrated value of `p`
in terms of its distribution function at the thresholds `α * j / (K * ℓ_K)`. -/
private lemma lintegral_byCalibrator_eq (hK : K ≠ 0) (hα₀ : α ≠ 0) (hp : AEMeasurable p P) :
    ∫⁻ ω, byCalibrator K α (p ω) ∂P = (P {ω | p ω ≤ α / ENNReal.ofReal (harmonic K)} +
      ∑ j ∈ Ico 1 K, (K : ℝ≥0∞) / (j * (j + 1)) *
        P {ω | p ω ≤ α * j / (K * ENNReal.ofReal (harmonic K))}) / α := by
  rcases eq_or_ne α ∞ with rfl | hα
  · simp
  have hK₀ : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  -- the threshold of index `K`, for the grid point `K / K = 1`, is `α / ℓ_K`
  have hone (ω : Ω) : 1 ≤ α / (ENNReal.ofReal (harmonic K) * p ω) ↔
      p ω ≤ α / ENNReal.ofReal (harmonic K) := by
    rw [← ENNReal.div_self hK₀ (by finiteness),
      div_le_div_harmonic_mul_iff (Nat.one_le_iff_ne_zero.2 hK) le_rfl hα₀ hα,
      mul_comm (K : ℝ≥0∞), ENNReal.mul_div_mul_right _ _ hK₀ (by finiteness)]
  simp_rw [byCalibrator_def, div_eq_mul_inv _ α]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hα₀),
    lintegral_eBHTruncation hK ((hp.const_mul _).const_div _)]
  simp_rw [hone]
  congr 2
  refine sum_congr rfl fun j hj ↦ ?_
  simp_rw [div_le_div_harmonic_mul_iff (mem_Ico.1 hj).1 (mem_Ico.1 hj).2.le hα₀ hα]

/-- **The Benjamini–Yekutieli calibrator turns p-variables into e-variables**, for every number
`K` of hypotheses, every level and every null. -/
theorem IsPVar.isEVar_byCalibrator (hp : IsPVar p S) (K : ℕ) (α : ℝ≥0∞) :
    IsEVar (fun ω ↦ byCalibrator K α (p ω)) S := by
  refine ⟨(measurable_byCalibrator K α).comp hp.measurable, fun P hP ↦ ?_⟩
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp
  rw [lintegral_byCalibrator_eq hK hα₀ hp.measurable.aemeasurable]
  refine le_trans ?_ (ENNReal.div_self_le_one (a := α))
  gcongr
  refine le_of_le_of_eq ?_ (div_harmonic_add_sum_Ico_eq hK α)
  gcongr <;> exact hp.measure_le_le P hP _

/-- **The calibrated exact p-variables have expectation `1`** [RW, proof of Proposition 9.16]: for
a level `0 < α ≤ ℓ_K`, the calibrated value of an exact p-variable for a null `S` has expectation
`1` under every member of `S`. -/
theorem IsExactPVar.lintegral_byCalibrator_eq_one (hp : IsExactPVar p S) (hP : P ∈ S)
    (hα₀ : α ≠ 0) (hα : α ≤ ENNReal.ofReal (harmonic K)) :
    ∫⁻ ω, byCalibrator K α (p ω) ∂P = 1 := by
  have hK : K ≠ 0 := by
    rintro rfl
    exact hα₀ (by simpa using hα)
  have hle (j : ℕ) (hj : j ∈ Ico 1 K) : α * j / (K * ENNReal.ofReal (harmonic K)) ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, mul_comm (K : ℝ≥0∞)]
    gcongr
    exact (mem_Ico.1 hj).2.le
  rw [lintegral_byCalibrator_eq hK hα₀ hp.measurable.aemeasurable,
    hp.measure_le_eq P hP _ (ENNReal.div_le_of_le_mul (by rwa [one_mul])),
    sum_congr rfl fun j hj ↦ by rw [hp.measure_le_eq P hP _ (hle j hj)],
    div_harmonic_add_sum_Ico_eq hK, ENNReal.div_self hα₀ (ne_top_of_le_ne_top (by finiteness) hα)]

/-- **For a level `α ≤ ℓ_K`, the Benjamini–Yekutieli calibrator is a p-to-e calibrator**
[RW, Proposition 9.16 (i)]. -/
theorem isPToECalibrator_byCalibrator (hα : α ≤ ENNReal.ofReal (harmonic K)) :
    IsPToECalibrator (byCalibrator K α) := by
  refine isPToECalibrator_iff_isEVar.2 ⟨antitone_byCalibrator K α, fun x hx ↦ ?_,
    isExactPVar_ofReal_volume.toIsPVar.isEVar_byCalibrator K α⟩
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  refine byCalibrator_eq_zero_of_lt (hα.trans_lt ?_)
  simpa using ENNReal.mul_lt_mul_right (ENNReal.ofReal_harmonic_ne_zero hK) (by finiteness) hx

/-! ### The Benjamini–Yekutieli procedure -/

section Procedure

variable [Fintype ι]

/-- **Calibrating the p-values is dividing the level by `ℓ_K`**, for self-consistency: for `K`
hypotheses and a level `α ≠ ∞`, a set is self-consistent at level `α` for the calibrated p-values
exactly when it is self-consistent at level `α / ℓ_K` for the inverse p-values. -/
theorem isSelfConsistent_byCalibrator_iff {p : ι → ℝ≥0∞} {R : Finset ι} (hα : α ≠ ∞) :
    IsSelfConsistent (fun i ↦ byCalibrator (Fintype.card ι) α (p i)) α R ↔
      IsSelfConsistent (fun i ↦ (p i)⁻¹)
        (α / ENNReal.ofReal (harmonic (Fintype.card ι))) R := by
  rw [isSelfConsistent_div_iff,
    ← isSelfConsistent_eBHTruncation_mul_div_iff (e := fun i ↦ (p i)⁻¹ / _) hα]
  congr! 2 with i
  have : Nonempty ι := ⟨i⟩
  have hℓ := ENNReal.ofReal_harmonic_ne_zero (Fintype.card_ne_zero (α := ι))
  rw [byCalibrator_def, ENNReal.div_eq_inv_mul (a := (p i)⁻¹),
    ← ENNReal.mul_inv (Or.inl hℓ) (Or.inl (by finiteness)), ← div_eq_mul_inv]

/-- **The Benjamini–Yekutieli procedure is e-BH of the calibrated p-values** [RW,
Proposition 9.16 (ii)]: for `K` hypotheses and a level `α ≠ ∞`, e-BH at level `α` of the calibrated
p-values is e-BH of the inverse p-values, the procedure of Benjamini and Hochberg, at level
`α / ℓ_K`. -/
theorem eBH_byCalibrator (p : ι → ℝ≥0∞) (hα : α ≠ ∞) :
    eBH (fun i ↦ byCalibrator (Fintype.card ι) α (p i)) α =
      eBH (fun i ↦ (p i)⁻¹) (α / ENNReal.ofReal (harmonic (Fintype.card ι))) := by
  ext i
  simp only [mem_eBH_iff_exists, isSelfConsistent_byCalibrator_iff hα]

/-- **The false discovery rate of self-consistent procedures at the corrected level**: for
p-variables `p i` for the hypotheses `H i`, with no assumption on their dependence, every rejection
procedure self-consistent at level `α / ℓ_K` for the inverse p-values has false discovery rate at
most `α * #N / K` under every measure `P`, with `N` the true nulls of `P` and `K` the number of
hypotheses. -/
theorem lintegral_fdp_le_of_isSelfConsistent_inv_div_harmonic [DecidableEq ι]
    {H : ι → Set (Measure Ω)} {p : ι → Ω → ℝ≥0∞} {D : Ω → Finset ι} (hp : ∀ i, IsPVar (p i) (H i))
    (hD : ∀ ω, IsSelfConsistent (fun i ↦ (p i ω)⁻¹)
      (α / ENNReal.ofReal (harmonic (Fintype.card ι))) (D ω)) (P : Measure Ω) :
    ∫⁻ ω, fdp (trueNulls H P) (D ω) ∂P ≤ α * #(trueNulls H P) / Fintype.card ι := by
  rcases eq_or_ne α ∞ with rfl | hα
  · -- at the level `∞`, the bound is `∞` unless there are no true nulls
    rcases (trueNulls H P).eq_empty_or_nonempty with hN | hN
    · simp [hN]
    · simp [ENNReal.top_mul (Nat.cast_ne_zero.2 hN.card_ne_zero), ENNReal.top_div_of_ne_top]
  exact lintegral_fdp_le_of_isEVar (fun i ↦ (hp i).isEVar_byCalibrator _ α)
    (fun ω ↦ (isSelfConsistent_byCalibrator_iff hα).2 (hD ω)) P

/-- **The false discovery rate of the Benjamini–Yekutieli procedure** [BY01, Theorem 1.3]: for
p-variables `p i` for the hypotheses `H i`, with no assumption on their dependence, the procedure of
Benjamini and Hochberg at level `α / ℓ_K`, written as e-BH of the inverse p-values, has false
discovery rate at most `α * #N / K` under every measure `P`, with `N` the true nulls of `P` and `K`
the number of hypotheses. -/
theorem lintegral_fdp_eBH_inv_div_harmonic_le [DecidableEq ι] {H : ι → Set (Measure Ω)}
    {p : ι → Ω → ℝ≥0∞} (hp : ∀ i, IsPVar (p i) (H i)) (α : ℝ≥0∞) (P : Measure Ω) :
    ∫⁻ ω, fdp (trueNulls H P)
        (eBH (fun i ↦ (p i ω)⁻¹) (α / ENNReal.ofReal (harmonic (Fintype.card ι)))) ∂P ≤
      α * #(trueNulls H P) / Fintype.card ι :=
  lintegral_fdp_le_of_isSelfConsistent_inv_div_harmonic hp (fun _ ↦ isSelfConsistent_eBH) P

end Procedure

end ProbabilityTheory
