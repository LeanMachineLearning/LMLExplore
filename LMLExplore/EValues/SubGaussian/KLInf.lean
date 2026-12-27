/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.SubGaussian.Null
import LMLExplore.EValues.ConstraintNull.SharpTail
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.Probability.Moments.SubGaussian.Basic
import Statlib.Divergence.KullbackLeibler.CondKL
import TauCeti.Probability.Moments.SubGaussian

/-!
# The smallest relative entropy to the two-sided sub-Gaussian null

For `σ2 > 0`, the smallest relative entropy `klInf Q (subgaussianNull σ2)` from a finite measure `Q`
on the line to the two-sided `σ2`-sub-Gaussian null is finite exactly when `Q` has a finite second
moment. For a probability measure `Q`, it is at most `log 2 * ∫ ⌈x ^ 2 / σ2⌉₊ ∂Q`.

From the point mass at `x`, it is `-log c`, where `c` is the supremum of the probability of the
half-line `[|x|, ∞)` over the null, studied in `LMLExplore.EValues.ConstraintNull.SharpTail`. At
`x = ±√σ2`, and so at `x = 1` for the variance `1`, it is `log 2`, and the bound above is an
equality.

## Main statements

* `ProbabilityTheory.klInf_subgaussianNull_le`: for `σ2 ≠ 0` and a finite measure `Q` of mass `m`,
  the smallest relative entropy is at most `log 2 * ∫ ⌈x ^ 2 / σ2⌉₊ ∂Q + m log m`.
* `ProbabilityTheory.klInf_subgaussianNull_ne_top_iff`: for `σ2 ≠ 0` and a finite measure `Q`, it is
  finite if and only if `Q` has a finite second moment [EVR26, Note 72]. One direction,
  `ProbabilityTheory.memLp_id_two_of_klInf_subgaussianNull_ne_top`, holds for `σ2 = 0` as well.
* `ProbabilityTheory.klInf_dirac_subgaussianNull`: from the point mass at `x`, it is
  `-log (⨆ μ ∈ subgaussianNull σ2, μ [|x|, ∞))`, for every `x` and every `σ2`.
* `ProbabilityTheory.klInf_dirac_subgaussianNull_of_sq_eq`: it is `log 2` for `x ^ 2 = σ2 ≠ 0`
  [EVR26, Note 72].

## Implementation notes

The theorems on the second moment and on the point mass at `1` are adapted from
`klInf_subgaussianNull_ne_top_iff` and `klInf_dirac_one_subgaussianNull` in
`EValuesResearch/Results/InfiniteConstraints/Compact.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where `Q` is a probability measure and only the point mass at `1` for the variance
`1` is treated.

*A finite value implies a finite second moment.* Under a member `P` of the null, `exp (s x ^ 2)` is
integrable for `2 σ2 s < 1` (`ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sq` of
Tau Ceti), and a finite relative entropy from `Q` to `P` transfers the integrability of the positive
part of its logarithm to `Q`.

*Upper bound.* Let `κ x` be the law of `x / n` times a sum of `n = ⌈x ^ 2 / σ2⌉₊` independent
uniform signs, a member of the null with mass at least `2⁻¹ ^ n` at `x`. The null contains the
mixture of the laws `κ x` over the normalization of `Q`, and by the data-processing inequality the
divergence from `Q` to `κ ∘ₘ Q` is at most the integral over `x` of the divergence
`-log (κ x {x}) ≤ n log 2` from the point mass at `x` to `κ x`. The source uses instead a member of
the null above the measure of density `ε exp (- K x ^ 2)` with respect to `Q`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {σ2 : ℝ≥0} {Q : Measure ℝ}

/-- **An upper bound of the smallest relative entropy to the sub-Gaussian null.** For `σ2 ≠ 0` and a
finite measure `Q` on the line of mass `m`, the smallest relative entropy from `Q` to the two-sided
`σ2`-sub-Gaussian null is at most `log 2 * ∫ ⌈x ^ 2 / σ2⌉₊ ∂Q + m log m`. The integral is a lower
integral, possibly infinite, and the last term is `0` for a probability measure. -/
theorem klInf_subgaussianNull_le (hσ2 : σ2 ≠ 0) (Q : Measure ℝ) [IsFiniteMeasure Q] :
    klInf Q (subgaussianNull σ2) ≤
      ((ENNReal.ofReal (Real.log 2) * ∫⁻ x, ⌈x ^ 2 / σ2⌉₊ ∂Q : ℝ≥0∞) : EReal) +
        ((Real.log (Q.real univ) * Q.real univ : ℝ) : EReal) := by
  rcases eq_zero_or_neZero Q with rfl | hQ
  · refine (klInf_le_klIntegral (dirac_zero_mem_subgaussianNull σ2)).trans ?_
    simp [klIntegral_of_ac_of_integrable (Measure.AbsolutelyContinuous.zero _)]
  obtain ⟨κ, hκ1, hκ⟩ :=
    exists_kernel_hasSubgaussianMGF_le_measure_singleton (pos_iff_ne_zero.2 hσ2)
  -- the member of the null is the mixture of the laws `κ x` over the normalization of `Q`
  have hm0 : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top Q univ)
  have hm : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (NeZero.ne (Q univ))
  have hP : (Q univ)⁻¹ • (κ ∘ₘ Q) ∈ subgaussianNull σ2 := by
    rw [← Measure.comp_smul]
    exact comp_mem_subgaussianNull <| ae_of_all _ fun x ↦
      mem_subgaussianNull_iff_hasSubgaussianMGF.2 ⟨inferInstance, (hκ x).1⟩
  -- the divergence of the point mass at `x` to `κ x`
  have hdirac (x : ℝ) :
      klDiv (Measure.dirac x) (κ x) ≤ ENNReal.ofReal (Real.log 2) * ⌈x ^ 2 / σ2⌉₊ := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← klIntegral_eq_klDiv (by simp),
      klIntegral_dirac_left, ← ENNReal.log_inv]
    calc ENNReal.log (κ x {x})⁻¹ ≤ ENNReal.log (2 ^ ⌈x ^ 2 / σ2⌉₊) :=
          ENNReal.log_le_log (ENNReal.inv_le_iff_inv_le.2 (by simpa [ENNReal.inv_pow] using
            (hκ x).2.2))
      _ = _ := by
          rw [ENNReal.log_pow, mul_comm, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
            max_eq_left (Real.log_nonneg one_le_two), ← ENNReal.log_ofReal_of_pos two_pos]
          simp
  have hdiv : klDiv Q (κ ∘ₘ Q) ≤ ENNReal.ofReal (Real.log 2) * ∫⁻ x, ⌈x ^ 2 / σ2⌉₊ ∂Q := by
    calc klDiv Q (κ ∘ₘ Q) = klDiv (Kernel.id ∘ₘ Q) (κ ∘ₘ Q) := by rw [Measure.id_comp]
      _ ≤ ∫⁻ x, klDiv (Measure.dirac x) (κ x) ∂Q := by
        simpa [condKL_eq_lintegral, Kernel.id_apply] using klDiv_comp_left_le Q Kernel.id κ
      _ ≤ _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono hdirac
  refine (klInf_le_klIntegral hP).trans ?_
  rw [klIntegral_smul_right hm0 hm, klIntegral_eq_klDiv (by simp), ENNReal.toReal_inv,
    Real.log_inv, sub_eq_add_neg, ← EReal.coe_neg, neg_mul, neg_neg]
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.2 hdiv) le_rfl

/-- A finite measure on the line at finite smallest relative entropy to the two-sided
`σ2`-sub-Gaussian null has a finite second moment. -/
theorem memLp_id_two_of_klInf_subgaussianNull_ne_top [IsFiniteMeasure Q]
    (h : klInf Q (subgaussianNull σ2) ≠ ⊤) : MemLp id 2 Q := by
  obtain ⟨P, hP, hQP⟩ := klInf_lt_top_iff.1 h.lt_top
  obtain ⟨hP1, hPσ⟩ := mem_subgaussianNull_iff_hasSubgaussianMGF.1 hP
  -- `exp (s x ^ 2)` is `P`-integrable for `s = 1 / (4 σ2 + 1)`
  have hs : 0 < (4 * σ2 + 1 : ℝ)⁻¹ := by positivity
  have hPs := hPσ.integrable_exp_mul_sq (s := (4 * σ2 + 1 : ℝ)⁻¹) <| by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [σ2.coe_nonneg]
  have hQs := integrable_posLog_of_klIntegral_ne_top hPs hQP.ne
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    ((integrable_const_mul_iff hs.ne'.isUnit _).1 (hQs.congr (ae_of_all _ fun x ↦ ?_)))
  simp only [Real.posLog_apply, Real.log_exp]
  exact max_eq_right (by positivity)

/-- **When the smallest relative entropy to the sub-Gaussian null is finite** [EVR26, Note 72]: for
`σ2 ≠ 0`, the smallest relative entropy from a finite measure `Q` on the line to the two-sided
`σ2`-sub-Gaussian null is finite if and only if `Q` has a finite second moment. -/
theorem klInf_subgaussianNull_ne_top_iff (hσ2 : σ2 ≠ 0) [IsFiniteMeasure Q] :
    klInf Q (subgaussianNull σ2) ≠ ⊤ ↔ MemLp id 2 Q := by
  refine ⟨memLp_id_two_of_klInf_subgaussianNull_ne_top, fun h ↦ ?_⟩
  have hint : ∫⁻ x, ⌈x ^ 2 / σ2⌉₊ ∂Q ≠ ⊤ := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2 / σ2 + 1) Q :=
      (h.integrable_sq.div_const _).add (integrable_const 1)
    refine ne_top_of_le_ne_top h1.lintegral_lt_top.ne (lintegral_mono fun x ↦ ?_)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (by positivity)).le
  refine ne_top_of_le_ne_top ?_ (klInf_subgaussianNull_le hσ2 Q)
  exact EReal.add_ne_top (mt EReal.coe_ennreal_eq_top_iff.1
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint)) (EReal.coe_ne_top _)

/-- **The smallest relative entropy from a point mass to the sub-Gaussian null**: from the point
mass at `x`, it is `-log c`, where `c` is the supremum of the probability of `[|x|, ∞)` over the
two-sided `σ2`-sub-Gaussian null. -/
theorem klInf_dirac_subgaussianNull (σ2 : ℝ≥0) (x : ℝ) :
    klInf (Measure.dirac x) (subgaussianNull σ2) =
      -ENNReal.log (⨆ μ ∈ subgaussianNull σ2, μ (Ici |x|)) := by
  rw [← iSup_measure_singleton_subgaussianNull]
  refine klInf_dirac (fun μ hμ ↦ ?_) x
  have := isProbabilityMeasure_of_mem_subgaussianNull hμ
  infer_instance

/-- The smallest relative entropy from the point mass at `x`, where `x ^ 2 = σ2 ≠ 0`, to the
two-sided `σ2`-sub-Gaussian null is `log 2`. For `σ2 = 1`, this is its value at the point mass at
`1` [EVR26, Note 72]. -/
theorem klInf_dirac_subgaussianNull_of_sq_eq (hσ2 : σ2 ≠ 0) {x : ℝ} (hx : x ^ 2 = σ2) :
    klInf (Measure.dirac x) (subgaussianNull σ2) = Real.log 2 := by
  rw [klInf_dirac_subgaussianNull, ← Real.sqrt_sq_eq_abs, hx,
    iSup_measure_Ici_sqrt_subgaussianNull (pos_iff_ne_zero.2 hσ2), one_div, ENNReal.log_inv,
    neg_neg]
  simpa using ENNReal.log_ofReal_of_pos (x := 2) two_pos

end ProbabilityTheory
