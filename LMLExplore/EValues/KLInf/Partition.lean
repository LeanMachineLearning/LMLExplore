/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf
import LMLExplore.EValues.EVariable
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner

/-!
# The largest e-power through finite partitions

For a probability measure `Q` on `Ω` and a null `S` of measures of mass at most one, the largest
e-power `maxEPower Q S` is the supremum, over the finite measurable partitions of `Ω`, of the
largest e-power of the image of `Q` against the image of the null on the cells. A finite
measurable partition is a measurable map `f : Ω → Fin m`, whose fibers are the cells, as in
`ProbabilityTheory.partitionDivergence`.

Data processing (`ProbabilityTheory.maxEPower_map_le`) gives one inequality. For the other, an
e-variable with expected logarithm above a real `r` gives a bounded measurable `g` with `exp g` an
e-variable and mean above `r`
(`ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`). A step function
`h ∘ f` close to `g` from below (`LMLExplore.exists_measurable_fin_step_le`) still has mean above
`r`, and `exp h` is an e-variable for the image of the null on the cells of `f`.

## Main statements

* `ProbabilityTheory.maxEPower_eq_iSup_maxEPower_map`: the largest e-power is the supremum of the
  largest e-powers of the images on the finite measurable partitions.

## Implementation notes

The statement gives the upper bound in the partition formula for the bipolar rate
(`ProbabilityTheory.bipolarRate_eq_iSup_iInf_klDiv_map`) [EVR26, Note 43, Theorem 4]. The
statement and its proof are adapted from `eintegral_log_le_iSup_iInf_klDiv_map` of
`EValuesResearch/Results/PartitionRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore: the source bounds the
expected logarithm of one e-variable for a null of probability measures by the supremum of the
smallest relative entropies to the images, and the statement here is the equality for the largest
e-powers of the images, for a null of measures of mass at most one.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)}

/-- **The largest e-power through finite partitions.** For a probability measure `Q` and a null of
measures of mass at most one, the largest e-power is the supremum, over the finite measurable
partitions of `Ω` (measurable maps `f : Ω → Fin m`), of the largest e-power of the image of `Q`
against the image of the null: e-variables that are functions of a finite partition approach the
largest e-power. -/
theorem maxEPower_eq_iSup_maxEPower_map (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P Set.univ ≤ 1) :
    maxEPower Q S =
      ⨆ (m : ℕ) (f : Ω → Fin m) (_ : Measurable f), maxEPower (Q.map f) (mapNull f S) := by
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
    (iSup₂_le fun m f ↦ iSup_le fun hf ↦ maxEPower_map_le Q hf)
  obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨X, hX, hrX⟩ := lt_maxEPower_iff.1 hr
  -- a bounded `g` with `exp g` an e-variable and mean above `r`
  obtain ⟨N, g, hgm, hgN, hgS, hrg⟩ := hX.exists_bounded_lt_integral_of_lt_eintegral_log Q hS hrX
  -- a step function `h ∘ π` below `g`, at distance at most `(∫ g ∂Q - r) / 2`
  obtain ⟨m, π, h, hπ, hgh, hhN⟩ := LMLExplore.exists_measurable_fin_step_le hgm hgN
    (half_pos (sub_pos.2 hrg))
  -- `exp h` is an e-variable for the image of the null on the cells
  have hY : IsEVar (fun j ↦ ENNReal.ofReal (Real.exp (h j))) (mapNull π S) := by
    refine ⟨measurable_of_finite _, fun ν hν ↦ ?_⟩
    obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hν
    rw [lintegral_map (measurable_of_finite _) hπ]
    exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (hgh x).2)).trans (hgS P hP)
  refine hcr.le.trans (le_trans ?_ (le_iSup_of_le m (le_iSup_of_le π (le_iSup_of_le hπ
    (hY.eintegral_log_le_maxEPower _)))))
  -- its expected logarithm is the mean of `h ∘ π`, at least `∫ g ∂Q - (∫ g ∂Q - r) / 2`
  have hgint := LMLExplore.integrable_of_abs_le hgm hgN Q
  have hint : Integrable (fun x ↦ h (π x)) Q :=
    LMLExplore.integrable_of_abs_le ((measurable_of_finite h).comp hπ) (fun x ↦ hhN (π x)) Q
  rw [eintegral_map (f := fun j ↦ ENNReal.log (ENNReal.ofReal (Real.exp (h j))))
    (measurable_of_finite _) hπ]
  simp_rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  rw [eintegral_eq_integral hint, EReal.coe_le_coe_iff]
  have hle : ∫ x, (g x - (∫ y, g y ∂Q - r) / 2) ∂Q ≤ ∫ x, h (π x) ∂Q :=
    integral_mono (hgint.sub (integrable_const _)) hint fun x ↦ (hgh x).1
  rw [integral_sub hgint (integrable_const _), integral_const, probReal_univ, one_smul] at hle
  linarith

end ProbabilityTheory
