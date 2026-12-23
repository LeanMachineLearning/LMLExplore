/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Statlib.Divergence.MutualInformation.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Finite
import LMLExplore.MeasureTheory.Measure.Prod

/-!
# The mutual information: zeros and finite types

The mutual information of a joint law `ρ` on `α × β` is Statlib's `ProbabilityTheory.mutualInfo ρ`,
the Kullback–Leibler divergence of `ρ` from the product of its marginals. On finite types with
measurable singletons it is finite, and for a probability measure it is the sum of the entropies of
the marginals minus the entropy of `ρ`. The mutual information of `μ ⊗ₘ κ` vanishes
exactly when the kernel `κ` is `μ`-almost everywhere constant.

## Main statements

* `ProbabilityTheory.mutualInfo_ne_top`: on finite types with measurable singletons, the mutual
  information of a finite measure is finite.
* `ProbabilityTheory.toReal_mutualInfo_eq_sum_negMulLog`: on finite types with measurable
  singletons, the mutual information of a probability measure is `H(ρ.fst) + H(ρ.snd) - H(ρ)`.
* `ProbabilityTheory.mutualInfo_compProd_eq_zero_iff`: the mutual information of `μ ⊗ₘ κ`, for a
  finite measure `μ` and a Markov kernel `κ`, vanishes exactly when `κ` is `μ`-almost
  everywhere constant, equal to `κ ∘ₘ μ`.
-/

public section

open MeasureTheory Real InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure (α × β)}

/-! ### Zero mutual information -/

/-- The mutual information of `μ ⊗ₘ κ`, for a finite measure `μ` and a Markov kernel `κ`,
vanishes exactly when `κ` is `μ`-almost everywhere constant, equal to `κ ∘ₘ μ`. -/
theorem mutualInfo_compProd_eq_zero_iff [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [IsFiniteMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ] :
    mutualInfo (μ ⊗ₘ κ) = 0 ↔ ∀ᵐ a ∂μ, κ a = κ ∘ₘ μ := by
  rw [mutualInfo_compProd, klDiv_eq_zero_iff, ← Measure.compProd_const, Kernel.compProd_eq_iff,
    Filter.EventuallyEq]
  simp_rw [Kernel.const_apply]

/-! ### Finite types -/

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β]

/-- On finite types with measurable singletons, the mutual information of a finite measure is
finite. -/
theorem mutualInfo_ne_top [Finite α] [Finite β] [IsFiniteMeasure ρ] : mutualInfo ρ ≠ ∞ :=
  klDiv_ne_top Measure.absolutelyContinuous_fst_prod_snd Integrable.of_finite

/-- **The mutual information as a difference of entropies**: on finite types with measurable
singletons, the mutual information of a probability measure `ρ` on `α × β` is
`H(ρ.fst) + H(ρ.snd) - H(ρ)`, where `H` is the entropy, `∑ -p log p`. -/
theorem toReal_mutualInfo_eq_sum_negMulLog [Fintype α] [Fintype β] [IsProbabilityMeasure ρ] :
    (mutualInfo ρ).toReal = ∑ a, negMulLog (ρ.fst.real {a}) + ∑ b, negMulLog (ρ.snd.real {b}) -
      ∑ p, negMulLog (ρ.real {p}) := by
  have hac := Measure.absolutelyContinuous_fst_prod_snd (ρ := ρ)
  have hfst (a : α) := Measure.fst_real_singleton (ρ := ρ) a
  have hsnd (b : β) := Measure.snd_real_singleton (ρ := ρ) b
  have hterm (p : α × β) : ρ.real {p} * log (ρ.real {p} / (ρ.fst.prod ρ.snd).real {p}) =
      -(ρ.real {p} * log (ρ.fst.real {p.1})) - ρ.real {p} * log (ρ.snd.real {p.2}) -
        negMulLog (ρ.real {p}) := by
    have hprod : (ρ.fst.prod ρ.snd).real {p} = ρ.fst.real {p.1} * ρ.snd.real {p.2} := by
      rw [← measureReal_prod_prod, Set.singleton_prod_singleton]
    by_cases hp : ρ.real {p} = 0
    · simp [hp]
    have hne : ρ.fst.real {p.1} * ρ.snd.real {p.2} ≠ 0 := fun h ↦ hp <| by
      rw [← hprod, measureReal_eq_zero_iff] at h
      exact (measureReal_eq_zero_iff).2 (hac h)
    rw [hprod, log_div hp hne, log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
      negMulLog]
    ring
  rw [mutualInfo, LMLExplore.toReal_klDiv_eq_sum_mul_log_div hac, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp_rw [← Finset.sum_mul, ← hfst, ← hsnd, negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

end ProbabilityTheory
