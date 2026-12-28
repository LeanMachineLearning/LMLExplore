/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Statlib.Divergence.MutualInformation.Basic
public import LMLExplore.InformationTheory.ShannonEntropy.Basic
import LMLExplore.MeasureTheory.Measure.Prod

/-!
# The mutual information: zeros, entropies and finite types

The mutual information of a joint law `ρ` on `α × β` is Statlib's `ProbabilityTheory.mutualInfo ρ`,
the Kullback–Leibler divergence of `ρ` from the product of its marginals. The mutual information of
`μ ⊗ₘ κ` vanishes exactly when the kernel `κ` is `μ`-almost everywhere constant. On countable types
with measurable singletons, the mutual information of a probability measure `ρ` plus the entropy of
`ρ` is the sum of the entropies of the marginals; on finite types all these quantities are finite.

## Main statements

* `ProbabilityTheory.mutualInfo_add_shannonEntropy`: on countable types with measurable singletons,
  the mutual information of a probability measure `ρ` plus `H(ρ)` is `H(ρ.fst) + H(ρ.snd)`.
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

/-! ### Mutual information and entropy -/

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β]

/-- **The mutual information and the entropies**: on countable spaces with measurable singletons,
the mutual information of a probability measure `ρ` on `α × β` plus the entropy of `ρ` is the sum of
the entropies of the marginals of `ρ`, in `[0, ∞]`. -/
theorem mutualInfo_add_shannonEntropy [Countable α] [Countable β] (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] :
    mutualInfo ρ + shannonEntropy ρ = shannonEntropy ρ.fst + shannonEntropy ρ.snd := by
  have hprod (p : α × β) : ρ.fst.prod ρ.snd {p} = ρ.fst {p.1} * ρ.snd {p.2} := by
    rw [← Measure.prod_prod, Set.singleton_prod_singleton]
  rw [mutualInfo, klDiv_add_shannonEntropy, crossEntropy_def]
  simp_rw [hprod, ENNReal.toENNReal_log_inv_mul prob_le_one prob_le_one]
  rw [lintegral_add_left (measurable_of_countable _), Measure.fst, Measure.snd]
  rw [shannonEntropy_map_eq_lintegral measurable_fst.aemeasurable,
    shannonEntropy_map_eq_lintegral measurable_snd.aemeasurable]

/-! ### Finite types -/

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
  have h := congrArg ENNReal.toReal (mutualInfo_add_shannonEntropy ρ)
  rw [ENNReal.toReal_add mutualInfo_ne_top (shannonEntropy_ne_top _),
    ENNReal.toReal_add (shannonEntropy_ne_top _) (shannonEntropy_ne_top _)] at h
  simp only [toReal_shannonEntropy_eq_sum_negMulLog] at h
  linarith

end ProbabilityTheory
