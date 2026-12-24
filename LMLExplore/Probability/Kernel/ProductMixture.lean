/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod

import LMLExplore.MeasureTheory.Measure.Support
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Moments.Variance

/-!
# Mixtures of product measures above a product measure

Let `κ` be a kernel from `K` to `𝓧` and `π` a probability measure on `K`. The mixture
`(κ ×ₖ κ) ∘ₘ π` is the law of two observations drawn independently from `κ k`, for a parameter `k`
drawn from `π`. Suppose that it is above a product measure `m ⊗ m`, and that some function
`N : 𝓧 → ℝ≥0∞` has mean `1` under `m` and at most `1` under the measures `κ k`. Then `κ k` and `m`
have the same restriction to `{x | N x ≠ 0}`, for `k` in the support of `π` if `k ↦ κ k A` is
continuous for every measurable set `A`. If `K` is a Lindelöf space, for example a compact space,
the support is nonempty, so one of the measures `κ k` agrees with `m` where `N` does not vanish.

The restriction to `{x | N x ≠ 0}` cannot be removed: if `κ k` is the same probability measure `P`
for every `k`, and `N` is the indicator of an event `A` divided by `P A`, with `0 < P A < 1`, the
hypotheses hold for the restriction `m` of `P` to `A`, and `m ≠ P`. The equality `κ k = m` holds
when `N` vanishes almost nowhere under the measures `κ k`. For `N = 1`, this is the case of a
probability measure `m` and of measures `κ k` of mass at most `1`.

In [EVR26, e-values atlas], the measures `κ k` are the laws of a null hypothesis that is compact in
total variation, and `N` is the numeraire of one observation.

## Main statements

* `ProbabilityTheory.Kernel.lintegral_comp_prod_mul`: the integral of a product of two functions of
  one observation each against a mixture of product measures.
* `ProbabilityTheory.Kernel.ae_measure_inter_support_eq_of_prod_le_comp_prod`: for each event `A`,
  `κ k` and `m` give the same mass to `A ∩ {x | N x ≠ 0}`, for `π`-almost every `k`. No topology on
  `K` is used.
* `ProbabilityTheory.Kernel.restrict_support_eq_of_prod_le_comp_prod`,
  `ProbabilityTheory.Kernel.exists_restrict_support_eq_of_prod_le_comp_prod`: the restrictions of
  `κ k` and `m` to `{x | N x ≠ 0}` are equal, for every `k` in the support of `π`, and for some `k`
  if `K` is a Lindelöf space.
* `ProbabilityTheory.Kernel.eq_of_prod_le_comp_prod`,
  `ProbabilityTheory.Kernel.exists_eq_of_prod_le_comp_prod`: `κ k = m`, for the same `k`, if `N`
  vanishes almost nowhere under the measures `κ k`.

## Implementation notes

The masses of `m ⊗ m` and of the mixture weighted by `N x * N y` are both `1`, so the two measures
agree where `N x * N y ≠ 0`. Hence the mass `κ k B` of an event `B ⊆ {x | N x ≠ 0}` has mean `m B`
and second moment `(m B) ^ 2` under `π`, and is almost surely constant. The parameters `k` such that
`κ k B = m B` form a closed set of full measure, which contains the support of `π`.

A map `κ : K → Measure 𝓧` such that `k ↦ κ k A` is continuous for every measurable set `A` is
measurable if the open sets of `K` are (`MeasureTheory.Measure.measurable_of_measurable_coe`), so it
defines a kernel. For a kernel, no link between the topology and the σ-algebra of `K` is needed.

Adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/ProductMixture.lean` and
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/CompactParameter.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, the e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {K 𝓧 𝓨 : Type*} {mK : MeasurableSpace K} {m𝓧 : MeasurableSpace 𝓧}
  {m𝓨 : MeasurableSpace 𝓨} {π : Measure K}

/-- The integral of `f x * g y` against the mixture `(κ ×ₖ η) ∘ₘ π` of the product measures
`κ k ⊗ η k` is the mean under `π` of the products of the integrals of `f` and of `g`. -/
lemma lintegral_comp_prod_mul (κ : Kernel K 𝓧) [IsSFiniteKernel κ] (η : Kernel K 𝓨)
    [IsSFiniteKernel η] {f : 𝓧 → ℝ≥0∞} {g : 𝓨 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ p, f p.1 * g p.2 ∂((κ ×ₖ η) ∘ₘ π) = ∫⁻ k, (∫⁻ x, f x ∂κ k) * ∫⁻ y, g y ∂η k ∂π := by
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  refine lintegral_congr fun k ↦ ?_
  rw [prod_apply, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

variable {κ : Kernel K 𝓧} [IsSFiniteKernel κ] {m : Measure 𝓧} [IsProbabilityMeasure π]
  {N : 𝓧 → ℝ≥0∞}

/-- If `m ⊗ m` is at most the mixture `(κ ×ₖ κ) ∘ₘ π`, and `N` has mean `1` under `m` and at most
`1` under `κ k` for almost every `k`, then `m ⊗ m` and the mixture give the same integral to
`f x * g y` for measurable functions `f` and `g` that vanish where `N` does. -/
private lemma lintegral_mul_lintegral_eq_of_prod_le_comp_prod [SFinite m] (hN : Measurable N)
    (hκN : ∀ᵐ k ∂π, ∫⁻ x, N x ∂κ k ≤ 1) (hmN : ∫⁻ x, N x ∂m = 1)
    (h : m.prod m ≤ (κ ×ₖ κ) ∘ₘ π) {f g : 𝓧 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfN : support f ⊆ support N) (hgN : support g ⊆ support N) :
    (∫⁻ x, f x ∂m) * ∫⁻ x, g x ∂m = ∫⁻ k, (∫⁻ x, f x ∂κ k) * ∫⁻ x, g x ∂κ k ∂π := by
  have hm : ∫⁻ p, N p.1 * N p.2 ∂(m.prod m) = 1 := by
    rw [lintegral_prod_mul hN.aemeasurable hN.aemeasurable, hmN, one_mul]
  have hκ : ∫⁻ p, N p.1 * N p.2 ∂((κ ×ₖ κ) ∘ₘ π) ≤ 1 := by
    rw [lintegral_comp_prod_mul κ κ hN hN]
    exact (lintegral_mono_ae (hκN.mono fun k hk ↦ mul_le_one' hk hk)).trans_eq (by simp)
  have hrestrict := restrict_support_eq_of_le_of_lintegral_le h (by fun_prop) (by simp [hm])
    (hκ.trans_eq hm.symm)
  have hfg : support (fun p : 𝓧 × 𝓧 ↦ f p.1 * g p.2) ⊆ support fun p ↦ N p.1 * N p.2 :=
    fun p hp ↦ mul_ne_zero (hfN (left_ne_zero_of_mul hp)) (hgN (right_ne_zero_of_mul hp))
  rw [← lintegral_prod_mul hf.aemeasurable hg.aemeasurable, ← lintegral_comp_prod_mul κ κ hf hg,
    ← setLIntegral_eq_of_support_subset hfg, hrestrict, setLIntegral_eq_of_support_subset hfg]

variable [IsFiniteMeasure m]

/-- Let `m` be a finite measure such that `m ⊗ m` is at most the mixture `(κ ×ₖ κ) ∘ₘ π`, for a
probability measure `π`, and let `N` be a measurable function of mean `1` under `m` and at most `1`
under `κ k` for almost every `k`. Then for each measurable set `A`, `κ k` and `m` give the same mass
to the points of `A` where `N` does not vanish, for almost every `k`. -/
theorem ae_measure_inter_support_eq_of_prod_le_comp_prod (hN : Measurable N)
    (hκN : ∀ᵐ k ∂π, ∫⁻ x, N x ∂κ k ≤ 1) (hmN : ∫⁻ x, N x ∂m = 1)
    (h : m.prod m ≤ (κ ×ₖ κ) ∘ₘ π) {A : Set 𝓧} (hA : MeasurableSet A) :
    ∀ᵐ k ∂π, κ k (A ∩ support N) = m (A ∩ support N) := by
  have hmul {f g : 𝓧 → ℝ≥0∞} := lintegral_mul_lintegral_eq_of_prod_le_comp_prod
    hN hκN hmN h (f := f) (g := g)
  -- Step 1: almost every `κ k` gives the mean `1` to `N`.
  have hN1 : ∀ᵐ k ∂π, ∫⁻ x, N x ∂κ k = 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le hκN ?_ aemeasurable_const ?_
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae hκN).trans_eq (by simp))
    calc ∫⁻ _, 1 ∂π = ∫⁻ k, (∫⁻ x, N x ∂κ k) * ∫⁻ x, N x ∂κ k ∂π := by
          simp [← hmul hN hN subset_rfl subset_rfl, hmN]
      _ ≤ ∫⁻ k, ∫⁻ x, N x ∂κ k ∂π :=
          lintegral_mono_ae (hκN.mono fun k hk ↦ mul_le_of_le_one_right' hk)
  -- Step 2: the mass of `B = A ∩ support N` has mean `m B` and second moment `m B ^ 2`.
  set B := A ∩ support N
  have hB : MeasurableSet B := hA.inter (measurableSet_support hN)
  have hf : Measurable (B.indicator (1 : 𝓧 → ℝ≥0∞)) := measurable_one.indicator hB
  have hfN : support (B.indicator (1 : 𝓧 → ℝ≥0∞)) ⊆ support N :=
    support_indicator_subset.trans inter_subset_right
  have hmean : ∫⁻ k, κ k B ∂π = m B := by
    have hmB := hmul hf hN hfN subset_rfl
    simp only [lintegral_indicator_one hB, hmN, mul_one] at hmB
    rw [hmB]
    exact lintegral_congr_ae (hN1.mono fun k hk ↦ by simp [hk])
  have hsq : ∫⁻ k, κ k B ^ 2 ∂π = m B ^ 2 := by
    simpa only [lintegral_indicator_one hB, ← sq] using (hmul hf hf hfN hfN).symm
  filter_upwards [ae_eq_lintegral_of_lintegral_sq_le (κ.measurable_coe hB).aemeasurable
    (by simp [hmean]) (by rw [hsq, hmean])] with k hk
  rw [hk, hmean]

variable [TopologicalSpace K]

/-- Let `m` be a finite measure such that `m ⊗ m` is at most the mixture `(κ ×ₖ κ) ∘ₘ π`, for a
probability measure `π` and a kernel `κ` such that `κ k s` is continuous in `k` for every measurable
set `s`. If a measurable function `N` has mean `1` under `m` and at most `1` under `κ k` for almost
every `k`, then for every `k` in the support of `π`, `κ k` and `m` have the same restriction to the
set where `N` does not vanish. -/
theorem restrict_support_eq_of_prod_le_comp_prod
    (hκ : ∀ s, MeasurableSet s → Continuous fun k ↦ κ k s) (hN : Measurable N)
    (hκN : ∀ᵐ k ∂π, ∫⁻ x, N x ∂κ k ≤ 1) (hmN : ∫⁻ x, N x ∂m = 1)
    (h : m.prod m ≤ (κ ×ₖ κ) ∘ₘ π) {k : K} (hk : k ∈ π.support) :
    (κ k).restrict (support N) = m.restrict (support N) := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact Measure.support_subset_of_isClosed
    (isClosed_eq (hκ _ (hA.inter (measurableSet_support hN))) continuous_const)
    (ae_measure_inter_support_eq_of_prod_le_comp_prod hN hκN hmN h hA) hk

/-- **A product measure `m ⊗ m` below a mixture of products `κ k ⊗ κ k` over a Lindelöf space**, for
example a compact space, is one of them where `N` does not vanish: if `m` is a finite measure with
`m ⊗ m ≤ (κ ×ₖ κ) ∘ₘ π` for a probability measure `π`, if `κ k s` is continuous in `k` for every
measurable set `s`, and if the measurable function `N` has mean `1` under `m` and at most `1` under
`κ k` for almost every `k`, then there is `k` such that `κ k` and `m` have the same restriction to
the set where `N` does not vanish. -/
theorem exists_restrict_support_eq_of_prod_le_comp_prod [LindelofSpace K]
    (hκ : ∀ s, MeasurableSet s → Continuous fun k ↦ κ k s) (hN : Measurable N)
    (hκN : ∀ᵐ k ∂π, ∫⁻ x, N x ∂κ k ≤ 1) (hmN : ∫⁻ x, N x ∂m = 1)
    (h : m.prod m ≤ (κ ×ₖ κ) ∘ₘ π) :
    ∃ k, (κ k).restrict (support N) = m.restrict (support N) :=
  (Measure.nonempty_support_of_lindelofSpace (IsProbabilityMeasure.ne_zero π)).imp
    fun _ ↦ restrict_support_eq_of_prod_le_comp_prod hκ hN hκN hmN h

/-- Under the hypotheses of `ProbabilityTheory.Kernel.restrict_support_eq_of_prod_le_comp_prod`, if
moreover for almost every `k` the function `N` vanishes almost nowhere under `κ k`, then `κ k = m`
for every `k` in the support of `π`. For `N = 1`, this is the case of a probability measure `m` and
of measures `κ k` of mass at most `1`. -/
theorem eq_of_prod_le_comp_prod
    (hκ : ∀ s, MeasurableSet s → Continuous fun k ↦ κ k s) (hN : Measurable N)
    (hκN : ∀ᵐ k ∂π, ∫⁻ x, N x ∂κ k ≤ 1) (hmN : ∫⁻ x, N x ∂m = 1)
    (h : m.prod m ≤ (κ ×ₖ κ) ∘ₘ π) (hN0 : ∀ᵐ k ∂π, ∀ᵐ x ∂κ k, N x ≠ 0) {k : K}
    (hk : k ∈ π.support) : κ k = m := by
  have hZ : MeasurableSet {x | N x = 0} := hN (measurableSet_singleton 0)
  have hκ0 : ∀ᵐ k ∂π, κ k {x | N x = 0} = 0 := by simpa [ae_iff] using hN0
  have hκk : κ k {x | N x = 0} = 0 :=
    Measure.support_subset_of_isClosed (isClosed_eq (hκ _ hZ) continuous_const) hκ0 hk
  -- the mixture does not charge the pairs with `N x = 0`, so neither does `m ⊗ m`
  have hm0 : m {x | N x = 0} = 0 := by
    have hprod : m {x | N x = 0} * m univ ≤ 0 := by
      rw [← Measure.prod_prod]
      refine (h _).trans_eq ?_
      rw [Measure.bind_apply (hZ.prod .univ) (Kernel.aemeasurable _)]
      refine (lintegral_congr_ae (hκ0.mono fun k hk ↦ ?_)).trans lintegral_zero
      simp [Kernel.prod_apply_prod, hk]
    have hm : m ≠ 0 := by rintro rfl; simp at hmN
    simpa [hm] using hprod
  have hself {μ : Measure 𝓧} (hμ : μ {x | N x = 0} = 0) : μ.restrict (support N) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by simpa [ae_iff] using hμ)
  rw [← hself hκk, ← hself hm0, restrict_support_eq_of_prod_le_comp_prod hκ hN hκN hmN h hk]

/-- **A product measure `m ⊗ m` below a mixture of products `κ k ⊗ κ k` over a Lindelöf space**, for
example a compact space, is one of them: under the hypotheses of
`ProbabilityTheory.Kernel.exists_restrict_support_eq_of_prod_le_comp_prod`, if moreover for almost
every `k` the function `N` vanishes almost nowhere under `κ k`, then there is `k` such that
`κ k = m`. For `N = 1`, this is the case of a probability measure `m` and of measures `κ k` of mass
at most `1`. -/
theorem exists_eq_of_prod_le_comp_prod [LindelofSpace K]
    (hκ : ∀ s, MeasurableSet s → Continuous fun k ↦ κ k s) (hN : Measurable N)
    (hκN : ∀ᵐ k ∂π, ∫⁻ x, N x ∂κ k ≤ 1) (hmN : ∫⁻ x, N x ∂m = 1)
    (h : m.prod m ≤ (κ ×ₖ κ) ∘ₘ π) (hN0 : ∀ᵐ k ∂π, ∀ᵐ x ∂κ k, N x ≠ 0) : ∃ k, κ k = m :=
  (Measure.nonempty_support_of_lindelofSpace (IsProbabilityMeasure.ne_zero π)).imp
    fun _ ↦ eq_of_prod_le_comp_prod hκ hN hκN hmN h hN0

end ProbabilityTheory.Kernel
