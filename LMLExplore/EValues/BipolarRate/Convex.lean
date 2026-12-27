/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.Numeraire
import LMLExplore.EValues.BipolarRate.Saturation
import LMLExplore.EValues.BipolarRate.SingleLetter
import LMLExplore.EValues.EffectiveSet.ConvexSample
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# For a convex null, one observation is enough

Let `S₁` be a convex set of measures of mass at most one on a measurable space, and `Q₁` a
probability measure. The largest expected logarithm `maxLogGrowth Q₁ S₁ n` of an e-variable of `n`
independent observations is `n` times the largest expected logarithm `maxEPower Q₁ S₁` of an
e-variable of one observation, and the bipolar rate `bipolarRate Q₁ S₁` is `maxEPower Q₁ S₁`: no
bet on several observations grows faster, per observation, than the best bet on one
[EVR26, Note 72, Theorem 2]. The best e-variable of `n` observations is explicit: the product of the
numeraires of one observation is the numeraire of the `n`-sample null. The measurable space is
arbitrary, with no dominating measure, and the null has no other property than convexity.

For a null that is not convex, the rate can be larger than `maxEPower Q₁ S₁`: for the null
`{δ₀, δ₁}` of the two point masses on `{0, 1}` and `Q₁ = (δ₀ + δ₁) / 2`, no e-variable of one
observation has a positive expected logarithm, and the rate is infinite, since two observations that
differ exclude the null.

These statements follow from the products of the members of the effective null
(`ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_convex`): the i.i.d. saturation of `S₁` is
`effectiveSet S₁` (`ProbabilityTheory.iidSaturation_eq_effectiveSet_of_convex`), the bipolar rate is
at most the smallest relative entropy from `Q₁` to the saturation, and `maxEPower Q₁ S₁` is the
smallest relative entropy from `Q₁` to `effectiveSet S₁`.

## Main statements

* `ProbabilityTheory.bipolarRate_eq_maxEPower_of_convex`: **for a convex null, the bipolar rate is
  the largest e-power of one observation**.
* `ProbabilityTheory.maxLogGrowth_eq_mul_maxEPower_of_convex`: for a convex null, the maximal
  expected logarithm of an e-variable of `n` observations is `n` times that of one observation.
* `ProbabilityTheory.IsNumeraire.prod_sampleNull_of_convex`: for a convex null, the product of the
  numeraires of one observation is the numeraire of `n` observations.

## Implementation notes

The growth `maxLogGrowth Q₁ S₁ 1` of one observation is written `maxEPower Q₁ S₁`, its simp normal
form (`ProbabilityTheory.maxLogGrowth_one`). The statements are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Convex.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`. The statement on the numeraire holds for a finite measure `Q₁` and for a
numeraire that is infinite with positive probability, where the source assumes a probability measure
and a numeraire that is almost surely finite.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for `KL_inf` with infinitely many constraints*,
  Theorem 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {n : ℕ}

/-- **For a convex null, one observation is enough** [EVR26, Note 72, Theorem 2]. On any measurable
space, for a convex null `S₁` of measures of mass at most one, the bipolar rate, the supremum over
`n ≥ 1` of the maximal expected logarithm of an e-variable of `n` observations divided by `n`, is
the largest expected logarithm of an e-variable of one observation. -/
theorem bipolarRate_eq_maxEPower_of_convex (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hconv : Convex ℝ≥0∞ S₁) :
    bipolarRate Q₁ S₁ = maxEPower Q₁ S₁ := by
  rw [← maxLogGrowth_one]
  refine bipolarRate_eq_maxLogGrowth_one_of_le ?_
  rw [maxLogGrowth_one, maxEPower_eq_klInf_effectiveSet hS₁,
    ← iidSaturation_eq_effectiveSet_of_convex hS₁ hconv]
  exact bipolarRate_le_klInf_iidSaturation Q₁ hS₁

/-- **For a convex null, `n` observations are worth `n` times one** [EVR26, Note 72, Theorem 2]. On
any measurable space, for a convex null `S₁` of measures of mass at most one, the maximal expected
logarithm of an e-variable of `n` observations is `n` times that of an e-variable of one
observation. For `n = 0` the null has to be nonempty: every function is an e-variable for the empty
null, and its growth is `⊤`. -/
theorem maxLogGrowth_eq_mul_maxEPower_of_convex (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hconv : Convex ℝ≥0∞ S₁) (hn : n ≠ 0 ∨ S₁.Nonempty) :
    maxLogGrowth Q₁ S₁ n = n * maxEPower Q₁ S₁ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [maxLogGrowth_zero Q₁ (hn.resolve_left (by simp))]
  rw [← maxLogGrowth_one]
  exact maxLogGrowth_eq_mul_of_bipolarRate_le Q₁ hS₁
    (by rw [bipolarRate_eq_maxEPower_of_convex Q₁ hS₁ hconv, maxLogGrowth_one]) hn0

/-- **For a convex null, the product of the numeraires is a numeraire of the sample** [EVR26,
Note 72, Theorem 2]. On any measurable space, let `S₁` be a convex null of measures of mass at most
one and `E` a numeraire e-variable of one observation, for a finite measure `Q₁`. Then
`x ↦ ∏ i, E (x i)` is a numeraire e-variable of `n` observations, for the `n`-sample null and the
`n`-fold product of `Q₁`. For `n = 0` the null has to be nonempty. -/
theorem IsNumeraire.prod_sampleNull_of_convex {Q₁ : Measure 𝓧} [IsFiniteMeasure Q₁]
    {E : 𝓧 → ℝ≥0∞} (hE : IsNumeraire E S₁ Q₁) (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hconv : Convex ℝ≥0∞ S₁) (hn : n ≠ 0 ∨ S₁.Nonempty) :
    IsNumeraire (fun x : Fin n → 𝓧 ↦ ∏ i, E (x i)) (sampleNull S₁ n)
      (Measure.pi fun _ : Fin n ↦ Q₁) := by
  have hE_inv : Measurable E⁻¹ := hE.isEVar.measurable.inv
  -- `μ = c • Q₁.withDensity E⁻¹` is in the effective null of one observation
  set c := (Q₁ E.fsupport)⁻¹
  have hμ : Q₁.withDensity (c • E⁻¹) ∈ effectiveSet S₁ := by
    rw [withDensity_smul _ hE_inv]
    exact (isNumeraire_iff_smul_withDensity_inv_mem_effectiveSet.1 hE).2
  have := isFiniteMeasure_of_mem_effectiveSet hS₁ hμ
  -- its products are above the normalized measures for `n` observations
  refine isNumeraire_of_smul_withDensity_inv_le (hE.isEVar.prod_sampleNull
    (fun P hP ↦ have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
      inferInstance) n) (pi_mem_effectiveSet_sampleNull_of_convex hS₁ hconv hμ hn) ?_
  have hc : ((Measure.pi fun _ : Fin n ↦ Q₁) (fun x : Fin n → 𝓧 ↦ ∏ i, E (x i)).fsupport)⁻¹ ≤
      c ^ n := by
    have h : univ.pi (fun _ : Fin n ↦ E.fsupport) ⊆
        (fun x : Fin n → 𝓧 ↦ ∏ i, E (x i)).fsupport := fun x hx ↦
      ⟨ENNReal.prod_ne_top fun i _ ↦ (hx i trivial).1,
        Finset.prod_ne_zero_iff.2 fun i _ ↦ (hx i trivial).2⟩
    calc _ ≤ ((Measure.pi fun _ : Fin n ↦ Q₁) (univ.pi fun _ ↦ E.fsupport))⁻¹ := by gcongr
    _ = c ^ n := by simp [c, Measure.pi_pi, ENNReal.inv_pow]
  -- the numeraire is positive at every observation
  have hE0 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ Q₁), ∀ i, E (x i) ≠ 0 :=
    ae_all_iff.2 fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ Q₁) i).ae
      (hE.ae_ne_zero hS₁)
  rw [TauCeti.pi_withDensity _ fun _ ↦ hE_inv.const_smul c]
  calc _ ≤ c ^ n • (Measure.pi fun _ : Fin n ↦ Q₁).withDensity fun x ↦ (∏ i, E (x i))⁻¹ := by
        gcongr
  _ = (Measure.pi fun _ : Fin n ↦ Q₁).withDensity fun x ↦ ∏ i, (c • E⁻¹) (x i) := by
    rw [← withDensity_smul _ (by have := hE.isEVar.measurable; fun_prop)]
    refine withDensity_congr_ae ?_
    filter_upwards [hE0] with x hx
    simp [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib fun i _ j _ _ ↦ Or.inl (hx i)]

end ProbabilityTheory
