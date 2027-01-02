/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Numeraire.AnytimeOptimality
import LMLExplore.EValues.BipolarRate.Countable
import LMLExplore.EValues.BipolarRate.Numeraire.CountableAlphabet
import LMLExplore.EValues.BipolarRate.Numeraire.TwoObservations
import LMLExplore.EValues.EffectiveSet.Compact
import LMLExplore.EValues.EffectiveSet.CountableSample
import LMLExplore.EValues.KLInf.Finite
import LMLExplore.EValues.Numeraire

/-!
# Two observations decide, with the closure of the null

Let `S` be a set of probability measures on a countable alphabet `𝓧` (the null) and `Q` a
probability measure (the alternative). The observations are i.i.d. The null and its pointwise
closure, the set of the measures whose masses of points are limits of those of members of `S`, have
the same e-variables of `n` observations, so that `Q` has the same numeraires, the same projection
and the same largest expected logarithms against both. If the closure contains only probability
measures, which means that no mass escapes along the sequences of null laws, it is compact in total
variation. The theorem that two observations decide whether the numeraires are products
(`LMLExplore/EValues/BipolarRate/Numeraire/TwoObservations.lean`) then applies to the closure, and
its conclusion holds for the null itself, with a likelihood ratio to a member of the closure
[EVR26, e-values atlas].

On a finite alphabet, no mass escapes, and the closure is at the same smallest relative entropy as
the null. If the null laws are absolutely continuous with respect to `Q`, and if one of them
dominates `Q`, for instance if `Q` and one null law have full support, then all the following
properties are equivalent: the numeraires have versions that form an e-process; one e-process is
optimal at every bounded stopping time; the numeraire of two observations is the product of those of
one; all the numeraires are products; the projection of `Q` is in the closure of the null; one
observation attains the smallest relative entropy `klInf Q S`; the largest expected logarithm of two
observations is twice that of one.

The validity of the numeraires of one and of two observations at the stopping times with values in
`{1, 2}` is equivalent to these properties when every null law dominates `Q` and the null is compact
in total variation. It is not in the list, because only one null law has to dominate `Q` here:
[EVR26, e-values atlas] has a null of four laws on four letters that satisfies it and for which the
projection of `Q` is not in the closure.

## Main statements

On a countable alphabet with measurable singletons:

* `ProbabilityTheory.numeraireEqProd_pointwiseClosure_iff`: the numeraires of a null are products if
  and only if those of its pointwise closure are.
* `ProbabilityTheory.numeraireEqRnDeriv_pointwiseClosure_tfae`: **two observations decide, with the
  closure of the null**, when the closure contains only probability measures, the null laws are
  absolutely continuous with respect to `Q`, and some member of the closure dominates `Q`.
* `ProbabilityTheory.numeraireEqRnDeriv_pointwiseClosure_maxLogGrowth_tfae`: the equivalences on the
  expected logarithms, when the closure contains only probability measures and is at a finite
  relative entropy.
* `ProbabilityTheory.HasNumeraireEProcess.numeraireEqRnDeriv`: for a null that contains its
  pointwise closure, if the null laws are absolutely continuous with respect to `Q`, if one of them
  dominates `Q`, and if versions of the numeraires form an e-process, then the numeraire of one
  observation is the likelihood ratio of `Q` to a null law.

On a finite alphabet with measurable singletons:

* `ProbabilityTheory.numeraireEqRnDeriv_tfae_of_finite`: all the equivalences together, when the
  null laws are absolutely continuous with respect to `Q` and one of them dominates `Q`.

Other implications between these properties on a finite alphabet are in the library. The bipolar
rate is the smallest relative entropy to the null
(`ProbabilityTheory.bipolarRate_eq_klInf_of_finite`). For a closed null, if one observation attains
this relative entropy, and if it is finite, the numeraire is a likelihood ratio to a null law
(`ProbabilityTheory.numeraireEqRnDeriv_iff_maxLogGrowth_one_eq_klInf`). For a convex null, one
observation attains it (`ProbabilityTheory.maxEPower_eq_klInf_convexHull_of_finite_measurableSet`).

## Implementation notes

The statements are adapted from `EValuesResearch/Results/Atlas/FiniteAlphabet.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the alphabet is finite and `Q` and one
null law have full support.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {S : Set (Measure 𝓧)}

section Countable

variable [Countable 𝓧] [MeasurableSingletonClass 𝓧]

/-! ### The numeraires of the pointwise closure -/

/-- On a countable space with measurable singletons, for a finite measure `Q` and a null of measures
of mass at most one, the numeraire of `n` observations is the product of those of one for the
pointwise closure of the null if and only if it is for the null. -/
theorem numeraire_sampleNull_pointwiseClosure_ae_eq_prod_iff [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull (pointwiseClosure S) n)
        =ᵐ[Measure.pi fun _ : Fin n ↦ Q] (fun x ↦ ∏ k, numeraire Q (pointwiseClosure S) (x k)) ↔
      numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n)
        =ᵐ[Measure.pi fun _ : Fin n ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k) := by
  have hcl : ∀ P ∈ pointwiseClosure S, P univ ≤ 1 := fun _ hP ↦
    measure_univ_le_of_mem_pointwiseClosure hS hP
  have h1 := numeraire_ae_eq_of_effectiveSet_eq (Q := Measure.pi fun _ : Fin n ↦ Q)
    (measure_univ_le_one_of_mem_sampleNull hcl n) (effectiveSet_sampleNull_pointwiseClosure hS n)
  have h2 : (fun x : Fin n → 𝓧 ↦ ∏ k, numeraire Q (pointwiseClosure S) (x k))
      =ᵐ[Measure.pi fun _ : Fin n ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k) :=
    (Measure.ae_eq_pi fun _ : Fin n ↦ numeraire_ae_eq_of_effectiveSet_eq hcl
      effectiveSet_pointwiseClosure).mono fun x hx ↦
        Finset.prod_congr rfl fun k _ ↦ congrFun hx k
  exact ⟨fun h ↦ h1.symm.trans (h.trans h2), fun h ↦ h1.trans (h.trans h2.symm)⟩

/-- On a countable space with measurable singletons, for a finite measure `Q` and a null of measures
of mass at most one, the numeraires are products for the pointwise closure of the null if and only
if they are for the null. -/
theorem numeraireEqProd_pointwiseClosure_iff [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) :
    NumeraireEqProd Q (pointwiseClosure S) ↔ NumeraireEqProd Q S := by
  simp only [numeraireEqProd_iff, numeraire_sampleNull_pointwiseClosure_ae_eq_prod_iff hS]

/-! ### Two observations decide -/

/-- **Two observations decide, with the closure of the null** [EVR26, e-values atlas]. On a
countable space with measurable singletons, let `Q` be a probability measure and `S` a null whose
pointwise closure contains only probability measures. Suppose that the null laws are absolutely
continuous with respect to `Q`, and that some member of the closure dominates `Q`. The following
properties are equivalent:

1. the numeraires of `n` observations have versions that form an e-process;
2. some e-process is a numeraire at every bounded stopping time;
3. the numeraire of two observations is almost surely the product of the values of the numeraire of
  one observation;
4. for every `n`, the numeraire of `n` observations is almost surely this product;
5. the numeraire of one observation against the closure is almost surely the likelihood ratio of `Q`
  to a member of the closure;
6. the reverse information projection of `Q` is in the closure. -/
theorem numeraireEqRnDeriv_pointwiseClosure_tfae [IsProbabilityMeasure Q]
    (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R) (hSQ : ∀ P ∈ S, P ≪ Q)
    (hQS : ∃ P ∈ pointwiseClosure S, Q ≪ P) :
    [HasNumeraireEProcess Q S,
      HasAnytimeNumeraire Q S,
      numeraire (Measure.pi fun _ : Fin 2 ↦ Q) (sampleNull S 2)
        =ᵐ[Measure.pi fun _ : Fin 2 ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k),
      NumeraireEqProd Q S,
      NumeraireEqRnDeriv Q (pointwiseClosure S),
      ripr Q S ∈ pointwiseClosure S].TFAE := by
  have hS : ∀ P ∈ S, IsProbabilityMeasure P := fun P hP ↦ hcl P (subset_pointwiseClosure hP)
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hcl1 : ∀ P ∈ pointwiseClosure S, P univ ≤ 1 := fun P hP ↦ (hcl P hP).measure_univ.le
  have hSQ' : ∀ P ∈ pointwiseClosure S, P ≪ Q := fun P hP ↦
    absolutelyContinuous_of_mem_effectiveSet (pointwiseClosure_subset_effectiveSet hP) hSQ
  have hQcl : ∀ᵐ x ∂Q, numeraire Q (pointwiseClosure S) x ≠ ∞ := by
    obtain ⟨P, hP, hQP⟩ := hQS
    exact hQP.ae_le ((isEVar_numeraire Q hcl1).ae_ne_top hP)
  have hQ : ∀ᵐ x ∂Q, numeraire Q S x ≠ ∞ := by
    filter_upwards [hQcl, numeraire_ae_eq_of_effectiveSet_eq hcl1 effectiveSet_pointwiseClosure]
      with x hx hx'
    rwa [← hx']
  tfae_have 1 → 6 := fun h ↦ h.ripr_mem_pointwiseClosure hcl hSQ hQS
  tfae_have 5 ↔ 6 := by
    rw [numeraireEqRnDeriv_iff_ripr_mem hcl1 hSQ' hQcl,
      ripr_eq_of_effectiveSet_eq hcl1 effectiveSet_pointwiseClosure]
  tfae_have 5 → 4 := fun h ↦ (numeraireEqProd_pointwiseClosure_iff hS1).1 (h.numeraireEqProd hcl1)
  tfae_have 4 → 3 := fun h ↦ numeraireEqProd_iff.1 h 2
  -- the closure is compact in total variation
  tfae_have 3 → 5 := fun h ↦ (isTVCompact_pointwiseClosure ENNReal.one_ne_top
    fun R hR ↦ (hcl R hR).measure_univ).numeraireEqRnDeriv_of_numeraire_sampleNull_two_ae_eq_prod
      hcl1 hQcl ((numeraire_sampleNull_pointwiseClosure_ae_eq_prod_iff hS1 2).2 h)
  tfae_have 4 → 2 := fun h ↦
    hasAnytimeNumeraire_iff.2 ⟨_, fun _ hτ ⟨_, hτN⟩ ↦ h.isNumeraireAt hS hQ hτ hτN⟩
  tfae_have 2 → 1 := fun h ↦ h.hasNumeraireEProcess hS
  tfae_finish

/-- **Two observations decide, on the expected logarithms, with the closure of the null**
[EVR26, e-values atlas]. On a countable space with measurable singletons, let `Q` be a probability
measure and `S` a null whose pointwise closure contains only probability measures, one of them at a
finite relative entropy from `Q`. The numeraire of one observation against the closure is the
likelihood ratio of `Q` to a member of the closure if and only if the largest expected logarithm of
one observation is the smallest relative entropy to the closure, and if and only if that of two
observations is twice that of one. -/
theorem numeraireEqRnDeriv_pointwiseClosure_maxLogGrowth_tfae [IsProbabilityMeasure Q]
    (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R)
    (hd : klInf Q (pointwiseClosure S) ≠ ⊤) :
    [NumeraireEqRnDeriv Q (pointwiseClosure S),
      maxLogGrowth Q S 1 = klInf Q (pointwiseClosure S),
      maxLogGrowth Q S 2 = 2 * maxLogGrowth Q S 1].TFAE := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦
    (hcl P (subset_pointwiseClosure hP)).measure_univ.le
  simpa only [maxLogGrowth_pointwiseClosure Q hS1] using
    (isTVCompact_pointwiseClosure ENNReal.one_ne_top fun R hR ↦
      (hcl R hR).measure_univ).numeraireEqRnDeriv_maxLogGrowth_tfae
        (fun R hR ↦ (hcl R hR).measure_univ.le) hd

/-- **Numeraires that form an e-process are likelihood ratios to null laws** [EVR26, e-values
atlas]. On a countable space with measurable singletons, let `Q` be a probability measure and `S` a
null of probability measures that contains all the pointwise limits of its members. Suppose that the
null laws are absolutely continuous with respect to `Q` and that one of them dominates `Q`. If the
numeraires have versions that form an e-process, then the numeraire of one observation is the
likelihood ratio of `Q` to a null law. -/
theorem HasNumeraireEProcess.numeraireEqRnDeriv [IsProbabilityMeasure Q]
    (h : HasNumeraireEProcess Q S) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hcl : pointwiseClosure S ⊆ S) (hSQ : ∀ P ∈ S, P ≪ Q) (hQS : ∃ P ∈ S, Q ≪ P) :
    NumeraireEqRnDeriv Q S := by
  have hS' : pointwiseClosure S = S := hcl.antisymm subset_pointwiseClosure
  have h1 := ((numeraireEqRnDeriv_pointwiseClosure_tfae (by rwa [hS']) hSQ (by rwa [hS'])).out
    1 5).1 h
  rwa [hS'] at h1

end Countable

/-! ### Finite alphabets -/

/-- **Two observations decide, on a finite alphabet** [EVR26, e-values atlas]. On a finite space
with measurable singletons, let `Q` be a probability measure and `S` a null of probability measures
that are absolutely continuous with respect to `Q`, one of which dominates `Q`. This holds if `Q`
and one null law have full support. The following properties are equivalent:

1. the numeraires of `n` observations have versions that form an e-process;
2. some e-process is a numeraire at every bounded stopping time;
3. the numeraire of two observations is almost surely the product of the values of the numeraire of
  one observation;
4. for every `n`, the numeraire of `n` observations is almost surely this product;
5. the numeraire of one observation against the closure of the null is almost surely the likelihood
  ratio of `Q` to a member of the closure;
6. the reverse information projection of `Q` is in the closure of the null;
7. the largest expected logarithm of one observation is the smallest relative entropy to the null;
8. the largest expected logarithm of two observations is twice that of one. -/
theorem numeraireEqRnDeriv_tfae_of_finite [Finite 𝓧] [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hSQ : ∀ P ∈ S, P ≪ Q)
    (hQS : ∃ P ∈ S, Q ≪ P) :
    [HasNumeraireEProcess Q S,
      HasAnytimeNumeraire Q S,
      numeraire (Measure.pi fun _ : Fin 2 ↦ Q) (sampleNull S 2)
        =ᵐ[Measure.pi fun _ : Fin 2 ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k),
      NumeraireEqProd Q S,
      NumeraireEqRnDeriv Q (pointwiseClosure S),
      ripr Q S ∈ pointwiseClosure S,
      maxLogGrowth Q S 1 = klInf Q S,
      maxLogGrowth Q S 2 = 2 * maxLogGrowth Q S 1].TFAE := by
  have hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R := fun R hR ↦
    isProbabilityMeasure_of_mem_pointwiseClosure hS hR
  have hd : klInf Q (pointwiseClosure S) = klInf Q S := klInf_pointwiseClosure_of_finite
    ENNReal.one_ne_top fun P hP ↦ (hS P hP).measure_univ.le
  obtain ⟨P, hP, hQP⟩ := hQS
  have h1 := numeraireEqRnDeriv_pointwiseClosure_tfae hcl hSQ ⟨P, subset_pointwiseClosure hP, hQP⟩
  have h2 := numeraireEqRnDeriv_pointwiseClosure_maxLogGrowth_tfae hcl
    (hd.trans_ne (klInf_ne_top_of_finite hP hQP))
  rw [hd] at h2
  tfae_have 1 ↔ 5 := h1.out 1 5
  tfae_have 2 ↔ 5 := h1.out 2 5
  tfae_have 3 ↔ 5 := h1.out 3 5
  tfae_have 4 ↔ 5 := h1.out 4 5
  tfae_have 6 ↔ 5 := h1.out 6 5
  tfae_have 7 ↔ 5 := h2.out 2 1
  tfae_have 8 ↔ 5 := h2.out 3 1
  tfae_finish

end ProbabilityTheory
