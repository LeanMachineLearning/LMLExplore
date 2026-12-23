/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.InformationTheory.IIDMaxLikelihood
public import LMLExplore.Probability.Process.Filtration
public import Statlib.EValues.RIPr
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Extreme
import LMLExplore.EValues.EProcess.Closure
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.Probability.Martingale.LikelihoodRatio.FiniteAlphabet
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.DeFinetti.Barycenter

/-!
# E-processes for exchangeability

The exchangeable probability laws on `ℕ → 𝓧` (Tau Ceti's
`TauCeti.Probability.exchangeableProbabilityMeasures 𝓧`) contain the laws of the i.i.d. sequences,
and for a standard Borel space `𝓧` they are the mixtures of these laws, by de Finetti's theorem.
As the e-variables of a null are e-variables of its mixtures, testing exchangeability and testing
that the observations are i.i.d. with an arbitrary law are the same problem: the two nulls have the
same e-variables, and the same e-processes for every filtration.

On a finite alphabet, the likelihood of the first `n` observations under a sequential predictor,
divided by their maximum likelihood among the i.i.d. laws, is an e-process for exchangeability:
under the i.i.d. law of `P` it is at most the likelihood ratio of the predictor against `P`, a test
supermartingale [RRLK22, Section 2.7].

## Main statements

* `ProbabilityTheory.exchangeableProbabilityMeasures_subset_effectiveSet_iidNull`: for a standard
  Borel space, the exchangeable probability laws are in the effective null of the i.i.d. laws.
* `ProbabilityTheory.isEVar_exchangeableProbabilityMeasures_iff`,
  `ProbabilityTheory.isEProcess_exchangeableProbabilityMeasures_iff`: for a standard Borel space,
  the e-variables and the e-processes for exchangeability are those for the i.i.d. laws.
* `ProbabilityTheory.isEProcess_prod_div_iidMaxLikelihood`: the likelihood of a predictor divided
  by the maximum likelihood of the i.i.d. laws is an e-process for exchangeability [RRLK22,
  Section 2.7].

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set TauCeti.Probability LMLExplore
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Exchangeable laws and i.i.d. laws -/

section DeFinetti

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The laws of the i.i.d. sequences are exchangeable. -/
theorem iidNull_subset_exchangeableProbabilityMeasures :
    iidNull {P : Measure 𝓧 | IsProbabilityMeasure P} ⊆ exchangeableProbabilityMeasures 𝓧 :=
  forall_mem_iidNull.2 fun P (hP : IsProbabilityMeasure P) ↦
    mem_exchangeableProbabilityMeasures_iff.2
      ⟨exchangeableLaw_infinitePi_const ⟨P, hP⟩, inferInstance⟩

variable [StandardBorelSpace 𝓧]

/-- **De Finetti's theorem for nulls**: on a standard Borel space, the exchangeable probability laws
belong to the effective null of the laws of the i.i.d. sequences. -/
theorem exchangeableProbabilityMeasures_subset_effectiveSet_iidNull :
    exchangeableProbabilityMeasures 𝓧 ⊆
      effectiveSet (iidNull {P : Measure 𝓧 | IsProbabilityMeasure P}) := by
  intro ρ hρ
  obtain ⟨hρ, _⟩ := mem_exchangeableProbabilityMeasures_iff.1 hρ
  obtain ⟨π, hπ, -⟩ := hρ.existsUnique_mixingLaw
  rw [hπ, Measure.deFinettiBarycenter_def]
  -- the kernel `P ↦ P^{⊗ℕ}`
  exact comp_mem_effectiveSet (κ := ⟨_, TauCeti.MeasureTheory.measurable_infinitePi_const⟩)
    prob_le_one (ae_of_all _ fun P ↦ subset_effectiveSet (infinitePi_mem_iidNull P.property))

/-- **The e-variables for exchangeability**: on a standard Borel space, a function is an e-variable
for the exchangeable probability laws exactly when it is one for the laws of the i.i.d.
sequences. -/
theorem isEVar_exchangeableProbabilityMeasures_iff {X : (ℕ → 𝓧) → ℝ≥0∞} :
    IsEVar X (exchangeableProbabilityMeasures 𝓧) ↔
      IsEVar X (iidNull {P : Measure 𝓧 | IsProbabilityMeasure P}) :=
  ⟨fun h ↦ h.anti_set iidNull_subset_exchangeableProbabilityMeasures, fun h ↦
    (isEVar_effectiveSet_iff.2 h).anti_set
      exchangeableProbabilityMeasures_subset_effectiveSet_iidNull⟩

/-- **The e-processes for exchangeability**: on a standard Borel space, a process is an e-process
for the exchangeable probability laws exactly when it is one for the laws of the i.i.d. sequences,
for every filtration. -/
theorem isEProcess_exchangeableProbabilityMeasures_iff {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    {ℱ : Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ 𝓧))} :
    IsEProcess E ℱ (exchangeableProbabilityMeasures 𝓧) ↔
      IsEProcess E ℱ (iidNull {P : Measure 𝓧 | IsProbabilityMeasure P}) :=
  ⟨fun h ↦ h.anti_set iidNull_subset_exchangeableProbabilityMeasures, fun h ↦
    (isEProcess_effectiveSet_iff.2 h).anti_set
      exchangeableProbabilityMeasures_subset_effectiveSet_iidNull⟩

end DeFinetti

/-! ### Predictors against the maximum likelihood -/

section FiniteAlphabet

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {q : ℕ → (ℕ → α) → α → ℝ}

/-- **Predictors against the maximum likelihood**: let `q t` be a prediction of the letter `t` from
the letters `0, …, t - 1`, nonnegative of total mass at most `1`. The likelihood
`∏ t < n, q t (x t)` of the predictor divided by the maximum likelihood of the first `n` letters
among the i.i.d. laws is an e-process for the exchangeable probability laws [RRLK22,
Section 2.7]. -/
theorem isEProcess_prod_div_iidMaxLikelihood
    (hq : ∀ t a, Measurable[Filtration.piLT (X := fun _ : ℕ ↦ α) t] fun x ↦ q t x a)
    (hq0 : ∀ t x a, 0 ≤ q t x a) (hq1 : ∀ t x, ∑ a, q t x a ≤ 1) :
    IsEProcess (fun n x ↦ ENNReal.ofReal
        ((∏ t ∈ Finset.range n, q t x (x t)) / iidMaxLikelihood (fun t y ↦ y t) n x))
      Filtration.piLT (exchangeableProbabilityMeasures α) := by
  have hX (t : ℕ) : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ α) (t + 1)]
      fun x : ℕ → α ↦ x t := Filtration.measurable_piLT_apply t.lt_succ_self
  -- the numerator is the likelihood ratio against the counting measure
  have hnum (n : ℕ) : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ α) n]
      fun x ↦ ∏ t ∈ Finset.range n, q t x (x t) := by
    simpa [funext (predictorLikelihoodRatio_def _), measureReal_def] using
      measurable_predictorLikelihoodRatio (ν := Measure.count) hX hq n
  refine isEProcess_exchangeableProbabilityMeasures_iff.2
    (.of_forall_exists_isTestSupermartingale (fun n ↦ ?_) (forall_mem_iidNull.2 fun P hP ↦ ?_))
  · exact ((hnum n).div (measurable_iidMaxLikelihood (m := Filtration.piLT n)
      (ξ := fun t (y : ℕ → α) ↦ y t) fun _ ht ↦
        Filtration.measurable_piLT_apply ht)).ennreal_ofReal
  have : IsProbabilityMeasure P := hP
  refine ⟨_, (supermartingale_predictorLikelihoodRatio (ν := P) hX
    (fun t ↦ by
      rw [Filtration.piLT_eq_naturalLT]
      exact Filtration.indep_naturalLT_infinitePi (fun _ ↦ P) t)
    (fun t ↦ (measurePreserving_eval_infinitePi (fun _ ↦ P) t).hasLaw) hq hq0
      hq1).isTestSupermartingale_ofReal
    (fun n ↦ ae_of_all _ (predictorLikelihoodRatio_nonneg hq0 n)) (by simp), fun n ↦ ?_⟩
  -- almost surely `P` charges every observation, and their likelihood is at most the maximum
  filter_upwards [Measure.ae_forall_apply_infinitePi (fun _ : ℕ ↦ P)
    (p := fun _ a ↦ P {a} ≠ 0) fun _ ↦ ae_iff_of_countable.2 fun _ h ↦ h] with x hx
  have hpos : 0 < ∏ t ∈ Finset.range n, P.real {x t} :=
    Finset.prod_pos fun t _ ↦ ENNReal.toReal_pos (hx t) (measure_ne_top _ _)
  rw [predictorLikelihoodRatio_def, Finset.prod_div_distrib]
  gcongr
  · exact Finset.prod_nonneg fun t _ ↦ hq0 _ _ _
  · exact prod_le_iidMaxLikelihood (ξ := fun t (y : ℕ → α) ↦ y t) (u := fun a ↦ P.real {a})
      (fun _ ↦ measureReal_nonneg) (by simp) n x

end FiniteAlphabet

end ProbabilityTheory
