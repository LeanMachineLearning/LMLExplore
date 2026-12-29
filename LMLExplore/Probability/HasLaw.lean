/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral

/-!
# Functions of random variables with a given law

For a random variable `Y` with law `ν` and a function `T` that is almost everywhere measurable for
`ν`, the random variable `T (Y)` has the law of `T` under `ν`, and the extended integral of `f (Y)`
is that of `f` under `ν`. If `T` is a measurable embedding, the law of `T (Y)` determines that of
`Y`. Applied to a family of independent random variables with law `ν`, the
variables `T (X i)` are independent. In a countable space, `ν` almost surely charges the value of
`Y`. In a space with at most one point, all laws agree.

## Main statements

* `ProbabilityTheory.HasLaw.identDistrib_comp`: if `Y` has law `ν`, then `T (Y)` under `P` and `T`
  under `ν` are identically distributed.
* `MeasurableEmbedding.hasLaw_comp_iff`: for a measurable embedding `T`, `T (Y)` has the law of `T`
  under `ν` if and only if `Y` has law `ν`.
* `ProbabilityTheory.HasLaw.eintegral_comp`: if `Y` has law `ν`, the extended integral of
  `f (Y)` under `P` is that of `f` under `ν`.
* `ProbabilityTheory.HasLaw.ae_apply_singleton_ne_zero`: if `Y` has law `ν` on a countable space
  with measurable singletons, then almost surely `ν {Y ω} ≠ 0`.
* `ProbabilityTheory.hasLaw_of_subsingleton_codomain`: with values in a space with at most one
  point, every variable has every probability measure as its law.
* `ProbabilityTheory.iIndepFun.comp_subtype_of_hasLaw`: for independent random variables `X i` with
  law `ν` for `i ∈ s`, the variables `T (X i)`, `i ∈ s`, are independent.
-/

public section

namespace ProbabilityTheory

open MeasureTheory

variable {Ω ι 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
  {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} {ν : Measure 𝓧} {T : 𝓧 → 𝓨} {Y : Ω → 𝓧}
  {X : ι → Ω → 𝓧} {s : Finset ι}

/-- The extended integral of a function of a random variable `Y` with law `ν` is the extended
integral of the function under `ν`. -/
lemma HasLaw.eintegral_comp (hY : HasLaw Y ν P) {f : 𝓧 → EReal} (hf : AEMeasurable f ν) :
    ∫ᵉ ω, f (Y ω) ∂P = ∫ᵉ x, f x ∂ν := by
  rw [← hY.map_eq] at hf ⊢
  exact (eintegral_map' hf hY.aemeasurable).symm

/-- If `Y` has law `ν` on a countable space with measurable singletons, then almost surely `ν`
charges the observed value of `Y`. -/
lemma HasLaw.ae_apply_singleton_ne_zero [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    (hY : HasLaw Y ν P) : ∀ᵐ ω ∂P, ν {Y ω} ≠ 0 :=
  (hY.ae_iff (p := fun x ↦ ν {x} ≠ 0) .of_discrete).2 (ae_iff_of_countable.2 fun _ hx ↦ hx)

/-- With values in a space with at most one point, every variable has every probability measure as
its law. -/
lemma hasLaw_of_subsingleton_codomain [Subsingleton 𝓧] (Y : Ω → 𝓧) (ν : Measure 𝓧)
    [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P] : HasLaw Y ν P := by
  refine ⟨aemeasurable_of_subsingleton_codomain, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable aemeasurable_of_subsingleton_codomain hs]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp [Subsingleton.eq_univ_of_nonempty hne]

/-- For a random variable `Y` with law `ν` and a function `T` almost everywhere measurable for `ν`,
the random variable `T (Y)` under `P` has the law of `T` under `ν`. -/
lemma HasLaw.identDistrib_comp (hT : AEMeasurable T ν) (hY : HasLaw Y ν P) :
    IdentDistrib (fun ω ↦ T (Y ω)) T P ν :=
  ((hasLaw_map hT).fun_comp hY).identDistrib (hasLaw_map hT)

/-- For a measurable embedding `T`, the variable `T (Y)` has the law of `T` under `ν` if and only if
`Y` has law `ν`. -/
lemma _root_.MeasurableEmbedding.hasLaw_comp_iff (hT : MeasurableEmbedding T) :
    HasLaw (T ∘ Y) (ν.map T) P ↔ HasLaw Y ν P := by
  refine ⟨fun h ↦ ?_, (hasLaw_map hT.measurable.aemeasurable).comp⟩
  have hY : AEMeasurable Y P := hT.aemeasurable_comp_iff.mp h.aemeasurable
  refine ⟨hY, hT.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hT.measurable.aemeasurable hY, h.map_eq]

/-- For random variables `X i` with law `ν` for `i ∈ s`, independent as a family, and a function
`T` almost everywhere measurable for `ν`, the variables `T (X i)`, `i ∈ s`, are independent. -/
lemma iIndepFun.comp_subtype_of_hasLaw (h_indep : iIndepFun X P) (hT : AEMeasurable T ν)
    (hX : ∀ i ∈ s, HasLaw (X i) ν P) :
    iIndepFun (fun i : s ↦ fun ω ↦ T (X i ω)) P :=
  (h_indep.precomp Subtype.val_injective).comp₀ (fun _ ↦ T) (fun i ↦ (hX i i.property).aemeasurable)
    fun i ↦ (hX i i.property).map_eq ▸ hT

end ProbabilityTheory
