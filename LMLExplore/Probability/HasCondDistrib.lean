/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.HasCondDistrib
public import LeanMachineLearning.ForMathlib.Probability.HasCondDistrib
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
public import LMLExplore.Probability.Kernel.Composition.IntegralCompProd
public import LMLExplore.Probability.Process.Filtration
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.Probability.Independence.Basic
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.KernelLemmas
import TauCeti.Probability.Kernel.Sub

/-!
# Conditional distributions: joint masses, integrals and composition-products

If `κ` is the conditional distribution of `Y` given `X` under `P`, then the joint mass of a
rectangle is obtained by integrating the conditional mass: for measurable sets `s` and `t`,
`P(X ∈ s, Y ∈ t) = ∫_{X ∈ s} κ X t dP`, and more generally
`∫_{X ∈ s} g(Y) dP = ∫_{X ∈ s} (∫ g dκ(X)) dP` and `∫ g(X, Y) dP = ∫ (∫ g(X, y) dκ(X)(y)) dP`
for measurable `g ≥ 0`; the last identity characterizes the conditional distribution, and its
Bochner form holds for every integrable `g`. The conditional expectation of `g(X, Y)` given `X` is
then `∫ g(X, y) dκ(X)(y)`, with no assumption on the space of `Y`: the kernel `κ` is given, rather
than obtained from the disintegration theorem as Mathlib's `condDistrib`. The second coordinate of
a composition-product `μ ⊗ₘ η.comap f` has conditional distribution `η` given `f` of the first
coordinate, and conditional distributions under each `κ a` glue into one under `μ ⊗ₘ κ`.

A conditional distribution given a sub-σ-algebra `m` of `Ω` is a conditional distribution given
the identity of `Ω` into `(Ω, m)`, with a kernel from `(Ω, m)`: this is how sequential statements
condition on the past `ℱ k` of a filtration. Conditioning on a random variable is conditioning on
the σ-algebra it generates, so that Mathlib's `condDistrib` provides conditional distributions
given the past of a sequence of observations.

## Main statements

* `ProbabilityTheory.HasCondDistrib.measure_preimage_inter_eq_setLIntegral`:
  `P (X ⁻¹' s ∩ Y ⁻¹' t) = ∫⁻ ω in X ⁻¹' s, κ (X ω) t ∂P`.
* `ProbabilityTheory.HasCondDistrib.setLIntegral_comp_eq_setLIntegral_lintegral`:
  `∫⁻ ω in X ⁻¹' s, g (Y ω) ∂P = ∫⁻ ω in X ⁻¹' s, ∫⁻ y, g y ∂(κ (X ω)) ∂P`.
* `ProbabilityTheory.HasCondDistrib.lintegral_comp_prodMk_eq_lintegral_lintegral`:
  `∫⁻ ω, g (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ y, g (X ω, y) ∂(κ (X ω)) ∂P`.
* `ProbabilityTheory.HasCondDistrib.lintegral_mul_apply_eq_setLIntegral_preimage`:
  `∫⁻ ω, f (X ω) * κ (X ω) t ∂P = ∫⁻ ω in Y ⁻¹' t, f (X ω) ∂P`.
* `ProbabilityTheory.HasCondDistrib.lintegral_div_apply_singleton_le`: for a countable space of
  `Y`, `∫⁻ ω, g (X ω, Y ω) / κ (X ω) {Y ω} ∂P ≤ ∫⁻ ω, ∑' y, g (X ω, y) ∂P`.
* `ProbabilityTheory.hasCondDistrib_iff_forall_lintegral_eq`: conversely, this identity for every
  measurable `g ≥ 0` characterizes the conditional distribution.
* `ProbabilityTheory.HasCondDistrib.integral_comp_prodMk_eq_integral_integral`: the Bochner form
  `∫ ω, g (X ω, Y ω) ∂P = ∫ ω, ∫ y, g (X ω, y) ∂(κ (X ω)) ∂P` for integrable `g`.
* `ProbabilityTheory.HasCondDistrib.ae_comp_prodMk_iff`: a measurable property of `(X, Y)` holds
  almost surely if and only if it holds for almost every `y` under almost every conditional law.
* `ProbabilityTheory.HasCondDistrib.ae_apply_singleton_ne_zero`: for a countable space of `Y`,
  almost surely the conditional mass `κ (X ω) {Y ω}` of the observed value of `Y` is positive.
* `ProbabilityTheory.HasCondDistrib.integrable_comp_prodMk_iff`: `g (X, Y)` is integrable if and
  only if `g` is integrable for the joint law `P.map X ⊗ₘ κ`.
* `ProbabilityTheory.HasCondDistrib.integrable_comp_prodMk_iff_ae_integrable`: for a strongly
  measurable `g`, this holds if and only if `g (X, ·)` is `κ X`-integrable almost everywhere and
  `∫ y, ‖g (X, y)‖ ∂(κ X)` is integrable.
* `ProbabilityTheory.HasCondDistrib.integrable_integral_comp_prodMk`: if `g (X, Y)` is
  integrable, so is the conditional mean `∫ y, g (X, y) ∂(κ X)`.
* `ProbabilityTheory.HasCondDistrib.integrable_and_integral_comp_prodMk_eq_of_ae_integral_eq`:
  if the conditional mean `∫ y, g (X, y) ∂(κ X)` is `G (X)` almost surely and `g (X, Y)` is
  integrable, then so is `G (X)`, with the same mean.
* `ProbabilityTheory.HasCondDistrib.condExp_prod_ae_eq_integral`:
  `P[g (X, Y) | σ(X)] = ∫ y, g (X, y) ∂(κ X)` almost everywhere, for integrable `g`.
* `ProbabilityTheory.HasCondDistrib.restrict_preimage`: `κ` is still the conditional
  distribution of `Y` given `X` under the restriction of `P` to an event `X ⁻¹' s`.
* `ProbabilityTheory.HasCondDistrib.cond_preimage`: `κ` is still the conditional distribution of
  `Y` given `X` under `P` conditioned on an event `X ⁻¹' s`; if `κ` is `η ∘ f` on `s`, then `η` is
  the conditional distribution of `Y` given `f ∘ X` under this law
  (`ProbabilityTheory.HasCondDistrib.comp_cond_preimage`).
* `ProbabilityTheory.HasCondDistrib.ae_mem`: if almost every conditional law is concentrated on a
  measurable set, then `Y` lies in that set almost surely.
* `ProbabilityTheory.HasCondDistrib.piecewise`: a conditional distribution `κ` under the
  restriction of `P` to `X ⁻¹' s` and `η` under the restriction to its complement glue into
  `Kernel.piecewise hs κ η` under `P`.
* `ProbabilityTheory.HasCondDistrib.map_cond_preimage_singleton`: `κ x` is the law of `Y`
  conditioned on the event `X = x`, when this event has positive finite mass.
* `ProbabilityTheory.HasCondDistrib.prodMkRight_of_indepFun`: if `Z` is independent of the pair
  `(X, Y)`, then the conditional distribution of `Y` given `X` and `Z` is the one given `X`.
* `ProbabilityTheory.IndepFun.hasCondDistrib_comp_prodMk`: if `U`, of law `ρ`, is independent of
  `X` under a finite measure, then the conditional distribution of `f (X, U)` given `X` is the
  kernel whose value at `x` is the law of `f (x, u)` for `u` of law `ρ`.
* `ProbabilityTheory.HasCondDistrib.prodMkLeft_of_comp`: if `Z` has conditional distribution
  `η ∘ₖ κ` given `X` and `f` reads off `Z` the point from which `η` draws it, then `Z` has
  conditional distribution `η (f Z)` given `X` and `f Z`.
* `ProbabilityTheory.HasCondDistrib.prodMkRight_of_prodMkRight`: if `Y` has conditional
  distribution `κ` given `X`, and that of `Z` given `X` and `Y` depends on `X` only, then `Y` has
  conditional distribution `κ` given `X` and `Z`.
* `ProbabilityTheory.HasLaw.fst_of_compProd`, `ProbabilityTheory.HasLaw.hasCondDistrib_of_compProd`:
  if a pair has law `μ ⊗ₘ η`, for a Markov kernel `η`, then its first coordinate has law `μ`, and
  its second coordinate has conditional distribution `η` given the first one.
* `ProbabilityTheory.hasCondDistrib_snd_compProd_comap`: under `μ ⊗ₘ η.comap f`, the second
  coordinate has conditional distribution `η` given `f` of the first coordinate.
* `ProbabilityTheory.hasCondDistrib_compProd_of_forall_sectR`: if `Y a` has conditional
  distribution `η (a, ·)` given `X a` under every `κ a`, then under `μ ⊗ₘ κ` the variable
  `(a, b) ↦ Y a b` has conditional distribution `η` given the first coordinate and
  `(a, b) ↦ X a b`.
* `ProbabilityTheory.HasCondDistrib.of_comp_hasLaw`: a conditional distribution of `Y ∘ f` given
  `X ∘ f` under `P` is one of `Y` given `X` under the law of `f`, the converse of LML's
  `HasCondDistrib.comp_hasLaw`.
* `ProbabilityTheory.hasCondDistrib_id_of_measure_inter_preimage`: a kernel `η` from `(Ω, m)`
  with `P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, η ω t ∂P` on rectangles is a conditional distribution of `X`
  given the identity of `Ω` into `(Ω, m)`, that is, given the σ-algebra `m`.
* `ProbabilityTheory.exists_isMarkovKernel_hasCondDistrib_id`: under a finite measure, every
  almost everywhere measurable random variable with values in a nonempty standard Borel space has
  a conditional distribution given a sub-σ-algebra `m`, a Markov kernel from `(Ω, m)`.
* `ProbabilityTheory.hasCondDistrib_id_const_of_indep`: a random variable independent of `m` has
  its law as constant conditional distribution given `m`.
* `ProbabilityTheory.HasCondDistrib.id_of_le_comap`: a conditional distribution `η` given a random
  variable `R` gives the conditional distribution `η.comap R` given the σ-algebra of `R`.
* `ProbabilityTheory.HasCondDistrib.id_sup_of_indep`: a conditional distribution of `X` given `m` is
  one given `m ⊔ m'` when `m'` is independent of `m` and `X` jointly.
* `ProbabilityTheory.hasCondDistrib_piLT_condDistrib`: on sequences in a standard Borel space,
  `condDistrib` of a coordinate given the previous ones is a conditional distribution given
  `Filtration.piLT`.
* `ProbabilityTheory.HasCondDistrib.condExp_id_comp_ae_eq_integral`: given a σ-algebra `m`, for a
  function `F ω x` jointly strongly measurable for `m` and the σ-algebra of `x`,
  `P[F ω (X ω) | m] = ∫ x, F ω x ∂(η ω)` almost everywhere, if `F ω (X ω)` is integrable. The case
  of a function `f x` is `ProbabilityTheory.HasCondDistrib.condExp_id_ae_eq_integral`.

`hasCondDistrib_snd_compProd_comap` is adapted from the LMLPapers project (same author). The
characterization, the Bochner integral, the conditional expectation,
`HasCondDistrib.restrict_preimage`, the gluing over `μ ⊗ₘ κ` and the transport by a law are
adapted from the Essakine2026Tight project
(`RemyDegenne/Essakine2026Tight`, Apache 2.0, files `HasCondDistribIntegral.lean`,
`HasCondDistribCondExp.lean` and `CondDistrib.lean` of `ForLMLExplore/Probability/`).
-/

public section

open MeasureTheory

open scoped ENNReal

namespace ProbabilityTheory

section JointMass

variable {Ω 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
  {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} [SFinite P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
  {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ]

/-- If `κ` is the conditional distribution of `Y` given `X`, then for measurable sets `s` and `t`,
`P(X ∈ s, Y ∈ t) = ∫_{X ∈ s} κ X t dP`. -/
lemma HasCondDistrib.measure_preimage_inter_eq_setLIntegral (h : HasCondDistrib Y X κ P)
    {s : Set 𝓧} (hs : MeasurableSet s) {t : Set 𝓨} (ht : MeasurableSet t) :
    P (X ⁻¹' s ∩ Y ⁻¹' t) = ∫⁻ ω in X ⁻¹' s, κ (X ω) t ∂P := by
  calc P (X ⁻¹' s ∩ Y ⁻¹' t)
      = P.map (fun ω ↦ (X ω, Y ω)) (s ×ˢ t) := by
        rw [Measure.map_apply_of_aemeasurable h.aemeasurable (hs.prod ht), Set.mk_preimage_prod]
    _ = (P.map X ⊗ₘ κ) (s ×ˢ t) := by rw [h.map_eq]
    _ = ∫⁻ x in s, κ x t ∂(P.map X) := Measure.compProd_apply_prod hs ht
    _ = ∫⁻ ω in X ⁻¹' s, κ (X ω) t ∂P := by
        rw [Measure.restrict_map_of_aemeasurable h.aemeasurable_fst hs,
          lintegral_map' (κ.measurable_coe ht).aemeasurable h.aemeasurable_fst.restrict]

/-- If `κ` is the conditional distribution of `Y` given `X`, then for a measurable set `s` and a
measurable function `g ≥ 0`, `∫_{X ∈ s} g(Y) dP = ∫_{X ∈ s} (∫ g dκ(X)) dP`. -/
lemma HasCondDistrib.setLIntegral_comp_eq_setLIntegral_lintegral (h : HasCondDistrib Y X κ P)
    {s : Set 𝓧} (hs : MeasurableSet s) {g : 𝓨 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in X ⁻¹' s, g (Y ω) ∂P = ∫⁻ ω in X ⁻¹' s, ∫⁻ y, g y ∂(κ (X ω)) ∂P := by
  have hg' : Measurable fun p : 𝓧 × 𝓨 ↦ g p.2 := hg.comp measurable_snd
  calc ∫⁻ ω in X ⁻¹' s, g (Y ω) ∂P
      = ∫⁻ p in s ×ˢ Set.univ, g p.2 ∂(P.map (fun ω ↦ (X ω, Y ω))) := by
        rw [Measure.restrict_map_of_aemeasurable h.aemeasurable (hs.prod .univ),
          lintegral_map' hg'.aemeasurable h.aemeasurable.restrict,
          Set.mk_preimage_prod, Set.preimage_univ, Set.inter_univ]
    _ = ∫⁻ p in s ×ˢ Set.univ, g p.2 ∂(P.map X ⊗ₘ κ) := by rw [h.map_eq]
    _ = ∫⁻ x in s, ∫⁻ y, g y ∂(κ x) ∂(P.map X) := by
        rw [Measure.setLIntegral_compProd hg' hs .univ]
        simp
    _ = ∫⁻ ω in X ⁻¹' s, ∫⁻ y, g y ∂(κ (X ω)) ∂P := by
        rw [Measure.restrict_map_of_aemeasurable h.aemeasurable_fst hs,
          lintegral_map' hg.lintegral_kernel.aemeasurable h.aemeasurable_fst.restrict]

/-- If `κ` is the conditional distribution of `Y` given `X`, then for a measurable function
`g ≥ 0` of both, `∫ g(X, Y) dP = ∫ (∫ g(X, y) dκ(X)(y)) dP`. -/
lemma HasCondDistrib.lintegral_comp_prodMk_eq_lintegral_lintegral (h : HasCondDistrib Y X κ P)
    {g : 𝓧 × 𝓨 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ y, g (X ω, y) ∂(κ (X ω)) ∂P := by
  calc ∫⁻ ω, g (X ω, Y ω) ∂P
      = ∫⁻ p, g p ∂(P.map (fun ω ↦ (X ω, Y ω))) :=
        (lintegral_map' hg.aemeasurable h.aemeasurable).symm
    _ = ∫⁻ p, g p ∂(P.map X ⊗ₘ κ) := by rw [h.map_eq]
    _ = ∫⁻ x, ∫⁻ y, g (x, y) ∂(κ x) ∂(P.map X) := Measure.lintegral_compProd hg
    _ = ∫⁻ ω, ∫⁻ y, g (X ω, y) ∂(κ (X ω)) ∂P :=
        lintegral_map' hg.lintegral_kernel_prod_right'.aemeasurable h.aemeasurable_fst

/-- If `κ` is the conditional distribution of `Y` given `X`, then for a measurable function
`f ≥ 0` and a measurable set `t`, `∫ f(X) κ(X)(t) dP = ∫_{Y ∈ t} f(X) dP`. -/
lemma HasCondDistrib.lintegral_mul_apply_eq_setLIntegral_preimage (h : HasCondDistrib Y X κ P)
    {f : 𝓧 → ℝ≥0∞} (hf : Measurable f) {t : Set 𝓨} (ht : MeasurableSet t) :
    ∫⁻ ω, f (X ω) * κ (X ω) t ∂P = ∫⁻ ω in Y ⁻¹' t, f (X ω) ∂P := by
  have hg := (hf.comp measurable_fst).indicator (measurable_snd (α := 𝓧) ht)
  have h_eq := h.lintegral_comp_prodMk_eq_lintegral_lintegral hg
  rw [← lintegral_indicator₀ (h.aemeasurable_snd.nullMeasurableSet_preimage ht)]
  refine (h_eq.trans (lintegral_congr fun ω ↦ ?_)).symm
  exact lintegral_indicator_const ht (f (X ω))

/-- **Division by the conditional probability of the observed value.** If `κ` is the conditional
distribution of `Y` given `X`, for `Y` with values in a countable space with measurable singletons,
then for a measurable function `g ≥ 0` of both, the integral of `g (X, Y) / κ (X) {Y}` is at most
that of the sum `∑ y, g (X, y)` over all the values of `Y`. -/
lemma HasCondDistrib.lintegral_div_apply_singleton_le [Countable 𝓨] [MeasurableSingletonClass 𝓨]
    (h : HasCondDistrib Y X κ P) {g : 𝓧 × 𝓨 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (X ω, Y ω) / κ (X ω) {Y ω} ∂P ≤ ∫⁻ ω, ∑' y, g (X ω, y) ∂P := by
  rw [h.lintegral_comp_prodMk_eq_lintegral_lintegral (g := fun p ↦ g p / κ p.1 {p.2})
    (hg.div ((κ.comap Prod.fst measurable_fst).measurable_apply_singleton measurable_snd))]
  refine lintegral_mono fun ω ↦ ?_
  rw [lintegral_countable']
  exact tsum_le_tsum fun y ↦ ENNReal.mul_le_of_le_div le_rfl

/-- A kernel `κ` is the conditional distribution of `Y` given `X` if and only if, for every
measurable function `g ≥ 0` of both, `∫ g(X, Y) dP = ∫ (∫ g(X, y) dκ(X)(y)) dP`. -/
lemma hasCondDistrib_iff_forall_lintegral_eq (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    HasCondDistrib Y X κ P ↔ ∀ g : 𝓧 × 𝓨 → ℝ≥0∞, Measurable g →
      ∫⁻ ω, g (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ y, g (X ω, y) ∂(κ (X ω)) ∂P := by
  refine ⟨fun h g hg ↦ h.lintegral_comp_prodMk_eq_lintegral_lintegral hg,
    fun h ↦ ⟨hX.prodMk hY, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩⟩
  rw [lintegral_map' hg.aemeasurable (hX.prodMk hY), h g hg, Measure.lintegral_compProd hg,
    lintegral_map' hg.lintegral_kernel_prod_right'.aemeasurable hX]

/-- If `κ` is the conditional distribution of `Y` given `X`, then for a function `g` of both,
integrable for the joint law, `∫ g(X, Y) dP = ∫ (∫ g(X, y) dκ(X)(y)) dP`. -/
lemma HasCondDistrib.integral_comp_prodMk_eq_integral_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : HasCondDistrib Y X κ P) {g : 𝓧 × 𝓨 → E}
    (hg : Integrable g (P.map X ⊗ₘ κ)) :
    ∫ ω, g (X ω, Y ω) ∂P = ∫ ω, ∫ y, g (X ω, y) ∂(κ (X ω)) ∂P := by
  calc ∫ ω, g (X ω, Y ω) ∂P
      = ∫ p, g p ∂(P.map X ⊗ₘ κ) := h.integral_comp hg.aestronglyMeasurable
    _ = ∫ x, ∫ y, g (x, y) ∂(κ x) ∂(P.map X) := Measure.integral_compProd hg
    _ = ∫ ω, ∫ y, g (X ω, y) ∂(κ (X ω)) ∂P :=
        integral_map h.aemeasurable_fst hg.integral_measure_compProd.aestronglyMeasurable

omit [SFinite P] [IsSFiniteKernel κ] in
/-- If `κ` is the conditional distribution of `Y` given `X`, then a function `g` of both that is
a.e.-strongly measurable for the joint law `P.map X ⊗ₘ κ` is integrable for the joint law if and
only if `g (X, Y)` is integrable. -/
lemma HasCondDistrib.integrable_comp_prodMk_iff {E : Type*} [NormedAddCommGroup E]
    (h : HasCondDistrib Y X κ P) {g : 𝓧 × 𝓨 → E} (hg : AEStronglyMeasurable g (P.map X ⊗ₘ κ)) :
    Integrable (fun ω ↦ g (X ω, Y ω)) P ↔ Integrable g (P.map X ⊗ₘ κ) := by
  rw [← h.map_eq] at hg ⊢
  exact (integrable_map_measure hg h.aemeasurable).symm

/-- **Almost sure properties under a conditional distribution.** If `κ` is the conditional
distribution of `Y` given `X`, then a measurable property `p` of the pair `(X, Y)` holds almost
surely if and only if, for almost every `ω`, `p (X ω, y)` holds for `κ (X ω)`-almost every `y`. -/
lemma HasCondDistrib.ae_comp_prodMk_iff (h : HasCondDistrib Y X κ P) {p : 𝓧 × 𝓨 → Prop}
    (hp : MeasurableSet {q | p q}) :
    (∀ᵐ ω ∂P, p (X ω, Y ω)) ↔ ∀ᵐ ω ∂P, ∀ᵐ y ∂(κ (X ω)), p (X ω, y) := by
  have hset : MeasurableSet {x | ∀ᵐ y ∂(κ x), p (x, y)} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hp.compl) measurable_const
  rw [← ae_map_iff h.aemeasurable hp, h.map_eq, Measure.ae_compProd_iff hp,
    ae_map_iff h.aemeasurable_fst hset]

/-- If `κ` is the conditional distribution of `Y` given `X`, for `Y` with values in a countable
space with measurable singletons, then almost surely the conditional probability `κ (X ω) {Y ω}` of
the observed value of `Y` is positive. -/
lemma HasCondDistrib.ae_apply_singleton_ne_zero [Countable 𝓨] [MeasurableSingletonClass 𝓨]
    (h : HasCondDistrib Y X κ P) : ∀ᵐ ω ∂P, κ (X ω) {Y ω} ≠ 0 :=
  (h.ae_comp_prodMk_iff (p := fun p ↦ κ p.1 {p.2} ≠ 0)
    ((κ.comap Prod.fst measurable_fst).measurable_apply_singleton measurable_snd
      (measurableSet_singleton 0).compl)).2
    (ae_of_all _ fun _ ↦ ae_iff_of_countable.2 fun _ hy ↦ hy)

/-- **Integrability under a conditional distribution.** If `κ` is the conditional distribution of
`Y` given `X`, then for a strongly measurable function `g` of both, `g (X, Y)` is integrable if and
only if `y ↦ g (X ω, y)` is `κ (X ω)`-integrable for almost every `ω` and the conditional mean of
the norm, `ω ↦ ∫ ‖g (X ω, y)‖ dκ(X ω)(y)`, is integrable. -/
lemma HasCondDistrib.integrable_comp_prodMk_iff_ae_integrable {E : Type*} [NormedAddCommGroup E]
    (h : HasCondDistrib Y X κ P) {g : 𝓧 × 𝓨 → E} (hg : StronglyMeasurable g) :
    Integrable (fun ω ↦ g (X ω, Y ω)) P ↔
      (∀ᵐ ω ∂P, Integrable (fun y ↦ g (X ω, y)) (κ (X ω))) ∧
        Integrable (fun ω ↦ ∫ y, ‖g (X ω, y)‖ ∂(κ (X ω))) P := by
  have hset : MeasurableSet {x | Integrable (fun y ↦ g (x, y)) (κ x)} :=
    measurableSet_kernel_integrable (f := fun x y ↦ g (x, y)) hg
  have hnorm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖g (x, y)‖ ∂(κ x)) (P.map X) :=
    (hg.norm.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
  rw [h.integrable_comp_prodMk_iff hg.aestronglyMeasurable,
    Measure.integrable_compProd_iff hg.aestronglyMeasurable, ae_map_iff h.aemeasurable_fst hset,
    integrable_map_measure hnorm h.aemeasurable_fst]
  simp only [Function.comp_def]

/-- If `κ` is the conditional distribution of `Y` given `X` and `g (X, Y)` is integrable, for a
function `g` of both that is a.e.-strongly measurable for the joint law `P.map X ⊗ₘ κ`, then the
conditional mean `ω ↦ ∫ g (X ω, y) dκ(X ω)(y)` is integrable. -/
lemma HasCondDistrib.integrable_integral_comp_prodMk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : HasCondDistrib Y X κ P) {g : 𝓧 × 𝓨 → E}
    (hg : AEStronglyMeasurable g (P.map X ⊗ₘ κ)) (hint : Integrable (fun ω ↦ g (X ω, Y ω)) P) :
    Integrable (fun ω ↦ ∫ y, g (X ω, y) ∂(κ (X ω))) P :=
  ((h.integrable_comp_prodMk_iff hg).1 hint).integral_measure_compProd.comp_aemeasurable
    h.aemeasurable_fst

/-- If `κ` is the conditional distribution of `Y` given `X`, the conditional mean
`∫ y, g (X ω, y) ∂(κ (X ω))` equals `G (X ω)` for almost every `ω`, and `g (X, Y)` is integrable,
for a function `g` of both that is a.e.-strongly measurable for the joint law `P.map X ⊗ₘ κ`, then
`G (X)` is integrable, with the same mean as `g (X, Y)`. -/
lemma HasCondDistrib.integrable_and_integral_comp_prodMk_eq_of_ae_integral_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : HasCondDistrib Y X κ P) {g : 𝓧 × 𝓨 → E}
    (hg : AEStronglyMeasurable g (P.map X ⊗ₘ κ)) {G : 𝓧 → E}
    (hG : ∀ᵐ ω ∂P, ∫ y, g (X ω, y) ∂(κ (X ω)) = G (X ω))
    (hint : Integrable (fun ω ↦ g (X ω, Y ω)) P) :
    Integrable (fun ω ↦ G (X ω)) P ∧ ∫ ω, g (X ω, Y ω) ∂P = ∫ ω, G (X ω) ∂P := by
  refine ⟨(h.integrable_integral_comp_prodMk hg hint).congr hG, ?_⟩
  rw [h.integral_comp_prodMk_eq_integral_integral ((h.integrable_comp_prodMk_iff hg).1 hint)]
  exact integral_congr_ae hG

omit [IsSFiniteKernel κ] in
/-- If `κ` is the conditional distribution of `Y` given `X` under `P`, it is also the conditional
distribution of `Y` given `X` under the restriction of `P` to an event `X ⁻¹' s` determined by
`X`. -/
lemma HasCondDistrib.restrict_preimage (h : HasCondDistrib Y X κ P) {s : Set 𝓧}
    (hs : MeasurableSet s) :
    HasCondDistrib Y X κ (P.restrict (X ⁻¹' s)) := by
  refine ⟨h.aemeasurable.restrict, ?_⟩
  have h_pre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ Set.univ) = X ⁻¹' s := by
    rw [Set.mk_preimage_prod, Set.preimage_univ, Set.inter_univ]
  calc (P.restrict (X ⁻¹' s)).map (fun ω ↦ (X ω, Y ω))
      = (P.map (fun ω ↦ (X ω, Y ω))).restrict (s ×ˢ Set.univ) := by
        rw [Measure.restrict_map_of_aemeasurable h.aemeasurable (hs.prod .univ), h_pre]
    _ = (P.map X).restrict s ⊗ₘ κ := by
        rw [h.map_eq, Measure.compProd_restrict_left _ _ hs]
    _ = (P.restrict (X ⁻¹' s)).map X ⊗ₘ κ := by
        rw [Measure.restrict_map_of_aemeasurable h.aemeasurable_fst hs]

/-- If `κ` is the conditional distribution of `Y` given `X` under `P`, it is also the conditional
distribution of `Y` given `X` under `P` conditioned on an event `X ⁻¹' s` determined by `X`. -/
lemma HasCondDistrib.cond_preimage (h : HasCondDistrib Y X κ P) {s : Set 𝓧}
    (hs : MeasurableSet s) :
    HasCondDistrib Y X κ P[|X ⁻¹' s] := by
  have h' := h.restrict_preimage hs
  refine ⟨h'.aemeasurable.smul_measure _, ?_⟩
  -- `P[|s]` is `(P s)⁻¹ • P.restrict s` by definition
  rw [cond, Measure.map_smul _ h'.aemeasurable, h'.map_eq, Measure.map_smul _ h'.aemeasurable_fst,
    Measure.compProd_smul_left]

/-- Let `κ` be the conditional distribution of `Y` given `X` under `P`, and `s` a measurable set on
which `κ x` is `η (f x)`, for a measurable function `f` and a kernel `η`. Then `η` is the
conditional distribution of `Y` given `f ∘ X` under `P` conditioned on the event `X ⁻¹' s`. For a
constant `f`, this is LML's `HasCondDistrib.hasLaw_cond`. -/
lemma HasCondDistrib.comp_cond_preimage {𝓩 : Type*} {m𝓩 : MeasurableSpace 𝓩}
    (h : HasCondDistrib Y X κ P) {s : Set 𝓧} (hs : MeasurableSet s) {f : 𝓧 → 𝓩}
    (hf : Measurable f) {η : Kernel 𝓩 𝓨} [IsSFiniteKernel η] (hκ : ∀ x ∈ s, κ x = η (f x)) :
    HasCondDistrib Y (f ∘ X) η P[|X ⁻¹' s] := by
  have h' := h.cond_preimage hs
  refine HasCondDistrib.comp_right (hf := hf) ⟨h'.aemeasurable, ?_⟩
  rw [h'.map_eq]
  refine Measure.compProd_congr ?_
  -- under `P[|X ⁻¹' s]`, the law of `X` is a multiple of the restriction to `s` of `P.map X`
  rw [cond, Measure.map_smul _ h.aemeasurable_fst.restrict,
    ← Measure.restrict_map_of_aemeasurable h.aemeasurable_fst hs]
  exact Measure.ae_smul_measure (ae_restrict_of_forall_mem hs fun x hx ↦ by
    rw [hκ x hx, Kernel.comap_apply]) _

omit [SFinite P] [IsSFiniteKernel κ] in
/-- If `κ` is the conditional distribution of `Y` given `X` and the measure `κ (X ω)` is
concentrated on a measurable set `t` for almost every `ω`, then `Y` lies in `t` almost surely. -/
lemma HasCondDistrib.ae_mem (h : HasCondDistrib Y X κ P) {t : Set 𝓨} (ht : MeasurableSet t)
    (hκ : ∀ᵐ ω ∂P, ∀ᵐ y ∂(κ (X ω)), y ∈ t) :
    ∀ᵐ ω ∂P, Y ω ∈ t := by
  have h_meas : MeasurableSet {x | ∀ᵐ y ∂(κ x), y ∈ t} := by
    simp only [ae_iff, ← Set.compl_def]
    exact measurableSet_eq_fun (κ.measurable_coe ht.compl) measurable_const
  have h_ae : ∀ᵐ q ∂(P.map X ⊗ₘ κ), q.2 ∈ t :=
    Measure.ae_compProd_of_ae_ae (ht.preimage measurable_snd)
      ((ae_map_iff h.aemeasurable_fst h_meas).2 hκ)
  rw [← h.map_eq] at h_ae
  exact ae_of_ae_map h.aemeasurable h_ae

/-- If `κ` is the conditional distribution of `Y` given `X` under the restriction of `P` to the
event `X ⁻¹' s`, for a measurable set `s`, and `η` is the one under the restriction of `P` to the
complement of this event, then the kernel equal to `κ` on `s` and to `η` elsewhere is the
conditional distribution of `Y` given `X` under `P`. -/
lemma HasCondDistrib.piecewise {η : Kernel 𝓧 𝓨} [IsSFiniteKernel η] {s : Set 𝓧}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (h : HasCondDistrib Y X κ (P.restrict (X ⁻¹' s)))
    (h' : HasCondDistrib Y X η (P.restrict (X ⁻¹' s)ᶜ)) :
    HasCondDistrib Y X (Kernel.piecewise hs κ η) P := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := by
    simpa using aemeasurable_union_iff.2 ⟨h.aemeasurable, h'.aemeasurable⟩
  have hX : AEMeasurable X P := hXY.fst
  -- the piecewise kernel is `κ` for the law of `X` restricted to `s`, and `η` on the complement
  have h1 : (P.restrict (X ⁻¹' s)).map X ⊗ₘ κ =
      (P.restrict (X ⁻¹' s)).map X ⊗ₘ Kernel.piecewise hs κ η := by
    rw [← Measure.restrict_map_of_aemeasurable hX hs, Measure.restrict_compProd_piecewise]
  have h2 : (P.restrict (X ⁻¹' s)ᶜ).map X ⊗ₘ η =
      (P.restrict (X ⁻¹' s)ᶜ).map X ⊗ₘ Kernel.piecewise hs κ η := by
    rw [← Set.preimage_compl, ← Measure.restrict_map_of_aemeasurable hX hs.compl,
      Measure.restrict_compl_compProd_piecewise]
  refine ⟨hXY, ?_⟩
  calc P.map (fun ω ↦ (X ω, Y ω))
      = (P.restrict (X ⁻¹' s)).map (fun ω ↦ (X ω, Y ω)) +
          (P.restrict (X ⁻¹' s)ᶜ).map (fun ω ↦ (X ω, Y ω)) := by
        rw [← AEMeasurable.map_add₀ h.aemeasurable h'.aemeasurable,
          Measure.restrict_add_restrict_compl₀ (hX.nullMeasurable hs)]
    _ = ((P.restrict (X ⁻¹' s)).map X + (P.restrict (X ⁻¹' s)ᶜ).map X) ⊗ₘ
          Kernel.piecewise hs κ η := by
        rw [h.map_eq, h'.map_eq, h1, h2, Measure.compProd_add_left]
    _ = P.map X ⊗ₘ Kernel.piecewise hs κ η := by
        rw [← AEMeasurable.map_add₀ h.aemeasurable_fst h'.aemeasurable_fst,
          Measure.restrict_add_restrict_compl₀ (hX.nullMeasurable hs)]

/-- If `κ` is the conditional distribution of `Y` given `X`, then `κ x` is the law of `Y` under
`P` conditioned on the event `X = x`, for every `x` of positive finite mass. -/
lemma HasCondDistrib.map_cond_preimage_singleton [MeasurableSingletonClass 𝓧]
    (h : HasCondDistrib Y X κ P) {x : 𝓧} (hx : P (X ⁻¹' {x}) ≠ 0) (hx' : P (X ⁻¹' {x}) ≠ ∞) :
    (P[|X ⁻¹' {x}]).map Y = κ x := by
  -- the law of `X` under `P` restricted to `X = x` is a multiple of the Dirac mass at `x`
  have h_map : (P.restrict (X ⁻¹' {x})).map X = P (X ⁻¹' {x}) • Measure.dirac x := by
    rw [← Measure.restrict_map_of_aemeasurable h.aemeasurable_fst (measurableSet_singleton x),
      Measure.restrict_singleton,
      Measure.map_apply_of_aemeasurable h.aemeasurable_fst (measurableSet_singleton x)]
  have h' := h.restrict_preimage (measurableSet_singleton x)
  -- the law of `Y` under `P` restricted to `X = x` is `P (X = x) • κ x`: it is the second
  -- marginal of the law `(P.restrict (X ⁻¹' {x})).map X ⊗ₘ κ` of `(X, Y)`
  have h_restrict : (P.restrict (X ⁻¹' {x})).map Y = P (X ⁻¹' {x}) • κ x := by
    rw [← Measure.snd_map_prodMk₀ h'.aemeasurable_fst h'.aemeasurable_snd, h'.map_eq,
      Measure.snd_compProd, h_map]
    rw [Measure.comp_smul, Measure.dirac_bind κ.measurable]
  -- `P[|s]` is `(P s)⁻¹ • P.restrict s` by definition, and the two factors cancel
  rw [cond, Measure.map_smul _ h'.aemeasurable_snd, h_restrict]
  simp [smul_smul, ENNReal.inv_mul_cancel hx hx']

/-- **Independent information.** If `κ` is the conditional distribution of `Y` given `X` and `Z` is
independent of the pair `(X, Y)`, under a finite measure, then the conditional distribution of `Y`
given `X` and `Z` is `κ X`: the kernel `κ.prodMkRight 𝓩` ignores the value of `Z`. -/
lemma HasCondDistrib.prodMkRight_of_indepFun {𝓩 : Type*} {m𝓩 : MeasurableSpace 𝓩}
    [IsFiniteMeasure P] {Z : Ω → 𝓩} (h : HasCondDistrib Y X κ P) (hZ : AEMeasurable Z P)
    (hind : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    HasCondDistrib Y (fun ω ↦ (X ω, Z ω)) (κ.prodMkRight 𝓩) P := by
  have hX := h.aemeasurable_fst
  refine (hasCondDistrib_iff_forall_lintegral_eq (hX.prodMk hZ) h.aemeasurable_snd).2
    fun g hg ↦ ?_
  have hg₁ : Measurable fun p : (𝓧 × 𝓨) × 𝓩 ↦ g ((p.1.1, p.2), p.1.2) := by fun_prop
  have hg₂ : Measurable fun p : 𝓧 × 𝓩 ↦ ∫⁻ y, g (p, y) ∂(κ.prodMkRight 𝓩 p) :=
    hg.lintegral_kernel_prod_right'
  -- both sides are integrals for a product of laws, of `(X, Y)` and `Z` and of `X` and `Z`
  calc ∫⁻ ω, g ((X ω, Z ω), Y ω) ∂P
      = ∫⁻ p, g ((p.1.1, p.2), p.1.2) ∂(P.map fun ω ↦ ((X ω, Y ω), Z ω)) :=
        (lintegral_map' hg₁.aemeasurable (h.aemeasurable.prodMk hZ)).symm
    _ = ∫⁻ z, ∫⁻ q, g ((q.1, z), q.2) ∂(P.map X ⊗ₘ κ) ∂(P.map Z) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map h.aemeasurable hZ).1 hind,
          lintegral_prod_symm' _ hg₁, h.map_eq]
    _ = ∫⁻ z, ∫⁻ x, ∫⁻ y, g ((x, z), y) ∂(κ x) ∂(P.map X) ∂(P.map Z) :=
        lintegral_congr fun z ↦ Measure.lintegral_compProd
          (f := fun q : 𝓧 × 𝓨 ↦ g ((q.1, z), q.2)) (by fun_prop)
    _ = ∫⁻ p, ∫⁻ y, g (p, y) ∂(κ.prodMkRight 𝓩 p) ∂(P.map fun ω ↦ (X ω, Z ω)) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hX hZ).1
          (hind.comp measurable_fst measurable_id), lintegral_prod_symm' _ hg₂]
        simp only [Kernel.prodMkRight_apply]
    _ = ∫⁻ ω, ∫⁻ y, g ((X ω, Z ω), y) ∂(κ.prodMkRight 𝓩 (X ω, Z ω)) ∂P :=
        lintegral_map' hg₂.aemeasurable (hX.prodMk hZ)

omit [SFinite P] [IsSFiniteKernel κ] in
/-- **A function of a variable and of independent randomness.** Let `U` be independent of `X` under
a finite measure, with law `ρ`. If for every `x` the law of `f (x, u)` for `u` of law `ρ` is `κ x`,
then the conditional distribution of `f (X, U)` given `X` is `κ`. -/
lemma IndepFun.hasCondDistrib_comp_prodMk [IsFiniteMeasure P] {𝓤 : Type*} {m𝓤 : MeasurableSpace 𝓤}
    {U : Ω → 𝓤} {ρ : Measure 𝓤} (hind : IndepFun X U P) (hX : AEMeasurable X P)
    (hU : HasLaw U ρ P) {f : 𝓧 × 𝓤 → 𝓨} (hf : Measurable f)
    (hκ : ∀ x, ρ.map (fun u ↦ f (x, u)) = κ x) :
    HasCondDistrib (fun ω ↦ f (X ω, U ω)) X κ P := by
  -- the measures `κ x` are images of the finite measure `ρ`, so `κ` is a finite kernel
  have hρ : IsFiniteMeasure ρ := by rw [← hU.map_eq]; infer_instance
  have hκ_fin : IsFiniteKernel κ := ⟨ρ Set.univ, measure_lt_top ρ _, fun x ↦ by
    rw [← hκ, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ]⟩
  refine (hasCondDistrib_iff_forall_lintegral_eq hX
    (hf.comp_aemeasurable (hX.prodMk hU.aemeasurable))).2 fun g hg ↦ ?_
  have h := hind.symm.lintegral_comp_prodMk_eq_lintegral hU.aemeasurable hX
    (f := fun p ↦ g (p.2, f (p.2, p.1))) (by fun_prop)
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  refine lintegral_congr fun ω ↦ ?_
  rw [← hκ, lintegral_map (by fun_prop) (by fun_prop),
    ← hU.lintegral_comp (f := fun u ↦ g (X ω, f (X ω, u))) (by fun_prop)]

omit [SFinite P] [IsSFiniteKernel κ] in
/-- A conditional distribution under a nonzero measure is an s-finite kernel. -/
lemma HasCondDistrib.isSFiniteKernel [NeZero P] (h : HasCondDistrib Y X κ P) :
    IsSFiniteKernel κ := by
  -- for a kernel that is not s-finite, the joint law `P.map X ⊗ₘ κ` vanishes, and so does `P`
  by_contra hκ
  refine NeZero.ne P ?_
  rw [← Measure.map_eq_zero_iff h.aemeasurable, h.map_eq,
    Measure.compProd_of_not_isSFiniteKernel _ _ hκ]

end JointMass

section Comp

variable {Ω α β γ : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {P : Measure Ω} [SFinite P] {X : Ω → α}
  {Z : Ω → γ}

/-- Let `Z` have conditional distribution `η ∘ₖ κ` given `X`: a point `b` is drawn from `κ X`,
then `Z` from `η b`. If `f` reads `b` off `Z`, in the sense that `η.map (fun z ↦ (f z, z))` is
`Kernel.id ×ₖ η` (the joint-law form of `f z = b` for `η b`-almost every `z`, which needs no
measurable singletons), then `Z` has conditional distribution `η (f Z)` given `X` and `f Z`. -/
lemma HasCondDistrib.prodMkLeft_of_comp {κ : Kernel α β} [IsSFiniteKernel κ] {η : Kernel β γ}
    [IsMarkovKernel η] {f : γ → β} (hf : Measurable f)
    (hη : η.map (fun z ↦ (f z, z)) = Kernel.id ×ₖ η) (h : HasCondDistrib Z X (η ∘ₖ κ) P) :
    HasCondDistrib Z (fun ω ↦ (X ω, f (Z ω))) (Kernel.prodMkLeft α η) P := by
  have h2 := h.comp_left (f := fun z ↦ (f z, z)) (by fun_prop)
  rw [Kernel.map_comp, hη, ← Kernel.compProd_prodMkLeft_eq_comp] at h2
  exact h2.of_compProd

/-- **Symmetry of conditional independence, with kernels.** If `Y` has conditional distribution `κ`
given `X`, and the conditional distribution of `Z` given `X` and `Y` is a kernel `η` applied to `X`
only, then the conditional distribution of `Y` given `X` and `Z` is `κ` applied to `X`. -/
lemma HasCondDistrib.prodMkRight_of_prodMkRight {Y : Ω → β} {κ : Kernel α β} [IsMarkovKernel κ]
    {η : Kernel α γ} [IsSFiniteKernel η] (hY : HasCondDistrib Y X κ P)
    (hZ : HasCondDistrib Z (fun ω ↦ (X ω, Y ω)) (η.prodMkRight β) P) :
    HasCondDistrib Y (fun ω ↦ (X ω, Z ω)) (κ.prodMkRight γ) P := by
  have h := (hY.compProd hZ).comp_left measurable_swap
  rw [Kernel.compProd_prodMkRight_eq_prod, Kernel.map_prod_swap,
    ← Kernel.compProd_prodMkRight_eq_prod] at h
  exact h.of_compProd

end Comp

section CompProd

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

/-- The first coordinate of a pair with law `μ ⊗ₘ η`, for a Markov kernel `η`, has law `μ`. -/
lemma HasLaw.fst_of_compProd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → α × β}
    {μ : Measure α} [SFinite μ] {η : Kernel α β} [IsMarkovKernel η] (h : HasLaw Z (μ ⊗ₘ η) P) :
    HasLaw (fun ω ↦ (Z ω).1) μ P where
  aemeasurable := h.aemeasurable.fst
  map_eq := by
    refine (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      h.aemeasurable).symm.trans ?_
    rw [h.map_eq, ← Measure.fst, Measure.fst_compProd]

/-- The second coordinate of a pair with law `μ ⊗ₘ η`, for a Markov kernel `η`, has conditional
distribution `η` given the first one. -/
lemma HasLaw.hasCondDistrib_of_compProd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → α × β} {μ : Measure α} [SFinite μ] {η : Kernel α β} [IsMarkovKernel η]
    (h : HasLaw Z (μ ⊗ₘ η) P) :
    HasCondDistrib (fun ω ↦ (Z ω).2) (fun ω ↦ (Z ω).1) η P := by
  rw [HasCondDistrib, h.fst_of_compProd.map_eq]
  exact h

/-- Under `μ ⊗ₘ η.comap f`, the second coordinate has conditional distribution `η` given `f` of
the first coordinate, when `η` is a probability measure at every point of the range of `f`. -/
lemma hasCondDistrib_snd_compProd_comap (μ : Measure α) [SFinite μ]
    (η : Kernel β γ) [IsSFiniteKernel η] {f : α → β} (hf : Measurable f)
    (hη : ∀ a, IsProbabilityMeasure (η (f a))) :
    HasCondDistrib Prod.snd (fun p : α × γ ↦ f p.1) η (μ ⊗ₘ η.comap f hf) := by
  have : IsMarkovKernel (η.comap f hf) := ⟨fun a ↦ by rw [Kernel.comap_apply]; exact hη a⟩
  refine ⟨by fun_prop, (Measure.map_prodMap_compProd_comap μ η hf).trans ?_⟩
  congr 1
  conv_lhs => rw [← Measure.fst_compProd μ (η.comap f hf)]
  rw [Measure.fst, Measure.map_map hf measurable_fst]
  rfl

variable {δ : Type*} {mδ : MeasurableSpace δ}

/-- If `Y a` has conditional distribution `η.sectR a = η (a, ·)` given `X a` under every `κ a`, then
under `μ ⊗ₘ κ` the variable `(a, b) ↦ Y a b` has conditional distribution `η` given the first
coordinate and `(a, b) ↦ X a b`. -/
lemma hasCondDistrib_compProd_of_forall_sectR {μ : Measure α} [SFinite μ] {κ : Kernel α β}
    [IsSFiniteKernel κ] {X : α → β → γ} {Y : α → β → δ} {η : Kernel (α × γ) δ} [IsSFiniteKernel η]
    (hX : Measurable fun p : α × β ↦ X p.1 p.2) (hY : Measurable fun p : α × β ↦ Y p.1 p.2)
    (h : ∀ a, HasCondDistrib (Y a) (X a) (η.sectR a) (κ a)) :
    HasCondDistrib (fun p ↦ Y p.1 p.2) (fun p ↦ (p.1, X p.1 p.2)) η (μ ⊗ₘ κ) := by
  refine (hasCondDistrib_iff_forall_lintegral_eq (by fun_prop) (by fun_prop)).mpr fun g hg ↦ ?_
  rw [Measure.lintegral_compProd (f := fun p ↦ g ((p.1, X p.1 p.2), Y p.1 p.2)) (by fun_prop),
    Measure.lintegral_compProd (f := fun p ↦ ∫⁻ y, g ((p.1, X p.1 p.2), y) ∂η (p.1, X p.1 p.2))
      (hg.lintegral_kernel_prod_right'.comp (by fun_prop))]
  refine lintegral_congr fun a ↦ ?_
  simpa using (h a).lintegral_comp_prodMk_eq_lintegral_lintegral
    (g := fun q ↦ g ((a, q.1), q.2)) (by fun_prop)

end CompProd

section Transport

variable {Ω Ω' 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} {P' : Measure Ω'}
  {f : Ω → Ω'} {X : Ω' → 𝓧} {Y : Ω' → 𝓨} {κ : Kernel 𝓧 𝓨}

/-- If `Y ∘ f` has conditional distribution `κ` given `X ∘ f` under `P` and `f` has law `P'`
under `P`, then `Y` has conditional distribution `κ` given `X` under `P'`. This is the converse
of LML's `HasCondDistrib.comp_hasLaw`. -/
lemma HasCondDistrib.of_comp_hasLaw (h : HasCondDistrib (Y ∘ f) (X ∘ f) κ P) (hf : HasLaw f P' P)
    (hX : AEMeasurable X P') (hY : AEMeasurable Y P') :
    HasCondDistrib Y X κ P' := by
  refine ⟨hX.prodMk hY, ?_⟩
  rw [← hf.map_eq, AEMeasurable.map_map_of_aemeasurable (hf.map_eq ▸ hX.prodMk hY) hf.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (hf.map_eq ▸ hX) hf.aemeasurable]
  exact h.map_eq

end Transport

section CondExp

variable {Ω 𝓧 𝓨 E : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
  {m𝓨 : MeasurableSpace 𝓨} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨}
  [IsSFiniteKernel κ]

/-- If `κ` is the conditional distribution of `Y` given `X`, then for a function `g` of both,
integrable for the joint law, `𝔼[g(X, Y) | σ(X)] = ∫ g(X, y) dκ(X)(y)` almost everywhere.
Unlike Mathlib's `condExp_prod_ae_eq_integral_condDistrib'`, this needs no standard Borel
assumption on the space of `Y`; it generalizes LML's `HasCondDistrib.condExp_comp_ae_eq` to
functions of `(X, Y)`, on any measurable space. -/
lemma HasCondDistrib.condExp_prod_ae_eq_integral (h : HasCondDistrib Y X κ P) (hX : Measurable X)
    {g : 𝓧 × 𝓨 → E} (hg : Integrable g (P.map X ⊗ₘ κ)) :
    P[fun ω ↦ g (X ω, Y ω) | m𝓧.comap X] =ᵐ[P] fun ω ↦ ∫ y, g (X ω, y) ∂(κ (X ω)) := by
  have hg' := hg.integral_measure_compProd
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le (h.integrable_comp hg)
    (fun _ _ _ ↦ (hg'.comp_aemeasurable hX.aemeasurable).integrableOn) ?_
    (hg'.aestronglyMeasurable.comp_ae_measurable' hX.aemeasurable)).symm
  rintro _ ⟨t, ht, rfl⟩ _
  -- Both set integrals over `X ⁻¹' t` are integrals of `g` restricted to `t ×ˢ univ`.
  rw [← integral_indicator (hX ht), ← integral_indicator (hX ht)]
  convert (h.integral_comp_prodMk_eq_integral_integral (hg.indicator (ht.prod .univ))).symm
    using 1
  all_goals
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : X ω ∈ t <;> simp [hω]

end CondExp

section SubSigmaAlgebra

/-! ### Conditional distributions given a σ-algebra

A conditional distribution of `X` given a sub-σ-algebra `m` of `Ω` is a conditional distribution
`HasCondDistrib X id κ P` given the identity of `Ω` into `(Ω, m)`, with `κ` a kernel from
`(Ω, m)`. -/

variable {Ω 𝓧 𝓨 : Type*} {m mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
  {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} {X : Ω → 𝓧}

/-- **A conditional distribution given a σ-algebra from its values on rectangles.** If `η` is an
s-finite kernel from `(Ω, m)` and `P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, η ω t ∂P` for every
`m`-measurable `s` and measurable `t`, then `η` is a conditional distribution of `X` given `m`
under the finite measure `P`. -/
lemma hasCondDistrib_id_of_measure_inter_preimage [IsFiniteMeasure P] (hm : m ≤ mΩ)
    (hX : AEMeasurable X P) {η : Kernel[m] Ω 𝓧} [IsSFiniteKernel η]
    (h : ∀ s t, MeasurableSet[m] s → MeasurableSet t → P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, η ω t ∂P) :
    HasCondDistrib (m𝓧 := m) X id η P := by
  -- the σ-algebra on `Ω × 𝓧` is the one built from `m`, not from `mΩ`
  let : MeasurableSpace (Ω × 𝓧) := m.prod m𝓧
  have hΦ : AEMeasurable (fun ω ↦ (id ω, X ω)) P :=
    ⟨fun ω ↦ (ω, hX.mk X ω), (measurable_id'' hm).prodMk hX.measurable_mk,
      hX.ae_eq_mk.mono fun ω hω ↦ by simp only [id, hω]⟩
  refine ⟨hΦ, ?_⟩
  rw [← trim_eq_map hm]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hΦ (hs.prod ht), Measure.compProd_apply_prod hs ht,
    Set.mk_preimage_prod, Set.preimage_id, h s t hs ht,
    setLIntegral_trim hm (η.measurable_coe ht) hs]

variable (P) in
/-- **Conditional distributions given a σ-algebra exist on a standard Borel space.** For a finite
measure `P`, a sub-σ-algebra `m` and an almost everywhere measurable `X` with values in a nonempty
standard Borel space, some Markov kernel from `(Ω, m)` is a conditional distribution of `X` given
`m`. -/
lemma exists_isMarkovKernel_hasCondDistrib_id [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [IsFiniteMeasure P] (hm : m ≤ mΩ) (hX : AEMeasurable X P) :
    ∃ κ : Kernel[m] Ω 𝓧, IsMarkovKernel κ ∧ HasCondDistrib (m𝓧 := m) X id κ P :=
  ⟨_, inferInstance, hasCondDistrib_of_condDistrib_ae_eq (μ := P) (mβ := m) (X := id) (Y := X)
    ⟨id, measurable_id'' hm, .rfl⟩ hX .rfl⟩

/-- **Independence gives a constant conditional distribution.** If `X` is independent of the
sub-σ-algebra `m` under a finite measure `P` and has law `ν`, then the constant kernel `ν` is a
conditional distribution of `X` given `m`. -/
lemma hasCondDistrib_id_const_of_indep [IsFiniteMeasure P] (hm : m ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap X m𝓧) m P) {ν : Measure 𝓧} (hlaw : HasLaw X ν P) :
    HasCondDistrib (m𝓧 := m) X id (@Kernel.const Ω 𝓧 m _ ν) P := by
  have : IsFiniteMeasure ν := hlaw.map_eq ▸ inferInstance
  refine (indepFun_iff_hasCondDistrib_const_of_hasLaw (m𝓧 := m) ⟨id, measurable_id'' hm, .rfl⟩
    hlaw).1 ?_
  rw [IndepFun_iff_Indep (mβ := m), MeasurableSpace.comap_id]
  exact hind.symm

/-- **Conditioning on a random variable is conditioning on the σ-algebra it generates.** If `η` is
a conditional distribution of `X` given `R`, then `η.comap R` is a conditional distribution of `X`
given every sub-σ-algebra `m` for which `R` is measurable and which `R` generates. -/
lemma HasCondDistrib.id_of_le_comap [IsFiniteMeasure P] {R : Ω → 𝓨} {η : Kernel 𝓨 𝓧}
    [IsSFiniteKernel η] (h : HasCondDistrib X R η P) (hm : m ≤ mΩ) (hR : Measurable[m] R)
    (hmR : m ≤ m𝓨.comap R) :
    HasCondDistrib (m𝓧 := m) X id (η.comap R hR) P :=
  hasCondDistrib_id_of_measure_inter_preimage hm h.aemeasurable_snd fun s t hs ht ↦ by
    obtain ⟨s', hs', rfl⟩ := hmR s hs
    exact h.measure_preimage_inter_eq_setLIntegral hs' ht

/-- **Independent information, given a σ-algebra.** If the s-finite kernel `η` from `(Ω, m)` is a
conditional distribution of `X` given `m` under the finite measure `P`, then it is also one given
`m ⊔ m'`, for every sub-σ-algebra `m'` that is independent of `m` and `X` jointly. -/
lemma HasCondDistrib.id_sup_of_indep [IsFiniteMeasure P] {m' : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hm' : m' ≤ mΩ) {η : Kernel[m] Ω 𝓧} [IsSFiniteKernel η]
    (h : HasCondDistrib (m𝓧 := m) X id η P) (hind : Indep (m ⊔ m𝓧.comap X) m' P) :
    HasCondDistrib (m𝓧 := m ⊔ m') X id
      (Kernel.comap (mα := m) (mγ := m ⊔ m') η id (measurable_id'' le_sup_left)) P := by
  have h' := h.prodMkRight_of_indepFun (m𝓩 := m') (Z := id) ⟨id, measurable_id'' hm', .rfl⟩ (by
    rw [IndepFun_iff_Indep (mβ := m.prod m𝓧) (mγ := m'), MeasurableSpace.comap_id,
      MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id]
    exact hind)
  have hsup := MeasurableSpace.comap_prodMk (mβ := m) (mγ := m') (id : Ω → Ω) id
  rw [MeasurableSpace.comap_id, MeasurableSpace.comap_id] at hsup
  -- both kernels have the value `η ω` at `ω`, by definition
  exact h'.id_of_le_comap (sup_le hm hm')
    ((measurable_id'' le_sup_left).prodMk (measurable_id'' le_sup_right)) hsup.ge

/-- **The conditional law of a coordinate given the strict past.** For a finite measure `P` on
sequences in a standard Borel space, Mathlib's `condDistrib` of the coordinate `ω k` given the
first `k` coordinates `initSeg k ω`, composed with `initSeg k`, is a conditional distribution of
`ω k` given time `k` of the filtration `Filtration.piLT` of the strict past. -/
lemma hasCondDistrib_piLT_condDistrib [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (P : Measure (ℕ → 𝓧)) [IsFiniteMeasure P] (k : ℕ) :
    HasCondDistrib (m𝓧 := Filtration.piLT k) (fun ω ↦ ω k) id
      ((condDistrib (fun ω ↦ ω k) (initSeg k) P).comap (initSeg k)
        (Filtration.measurable_piLT_initSeg le_rfl)) P :=
  (hasCondDistrib_of_condDistrib_ae_eq (measurable_initSeg k).aemeasurable
      (measurable_pi_apply k).aemeasurable .rfl).id_of_le_comap (Filtration.le _ k) _
    (Filtration.piLT_eq_comap_initSeg k).le

section Integral

variable {E : Type*} [NormedAddCommGroup E] {η : Kernel[m] Ω 𝓧} [IsSFiniteKernel η]
  {f : 𝓧 → E}

/-- **Integrability under a conditional distribution given a σ-algebra.** If the s-finite kernel
`η` from `(Ω, m)` is a conditional distribution of `X` given `m` and `f (X)` is integrable, then
`f` is `η ω`-integrable for almost every `ω`. -/
lemma HasCondDistrib.ae_integrable_id [SFinite P] (h : HasCondDistrib (m𝓧 := m) X id η P)
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω)) P) :
    ∀ᵐ ω ∂P, Integrable f (η ω) :=
  ((h.integrable_comp_prodMk_iff_ae_integrable (hf.comp_measurable measurable_snd)).1 hint).1

/-- **Conditional expectations given a σ-algebra, for a function that depends on the past.** Let the
s-finite kernel `η` from `(Ω, m)` be a conditional distribution of `X` given `m` under the finite
measure `P`, and let `F ω x` be jointly strongly measurable, for `m` in `ω`. If `F ω (X ω)` is
integrable, its conditional expectation given `m` is `∫ x, F ω x ∂(η ω)` almost everywhere. This is
the case of the identity of `Ω` into `(Ω, m)` of
`HasCondDistrib.condExp_prod_ae_eq_integral`. -/
lemma HasCondDistrib.condExp_id_comp_ae_eq_integral [NormedSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure P] (hm : m ≤ mΩ) (h : HasCondDistrib (m𝓧 := m) X id η P) {F : Ω → 𝓧 → E}
    (hF : StronglyMeasurable[m.prod m𝓧] (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F ω (X ω)) P) :
    P[fun ω ↦ F ω (X ω) | m] =ᵐ[P] fun ω ↦ ∫ x, F ω x ∂(η ω) := by
  have := h.condExp_prod_ae_eq_integral (measurable_id'' hm)
    ((h.integrable_comp_prodMk_iff hF.aestronglyMeasurable).1 hint)
  simpa only [MeasurableSpace.comap_id, id, Function.uncurry] using this

/-- **Conditional expectations given a σ-algebra.** If the s-finite kernel `η` from `(Ω, m)` is a
conditional distribution of `X` given `m` under the finite measure `P` and `f (X)` is integrable,
then `P[f (X) | m] = ∫ f dη ω` almost everywhere. This is the case of a function of `X` alone of
`HasCondDistrib.condExp_id_comp_ae_eq_integral`. -/
lemma HasCondDistrib.condExp_id_ae_eq_integral [NormedSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure P] (hm : m ≤ mΩ) (h : HasCondDistrib (m𝓧 := m) X id η P)
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω)) P) :
    P[fun ω ↦ f (X ω) | m] =ᵐ[P] fun ω ↦ ∫ x, f x ∂(η ω) :=
  h.condExp_id_comp_ae_eq_integral hm (F := fun _ ↦ f) (hf.comp_measurable measurable_snd) hint

end Integral

end SubSigmaAlgebra

end ProbabilityTheory
