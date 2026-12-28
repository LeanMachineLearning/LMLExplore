/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.ShannonEntropy.Basic
public import LeanMachineLearning.ForMathlib.Probability.HasCondDistrib
public import Mathlib.Probability.IdentDistrib
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Conditional entropy

The conditional entropy `H(Y | X)` of a random variable `Y` given a random variable `X` is the mean
of the Shannon entropies of the conditional laws of `Y` given `X`. It is in `[0, ∞]`, and no result
of this file assumes that an entropy is finite, except the equality case of Gibbs' inequality,
`InformationTheory.condEntropy_eq_lintegral_log_inv_iff`.

## Main definitions

* `InformationTheory.condEntropy Y X μ`: the conditional entropy of `Y` given `X` under `μ`, in
  `ℝ≥0∞`, defined with Mathlib's `ProbabilityTheory.condDistrib`.

## Main statements

In the inequalities and in the chain rule, `Y` and `Z` take their values in countable spaces with
measurable singletons.

* `ProbabilityTheory.HasCondDistrib.condEntropy_eq`: the conditional entropy can be computed with
  any version of the conditional law.
* `InformationTheory.condEntropy_congr`, `ProbabilityTheory.IdentDistrib.condEntropy_eq`: the
  conditional entropy depends only on the almost everywhere equivalence classes of `X` and `Y`, and
  only on the joint law of `(X, Y)`, for `Y` with values in any nonempty standard Borel space.
* `ProbabilityTheory.IndepFun.condEntropy_eq_shannonEntropy_map`: `H(Y | X) = H(Y)` if `X` and `Y`
  are independent, `InformationTheory.condEntropy_eq_shannonEntropy_map_of_subsingleton`: the same
  if `X` has values in a space of at most one point, and
  `InformationTheory.condEntropy_comp_self`: `H(g(X) | X) = 0`, for `Y` and `g(X)` with values in
  any nonempty standard Borel space.
* `InformationTheory.condEntropy_eq_lintegral_log_inv`: `H(Y | X)` is the mean of
  `log (1 / p(Y | X))`.
* `InformationTheory.lintegral_klDiv_condDistrib_add_condEntropy`: for every Markov kernel `η`, the
  mean of the relative entropies of the conditional laws of `Y` given `X` with respect to `η (X)`,
  plus `H(Y | X)`, is the mean of `log (1 / η (X) {Y})`.
* `InformationTheory.condEntropy_le_lintegral_log_inv`: Gibbs' inequality for conditional laws:
  `H(Y | X)` is at most the mean of `log (1 / η (X) {Y})`, for every Markov kernel `η`;
  `InformationTheory.condEntropy_eq_lintegral_log_inv_iff`: if `H(Y | X) < ∞`, there is equality if
  and only if `η` is a version of the conditional law of `Y` given `X`.
* `InformationTheory.condEntropy_le_shannonEntropy_map`: `H(Y | X) ≤ H(Y)`, and
  `InformationTheory.condEntropy_le_condEntropy_comp`: `H(Y | X) ≤ H(Y | g(X))`, for a random
  variable `X` with values in any measurable space.
* `InformationTheory.shannonEntropy_map_prodMk`: the chain rule `H(X, Y) = H(X) + H(Y | X)`, for `X`
  with values in a countable space with measurable singletons.
* `InformationTheory.shannonEntropy_map_prodMk_prodMk_add_le`: strong subadditivity,
  `H(X, Y, Z) + H(X) ≤ H(X, Y) + H(X, Z)`, for `X` with values in a countable space with measurable
  singletons.

## Implementation notes

The definition, the chain rule and strong subadditivity are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/ShannonEntropy.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [CT] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {Ω α β γ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] {μ : Measure Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

/-- The **conditional entropy** `H(Y | X)` of `Y` given `X` under `μ`: the mean over `X` of the
Shannon entropy of the conditional distribution of `Y` given `X`, in `[0, ∞]`. The space of `Y` is
a nonempty standard Borel space, for example a nonempty countable space with measurable
singletons. -/
noncomputable def condEntropy [StandardBorelSpace β] [Nonempty β] (Y : Ω → β) (X : Ω → α)
    (μ : Measure Ω) [IsFiniteMeasure μ] : ℝ≥0∞ :=
  ∫⁻ ω, shannonEntropy (condDistrib Y X μ (X ω)) ∂μ

section StandardBorel

variable [StandardBorelSpace β] [Nonempty β] [IsFiniteMeasure μ]

lemma condEntropy_def (Y : Ω → β) (X : Ω → α) (μ : Measure Ω) [IsFiniteMeasure μ] :
    condEntropy Y X μ = ∫⁻ ω, shannonEntropy (condDistrib Y X μ (X ω)) ∂μ := (rfl)

/-- The conditional entropy is the mean of the entropies of the conditional laws, for every version
`κ` of the conditional distribution of `Y` given `X` that is a finite kernel. -/
theorem _root_.ProbabilityTheory.HasCondDistrib.condEntropy_eq {κ : Kernel α β} [IsFiniteKernel κ]
    (h : HasCondDistrib Y X κ μ) :
    condEntropy Y X μ = ∫⁻ ω, shannonEntropy (κ (X ω)) ∂μ := by
  rw [condEntropy_def]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map h.aemeasurable_fst h.condDistrib_ae_eq] with ω hω
  rw [hω]

/-- The conditional entropy does not change when the two random variables are replaced by almost
everywhere equal ones. -/
lemma condEntropy_congr {X' : Ω → α} {Y' : Ω → β} (hY : Y =ᵐ[μ] Y') (hX : X =ᵐ[μ] X') :
    condEntropy Y X μ = condEntropy Y' X' μ := by
  rw [condEntropy_def, condEntropy_def, condDistrib_congr hY hX]
  refine lintegral_congr_ae ?_
  filter_upwards [hX] with ω hω
  rw [hω]

/-- The conditional entropy depends only on the joint law: it is the same for two pairs of random
variables with the same joint law, possibly on different probability spaces. -/
theorem _root_.ProbabilityTheory.IdentDistrib.condEntropy_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {μ' : Measure Ω'} [IsFiniteMeasure μ'] {X' : Ω' → α} {Y' : Ω' → β}
    (h : IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (X' ω, Y' ω)) μ μ') :
    condEntropy Y X μ = condEntropy Y' X' μ' := by
  have hX : IdentDistrib X X' μ μ' := h.comp measurable_fst
  -- the conditional law of `Y` given `X` is a version of the conditional law of `Y'` given `X'`
  have hκ : HasCondDistrib Y' X' (condDistrib Y X μ) μ' := by
    refine ⟨h.aemeasurable_snd, ?_⟩
    rw [← h.map_eq, ← hX.map_eq,
      compProd_map_condDistrib hX.aemeasurable_fst h.aemeasurable_fst.snd]
  rw [hκ.condEntropy_eq, condEntropy_def]
  exact (hX.comp (condDistrib Y X μ).measurable_shannonEntropy).lintegral_eq

/-- The conditional entropy of `Y` given an independent random variable `X` is the entropy of `Y`:
`H(Y | X) = H(Y)`. -/
theorem _root_.ProbabilityTheory.IndepFun.condEntropy_eq_shannonEntropy_map {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IndepFun X Y μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    condEntropy Y X μ = shannonEntropy (μ.map Y) := by
  simp [(h.hasCondDistrib_const hX (hasLaw_map hY)).condEntropy_eq]

/-- A random variable `X` with values in a space of at most one point gives no information:
`H(Y | X) = H(Y)`. -/
theorem condEntropy_eq_shannonEntropy_map_of_subsingleton {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Subsingleton α] (hY : AEMeasurable Y μ) :
    condEntropy Y X μ = shannonEntropy (μ.map Y) := by
  obtain ⟨ω⟩ := μ.nonempty_of_neZero
  have hX : X = fun _ ↦ X ω := funext fun _ ↦ Subsingleton.elim _ _
  rw [hX]
  exact (indepFun_const_left _ Y).condEntropy_eq_shannonEntropy_map aemeasurable_const hY

/-- A measurable function of `X` has conditional entropy `0` given `X`: `H(g(X) | X) = 0`. -/
theorem condEntropy_comp_self (hX : AEMeasurable X μ) {g : α → β} (hg : Measurable g) :
    condEntropy (fun ω ↦ g (X ω)) X μ = 0 := by
  have hκ : HasCondDistrib (fun ω ↦ g (X ω)) X (Kernel.deterministic g hg) μ :=
    hasCondDistrib_comp_self hg hX
  simp [hκ.condEntropy_eq, Kernel.deterministic_apply]

end StandardBorel

section Countable

variable [Countable β] [MeasurableSingletonClass β] [Nonempty β]

/-- For a random variable `Y` with values in a countable space with measurable singletons and a
kernel `η`, the mean over `X` of the cross-entropy of the conditional law of `Y` given `X` with
respect to `η (X)` is the mean of the positive part `(log (1 / η (X) {Y}))⁺`, which is the logarithm
itself if `η` is a Markov kernel. -/
lemma lintegral_crossEntropy_condDistrib [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (η : Kernel α β) :
    ∫⁻ ω, crossEntropy (condDistrib Y X μ (X ω)) (η (X ω)) ∂μ =
      ∫⁻ ω, (ENNReal.log (η (X ω) {Y ω})⁻¹).toENNReal ∂μ := by
  have h : HasCondDistrib Y X (condDistrib Y X μ) μ :=
    hasCondDistrib_of_condDistrib_ae_eq hX hY Filter.EventuallyEq.rfl
  have hm : Measurable fun p : α × β ↦ (ENNReal.log (η p.1 {p.2})⁻¹).toENNReal :=
    ENNReal.continuous_toENNReal_log_inv.measurable.comp <|
      measurable_from_prod_countable_left fun y ↦ η.measurable_coe (measurableSet_singleton y)
  simpa only [crossEntropy_def] using
    (h.lintegral_comp_prodMk_eq_lintegral_lintegral hm).symm

/-- The conditional entropy of `Y` given `X` is the mean of `log (1 / p(Y | X))`, with `p(· | X)`
the conditional probability mass function of `Y` given `X`, for `Y` with values in a countable space
with measurable singletons. -/
lemma condEntropy_eq_lintegral_log_inv [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) :
    condEntropy Y X μ = ∫⁻ ω, (ENNReal.log (condDistrib Y X μ (X ω) {Y ω})⁻¹).toENNReal ∂μ := by
  simpa [condEntropy_def] using lintegral_crossEntropy_condDistrib hX hY (condDistrib Y X μ)

/-- **The conditional entropy plus the relative entropy is the conditional cross-entropy**: for a
Markov kernel `η` and a random variable `Y` with values in a countable space with measurable
singletons, the mean over `X` of the relative entropy of the conditional law of `Y` given `X` with
respect to `η (X)`, plus `H(Y | X)`, is the mean of `log (1 / η (X) {Y})`, in `[0, ∞]`. -/
theorem lintegral_klDiv_condDistrib_add_condEntropy [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (η : Kernel α β) [IsMarkovKernel η] :
    ∫⁻ ω, klDiv (condDistrib Y X μ (X ω)) (η (X ω)) ∂μ + condEntropy Y X μ =
      ∫⁻ ω, (ENNReal.log (η (X ω) {Y ω})⁻¹).toENNReal ∂μ := by
  have hm : AEMeasurable (fun ω ↦ shannonEntropy (condDistrib Y X μ (X ω))) μ :=
    (condDistrib Y X μ).measurable_shannonEntropy.comp_aemeasurable hX
  rw [← lintegral_crossEntropy_condDistrib hX hY, condEntropy_def, ← lintegral_add_right' _ hm]
  simp_rw [klDiv_add_shannonEntropy]

/-- **Gibbs' inequality for conditional laws**: the conditional entropy of `Y` given `X` is at most
the mean of `log (1 / η (X) {Y})`, for every Markov kernel `η` and every random variable `Y` with
values in a countable space with measurable singletons. -/
theorem condEntropy_le_lintegral_log_inv [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (η : Kernel α β) [IsMarkovKernel η] :
    condEntropy Y X μ ≤ ∫⁻ ω, (ENNReal.log (η (X ω) {Y ω})⁻¹).toENNReal ∂μ := by
  rw [← lintegral_klDiv_condDistrib_add_condEntropy hX hY]
  exact le_add_self

/-- **The equality case of Gibbs' inequality for conditional laws**: if the conditional entropy of
`Y` given `X` is finite, it is equal to the mean of `log (1 / η (X) {Y})`, for a Markov kernel `η`,
if and only if `η` is a version of the conditional law of `Y` given `X`. Here `Y` has values in a
countable space with measurable singletons. -/
theorem condEntropy_eq_lintegral_log_inv_iff [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (h : condEntropy Y X μ ≠ ∞) (η : Kernel α β) [IsMarkovKernel η] :
    condEntropy Y X μ = ∫⁻ ω, (ENNReal.log (η (X ω) {Y ω})⁻¹).toENNReal ∂μ ↔
      HasCondDistrib Y X η μ := by
  have hm := Kernel.measurable_klDiv (condDistrib Y X μ) η
  have h_cancel (a : ℝ≥0∞) : condEntropy Y X μ = a + condEntropy Y X μ ↔ a = 0 := by
    simpa [eq_comm] using ENNReal.add_left_inj h (b := 0) (c := a)
  rw [← lintegral_klDiv_condDistrib_add_condEntropy hX hY, h_cancel,
    ← lintegral_map' hm.aemeasurable hX, lintegral_eq_zero_iff hm]
  simp only [Filter.EventuallyEq, Pi.zero_apply, klDiv_eq_zero_iff]
  exact ⟨hasCondDistrib_of_condDistrib_ae_eq hX hY, fun h ↦ h.condDistrib_ae_eq⟩

/-- **Conditioning on less information does not decrease the entropy**: `H(Y | X) ≤ H(Y | g(X))` for
a measurable map `g`, a random variable `Y` with values in a countable space with measurable
singletons, and a random variable `X` with values in any measurable space. -/
theorem condEntropy_le_condEntropy_comp [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) {g : α → γ} (hg : Measurable g) :
    condEntropy Y X μ ≤ condEntropy Y (fun ω ↦ g (X ω)) μ := by
  rw [condEntropy_eq_lintegral_log_inv (X := fun ω ↦ g (X ω)) (hg.comp_aemeasurable hX) hY]
  exact condEntropy_le_lintegral_log_inv hX hY ((condDistrib Y (fun ω ↦ g (X ω)) μ).comap g hg)

/-- **Conditioning reduces the entropy** [CT, Theorem 2.6.5]: `H(Y | X) ≤ H(Y)`, for a random
variable `Y` with values in a countable space with measurable singletons and a random variable `X`
with values in any measurable space. -/
theorem condEntropy_le_shannonEntropy_map [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) : condEntropy Y X μ ≤ shannonEntropy (μ.map Y) := by
  rw [shannonEntropy_map_eq_lintegral hY]
  exact condEntropy_le_lintegral_log_inv hX hY (Kernel.const α (μ.map Y))

variable [Countable α] [MeasurableSingletonClass α]

/-- **The chain rule for the Shannon entropy** [CT, Theorem 2.2.1]: `H(X, Y) = H(X) + H(Y | X)`, for
random variables with values in countable spaces with measurable singletons. -/
theorem shannonEntropy_map_prodMk [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) :
    shannonEntropy (μ.map fun ω ↦ (X ω, Y ω)) = shannonEntropy (μ.map X) + condEntropy Y X μ := by
  have hs (x : α) (y : β) :
      μ.map (fun ω ↦ (X ω, Y ω)) {(x, y)} = μ.map X {x} * condDistrib Y X μ x {y} := by
    rw [← compProd_map_condDistrib hX hY, Measure.compProd_apply_singleton]
  have hm : AEMeasurable (fun ω ↦ (ENNReal.log (μ.map X {X ω})⁻¹).toENNReal) μ :=
    (measurable_of_countable fun x ↦ (ENNReal.log (μ.map X {x})⁻¹).toENNReal).comp_aemeasurable hX
  rw [shannonEntropy_map_eq_lintegral (hX.prodMk hY), shannonEntropy_map_eq_lintegral hX,
    condEntropy_eq_lintegral_log_inv hX hY, ← lintegral_add_left' hm]
  simp_rw [hs, ENNReal.toENNReal_log_inv_mul prob_le_one prob_le_one]

omit [Nonempty β] in
/-- **Strong subadditivity of the Shannon entropy**: `H(X, Y, Z) + H(X) ≤ H(X, Y) + H(X, Z)`, for
random variables with values in countable spaces with measurable singletons. -/
theorem shannonEntropy_map_prodMk_prodMk_add_le [Countable γ] [MeasurableSingletonClass γ]
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hZ : AEMeasurable Z μ) :
    shannonEntropy (μ.map fun ω ↦ (X ω, Y ω, Z ω)) + shannonEntropy (μ.map X) ≤
      shannonEntropy (μ.map fun ω ↦ (X ω, Y ω)) + shannonEntropy (μ.map fun ω ↦ (X ω, Z ω)) := by
  have : Nonempty γ := μ.nonempty_of_neZero.map Z
  have hassoc : shannonEntropy (μ.map fun ω ↦ (X ω, Y ω, Z ω)) =
      shannonEntropy (μ.map fun ω ↦ ((X ω, Y ω), Z ω)) := by
    rw [← MeasurableEquiv.prodAssoc.measurableEmbedding.shannonEntropy_map,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, MeasurableEquiv.prodAssoc]
  calc shannonEntropy (μ.map fun ω ↦ (X ω, Y ω, Z ω)) + shannonEntropy (μ.map X)
      = shannonEntropy (μ.map fun ω ↦ (X ω, Y ω)) + condEntropy Z (fun ω ↦ (X ω, Y ω)) μ +
          shannonEntropy (μ.map X) := by rw [hassoc, shannonEntropy_map_prodMk (hX.prodMk hY) hZ]
    _ ≤ shannonEntropy (μ.map fun ω ↦ (X ω, Y ω)) + condEntropy Z X μ +
          shannonEntropy (μ.map X) := by
        gcongr
        exact condEntropy_le_condEntropy_comp (hX.prodMk hY) hZ measurable_fst
    _ = shannonEntropy (μ.map fun ω ↦ (X ω, Y ω)) + shannonEntropy (μ.map fun ω ↦ (X ω, Z ω)) := by
        rw [shannonEntropy_map_prodMk hX hZ, add_assoc, add_comm (condEntropy Z X μ)]

end Countable

end InformationTheory
