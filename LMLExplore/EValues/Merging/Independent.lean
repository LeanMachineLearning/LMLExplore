/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Statlib.EValues.EVariable
public import LMLExplore.EValues.Merging
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import LMLExplore.Algebra.BigOperators.Group.Finset.Powerset
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.Distributions.Bernoulli
import LMLExplore.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Merging functions for independent e-values

A merging function for independent e-values indexed by a finite type `ι` is a measurable
`F : (ι → ℝ≥0∞) → ℝ≥0∞` with `∫⁻ e, F e ∂Measure.pi μ ≤ 1` for all probability measures `μ i` on
`ℝ≥0∞` with expectation at most `1`. The law of e-variables that are independent under a
probability measure is such a product, so `F` turns e-variables that are independent under every
member of the null into an e-variable, and this characterizes merging functions for independent
e-values (`ProbabilityTheory.isIEMerging_iff_forall_isEVar`). Equivalently, they are the
e-variables of the merging null of the product laws `ProbabilityTheory.productLaws`, the joint laws
of independent e-values (`ProbabilityTheory.isIEMerging_iff_isEVar_mergingNull`); so every
e-merging function, and the product of the e-values, is one. No monotonicity is assumed. Such a
function is precise when its integral is `1` against every product of laws with expectation `1`.
As for e-merging functions, the values at infinite arguments are irrelevant
(`ProbabilityTheory.IsIEMerging.of_le`), so domination is a statement about finite arguments.

A precise merging function for independent e-values is admissible [VW21, Proposition 4.1]: a
product of laws with expectation `1` charges every point with finite coordinates. As for
e-merging functions, admissibility is admissibility among the e-variables of the merging null of
the product laws, whose quasi-sure filter is the principal filter of the points with finite
coordinates; an e-merging function that is admissible in this sense is an admissible e-merging
function. It is enough to test merging functions for independent e-values on the products of laws
with expectation exactly `1`, so the precise ones are the measurable functions whose integral is
`1` under these products. A measurable function whose integral is `1` under the products of laws
(respectively, under all the joint laws) with expectations `1` is therefore an admissible merging
function for independent e-values (respectively, an admissible e-merging function); this
generalizes [VW21, Proposition 4.1], which also assumes the function nondecreasing. The product
of the e-values, the U-statistics `uStatistic n` of order `n ≤ card ι`, which average the products
of `n` of the e-values, and their mixtures are precise, hence admissible [VW21, Section 4].

Vovk and Wang ask whether every increasing merging function for independent e-values is
dominated by a generalized martingale merging function, and whether every precise one is such a
function [VW24, Section 7]; the negative answers are in
`LMLExplore.EValues.Examples.Merging.Independent`.

## Main definitions

* `ProbabilityTheory.productLaws`: the products of probability measures on `ι → α`, the null
  `ProbabilityTheory.piNull` of independent observations with probability laws.
* `ProbabilityTheory.IsIEMerging F`: `F` is a merging function for independent e-values.
* `ProbabilityTheory.IsPreciseIEMerging F`: `F` is a precise merging function for independent
  e-values.
* `ProbabilityTheory.IsAdmissibleIEMerging F`: `F` is an admissible e-variable for the merging
  null of the product laws.
* `ProbabilityTheory.uStatistic n e`: the U-statistic of order `n` of the e-values `e`, the
  elementary symmetric polynomial of degree `n` divided by the number of its terms.

## Main statements

* `ProbabilityTheory.map_mem_productLaws_iff`: the joint law of random variables is a product law
  exactly when they are independent.
* `ProbabilityTheory.isIEMerging_iff_isEVar_mergingNull`: the merging functions for independent
  e-values are the e-variables of the merging null of the product laws.
* `ProbabilityTheory.IsPreciseIEMerging.isExactEVar_pi`: a precise merging function for
  independent e-values is an exact e-variable for each product of laws with expectation `1`.
* `ProbabilityTheory.IsEMerging.isIEMerging`, `ProbabilityTheory.isIEMerging_prod`: e-merging
  functions and the product are merging functions for independent e-values.
* `ProbabilityTheory.isPreciseIEMerging_prod`: the product is precise.
* `ProbabilityTheory.IsIEMerging.isEVar_comp`: a merging function for independent e-values of
  e-variables that are independent under every member of the null is an e-variable, and
  `ProbabilityTheory.isIEMerging_iff_forall_isEVar` characterizes these functions by this property.
* `ProbabilityTheory.IsIEMerging.of_le`: a measurable function dominated on finite arguments by a
  merging function for independent e-values is one.
* `ProbabilityTheory.quasiSure_mergingNull_productLaws_eq_principal`: the quasi-sure filter of the
  merging null of the product laws is the principal filter of the points with finite coordinates.
* `ProbabilityTheory.isAdmissibleIEMerging_iff_isAdmissible`,
  `ProbabilityTheory.IsAdmissibleIEMerging.eq_of_le`: admissibility reads at finite arguments.
* `ProbabilityTheory.IsPreciseIEMerging.isAdmissibleIEMerging`: precise merging functions for
  independent e-values are admissible [VW21, Proposition 4.1].
* `ProbabilityTheory.IsAdmissibleIEMerging.isAdmissibleEMerging`: an e-merging function that is
  admissible among the merging functions for independent e-values is an admissible e-merging
  function.
* `ProbabilityTheory.isIEMerging_of_lintegral_pi_le_one`: a measurable function with integral at
  most `1` under the products of laws with expectation `1` is a merging function for independent
  e-values, and `ProbabilityTheory.isPreciseIEMerging_iff`: the precise ones are the measurable
  functions with integral `1` under these products.
* `ProbabilityTheory.isAdmissibleEMerging_of_lintegral_eq_one`: a measurable function with
  integral `1` under every law whose coordinates have expectation `1` is an admissible e-merging
  function, which generalizes [VW21, Proposition 4.1].
* `ProbabilityTheory.isIEMerging_tsum_mul`, `ProbabilityTheory.isPreciseIEMerging_tsum_mul`:
  countable mixtures of (precise) merging functions for independent e-values are (precise) merging
  functions for independent e-values; `ProbabilityTheory.isIEMerging_lintegral` and
  `ProbabilityTheory.isPreciseIEMerging_lintegral` give the same for jointly measurable mixtures
  against a measure.
* `ProbabilityTheory.monotone_uStatistic`, `ProbabilityTheory.uStatistic_comp_equiv`: the
  U-statistics are nondecreasing in the e-values, and symmetric.
* `ProbabilityTheory.sum_powersetCard_prod_eq_choose_mul_uStatistic`: the sum of the products over
  the sets of `n` indices is `choose (card ι) n` times the U-statistic of order `n`.
* `ProbabilityTheory.uStatistic_eq_inv_mul_sum_sum`,
  `ProbabilityTheory.uStatistic_succ_eq_inv_mul_sum_sum`: the U-statistics of orders `n` and
  `n + 1` as averages over the pairs of a set of `n` indices and an index outside it.
* `ProbabilityTheory.prod_one_sub_add_mul_le_iSup_uStatistic`: the U-statistics dominate the
  constant betting products `∏ i, (1 - λ + λ * e i)` [MRS+26, Theorem 3.3, (11)].
* `ProbabilityTheory.isIEMerging_uStatistic`, `ProbabilityTheory.isPreciseIEMerging_uStatistic`:
  the U-statistics are merging functions for independent e-values, precise up to order `card ι`.
* `ProbabilityTheory.isAdmissibleIEMerging_uStatistic`,
  `ProbabilityTheory.isAdmissibleIEMerging_prod`,
  `ProbabilityTheory.isAdmissibleIEMerging_sum_mul_uStatistic`: the U-statistics of order at most
  `card ι`, the product, and the mixtures of these U-statistics, are admissible merging functions
  for independent e-values [VW21, Section 4].

## Implementation notes

The admissibility of the exact merging functions is adapted from
`Vovk2021EValues/ForLMLExplore/EValues/Merging.lean` and
`Vovk2021EValues/ForLMLExplore/EValues/Merging/Independent.lean` in `RemyDegenne/Vovk2021EValues`
at commit `08d6ec816411a21ad98078147523db5af8d92a77`, where the functions are also assumed
nondecreasing at finite arguments and the merging property comes from shifting the factors up
[VW21, proof of Proposition 4.1]. Here each factor `μ i` with mean `m i ≤ 1` is instead mixed, with
weight `a < 1`, with a Dirac mass that brings its mean to `1`; the product of these mixtures is at
least `a ^ card ι` times the product of the `μ i`, and `a` tends to `1`. The admissible e-merging
functions go through the admissibility among the merging functions for independent e-values, under
which only the products of laws are needed.

`ProbabilityTheory.uStatistic_comp_equiv` is adapted from `uStatistic_comp_perm` in
`Vovk2021EValues/ForLMLExplore/EValues/Merging/Sequential.lean` in `RemyDegenne/Vovk2021EValues` at
commit `d32acdfd1581f7b47e7cbf729bca15a330aff5fb`, from permutations to bijections.

## References

* [MRS+26] W. Ming, A. Ramdas, Y. Shen, R. Wang and I. Waudby-Smith, *Combining e-values using
  demi-supermartingales*, arXiv:2603.10329v4: Theorem 3.3, (11) (the U-statistics dominate the
  constant betting products).
* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), arXiv:1912.06116v4: Section 4 (the product of independent e-values, the
  U-statistics, Proposition 4.1 on admissibility).
* [VW24] V. Vovk and R. Wang, *Merging sequential e-values via martingales*, Electron. J.
  Statist. 18 (2024), arXiv:2007.06382v3: Section 2 (merging functions for independent e-values),
  Section 7 (precise merging functions).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

universe u

/-! ### The product laws -/

section ProductLaws

variable {ι α Ω : Type*} [Fintype ι] {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω}
  {μ : Measure (ι → α)}

/-- The **product laws** on `ι → α`: the products `Measure.pi ν` of probability measures `ν i` on
`α`, the joint laws of independent random variables (`ProbabilityTheory.map_mem_productLaws_iff`).
This is the null `piNull` of independent observations with probability laws. Their merging null is
the null of the joint laws of independent e-values. -/
noncomputable def productLaws : Set (Measure (ι → α)) :=
  piNull fun _ ↦ {P | IsProbabilityMeasure P}

/-- The product laws are the null `piNull` of independent observations with probability laws. -/
theorem productLaws_def :
    (productLaws : Set (Measure (ι → α))) = piNull fun _ ↦ {P | IsProbabilityMeasure P} :=
  (rfl)

@[simp]
theorem mem_productLaws :
    μ ∈ productLaws ↔
      ∃ ν : ι → Measure α, (∀ i, IsProbabilityMeasure (ν i)) ∧ Measure.pi ν = μ := by
  simp only [productLaws_def, mem_piNull, Set.mem_ofPred_eq]

/-- A product of probability measures is a product law. It has priority over the unfolding
`ProbabilityTheory.mem_productLaws`, after which `simp` could not close the goal. -/
@[simp high]
theorem pi_mem_productLaws (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.pi ν ∈ productLaws :=
  mem_productLaws.2 ⟨ν, inferInstance, rfl⟩

/-- **The joint law of independent random variables is a product law**: for a probability measure
`P`, the joint law of almost everywhere measurable `X i` is a product of laws exactly when the
`X i` are independent. -/
theorem map_mem_productLaws_iff {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P) :
    P.map (fun ω i ↦ X i ω) ∈ productLaws ↔ iIndepFun X P := by
  refine ⟨fun hP ↦ (iIndepFun_iff_map_fun_eq_pi_map hX).2 ?_, fun h ↦ ?_⟩
  · obtain ⟨ν, hν, h⟩ := mem_productLaws.1 hP
    -- the factors of the product are the laws of the `X i`
    have hm : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
    have hmarg (i : ι) : P.map (X i) = ν i := by
      rw [← (measurePreserving_eval ν i).map_eq, h, AEMeasurable.map_map_of_aemeasurable
        (measurable_pi_apply i).aemeasurable hm]
      rfl
    simp_rw [hmarg, h]
  · rw [h.map_fun_eq_pi_map hX]
    exact pi_mem_productLaws _

end ProductLaws

/-! ### Merging functions for independent e-values -/

section Definition

variable {ι : Type*} [Fintype ι] {F G : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- A **merging function for independent e-values** indexed by `ι` [VW24, Section 2]: a
measurable `F : (ι → ℝ≥0∞) → ℝ≥0∞` with `∫⁻ e, F e ∂Measure.pi μ ≤ 1` for all probability
measures `μ i` on `ℝ≥0∞` with expectation at most `1`. It is not required to be monotone. -/
structure IsIEMerging (F : (ι → ℝ≥0∞) → ℝ≥0∞) : Prop where
  measurable : Measurable F
  lintegral_le_one : ∀ (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)],
    (∀ i, ∫⁻ x, x ∂μ i ≤ 1) → ∫⁻ e, F e ∂Measure.pi μ ≤ 1

/-- A **precise merging function for independent e-values** [VW24, Section 7]: a merging function
for independent e-values whose integral against `Measure.pi μ` is `1` for all probability measures
`μ i` on `ℝ≥0∞` with expectation `1`. -/
structure IsPreciseIEMerging (F : (ι → ℝ≥0∞) → ℝ≥0∞) : Prop extends IsIEMerging F where
  lintegral_eq_one : ∀ (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)],
    (∀ i, ∫⁻ x, x ∂μ i = 1) → ∫⁻ e, F e ∂Measure.pi μ = 1

/-- The members of the merging null of the product laws are the products of laws on `ℝ≥0∞` with
expectation at most `1`. -/
theorem pi_mem_mergingNull_productLaws_iff (μ : ι → Measure ℝ≥0∞)
    [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ ∈ mergingNull productLaws ↔ ∀ i, ∫⁻ x, x ∂μ i ≤ 1 := by
  simp only [mem_mergingNull, pi_mem_productLaws, true_and,
    fun i ↦ (measurePreserving_eval μ i).lintegral_comp measurable_id']
  exact ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- **Merging functions for independent e-values are the e-variables of the merging null of the
product laws**: they are the bets on the space of values against the joint laws of independent
e-values. -/
theorem isIEMerging_iff_isEVar_mergingNull :
    IsIEMerging F ↔ IsEVar F (mergingNull productLaws) := by
  refine ⟨fun hF ↦ ⟨hF.measurable, fun P hP ↦ ?_⟩, fun hF ↦ ⟨hF.measurable, fun μ _ hμ ↦
    hF.lintegral_le_one ((pi_mem_mergingNull_productLaws_iff μ).2 hμ)⟩⟩
  obtain ⟨⟨μ, hμ, rfl⟩, -⟩ := mem_mergingNull.1 hP |>.imp_left mem_productLaws.1
  exact hF.lintegral_le_one μ ((pi_mem_mergingNull_productLaws_iff μ).1 hP)

/-- A precise merging function for independent e-values is an exact e-variable for the product
`Measure.pi μ` of probability measures `μ i` on `ℝ≥0∞` with expectation `1`. -/
theorem IsPreciseIEMerging.isExactEVar_pi (hF : IsPreciseIEMerging F) (μ : ι → Measure ℝ≥0∞)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∫⁻ x, x ∂μ i = 1) :
    IsExactEVar F {Measure.pi μ} :=
  .of_lintegral_eq_one hF.measurable fun _ hP ↦ by
    rw [Set.mem_singleton_iff.1 hP]
    exact hF.lintegral_eq_one μ hμ

/-- An e-merging function is a merging function for independent e-values. -/
theorem IsEMerging.isIEMerging (hF : IsEMerging F) : IsIEMerging F :=
  isIEMerging_iff_isEVar_mergingNull.2 (hF.isEVar_mergingNull _)

/-- **The product merges independent e-values** [VW21, Section 4]: the product of the e-values is a
merging function for independent e-values. -/
theorem isIEMerging_prod : IsIEMerging fun e : ι → ℝ≥0∞ ↦ ∏ i, e i :=
  -- the `i`-th coordinate is an e-variable for the null `{μ i}`
  ⟨by fun_prop, fun μ _ hμ ↦ (IsEVar.pi (S := fun i ↦ {μ i}) (E := fun _ x ↦ x)
    (fun _ ↦ Set.forall_mem_singleton.2 inferInstance)
    fun i ↦ ⟨measurable_id, Set.forall_mem_singleton.2 (hμ i)⟩).lintegral_le_one
      (pi_mem_piNull fun i ↦ Set.mem_singleton (μ i))⟩

/-- **The product is a precise merging function for independent e-values**: its integral against
a product of laws with mean `1` is `1`. -/
theorem isPreciseIEMerging_prod : IsPreciseIEMerging fun e : ι → ℝ≥0∞ ↦ ∏ i, e i :=
  -- the `i`-th coordinate is an exact e-variable for the null `{μ i}`
  ⟨isIEMerging_prod, fun μ _ hμ ↦ (IsExactEVar.pi (S := fun i ↦ {μ i}) (E := fun _ x ↦ x)
    (fun _ ↦ Set.forall_mem_singleton.2 inferInstance)
    fun i ↦ .of_lintegral_eq_one measurable_id (Set.forall_mem_singleton.2 (hμ i))).lintegral_eq_one
      (pi_mem_piNull fun i ↦ Set.mem_singleton (μ i))⟩

/-- A measurable function dominated on finite arguments by a merging function for independent
e-values is one: the values at infinite arguments are irrelevant, since the coordinates are
almost surely finite under a product of laws with finite expectations. -/
theorem IsIEMerging.of_le (hG : IsIEMerging G) (hF : Measurable F)
    (hle : ∀ e : ι → ℝ≥0, F (fun i ↦ e i) ≤ G (fun i ↦ e i)) : IsIEMerging F :=
  isIEMerging_iff_isEVar_mergingNull.2
    ((isIEMerging_iff_isEVar_mergingNull.1 hG).mono_mergingNull hF hle)

/-- A merging function for independent e-values, applied to e-variables that are independent under
every member of the null, is an e-variable. -/
theorem IsIEMerging.isEVar_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)}
    (hF : IsIEMerging F) (hS : ∀ P ∈ S, IsProbabilityMeasure P) {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ i, IsEVar (E i) S) (hindep : ∀ P ∈ S, iIndepFun E P) :
    IsEVar (fun ω ↦ F fun i ↦ E i ω) S :=
  (isIEMerging_iff_isEVar_mergingNull.1 hF).comp_isEVar hS hE fun P hP ↦
    have := hS P hP
    (map_mem_productLaws_iff fun i ↦ (hE i).measurable.aemeasurable).2 (hindep P hP)

/-- A function of e-values is a merging function for independent e-values exactly when it turns
e-variables that are independent under every member of the null into an e-variable, for every
null hypothesis of probability measures on every measurable space in the universe of `ι`. The
forward direction holds on measurable spaces in any universe
(`ProbabilityTheory.IsIEMerging.isEVar_comp`). -/
theorem isIEMerging_iff_forall_isEVar {ι : Type u} [Fintype ι] {F : (ι → ℝ≥0∞) → ℝ≥0∞} :
    IsIEMerging F ↔ ∀ (Ω : Type u) [MeasurableSpace Ω] (S : Set (Measure Ω)),
      (∀ P ∈ S, IsProbabilityMeasure P) → ∀ E : ι → Ω → ℝ≥0∞, (∀ i, IsEVar (E i) S) →
        (∀ P ∈ S, iIndepFun E P) → IsEVar (fun ω ↦ F fun i ↦ E i ω) S := by
  refine ⟨fun hF Ω _ S hS E hE hindep ↦ hF.isEVar_comp hS hE hindep, fun h ↦ ?_⟩
  -- Apply the hypothesis to the coordinates, under the merging null of the product laws.
  refine isIEMerging_iff_isEVar_mergingNull.2 <| h (ι → ℝ≥0∞) (mergingNull productLaws)
    (fun _ ↦ isProbabilityMeasure_of_mem_mergingNull) (fun i e ↦ e i)
    (isEVar_eval_mergingNull productLaws) fun P hP ↦ ?_
  obtain ⟨⟨μ, hμ, rfl⟩, -⟩ := mem_mergingNull.1 hP |>.imp_left mem_productLaws.1
  exact iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id'

end Definition

/-! ### Admissible merging functions for independent e-values -/

section Admissible

variable {ι : Type*} [Fintype ι] {F G : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- **The quasi-sure filter of the merging null of the product laws** is the principal filter of
the points with finite coordinates: a product of laws with mean `1` charges each of them
(`exists_pi_lintegral_id_eq_one`). -/
theorem quasiSure_mergingNull_productLaws_eq_principal :
    quasiSure (mergingNull (productLaws : Set (Measure (ι → ℝ≥0∞)))) =
      Filter.principal (Set.range fun (e : ι → ℝ≥0) i ↦ (e i : ℝ≥0∞)) := by
  refine quasiSure_mergingNull_eq_principal fun e ↦ ?_
  obtain ⟨μ, hμ, hmean, hne⟩ := exists_pi_lintegral_id_eq_one e
  exact ⟨_, (pi_mem_mergingNull_productLaws_iff μ).2 fun i ↦ (hmean i).le, hne⟩

/-- An **admissible merging function for independent e-values** [VW21, Section 4]: an admissible
e-variable for the merging null of the product laws, whose e-variables are the merging functions
for independent e-values (`isIEMerging_iff_isEVar_mergingNull`). Its quasi-sure filter is the
principal filter of the points with finite coordinates
(`quasiSure_mergingNull_productLaws_eq_principal`), so `F` is admissible when every merging
function for independent e-values dominating it at finite arguments equals it there
(`isAdmissibleIEMerging_iff_isAdmissible`, `IsAdmissibleIEMerging.eq_of_le`). -/
abbrev IsAdmissibleIEMerging (F : (ι → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  IsAdmissibleEVar F (mergingNull productLaws)

/-- An admissible merging function for independent e-values is a merging function for independent
e-values. -/
theorem IsAdmissibleIEMerging.isIEMerging (hF : IsAdmissibleIEMerging F) : IsIEMerging F :=
  isIEMerging_iff_isEVar_mergingNull.2 hF.mem

/-- An admissible merging function for independent e-values is admissible (`Filter.IsAdmissible`)
among the merging functions for independent e-values for the order at finite arguments, the
eventual order along the principal filter of the finite vectors, and conversely. -/
theorem isAdmissibleIEMerging_iff_isAdmissible :
    IsAdmissibleIEMerging F ↔
      (Filter.principal (Set.range fun (e : ι → ℝ≥0) i ↦ (e i : ℝ≥0∞))).IsAdmissible
        {G | IsIEMerging G} F := by
  simp only [IsAdmissibleIEMerging, IsAdmissibleEVar,
    quasiSure_mergingNull_productLaws_eq_principal, ← isIEMerging_iff_isEVar_mergingNull]

/-- A merging function for independent e-values that dominates an admissible one at finite
arguments is equal to it there. -/
theorem IsAdmissibleIEMerging.eq_of_le (hF : IsAdmissibleIEMerging F) (hG : IsIEMerging G)
    (hFG : ∀ e : ι → ℝ≥0, F (fun i ↦ e i) ≤ G (fun i ↦ e i)) (e : ι → ℝ≥0) :
    G (fun i ↦ e i) = F (fun i ↦ e i) :=
  (isAdmissibleIEMerging_iff_isAdmissible.1 hF).eq_of_le_principal_range hG hFG e

/-- **Precise merging functions for independent e-values are admissible** [VW21,
Proposition 4.1]. -/
theorem IsPreciseIEMerging.isAdmissibleIEMerging (hF : IsPreciseIEMerging F) :
    IsAdmissibleIEMerging F := by
  -- A product of laws with mean `1`, under which `F` is exact, charges any given finite point.
  refine (IsEVar.isStronglyAdmissibleEVar_mergingNull
    (isIEMerging_iff_isEVar_mergingNull.1 hF.toIsIEMerging) fun e ↦ ?_).isAdmissibleEVar
  obtain ⟨μ, hμ, hmean, hne⟩ := exists_pi_lintegral_id_eq_one e
  exact ⟨_, (pi_mem_mergingNull_productLaws_iff μ).2 fun i ↦ (hmean i).le, hne,
    hF.lintegral_eq_one μ hmean⟩

/-- **An e-merging function that is admissible among the merging functions for independent
e-values is an admissible e-merging function.** -/
theorem IsAdmissibleIEMerging.isAdmissibleEMerging (hF : IsAdmissibleIEMerging F)
    (hFe : IsEMerging F) : IsAdmissibleEMerging F := by
  have hF' := isAdmissibleIEMerging_iff_isAdmissible.1 hF
  exact isAdmissibleEMerging_iff_isAdmissible.2
    ⟨hFe, fun G hG hle ↦ hF'.eventuallyLE (IsEMerging.isIEMerging hG) hle⟩

/-- **Merging functions for independent e-values are tested on the products of laws with means
`1`**: a measurable function whose integral is at most `1` against every product of probability
measures on `ℝ≥0∞` with expectation `1` is a merging function for independent e-values. -/
theorem isIEMerging_of_lintegral_pi_le_one (hF : Measurable F)
    (h : ∀ (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)], (∀ i, ∫⁻ x, x ∂μ i = 1) →
      ∫⁻ e, F e ∂Measure.pi μ ≤ 1) :
    IsIEMerging F := by
  refine ⟨hF, fun μ _ hμ ↦ ENNReal.le_of_forall_lt_one_pow_mul_le (Fintype.card ι) fun a ha ↦ ?_⟩
  -- Mixing each `μ i` with weight `a` and the Dirac mass at `(1 - a * m i) / (1 - a)`, for its
  -- mean `m i`, gives a law with mean `1`; the product of these laws is at least the product of
  -- the `a • μ i`, which is `a ^ card ι` times the product of the `μ i`.
  set ν : ι → Measure ℝ≥0∞ := fun i ↦
    a • μ i + (1 - a) • Measure.dirac ((1 - a * ∫⁻ x, x ∂μ i) / (1 - a))
  have hle (i : ι) : a • μ i ≤ ν i := Measure.le_add_right le_rfl
  have (i : ι) : IsProbabilityMeasure (ν i) := ⟨by simp [ν, add_tsub_cancel_of_le ha.le]⟩
  have (i : ι) : IsFiniteMeasure (a • μ i) := isFiniteMeasure_of_le (ν i) (hle i)
  calc a ^ Fintype.card ι * ∫⁻ e, F e ∂Measure.pi μ = ∫⁻ e, F e ∂Measure.pi fun i ↦ a • μ i := by
        rw [Measure.pi_smul (fun _ ↦ a) μ, lintegral_smul_measure, Finset.prod_const,
          Finset.card_univ, smul_eq_mul]
    _ ≤ ∫⁻ e, F e ∂Measure.pi ν := lintegral_mono' (Measure.pi_mono hle) le_rfl
    _ ≤ 1 := h ν fun i ↦ by
        simp only [ν, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
        exact ENNReal.mul_add_tsub_mul_div_tsub_eq_one ha (hμ i)

/-- **The precise merging functions for independent e-values are the measurable functions whose
integral is `1` against every product of probability measures on `ℝ≥0∞` with expectation `1`.** -/
theorem isPreciseIEMerging_iff :
    IsPreciseIEMerging F ↔ Measurable F ∧ ∀ (μ : ι → Measure ℝ≥0∞)
      [∀ i, IsProbabilityMeasure (μ i)], (∀ i, ∫⁻ x, x ∂μ i = 1) → ∫⁻ e, F e ∂Measure.pi μ = 1 :=
  ⟨fun hF ↦ ⟨hF.toIsIEMerging.measurable, hF.lintegral_eq_one⟩, fun ⟨hF, h⟩ ↦
    ⟨isIEMerging_of_lintegral_pi_le_one hF fun μ _ hμ ↦ (h μ hμ).le, h⟩⟩

omit [Fintype ι] in
/-- **Exact functions of e-values are admissible e-merging functions**: a measurable function
whose integral is `1` against every probability measure on `ι → ℝ≥0∞` with coordinates of
expectation `1`, for finite `ι`, is an admissible e-merging function. This generalizes
[VW21, Proposition 4.1], which also assumes the function nondecreasing. -/
theorem isAdmissibleEMerging_of_lintegral_eq_one [Finite ι] (hF : Measurable F)
    (h : ∀ (μ : Measure (ι → ℝ≥0∞)) [IsProbabilityMeasure μ], (∀ i, ∫⁻ e, e i ∂μ = 1) →
      ∫⁻ e, F e ∂μ = 1) :
    IsAdmissibleEMerging F :=
  have := Fintype.ofFinite ι
  (isPreciseIEMerging_iff.2 ⟨hF, fun μ _ hμ ↦
    h _ fun i ↦ ((measurePreserving_eval μ i).lintegral_comp measurable_id').trans (hμ i)⟩
    ).isAdmissibleIEMerging.isAdmissibleEMerging
    (isEMerging_of_lintegral_le_one hF fun μ _ hμ ↦ (h μ hμ).le)

/-- **The product is an admissible merging function for independent e-values** [VW21,
Section 4]. -/
theorem isAdmissibleIEMerging_prod : IsAdmissibleIEMerging fun e : ι → ℝ≥0∞ ↦ ∏ i, e i :=
  isPreciseIEMerging_prod.isAdmissibleIEMerging

end Admissible

/-! ### Mixtures and U-statistics -/

section Mixture

variable {ι κ : Type*} [Fintype ι] [Countable κ] {w : κ → ℝ≥0∞}
  {F : κ → (ι → ℝ≥0∞) → ℝ≥0∞}

/-- A countable mixture `∑' j, w j * F j e`, with total weight at most `1`, of merging functions
for independent e-values is one: an instance of `isEVar_tsum_mul` for the merging null of the
product laws. -/
theorem isIEMerging_tsum_mul (hw : ∑' j, w j ≤ 1) (hF : ∀ j, IsIEMerging (F j)) :
    IsIEMerging fun e ↦ ∑' j, w j * F j e :=
  isIEMerging_iff_isEVar_mergingNull.2
    (isEVar_tsum_mul (fun j ↦ isIEMerging_iff_isEVar_mergingNull.1 (hF j)) hw)

/-- A countable mixture `∑' j, w j * F j e`, with total weight `1`, of precise merging functions
for independent e-values is one. -/
theorem isPreciseIEMerging_tsum_mul (hw : ∑' j, w j = 1) (hF : ∀ j, IsPreciseIEMerging (F j)) :
    IsPreciseIEMerging fun e ↦ ∑' j, w j * F j e :=
  ⟨isIEMerging_tsum_mul hw.le fun j ↦ (hF j).toIsIEMerging, fun μ _ hμ ↦
    -- a mixture of exact e-variables for the simple null `{Measure.pi μ}`
    (isExactEVar_tsum_mul (fun j ↦ (hF j).isExactEVar_pi μ hμ) hw).lintegral_eq_one
      (Set.mem_singleton _)⟩

/-- A mixture `∫⁻ a, G a e ∂ρ`, against a measure `ρ` of mass at most `1`, of a jointly measurable
family of functions `G a` that are merging functions for independent e-values for `ρ`-almost
every `a` is one. -/
theorem isIEMerging_lintegral {A : Type*} {mA : MeasurableSpace A} {ρ : Measure A}
    (hρ : ρ Set.univ ≤ 1) {G : A → (ι → ℝ≥0∞) → ℝ≥0∞} (hGm : Measurable (Function.uncurry G))
    (hG : ∀ᵐ a ∂ρ, IsIEMerging (G a)) :
    IsIEMerging fun e ↦ ∫⁻ a, G a e ∂ρ :=
  isIEMerging_iff_isEVar_mergingNull.2 <| isEVar_lintegral hρ
    (fun _ hP ↦ have := isProbabilityMeasure_of_mem_mergingNull hP; inferInstance) hGm
    (hG.mono fun _ h ↦ isIEMerging_iff_isEVar_mergingNull.1 h)

/-- A mixture `∫⁻ a, G a e ∂ρ`, against a probability measure `ρ`, of a jointly measurable family
of functions `G a` that are precise merging functions for independent e-values for `ρ`-almost
every `a` is one. -/
theorem isPreciseIEMerging_lintegral {A : Type*} {mA : MeasurableSpace A} {ρ : Measure A}
    [IsProbabilityMeasure ρ] {G : A → (ι → ℝ≥0∞) → ℝ≥0∞}
    (hGm : Measurable (Function.uncurry G)) (hG : ∀ᵐ a ∂ρ, IsPreciseIEMerging (G a)) :
    IsPreciseIEMerging fun e ↦ ∫⁻ a, G a e ∂ρ :=
  ⟨isIEMerging_lintegral prob_le_one hGm (hG.mono fun _ h ↦ h.toIsIEMerging), fun μ _ hμ ↦
    -- a mixture of exact e-variables for the simple null `{Measure.pi μ}`
    (isExactEVar_lintegral (fun _ hP ↦ by rw [Set.mem_singleton_iff.1 hP]; infer_instance) hGm
      (hG.mono fun _ h ↦ h.isExactEVar_pi μ hμ)).lintegral_eq_one (Set.mem_singleton _)⟩

end Mixture

section UStatistic

variable {ι : Type*} [Fintype ι]

/-- The **U-statistic of order `n`** of the e-values `e` [VW21, Section 4]: the average, over the
subsets `s` of `n` coordinates, of the products `∏ i ∈ s, e i`, that is, the elementary symmetric
polynomial `MvPolynomial.esymm` of degree `n` evaluated at `e`, divided by the number of its
terms. It is `1` for `n = 0` (`uStatistic_zero`), the arithmetic mean for `n = 1`
(`uStatistic_one`), the product of the e-values for `n = card ι` (`uStatistic_card`) and `0` for
`n > card ι` (`uStatistic_eq_zero_of_card_lt`). -/
noncomputable def uStatistic (n : ℕ) (e : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ((Fintype.card ι).choose n : ℝ≥0∞)⁻¹ * MvPolynomial.eval e (MvPolynomial.esymm ι ℝ≥0∞ n)

theorem uStatistic_apply (n : ℕ) (e : ι → ℝ≥0∞) :
    uStatistic n e =
      ((Fintype.card ι).choose n : ℝ≥0∞)⁻¹ * ∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, e i := by
  simp [uStatistic, MvPolynomial.esymm]

@[simp]
theorem uStatistic_zero (e : ι → ℝ≥0∞) : uStatistic 0 e = 1 := by
  simp [uStatistic_apply]

theorem uStatistic_one (e : ι → ℝ≥0∞) : uStatistic 1 e = (∑ i, e i) / Fintype.card ι := by
  simp only [uStatistic_apply, Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map,
    Function.Embedding.coeFn_mk, Finset.prod_singleton]
  rw [ENNReal.div_eq_inv_mul]

@[simp]
theorem uStatistic_card (e : ι → ℝ≥0∞) : uStatistic (Fintype.card ι) e = ∏ i, e i := by
  rw [uStatistic_apply, Nat.choose_self, ← Finset.card_univ, Finset.powersetCard_self]
  simp

/-- Above the number of e-values, there are no subsets of `n` coordinates, and the U-statistic of
order `n` is `0`. -/
@[simp]
theorem uStatistic_eq_zero_of_card_lt {n : ℕ} (h : Fintype.card ι < n) (e : ι → ℝ≥0∞) :
    uStatistic n e = 0 := by
  rw [uStatistic_apply, Finset.powersetCard_eq_empty.2 (by rwa [Finset.card_univ])]
  simp

@[fun_prop]
theorem measurable_uStatistic (n : ℕ) : Measurable (uStatistic (ι := ι) n) := by
  simp_rw [funext (uStatistic_apply n)]
  fun_prop

/-- The U-statistics are coordinatewise nondecreasing in the e-values. -/
theorem monotone_uStatistic (n : ℕ) : Monotone (uStatistic (ι := ι) n) := fun e e' he ↦ by
  simp_rw [uStatistic_apply]
  gcongr with s _ i
  exact he i

/-- **The U-statistics are symmetric**: reindexing the e-values by a bijection `σ` does not change
them. -/
@[simp]
theorem uStatistic_comp_equiv {κ : Type*} [Fintype κ] (n : ℕ) (σ : ι ≃ κ) (e : κ → ℝ≥0∞) :
    uStatistic n (fun i ↦ e (σ i)) = uStatistic n e := by
  rw [uStatistic, uStatistic, ← Function.comp_def, ← MvPolynomial.eval_rename,
    MvPolynomial.rename_esymm, Fintype.card_congr σ]

open Finset in
/-- The sum of the products over the sets of `n` indices is `choose (card ι) n` times the
U-statistic of order `n`. -/
theorem sum_powersetCard_prod_eq_choose_mul_uStatistic (n : ℕ) (e : ι → ℝ≥0∞) :
    ∑ s ∈ univ.powersetCard n, ∏ i ∈ s, e i = (Fintype.card ι).choose n * uStatistic n e := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · rw [uStatistic_apply, ENNReal.mul_inv_cancel_left (by simpa using (Nat.choose_pos hn).ne')
      (ENNReal.natCast_ne_top _)]
  · rw [powersetCard_eq_empty.2 (by rwa [card_univ]), Nat.choose_eq_zero_of_lt hn]
    simp

/-- The number of pairs of a set `s` of `n` indices and an index `i ∉ s` is not `0`. -/
private theorem natCast_choose_mul_sub_ne_zero {n : ℕ} (hn : n < Fintype.card ι) :
    (((Fintype.card ι).choose n * (Fintype.card ι - n) : ℕ) : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.2 (mul_ne_zero (Nat.choose_pos hn.le).ne' (Nat.sub_ne_zero_of_lt hn))

open Finset in
/-- **The U-statistic of order `n` as an average over the pairs `(s, i)`** of a set `s` of `n`
indices and an index `i ∉ s`, of `∏ j ∈ s, e j`. -/
theorem uStatistic_eq_inv_mul_sum_sum [DecidableEq ι] {n : ℕ} (hn : n < Fintype.card ι)
    (e : ι → ℝ≥0∞) :
    uStatistic n e = ((((Fintype.card ι).choose n * (Fintype.card ι - n) : ℕ) : ℝ≥0∞))⁻¹ *
      ∑ s ∈ univ.powersetCard n, ∑ _i ∈ univ \ s, ∏ j ∈ s, e j := by
  have hcard : ∀ s ∈ univ.powersetCard n, ∑ _i ∈ univ \ s, ∏ j ∈ s, e j =
      ((Fintype.card ι - n : ℕ) : ℝ≥0∞) * ∏ j ∈ s, e j := fun s hs ↦ by
    rw [sum_const, card_sdiff_of_subset (subset_univ _), card_univ, (mem_powersetCard.1 hs).2,
      nsmul_eq_mul]
  -- each set of `n` indices is counted once for each of the `card ι - n` indices outside it
  have hcount : ((Fintype.card ι - n : ℕ) : ℝ≥0∞) * ((Fintype.card ι).choose n * uStatistic n e) =
      (((Fintype.card ι).choose n * (Fintype.card ι - n) : ℕ) : ℝ≥0∞) * uStatistic n e := by
    push_cast
    ring
  rw [sum_congr rfl hcard, ← mul_sum, sum_powersetCard_prod_eq_choose_mul_uStatistic, hcount,
    ENNReal.inv_mul_cancel_left (natCast_choose_mul_sub_ne_zero hn) (ENNReal.natCast_ne_top _)]

open Finset in
/-- **The U-statistic of order `n + 1` as an average over the pairs `(s, i)`** of a set `s` of `n`
indices and an index `i ∉ s`, of `(∏ j ∈ s, e j) * e i`: each set of `n + 1` indices arises from
`n + 1` such pairs. -/
theorem uStatistic_succ_eq_inv_mul_sum_sum [DecidableEq ι] {n : ℕ} (hn : n < Fintype.card ι)
    (e : ι → ℝ≥0∞) :
    uStatistic (n + 1) e = ((((Fintype.card ι).choose n * (Fintype.card ι - n) : ℕ) : ℝ≥0∞))⁻¹ *
      ∑ s ∈ univ.powersetCard n, ∑ i ∈ univ \ s, (∏ j ∈ s, e j) * e i := by
  have h : ∀ t ∈ univ.powersetCard (n + 1), ∑ i ∈ t, (∏ j ∈ t.erase i, e j) * e i =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∏ j ∈ t, e j := fun t ht ↦ by
    rw [sum_congr rfl fun i hi ↦ prod_erase_mul t e hi, sum_const, (mem_powersetCard.1 ht).2,
      nsmul_eq_mul]
  -- `(n + 1) * choose (card ι) (n + 1) = choose (card ι) n * (card ι - n)`
  have hcount : ((n + 1 : ℕ) : ℝ≥0∞) *
        ((Fintype.card ι).choose (n + 1) * uStatistic (n + 1) e) =
      (((Fintype.card ι).choose n * (Fintype.card ι - n) : ℕ) : ℝ≥0∞) * uStatistic (n + 1) e := by
    rw [← Nat.choose_succ_right_eq]
    push_cast
    ring
  rw [sum_powersetCard_sum_sdiff, sum_congr rfl h, ← mul_sum,
    sum_powersetCard_prod_eq_choose_mul_uStatistic, hcount,
    ENNReal.inv_mul_cancel_left (natCast_choose_mul_sub_ne_zero hn) (ENNReal.natCast_ne_top _)]

open Finset in
/-- **The U-statistics dominate the constant betting products** [MRS+26, Theorem 3.3, (11)]: for
`λ ≤ 1`, `∏ i, (1 - λ + λ * e i)` is the mixture of the U-statistics `uStatistic k e` with the
binomial weights `choose (card ι) k * λ ^ k * (1 - λ) ^ (card ι - k)`, so it is at most their
supremum. -/
theorem prod_one_sub_add_mul_le_iSup_uStatistic {l : ℝ≥0∞} (hl : l ≤ 1) (e : ι → ℝ≥0∞) :
    ∏ i, (1 - l + l * e i) ≤ ⨆ k, uStatistic k e := by
  classical
  have hexp : ∏ i, (1 - l + l * e i) = ∑ k ∈ range (Fintype.card ι + 1),
      l ^ k * (1 - l) ^ (Fintype.card ι - k) * ∑ t ∈ univ.powersetCard k, ∏ i ∈ t, e i := by
    simp_rw [add_comm (1 - l)]
    rw [prod_add, ← card_univ, sum_powerset]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (subset_univ _),
      (mem_powersetCard.1 ht).2]
    ring
  rw [hexp]
  calc ∑ k ∈ range (Fintype.card ι + 1),
        l ^ k * (1 - l) ^ (Fintype.card ι - k) * ∑ t ∈ univ.powersetCard k, ∏ i ∈ t, e i
      ≤ ∑ k ∈ range (Fintype.card ι + 1),
          l ^ k * (1 - l) ^ (Fintype.card ι - k) * (Fintype.card ι).choose k *
            ⨆ k, uStatistic k e := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [sum_powersetCard_prod_eq_choose_mul_uStatistic,
          mul_assoc (l ^ k * (1 - l) ^ (Fintype.card ι - k))]
        gcongr
        exact le_iSup (fun k ↦ uStatistic k e) k
    _ = (l + (1 - l)) ^ Fintype.card ι * ⨆ k, uStatistic k e := by rw [add_pow, sum_mul]
    _ = ⨆ k, uStatistic k e := by rw [add_tsub_cancel_of_le hl, one_pow, one_mul]

/-- The integral of a U-statistic against a product of probability measures is the average, over
the subsets `s` of `n` coordinates, of the products of the means of the coordinates in `s`. -/
theorem lintegral_uStatistic_pi (n : ℕ) (μ : ι → Measure ℝ≥0∞)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∫⁻ e, uStatistic n e ∂Measure.pi μ = ((Fintype.card ι).choose n : ℝ≥0∞)⁻¹ *
      ∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, ∫⁻ z, z ∂μ i := by
  classical
  simp_rw [uStatistic_apply]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun s _ ↦ by fun_prop]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- The product over `s` is the product over all coordinates of `if i ∈ s then e i else 1`.
  have h := TauCeti.lintegral_fintype_prod_eq_prod μ (f := fun i x ↦ if i ∈ s then x else 1)
    fun i ↦ by fun_prop
  simp only [Finset.prod_ite_mem, Finset.univ_inter] at h
  rw [h]
  calc ∏ i, ∫⁻ y, (if i ∈ s then y else 1) ∂μ i = ∏ i, if i ∈ s then ∫⁻ z, z ∂μ i else 1 :=
        Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ∏ i ∈ s, ∫⁻ z, z ∂μ i := by rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **The U-statistics are merging functions for independent e-values** [VW21, Section 4]. -/
theorem isIEMerging_uStatistic (n : ℕ) : IsIEMerging (uStatistic (ι := ι) n) := by
  refine ⟨measurable_uStatistic n, fun μ _ hμ ↦ ?_⟩
  rw [lintegral_uStatistic_pi]
  calc ((Fintype.card ι).choose n : ℝ≥0∞)⁻¹ *
        ∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, ∫⁻ z, z ∂μ i ≤
      ((Fintype.card ι).choose n : ℝ≥0∞)⁻¹ * ∑ s ∈ Finset.univ.powersetCard n, 1 := by
        gcongr with s
        exact Finset.prod_le_one fun i _ ↦ hμ i
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_one]
        exact ENNReal.inv_mul_le_one _

/-- **The U-statistics of order at most the number of e-values are precise merging functions for
independent e-values**. Above that order, the U-statistic is `0`
(`uStatistic_eq_zero_of_card_lt`). -/
theorem isPreciseIEMerging_uStatistic {n : ℕ} (hn : n ≤ Fintype.card ι) :
    IsPreciseIEMerging (uStatistic (ι := ι) n) := by
  refine ⟨isIEMerging_uStatistic n, fun μ _ hμ ↦ ?_⟩
  rw [lintegral_uStatistic_pi]
  simp only [hμ, Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_one]
  exact ENNReal.inv_mul_cancel (by simpa using Nat.choose_pos hn |>.ne')
    (ENNReal.natCast_ne_top _)

/-- **The U-statistics of order at most the number of e-values are admissible merging functions
for independent e-values** [VW21, Section 4]. -/
theorem isAdmissibleIEMerging_uStatistic {n : ℕ} (hn : n ≤ Fintype.card ι) :
    IsAdmissibleIEMerging (uStatistic (ι := ι) n) :=
  (isPreciseIEMerging_uStatistic hn).isAdmissibleIEMerging

/-- **The mixtures of the U-statistics are admissible merging functions for independent
e-values** [VW21, Section 4]: for `d ≤ card ι` and weights `w n`, `n ≤ d`, summing to `1`, the
mixture `∑ n, w n * uStatistic n e` is admissible. It includes the product, the arithmetic mean
and the constant `1`. -/
theorem isAdmissibleIEMerging_sum_mul_uStatistic {d : ℕ} (hd : d ≤ Fintype.card ι)
    {w : Fin (d + 1) → ℝ≥0∞} (hw : ∑ n, w n = 1) :
    IsAdmissibleIEMerging fun e : ι → ℝ≥0∞ ↦ ∑ n, w n * uStatistic n e := by
  have h := isPreciseIEMerging_tsum_mul (F := fun (n : Fin (d + 1)) ↦ uStatistic (ι := ι) n)
    (by rwa [tsum_fintype]) fun n ↦ isPreciseIEMerging_uStatistic (n.is_le.trans hd)
  simp only [tsum_fintype] at h
  exact h.isAdmissibleIEMerging

end UStatistic

end ProbabilityTheory
