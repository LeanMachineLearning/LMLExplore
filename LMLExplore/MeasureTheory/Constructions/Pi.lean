/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.Algebra.BigOperators.Field
import LMLExplore.Algebra.BigOperators.Group.Finset.Piecewise
import LMLExplore.Algebra.Order.BigOperators.Ring.Finset
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import LMLExplore.MeasureTheory.MeasurableSpace.Embedding
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import all Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measures on products: monotonicity, laws of coordinatewise images, determining sets, restricted
factors, mixtures, bounds by lines and on boxes, binds, blocks and random maps

The product `Measure.pi μ` is the largest measure that gives to every measurable box at most the
product of the masses of its sides (`MeasureTheory.Measure.le_pi_iff`). So, for any measures,
σ-finite or not, it is monotone in its factors, it is `0` if one factor is, the product of the
multiples `c i • μ i` by finite constants is `∏ i, c i` times the product of the `μ i`,
reindexing the coordinates reindexes the factors, and the image of the product by measurable
embeddings of the coordinates is the product of the images. In particular, if each `μ i` with
density `f i` lies below a finite `ν i`, the product `Measure.pi μ` with density
`x ↦ ∏ i, f i (x i)` lies below `Measure.pi ν`.

The mass of a point under a product of finite measures is the product of the real masses of its
coordinates, as an extended nonnegative real. The law of two coordinates `i ≠ j` under a product of
σ-finite measures is the product of `μ i` and `μ j`, times the masses of the other factors.

Under the product measure `Measure.pi μ`, the law of a function `f` of the coordinatewise images
`X i (y i)` is the law of `f` under the product of the laws of the `X i`. For example, the law of
the empirical mean of a statistic `X` of independent samples of `P` is the law of the empirical
mean of independent samples of the law of `X`.

Restricting every factor of a product of copies of `μ` to a set `B` of finite positive measure
gives the product of the conditional measures `μ[|B]`, scaled by `μ(B)` to the number of factors.

The product of finite mixtures `∑ k, w i k • μ i k` of measures is the mixture, over the choices
`σ` of one component for each coordinate, of the products `Measure.pi fun i ↦ μ i (σ i)`, with
weights `∏ i, w i (σ i)`; in particular the product of copies of a finite mixture
`∑ k, w k • R k` is the mixture of the products `Measure.pi (fun i ↦ R (e i))` over the
assignments `e : ι → κ`, with weights `∏ i, w (e i)`. Expanding the product of copies of
`Q + t • B` this way makes its integrals polynomials in `t`, which is how equal integrals under
the products of copies of the convex combinations of finitely many measures `P i` transfer to
every probability measure `Q` with `Q + ∑ i, b i • P i = ∑ i, c i • P i`.
This polarization argument is the proof of [EVR26, Note 03, Theorem 1], and the lemmas are
adapted from `EValuesResearch/Results/TestMartingaleConverse.lean` (commit `6f05c5f`) in the
paper project `RemyDegenne/evalues_research`.

For any measures, σ-finite or not, the product of the sums `μ i + ν i` is at least the product of
the `μ i` plus, for every `i`, the product of the `μ j` in which the factor `μ i` is replaced by
`ν i`, and the same holds with weights for the mixtures `s i • μ i + t i • ν i`. Under a product of
σ-finite measures, the set of the points with at most one coordinate `x i` in a set `C i` has at
most the mass of the points with no such coordinate plus, for every `i`, that of the points with the
coordinate `i` only. These bounds are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Constructions/Pi.lean` and
`EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` (commit `6db2ef6`) in the paper
project `RemyDegenne/evalues_research`, where the bounds on products of sums are for copies of one
mixture `s • μ + t • ν` and the last one is for the powers of a law on the circle.

Under a product of probability measures, a measurable set whose lines along one coordinate `i`
all have `μ i`-measure at most `c` has product measure at most `c`, by resampling the coordinate
`i` and integrating the measures of the lines.

For finitely many σ-finite measures `P i` and `ρ i` and measurable sets `A i` with `P i (A i) ≤ 1`
(for example for probability measures `P i`), if every measurable subset of `A i` of `ρ i`-measure
at most `θ i` has `P i`-measure at most `η i`, for every `i`, then on the box of the `A i` the
product of the `P i` is at most `∑ i, η i` plus `∏ i, (θ i)⁻¹` times the product of the `ρ i`. This
is the local form, at one scale per factor, of the uniform absolute continuity of products
(`LMLExplore/MeasureTheory/Measure/UniformlyAC.lean`). It is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Constructions/PiSmallSets.lean` (commit `6db2ef6`) in
the paper project `RemyDegenne/evalues_research`, where the `P i` are probability measures, the
`ρ i (A i)` are finite, the `θ i` are finite and nonzero, and the `η i` are equal.

For measurable maps `G i` to finite measures, the product `Measure.pi fun i ↦ G i (x i)` depends
measurably on `x`, and binding a product measure along it gives the product of the binds: an
independent sample from `μ i` followed by independent draws from the `G i (x i)` is an
independent sample from the mixtures. These two lemmas, and the per-coordinate form of
`pi_sum_smul`, are adapted from the helpers `pi_sum_ennreal_smul`, `measurable_pi_comp` and
`lintegral_lintegral_pi_comp` of `EValuesResearch/Results/RateVersusKL.lean` (commit `dd4072f`)
in the paper project `RemyDegenne/evalues_research` (same author), where all the coordinates
share one mixture or one kernel. For measurable maps `κ i` whose values are almost everywhere
finite, `b ↦ Measure.pi fun i ↦ κ i b` is almost everywhere measurable: for a measure `ν` that
charges only finite measures, `ν.bind fun μ ↦ Measure.pi fun _ ↦ μ` is then the mixture of the
powers of the members of `ν` (`Measure.bind` along a map that is not almost everywhere
measurable is `0`). In particular `μ ↦ Measure.pi fun _ ↦ μ` is almost everywhere measurable for
a measure on the measures that charges only finite ones.

A product of finite measures in which one factor is replaced by a finite measure `ν` is the mixture
over `ν` of the products in which this factor is a point mass. The integral of a function is
therefore affine in each factor, with a coefficient that is a measurable function of one point.

A function of the images of the coordinates under measurable maps to finite types is measurable. A
finite product of almost everywhere measurable functions of one coordinate each is almost everywhere
measurable for a product of σ-finite measures.

Countably many measurable sets of finite powers `ι k → α` are determined by countably many
measurable sets of `α`: two finite measures that agree on these have products of copies that agree
on the given sets. The indicators of the given sets factor through the images of the coordinates
under one measurable map to the Cantor space
(`MeasurableSpace.exists_measurable_forall_eq_measurable_comp_piMap`), and the sets of `α` are the
preimages of countably many sets that determine the finite measures on the Cantor space
(`MeasureTheory.exists_seq_measurableSet_ext`). This is the step of [Ram26, proof
of Corollary 3.6] that reduces finite-block events to events of one observation.

The product of `n` copies of the product of `k` copies of a σ-finite measure is the product of
`n * k` copies, through the measurable equivalence `MeasurableEquiv.piFinProdFin` that lists the
blocks one after the other. The equivalence and its measure preservation are adapted from
`blockEquiv` and `map_blockEquiv_pi` of `EValuesResearch/Results/PartitionRate.lean`, used in
`EValuesResearch/Results/Envelopes.lean` (both at commit `83205cb`), in the paper project
`RemyDegenne/evalues_research`, where the measures are probability measures. Likewise, the product
of the products of `m` and of `n` copies of a σ-finite measure is the product of `m + n` copies,
through the measurable equivalence `MeasurableEquiv.piFinAppend` that concatenates two tuples
(`Fin.appendEquiv`); it replaces the splitting `RateComplements.blockSplit` of
`EValuesResearch/Results/RateComplements.lean` (commit `83205cb`) in the same paper project. The
images under one map of the consecutive blocks of `L * n` independent terms are `L` independent
variables; this is adapted from `EValuesResearch/Results/SaturationAux.lean` (commit `83205cb`)
in the same paper project.

On a space with measurable diagonal, two independent observations of a probability measure differ
with positive probability exactly when it is not a point mass; this is adapted from
`Ramdas2026Complete/Ram2026/Example3_11.lean` (commit `e49f1dd`) in the paper project
`RemyDegenne/Ramdas2026Complete`.

## Main definitions

* `MeasurableEquiv.piFinProdFin X n k`: `n` blocks of `k` terms of `X` as one tuple of `n * k`
  terms.
* `MeasurableEquiv.piFinAppend X m n`: a tuple of `m` terms followed by a tuple of `n` terms of
  `X`, as one tuple of `m + n` terms.

## Main statements

* `MeasureTheory.Measure.le_pi_iff`: `T ≤ Measure.pi μ` exactly when
  `T (univ.pi s) ≤ ∏ i, μ i (s i)` for all measurable `s i`.
* `MeasureTheory.Measure.pi_eq_zero`: a product with a zero factor is `0`.
* `MeasureTheory.Measure.pi_singleton_eq_ofReal_prod`: the mass of a point under a product of
  finite measures is `ENNReal.ofReal (∏ i, (μ i).real {x i})`.
* `MeasureTheory.Measure.tendsto_pi_singleton`: if the masses `P k i {x i}` of the coordinates of
  a point tend to those under finite measures `μ i`, the masses `Measure.pi (P k) {x}` tend to
  `Measure.pi μ {x}`.
* `MeasureTheory.Measure.pi_mono`: if `μ i ≤ ν i` for every `i`, then
  `Measure.pi μ ≤ Measure.pi ν`.
* `MeasureTheory.Measure.withDensity_prod_le_pi`: if `(μ i).withDensity (f i) ≤ ν i` for every
  `i`, then `(Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) ≤ Measure.pi ν`.
* `MeasureTheory.Measure.map_pi_comp_eq_map_pi_map`:
  `(Measure.pi μ).map (fun y ↦ f fun i ↦ X i (y i)) = (Measure.pi fun i ↦ (μ i).map (X i)).map f`.
* `MeasureTheory.Measure.exists_seq_measurableSet_pi_apply_eq`: countably many measurable sets of
  finite powers of `α` are determined by countably many measurable sets of `α`, for products of
  copies of finite measures.
* `MeasureTheory.Measure.pi_restrict_eq_pow_smul_pi_cond`:
  `Measure.pi (fun _ ↦ μ.restrict B) = μ B ^ card ι • Measure.pi (fun _ ↦ μ[|B])`.
* `MeasureTheory.Measure.pi_cond`:
  `Measure.pi (fun i ↦ (μ i)[|B i]) = (Measure.pi μ)[|univ.pi B]`.
* `MeasureTheory.Measure.pi_smul`:
  `Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ` for finite constants `c i`.
* `MeasureTheory.Measure.prod_smul_pi_le`:
  `(∏ i, c i) • Measure.pi μ ≤ Measure.pi (fun i ↦ c i • μ i)` for all constants `c i`.
* `MeasureTheory.Measure.pi_const_smul`:
  `Measure.pi (fun _ ↦ s • ν) = s ^ card ι • Measure.pi (fun _ ↦ ν)`.
* `MeasureTheory.Measure.pi_comap_piMap`, `MeasureTheory.Measure.pi_map_piMap`: the restriction and
  the image of a product along measurable embeddings of the coordinates are the products of the
  restrictions and of the images, for any measures.
* `MeasureTheory.measurePreserving_pi_comp_equiv`: for an equivalence `e`, `x ↦ x ∘ e` carries
  `Measure.pi μ` to `Measure.pi fun i ↦ μ (e i)`.
* `MeasureTheory.Measure.pi_map_pi_le`: the image of `Measure.pi μ` by measurable maps `f i` of the
  coordinates is at most `Measure.pi fun i ↦ (μ i).map (f i)`;
  `MeasureTheory.Measure.pi_map_piCongrRight`: for measurable equivalences they are equal.
* `MeasureTheory.Measure.pi_map_eval_prod`: the law of two coordinates.
* `MeasureTheory.Measure.ae_pi_of_forall_ae`: for σ-finite measures `μ i`, if almost every point for
  `μ i` satisfies `p i`, for every `i`, then almost every point `x` of the product satisfies
  `∀ i, p i (x i)`.
* `MeasureTheory.Measure.ae_injective_pi`: almost every point of a product of σ-finite measures
  that give mass `0` to singletons has distinct coordinates.
* `MeasureTheory.Measure.pi_sum_smul`: the product of the finite mixtures `∑ k, w i k • μ i k` is
  `∑ σ, (∏ i, w i (σ i)) • Measure.pi fun i ↦ μ i (σ i)`.
* `MeasureTheory.Measure.lintegral_pi_sum_smul`: the integral of `F` under
  `Measure.pi (fun _ ↦ ∑ k, w k • R k)` is
  `∑ e, (∏ i, w (e i)) * ∫⁻ x, F x ∂Measure.pi (fun i ↦ R (e i))`.
* `MeasureTheory.Measure.pi_add_sum_pi_update_le`:
  `Measure.pi μ + ∑ i, Measure.pi (Function.update μ i (ν i)) ≤ Measure.pi fun i ↦ μ i + ν i`.
* `MeasureTheory.Measure.smul_pi_add_sum_smul_pi_update_le`,
  `MeasureTheory.Measure.mul_pi_le_pi_smul_add_smul`: the same bound for the product of the mixtures
  `s i • μ i + t i • ν i`, with the weights of the terms, and the lower bound that it gives on the
  mass of a set.
* `MeasureTheory.Measure.lintegral_pi_eq_of_add_sum_eq_sum`: if `Q + ∑ i, b i • P i =
  ∑ i, c i • P i`, two functions with equal integrals under the products of copies of every convex
  combination of the `P i`, finite for the first one, have equal integrals under the product of
  copies of `Q`.
* `MeasureTheory.Measure.pi_eval_preimage`: for probability measures, the product measure of the
  cylinder `{y | y i ∈ s}` is `μ i s`, for every set `s`;
  `MeasureTheory.Measure.pi_eval_preimage_le`: for measures that are zero or probability measures,
  it is at most `μ i s`.
* `MeasureTheory.Measure.pi_setOf_forall_le`: for σ-finite measures, `{x | ∀ i, x i ≤ c i}` has
  product measure `∏ i, μ i (Iic (c i))`.
* `MeasureTheory.Measure.pi_setOf_lt_and_forall_ne_le`: for σ-finite measures,
  `{x | z < x j ∧ ∀ i ≠ j, x i ≤ c i}` has product measure `μ j (Ioi z) * ∏ i ≠ j, μ i (Iic (c i))`.
* `MeasureTheory.Measure.pi_setOf_subsingleton_le`: for σ-finite measures, the set of the points `x`
  with `x i ∈ C i` for at most one `i` has product measure at most
  `∏ i, μ i (C i)ᶜ + ∑ i, μ i (C i) * ∏ j ≠ i, μ j (C j)ᶜ`.
* `MeasureTheory.Measure.pi_setOf_exists_mem`: for probability measures and measurable sets `C i`,
  the set of the points `x` with `x i ∈ C i` for at least one `i` has product measure
  `1 - ∏ i, (1 - μ i (C i))`.
* `MeasureTheory.Measure.pi_le_of_forall_measure_update_preimage_le`: under a product of
  probability measures, a measurable set whose lines `{t | update x i t ∈ E}` along one coordinate
  `i` all have `μ i`-measure at most `c` has product measure at most `c`.
* `MeasureTheory.Measure.pi_le_sum_add_prod_inv_mul_pi`: for σ-finite measures and
  measurable sets `A i` with `P i (A i) ≤ 1`, if the measurable subsets of `A i` of `ρ i`-measure at
  most `θ i` have `P i`-measure at most `η i`, then
  `Measure.pi P B ≤ ∑ i, η i + (∏ i, (θ i)⁻¹) * Measure.pi ρ B` for every `B ⊆ univ.pi A`.
* `MeasureTheory.Measure.measurable_pi_comp`: `x ↦ Measure.pi fun i ↦ G i (x i)` is measurable.
* `MeasureTheory.Measure.measurable_pi`: `b ↦ Measure.pi fun i ↦ κ i b` is measurable for measurable
  maps `κ i` to finite measures.
* `MeasureTheory.Measure.measurable_pi_setOf_forall_le`: the mass of `{y | ∀ i, y i ≤ c i}` under
  `Measure.pi (F x)` is a measurable function of `x`, for measurable maps `x ↦ F x i` to σ-finite
  measures.
* `MeasureTheory.Measure.aemeasurable_pi`: `b ↦ Measure.pi fun i ↦ κ i b` is almost everywhere
  measurable where the `κ i b` are almost everywhere finite.
* `MeasureTheory.Measure.aemeasurable_pi_self`: `μ ↦ Measure.pi fun _ ↦ μ` is almost everywhere
  measurable for a measure on the measures that charges only finite ones.
* `MeasureTheory.Measure.measurable_prod_measure_singleton`: the mass `∏ i, μ {x i}` of a point
  under the product of copies of `μ` is a measurable function of `μ`.
* `MeasureTheory.Measure.tsum_mul_lintegral_prod_eq`: on a countable space, the integral of `f`
  against a mixture over `ν` of products of copies of finite measures is
  `∑' x, f x * ∫⁻ μ, ∏ i, μ {x i} ∂ν`.
* `MeasureTheory.Measure.pi_setOf_ne_ne_zero_iff`: two independent observations of a probability
  measure differ with positive probability exactly when it is not a point mass.
* `MeasureTheory.Measure.pi_bind_pi`: binding `Measure.pi μ` along
  `x ↦ Measure.pi fun i ↦ G i (x i)` gives `Measure.pi fun i ↦ (μ i).bind (G i)`.
* `MeasureTheory.Measure.measurable_pi_update_dirac`: the product in which the factor `i` is
  replaced by the point mass at `x` depends measurably on `x`.
* `MeasureTheory.Measure.map_update_prod_pi`: for σ-finite measures `μ j`, an s-finite measure `ν`
  and a measurable map `g` whose law under `(μ i).prod ν` is σ-finite, replacing the coordinate
  `x i` of `x` by `g (x i, y)`, for `(x, y)` of law `(Measure.pi μ).prod ν`, replaces the factor
  `μ i` by the law of `g` under `(μ i).prod ν`.
* `MeasureTheory.Measure.lintegral_lintegral_pi_update_dirac`: **Tonelli's theorem at one factor**:
  integrating over `x` under `ν` the integral of `f` under the product with factor `i` the point
  mass at `x` gives the integral of `f` under the product with factor `i` equal to `ν`.
* `MeasureTheory.lintegral_pi_unique`: the integral of `f` under the product of one copy of `μ` is
  `∫⁻ x, f (fun _ ↦ x) ∂μ`, for every function `f`.
* `MeasureTheory.measurable_pi_comp_of_finite`: `fun e ↦ g fun i ↦ φ i (e i)` is measurable for
  measurable maps `φ i` to finite types.
* `MeasureTheory.aemeasurable_prod_comp_eval`: `x ↦ ∏ i ∈ s, f i (x i)` is almost everywhere
  measurable for `Measure.pi μ`, when the measures `μ i` are σ-finite and `f i` is almost everywhere
  measurable for `μ i`, for every `i ∈ s`.
* `MeasureTheory.measurePreserving_piFinProdFin`: `MeasurableEquiv.piFinProdFin` carries the
  product of `n` copies of the product of `k` copies of `μ` to the product of `n * k` copies.
* `MeasureTheory.measurePreserving_piFinAppend`: `MeasurableEquiv.piFinAppend` carries the product
  of the products of `m` and of `n` copies of `μ` to the product of `m + n` copies.
* `MeasureTheory.measurePreserving_finSuccProd`: `MeasurableEquiv.finSuccProd` carries the product
  of `n + 1` copies of a σ-finite measure `μ` to the product of the product of `n` copies and `μ`.
* `MeasureTheory.measure_piFinAppend_image_prod`: the product of `m + n` copies of `μ` gives to the
  concatenations of the points of `A` and of `B` the product of the masses of `A` and `B`.
* `MeasureTheory.map_pi_finProdFin_blocks`: the images under `f` of the consecutive blocks of `n`
  terms among `L * n` independent terms of law `μ` are `L` independent variables.
* `MeasureTheory.ae_pi_map_apply_eq_zero`: a null set of tuples has mass `0` for the power of almost
  every image of a finite measure that gives mass `0` to singletons by a jointly measurable random
  map, if the joint laws of its values at distinct points are absolutely continuous.

## Implementation notes

Mathlib does not expose the definition of `Measure.pi`, and states its characterization for σ-finite
measures only. The proof of `MeasureTheory.Measure.le_pi_iff` needs the definition, through
`import all`; the other results use `le_pi_iff` or the public lemmas of Mathlib.

`MeasureTheory.Measure.pi_comap_piMap` is adapted from `MeasurableEmbedding.map_pi_comap` in
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/MeasurableEmbedding.lean` of the paper project
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for the powers of a finite measure.
`MeasureTheory.ae_pi_map_apply_eq_zero` is adapted from `ae_pi_map_randomDyadicMap_eq_zero` in
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/RandomDyadicMap.lean` of the same project at
the same commit, stated there for one random map of `ℝ` and the Lebesgue measure.
`MeasureTheory.Measure.map_update_prod_pi` generalizes `Measure.map_add_single_prod_pi` in
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/Pi.lean` of the same project at
the same commit, stated there for the sum with an independent variable.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 03, *Converse of the power-one theorem for test martingales*,
  Theorem 1.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {Ω 𝓨 : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
  [∀ i, MeasurableSpace (𝓨 i)] {β : Type*} {mβ : MeasurableSpace β}

/-! ### Products of any measures -/

/-- **The product measure is the largest measure below the products of the masses of the sides of
the boxes**: `T ≤ Measure.pi μ` exactly when `T` gives to every measurable box at most the product
of the masses of its sides. The measures `μ i` need not be σ-finite. -/
lemma le_pi_iff {μ : ∀ i, Measure (Ω i)} {T : Measure (∀ i, Ω i)} :
    T ≤ Measure.pi μ ↔ ∀ s : ∀ i, Set (Ω i), (∀ i, MeasurableSet (s i)) →
      T (Set.univ.pi s) ≤ ∏ i, μ i (s i) := by
  -- `Measure.pi μ` is the measure of the largest outer measure below the masses of the boxes
  refine ⟨fun h s hs ↦ (h _).trans ?_, fun h ↦ Measure.le_iff.2 fun B hB ↦ ?_⟩
  · rw [Measure.pi, toMeasure_apply _ _ (.univ_pi hs)]
    exact OuterMeasure.pi_pi_le _ s
  · rw [Measure.pi, toMeasure_apply _ _ hB]
    refine (OuterMeasure.le_pi (n := T.toOuterMeasure)).2 (fun s _ ↦ ?_) B
    calc T (Set.univ.pi s) ≤ T (Set.univ.pi fun i ↦ toMeasurable (μ i) (s i)) := by
          gcongr with i
          exact subset_toMeasurable _ _
    _ ≤ ∏ i, μ i (toMeasurable (μ i) (s i)) := h _ fun i ↦ measurableSet_toMeasurable _ _
    _ = ∏ i, μ i (s i) := by simp only [measure_toMeasurable]

/-- The mass of a measurable box under a product of measures, σ-finite or not, is at most the
product of the masses of its sides. For σ-finite measures it is an equality,
`MeasureTheory.Measure.pi_pi`. -/
lemma pi_pi_le (μ : ∀ i, Measure (Ω i)) {s : ∀ i, Set (Ω i)} (hs : ∀ i, MeasurableSet (s i)) :
    Measure.pi μ (Set.univ.pi s) ≤ ∏ i, μ i (s i) :=
  le_pi_iff.1 le_rfl s hs

/-- A product of measures with a zero factor is `0`. -/
lemma pi_eq_zero {μ : ∀ i, Measure (Ω i)} {i : ι} (h : μ i = 0) : Measure.pi μ = 0 := by
  rw [← measure_univ_eq_zero, ← nonpos_iff_eq_zero, ← Set.pi_univ]
  exact (pi_pi_le μ fun _ ↦ .univ).trans_eq (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))

/-- **Monotonicity of the product measure.** The product of measures is monotone in its factors: if
`μ i ≤ ν i` for every `i`, then `Measure.pi μ ≤ Measure.pi ν`. -/
@[gcongr]
lemma pi_mono {μ ν : ∀ i, Measure (Ω i)} (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν :=
  le_pi_iff.2 fun s hs ↦ (pi_pi_le μ hs).trans (Finset.prod_le_prod fun i _ ↦ h i (s i))

/-- The product of the multiples `c i • μ i` is at least `∏ i, c i` times the product of the `μ i`.
For finite constants it is an equality, `MeasureTheory.Measure.pi_smul`. -/
lemma prod_smul_pi_le (c : ι → ℝ≥0∞) (μ : ∀ i, Measure (Ω i)) :
    (∏ i, c i) • Measure.pi μ ≤ Measure.pi fun i ↦ c i • μ i := le_pi_iff.2 fun s hs ↦ by
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  gcongr
  exact pi_pi_le μ hs

/-- The product of the multiples `c i • μ i` by finite constants is `∏ i, c i` times the product of
the `μ i`. -/
lemma pi_smul {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) (μ : ∀ i, Measure (Ω i)) :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  by_cases h0 : ∃ i, c i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [pi_eq_zero (i := i) (by simp [hi]), Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_smul]
  simp only [not_exists] at h0
  refine le_antisymm ?_ (prod_smul_pi_le c μ)
  -- the other inequality is the same inequality for the inverses of the constants
  have h := prod_smul_pi_le (fun i ↦ (c i)⁻¹) fun i ↦ c i • μ i
  simp only [smul_smul, ENNReal.inv_mul_cancel (h0 _) (hc _), one_smul] at h
  calc Measure.pi (fun i ↦ c i • μ i)
  _ = (∏ i, c i) • (∏ i, (c i)⁻¹) • Measure.pi fun i ↦ c i • μ i := by
    rw [smul_smul, ← Finset.prod_mul_distrib]
    simp [ENNReal.mul_inv_cancel (h0 _) (hc _)]
  _ ≤ (∏ i, c i) • Measure.pi μ := by gcongr

/-- The product of copies of a multiple `s • ν` is `s ^ card ι` times the product of copies of
`ν`. -/
lemma pi_const_smul {α : Type*} {mα : MeasurableSpace α} (ν : Measure α) (s : ℝ≥0) :
    Measure.pi (fun _ : ι ↦ s • ν) = s ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ ν) := by
  simp_rw [ENNReal.smul_def, pi_smul (fun _ ↦ ENNReal.coe_ne_top) (fun _ ↦ ν), Finset.prod_const,
    Finset.card_univ, ENNReal.coe_pow]

/-- The image of a product of measures, σ-finite or not, by measurable maps of the coordinates is at
most the product of the images. If the images are σ-finite it is an equality,
`MeasureTheory.Measure.pi_map_pi`. -/
lemma pi_map_pi_le (μ : ∀ i, Measure (Ω i)) {f : ∀ i, Ω i → 𝓨 i} (hf : ∀ i, Measurable (f i)) :
    (Measure.pi μ).map (fun x i ↦ f i (x i)) ≤ Measure.pi fun i ↦ (μ i).map (f i) := by
  refine le_pi_iff.2 fun s hs ↦ ?_
  have h : (fun (x : ∀ i, Ω i) i ↦ f i (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ f i ⁻¹' s i := by
    ext x
    simp
  rw [map_apply (by fun_prop) (.univ_pi hs), h]
  refine (pi_pi_le μ fun i ↦ hf i (hs i)).trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [map_apply (hf i) (hs i)]

/-- **The restriction of a product along measurable embeddings** of the coordinates is the product
of the restrictions. The measures need not be σ-finite. -/
lemma pi_comap_piMap (μ : ∀ i, Measure (𝓨 i)) {f : ∀ i, Ω i → 𝓨 i}
    (hf : ∀ i, MeasurableEmbedding (f i)) :
    (Measure.pi μ).comap (Pi.map f) = Measure.pi fun i ↦ (μ i).comap (f i) := by
  have hF := measurableEmbedding_piMap hf
  refine le_antisymm (le_pi_iff.2 fun s hs ↦ ?_) ?_
  · rw [hF.comap_apply, Set.piMap_image_univ_pi]
    simp_rw [(hf _).comap_apply]
    exact pi_pi_le μ fun i ↦ (hf i).measurableSet_image.2 (hs i)
  -- the other inequality, for the images by the embedding
  have h : (Measure.pi fun i ↦ (μ i).comap (f i)).map (Pi.map f) ≤ Measure.pi μ :=
    (pi_map_pi_le _ fun i ↦ (hf i).measurable).trans
      (pi_mono fun i ↦ ((hf i).map_comap (μ i)).trans_le restrict_le_self)
  refine Measure.le_iff'.2 fun t ↦ ?_
  simpa only [hF.map_apply, Set.preimage_image_eq _ hF.injective, hF.comap_apply] using
    h (Pi.map f '' t)

/-- **The image of a product by measurable embeddings** of the coordinates is the product of the
images. The measures need not be σ-finite. -/
lemma pi_map_piMap (μ : ∀ i, Measure (Ω i)) {f : ∀ i, Ω i → 𝓨 i}
    (hf : ∀ i, MeasurableEmbedding (f i)) :
    (Measure.pi μ).map (Pi.map f) = Measure.pi fun i ↦ (μ i).map (f i) := by
  classical
  -- the product of the images is carried by the range of the embedding
  have h_range : ∀ᵐ x ∂Measure.pi fun i ↦ (μ i).map (f i), x ∈ Set.range (Pi.map f) := by
    simp_rw [Set.range_piMap, Set.mem_univ_pi]
    refine ae_all_iff.2 fun i ↦ ?_
    have h_box : {x : ∀ i, 𝓨 i | x i ∉ Set.range (f i)} =
        Set.univ.pi (Function.update (fun _ ↦ Set.univ) i (Set.range (f i))ᶜ) := by
      rw [← Set.eval_preimage]
      ext x
      simp
    rw [ae_iff, h_box, ← nonpos_iff_eq_zero]
    refine (pi_pi_le _ fun j ↦ ?_).trans_eq (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    · rcases eq_or_ne j i with rfl | hj
      · simpa using (hf j).measurableSet_range
      · simp [hj]
    · simp [(hf i).map_apply]
  rw [← restrict_eq_self_of_ae_mem h_range, ← (measurableEmbedding_piMap hf).map_comap,
    pi_comap_piMap _ hf]
  simp_rw [(hf _).comap_map]

/-- **The image of a product by measurable equivalences** of the coordinates is the product of the
images. The measures need not be σ-finite. -/
lemma pi_map_piCongrRight (μ : ∀ i, Measure (Ω i)) (e : ∀ i, Ω i ≃ᵐ 𝓨 i) :
    (Measure.pi μ).map (MeasurableEquiv.piCongrRight e) =
      Measure.pi fun i ↦ (μ i).map (e i) := by
  rw [MeasurableEquiv.coe_piCongrRight]
  exact pi_map_piMap μ fun i ↦ (e i).measurableEmbedding

/-- **Reindexing a product measure.** For an equivalence `e`, the map `x ↦ x ∘ e` carries the
product of the `μ i` to the product of the `μ (e i)`. For σ-finite measures, this is the inverse of
`MeasureTheory.measurePreserving_piCongrLeft`. -/
lemma _root_.MeasureTheory.measurePreserving_pi_comp_equiv {ι' : Type*} [Fintype ι']
    (μ : ∀ i, Measure (Ω i)) (e : ι' ≃ ι) :
    MeasurePreserving (fun (x : ∀ i, Ω i) i ↦ x (e i)) (Measure.pi μ)
      (Measure.pi fun i ↦ μ (e i)) := by
  have hm : Measurable fun (x : ∀ i, Ω i) i ↦ x (e i) := by fun_prop
  refine ⟨hm, le_antisymm (le_pi_iff.2 fun s hs ↦ ?_) ?_⟩
  · have h : (fun (x : ∀ i, Ω i) i ↦ x (e i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (e.piCongrLeft (fun i ↦ Set (Ω i)) s) := by
      ext x
      simp [e.surjective.forall]
    rw [map_apply hm (.univ_pi hs), h]
    refine (pi_pi_le μ (e.surjective.forall.2 fun i ↦ ?_)).trans_eq ?_
    · simpa using hs i
    · simp [← e.prod_comp]
  -- the same inequality for the inverse map
  have h : (Measure.pi fun i ↦ μ (e i)).map (MeasurableEquiv.piCongrLeft Ω e) ≤ Measure.pi μ := by
    refine le_pi_iff.2 fun s hs ↦ ?_
    have h : MeasurableEquiv.piCongrLeft Ω e ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ s (e i) := by
      ext x
      simp [e.surjective.forall, MeasurableEquiv.coe_piCongrLeft]
    rw [MeasurableEquiv.map_apply, h]
    exact (pi_pi_le _ fun i ↦ hs (e i)).trans_eq (e.prod_comp fun i ↦ μ i (s i))
  have h_id : (fun (x : ∀ i, Ω i) i ↦ x (e i)) ∘ MeasurableEquiv.piCongrLeft Ω e = id := by
    ext x i
    simp [MeasurableEquiv.coe_piCongrLeft]
  simpa only [map_map hm (MeasurableEquiv.measurable _), h_id, map_id] using map_mono h hm

/-! ### Points, coordinates and densities -/

/-- **The law of two coordinates of a product measure** is the product of their factors, times the
masses of the other factors. -/
lemma pi_map_eval_prod [DecidableEq ι] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)] {i j : ι}
    (hij : i ≠ j) :
    (Measure.pi μ).map (fun x ↦ (x i, x j)) =
      (∏ k ∈ (Finset.univ.erase i).erase j, μ k Set.univ) • (μ i).prod (μ j) := by
  -- the coordinates of `{i, j}` are independent of the other ones
  let p : ι → Prop := fun k ↦ k = i ∨ k = j
  let i' : {k // p k} := ⟨i, .inl rfl⟩
  let j' : {k // p k} := ⟨j, .inr rfl⟩
  have hij' : i' ≠ j' := fun h ↦ hij (congrArg Subtype.val h)
  have hp (k : {k // p k}) : k = i' ∨ k = j' := k.property.imp Subtype.ext Subtype.ext
  have hf : Measurable fun x : ∀ k : {k // p k}, Ω k ↦ (x i', x j') := by fun_prop
  -- the law of two coordinates when there is no other one
  have h_pair : (Measure.pi fun k : {k // p k} ↦ μ k).map (fun x ↦ (x i', x j')) =
      (μ i).prod (μ j) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have h : (fun x : ∀ k : {k // p k}, Ω k ↦ (x i', x j')) ⁻¹' s ×ˢ t = Set.univ.pi
        (Function.update (Function.update (fun _ ↦ Set.univ) i' s) j' t) := by
      ext x
      refine ⟨fun hx k _ ↦ ?_, fun hx ↦ ⟨by simpa [hij'] using hx i', by simpa using hx j'⟩⟩
      rcases hp k with rfl | rfl
      · simpa [hij'] using hx.1
      · simpa using hx.2
    rw [map_apply hf (hs.prod ht), h, pi_pi, Fintype.prod_eq_mul i' j' hij' fun k hk ↦
      ((hp k).elim hk.1 hk.2).elim]
    simp [hij', i', j']
  have h_prod : ∏ k : {k // ¬p k}, μ k Set.univ =
      ∏ k ∈ (Finset.univ.erase i).erase j, μ k Set.univ :=
    (Finset.prod_subtype _ (fun k ↦ by simp [p, and_comm]) fun k ↦ μ k Set.univ).symm
  have h_comp : (fun x : ∀ k, Ω k ↦ (x i, x j)) = (fun x : ∀ k : {k // p k}, Ω k ↦ (x i', x j')) ∘
      Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd Ω p := by
    -- by definition, the first component of `piEquivPiSubtypeProd Ω p x` is `fun k ↦ x k`
    funext x
    rfl
  rw [h_comp, ← map_map hf (measurable_fst.comp (MeasurableEquiv.measurable _)),
    ← map_map measurable_fst (MeasurableEquiv.measurable _),
    (measurePreserving_piEquivPiSubtypeProd μ p).map_eq, map_fst_prod]
  rw [Measure.map_smul _ hf.aemeasurable, h_pair, pi_univ, h_prod]

/-- If, for every `i`, almost every point for the σ-finite measure `μ i` satisfies `p i`, then for
almost every point `x` of the product, every coordinate `x i` satisfies `p i`. -/
lemma ae_pi_of_forall_ae {μ : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (μ i)] {p : ∀ i, Ω i → Prop}
    (h : ∀ i, ∀ᵐ x ∂μ i, p i x) : ∀ᵐ x ∂Measure.pi μ, ∀ i, p i (x i) :=
  ae_all_iff.2 fun i ↦ tendsto_eval_ae_ae.eventually (h i)

/-- **Almost every tuple has distinct coordinates** under a product of σ-finite measures that give
mass `0` to singletons, on a space with measurable diagonal. -/
lemma ae_injective_pi {α : Type*} [MeasurableSpace α] [MeasurableEq α] (μ : ι → Measure α)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ x ∂Measure.pi μ, Function.Injective x := by
  classical
  have hdiag : MeasurableSet {p : α × α | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  simp only [Function.Injective, ae_all_iff]
  intro i j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ ↦ hij
  have h : (Measure.pi μ).map (fun x ↦ (x i, x j)) {p | p.1 = p.2} = 0 := by
    have h0 : ((μ i).prod (μ j)) {p | p.1 = p.2} = 0 := by simp [Measure.prod_apply hdiag]
    rw [pi_map_eval_prod μ hij, smul_apply, h0, smul_zero]
  rw [map_apply (by fun_prop) hdiag] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx hxij
  exact absurd hxij hx

/-- The mass of a point under a product of finite measures, as the product of the real masses of
its coordinates. -/
lemma pi_singleton_eq_ofReal_prod (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (x : ∀ i, Ω i) : Measure.pi μ {x} = ENNReal.ofReal (∏ i, (μ i).real {x i}) := by
  rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
  simp

open Filter Topology in
/-- If, along a filter, the masses of the coordinates of a point `x` under the factors `P k i`
converge to those under finite measures `μ i`, the masses of `x` under the products
`Measure.pi (P k)` converge to its mass under `Measure.pi μ`. -/
lemma tendsto_pi_singleton {γ : Type*} {l : Filter γ} {P : γ → ∀ i, Measure (Ω i)}
    [∀ k i, SigmaFinite (P k i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    (x : ∀ i, Ω i) (h : ∀ i, Tendsto (fun k ↦ P k i {x i}) l (𝓝 (μ i {x i}))) :
    Tendsto (fun k ↦ Measure.pi (P k) {x}) l (𝓝 (Measure.pi μ {x})) := by
  simp_rw [Measure.pi_singleton]
  exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ ↦ h i) fun i _ ↦ measure_ne_top _ _

/-- **Domination of a product by a product density.** If each `μ i` with density `f i` lies below
a finite measure `ν i`, then `Measure.pi μ` with the product density `x ↦ ∏ i, f i (x i)` lies
below `Measure.pi ν`. -/
lemma withDensity_prod_le_pi {μ ν : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, IsFiniteMeasure (ν i)] {f : ∀ i, Ω i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (h : ∀ i, (μ i).withDensity (f i) ≤ ν i) :
    (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) ≤ Measure.pi ν := by
  have (i : ι) : IsFiniteMeasure ((μ i).withDensity (f i)) := isFiniteMeasure_of_le (ν i) (h i)
  rw [← TauCeti.pi_withDensity μ hf]
  exact pi_mono h

/-- The law under a product measure of a function `f` of the coordinatewise images `X i (y i)` is
the law of `f` under the product of the laws of the `X i`. -/
lemma map_pi_comp_eq_map_pi_map {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → 𝓨 i}
    [hμ : ∀ i, SigmaFinite ((μ i).map (X i))] (hX : ∀ i, AEMeasurable (X i) (μ i))
    {f : (∀ i, 𝓨 i) → β} (hf : AEMeasurable f (Measure.pi fun i ↦ (μ i).map (X i))) :
    (Measure.pi μ).map (fun y ↦ f fun i ↦ X i (y i)) =
      (Measure.pi fun i ↦ (μ i).map (X i)).map f := by
  have (i : ι) := (hμ i).of_map _ (hX i)
  have hX' : AEMeasurable (fun (y : ∀ i, Ω i) i ↦ X i (y i)) (Measure.pi μ) :=
    .of_eval fun i ↦ (hX i).comp_quasiMeasurePreserving (quasiMeasurePreserving_eval _ i)
  rw [← pi_map_pi hX] at hf ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hf hX']
  rfl

/-- **Countably many sets of one coordinate determine the products on countably many sets.** For
countably many measurable sets `s k` of finite powers `ι k → α`, there are countably many
measurable sets `A j` of `α` such that two finite measures that agree on every `A j` have products
of copies that agree on every `s k`. -/
theorem exists_seq_measurableSet_pi_apply_eq {α : Type*} [MeasurableSpace α] {κ : Type*}
    [Countable κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] {s : ∀ k, Set (ι k → α)}
    (hs : ∀ k, MeasurableSet (s k)) :
    ∃ A : ℕ → Set α, (∀ j, MeasurableSet (A j)) ∧
      ∀ (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν], (∀ j, μ (A j) = ν (A j)) →
        ∀ k, Measure.pi (fun _ : ι k ↦ μ) (s k) = Measure.pi (fun _ : ι k ↦ ν) (s k) := by
  -- the indicators of the `s k` are functions of the images of the coordinates under one map `q`
  -- to the Cantor space
  obtain ⟨q, hq, g, hg, hsg⟩ := MeasurableSpace.exists_measurable_forall_eq_measurable_comp_piMap
    (f := fun k ↦ (s k).indicator (1 : (ι k → α) → ℝ)) fun k ↦ measurable_one.indicator (hs k)
  -- countably many sets `D j` determine the finite measures on the Cantor space
  obtain ⟨D, hD, hDext⟩ := MeasureTheory.exists_seq_measurableSet_ext (α := ℕ → Bool)
  refine ⟨fun j ↦ q ⁻¹' D j, fun j ↦ hq (hD j), fun μ ν _ _ h k ↦ ?_⟩
  -- the laws of `q` under `μ` and `ν` agree on every `D j`, hence everywhere
  have hmap : μ.map q = ν.map q := hDext _ _ fun j ↦ by
    rw [map_apply hq (hD j), map_apply hq (hD j)]
    exact h j
  -- `s k` is the preimage of a measurable set under the coordinatewise map of `q`
  have hqk : Measurable fun (x : ι k → α) i ↦ q (x i) :=
    .of_eval fun i ↦ hq.comp (measurable_pi_apply i)
  have hsk : s k = (fun (x : ι k → α) i ↦ q (x i)) ⁻¹' (g k ⁻¹' {1}) := by
    ext x
    rw [← Set.indicator_eq_one_iff_mem (M₀ := ℝ), hsg k]
    simp
  rw [hsk, ← map_apply hqk (hg k (measurableSet_singleton 1)),
    ← map_apply hqk (hg k (measurableSet_singleton 1)), pi_map_pi fun _ ↦ hq.aemeasurable,
    pi_map_pi fun _ ↦ hq.aemeasurable, hmap]

open ProbabilityTheory in
/-- Restricting every factor of a product of copies of `μ` to a set `B` of finite positive measure
gives the product of the conditional measures `μ[|B]`, scaled by `μ(B) ^ card ι`. -/
lemma pi_restrict_eq_pow_smul_pi_cond {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] {B : Set α} (hB0 : μ B ≠ 0) (hB : μ B ≠ ⊤) :
    Measure.pi (fun _ : ι ↦ μ.restrict B) =
      μ B ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ μ[|B]) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cond_apply' (hs i), Measure.restrict_apply (hs i), ← mul_assoc,
    ENNReal.mul_inv_cancel hB0 hB, one_mul, Set.inter_comm]

open ProbabilityTheory in
/-- The product of the conditional measures `(μ i)[|B i]` on sets `B i` of finite measure is the
product measure conditioned on the box `univ.pi B`. -/
lemma pi_cond {μ : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (μ i)] {B : ∀ i, Set (Ω i)}
    (hB : ∀ i, μ i (B i) ≠ ∞) :
    Measure.pi (fun i ↦ (μ i)[|B i]) = (Measure.pi μ)[|Set.univ.pi B] := by
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [cond_apply' (.univ_pi hs), cond_apply' (hs _), ← Set.pi_inter_distrib, Measure.pi_pi,
    ENNReal.prod_inv_distrib fun i _ j _ _ ↦ .inr (hB j), Finset.prod_mul_distrib]

/-- **Products of finite mixtures.** The product of the finite mixtures `∑ k, w i k • μ i k` is the
mixture of the products `Measure.pi fun i ↦ μ i (σ i)` over the choices `σ` of a component for
each coordinate, with weights `∏ i, w i (σ i)`. -/
lemma pi_sum_smul [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] (w : ∀ i, κ i → ℝ≥0∞)
    (μ : ∀ i, κ i → Measure (Ω i)) [∀ i, SigmaFinite (∑ k, w i k • μ i k)]
    [∀ i k, SigmaFinite (μ i k)] :
    Measure.pi (fun i ↦ ∑ k, w i k • μ i k) =
      ∑ σ : ∀ i, κ i, (∏ i, w i (σ i)) • Measure.pi fun i ↦ μ i (σ i) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, Measure.pi_pi, Fintype.prod_sum,
    ← Finset.prod_mul_distrib]

/-- The integral under the product of copies of a finite mixture `∑ k, w k • R k` of finite
measures is a polynomial in the weights: the sum over the assignments `e : ι → κ` of
`∏ i, w (e i)` times the integral under `Measure.pi (fun i ↦ R (e i))`. -/
lemma lintegral_pi_sum_smul [DecidableEq ι] {α κ : Type*} {mα : MeasurableSpace α} [Fintype κ]
    {R : κ → Measure α} [∀ k, IsFiniteMeasure (R k)] (w : κ → ℝ≥0) (F : (ι → α) → ℝ≥0∞) :
    ∫⁻ x, F x ∂Measure.pi (fun _ : ι ↦ ∑ k, w k • R k) =
      ∑ e : ι → κ, (∏ i, (w (e i) : ℝ≥0∞)) * ∫⁻ x, F x ∂Measure.pi (fun i ↦ R (e i)) := by
  have (k : κ) : IsFiniteMeasure ((w k : ℝ≥0∞) • R k) := by
    rw [← ENNReal.smul_def]
    infer_instance
  simp_rw [ENNReal.smul_def]
  rw [pi_sum_smul (fun _ k ↦ (w k : ℝ≥0∞)) (fun _ ↦ R)]
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]

/-- The product of the masses `μ j (s j)`, with the measure `μ i` replaced by `ρ`, is the mass
`ρ (s i)` times the product of the masses `μ j (s j)` for `j ≠ i`. -/
lemma prod_update_apply [DecidableEq ι] (μ : ∀ i, Measure (Ω i)) (i : ι) (ρ : Measure (Ω i))
    (s : ∀ i, Set (Ω i)) :
    ∏ j, Function.update μ i ρ j (s j) = ρ (s i) * ∏ j ∈ Finset.univ.erase i, μ j (s j) :=
  Finset.prod_apply_update_of_mem (Finset.mem_univ i) (fun j (m : Measure (Ω j)) ↦ m (s j)) μ ρ

/-- **Terms with at most one factor `ν i` of a product of sums.** The product of the measures
`μ i + ν i` is at least the product of the `μ i` plus, for every `i`, the product of the `μ j` in
which the factor `μ i` is replaced by `ν i`. The measures need not be σ-finite. -/
lemma pi_add_sum_pi_update_le [DecidableEq ι] (μ ν : ∀ i, Measure (Ω i)) :
    Measure.pi μ + ∑ i, Measure.pi (Function.update μ i (ν i)) ≤
      Measure.pi fun i ↦ μ i + ν i := by
  refine le_pi_iff.2 fun s hs ↦ ?_
  simp only [add_apply, _root_.sum_apply]
  calc Measure.pi μ (Set.univ.pi s) + ∑ i, Measure.pi (Function.update μ i (ν i)) (Set.univ.pi s)
  _ ≤ ∏ i, μ i (s i) + ∑ i, ∏ j, Function.update μ i (ν i) j (s j) := by
    gcongr <;> exact pi_pi_le _ hs
  _ = ∏ i, μ i (s i) + ∑ i, ν i (s i) * ∏ j ∈ Finset.univ.erase i, μ j (s j) := by
    simp_rw [prod_update_apply]
  _ ≤ ∏ i, (μ i (s i) + ν i (s i)) := Finset.prod_add_sum_mul_prod_erase_le_prod_add _ _ _

/-- **Terms with at most one factor `ν i` of a product of mixtures.** The product of the measures
`s i • μ i + t i • ν i` is at least the sum of the terms of its expansion with at most one factor
`ν i`: `∏ i, s i` times the product of the `μ i` plus, for every `i`, `t i * ∏ j ≠ i, s j` times the
product of the `μ j` in which the factor `μ i` is replaced by `ν i`. The measures need not be
σ-finite, nor the weights finite. -/
lemma smul_pi_add_sum_smul_pi_update_le [DecidableEq ι] (s t : ι → ℝ≥0∞)
    (μ ν : ∀ i, Measure (Ω i)) :
    (∏ i, s i) • Measure.pi μ + ∑ i, (t i * ∏ j ∈ Finset.univ.erase i, s j) •
        Measure.pi (Function.update μ i (ν i)) ≤
      Measure.pi fun i ↦ s i • μ i + t i • ν i := by
  refine le_trans ?_ (pi_add_sum_pi_update_le (fun i ↦ s i • μ i) fun i ↦ t i • ν i)
  gcongr with i
  · exact prod_smul_pi_le s μ
  -- the weights of the product with the factor `i` replaced are the `s j`, with `t i` at `i`
  have hw : t i * ∏ j ∈ Finset.univ.erase i, s j = ∏ j, Function.update s i (t i) j := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  have hμ : Function.update (fun j ↦ s j • μ j) i (t i • ν i) =
      fun j ↦ Function.update s i (t i) j • Function.update μ i (ν i) j := by
    ext1 j
    exact (Function.apply_update₂ (fun _ (a : ℝ≥0∞) (ρ : Measure _) ↦ a • ρ) _ _ i _ _ j).symm
  rw [hw, hμ]
  exact prod_smul_pi_le _ _

/-- If the products of the `μ i` with one factor `μ i` replaced by `ν i` give to a set `A` at least
`c` times its mass under the product of the `μ i`, with `c ≤ 1`, then the product of the measures
`s i • μ i + t i • ν i` gives to `A` at least `c * (∏ i, s i + ∑ i, t i * ∏ j ≠ i, s j)` times this
mass. -/
lemma mul_pi_le_pi_smul_add_smul [DecidableEq ι] (s t : ι → ℝ≥0∞) {μ ν : ∀ i, Measure (Ω i)}
    {c : ℝ≥0∞} (hc : c ≤ 1) {A : Set (∀ i, Ω i)}
    (h : ∀ i, c * Measure.pi μ A ≤ Measure.pi (Function.update μ i (ν i)) A) :
    c * (∏ i, s i + ∑ i, t i * ∏ j ∈ Finset.univ.erase i, s j) * Measure.pi μ A ≤
      Measure.pi (fun i ↦ s i • μ i + t i • ν i) A := by
  refine le_trans ?_ (smul_pi_add_sum_smul_pi_update_le s t μ ν A)
  simp only [add_apply, smul_apply, _root_.sum_apply, smul_eq_mul]
  calc c * (∏ i, s i + ∑ i, t i * ∏ j ∈ Finset.univ.erase i, s j) * Measure.pi μ A
  _ = (∏ i, s i) * (c * Measure.pi μ A) +
      ∑ i, (t i * ∏ j ∈ Finset.univ.erase i, s j) * (c * Measure.pi μ A) := by
    rw [← Finset.sum_mul]
    ring
  _ ≤ (∏ i, s i) * Measure.pi μ A + ∑ i, (t i * ∏ j ∈ Finset.univ.erase i, s j) *
      Measure.pi (Function.update μ i (ν i)) A := by
    gcongr with i
    · exact mul_le_of_le_one_left' hc
    · exact h i

/-- **Identity theorem for the polynomials of the polarization.** Two families `a` and `a'` of
finite coefficients indexed by `ι → Bool` whose polynomials
`t ↦ ∑ e, (∏ i, bif e i then t else 1) * a e` agree for every `t > 1` agree for every `t ≥ 0`. -/
private lemma sum_prod_bif_mul_eq_of_one_lt [DecidableEq ι] {a a' : (ι → Bool) → ℝ≥0∞}
    (ha : ∀ e, a e ≠ ∞) (ha' : ∀ e, a' e ≠ ∞)
    (h : ∀ t : ℝ≥0, 1 < t → ∑ e, (∏ i, ((bif e i then t else 1 : ℝ≥0) : ℝ≥0∞)) * a e =
      ∑ e, (∏ i, ((bif e i then t else 1 : ℝ≥0) : ℝ≥0∞)) * a' e) (t : ℝ≥0) :
    ∑ e, (∏ i, ((bif e i then t else 1 : ℝ≥0) : ℝ≥0∞)) * a e =
      ∑ e, (∏ i, ((bif e i then t else 1 : ℝ≥0) : ℝ≥0∞)) * a' e := by
  have hfin (c : (ι → Bool) → ℝ≥0∞) (hc : ∀ e, c e ≠ ∞) (t : ℝ≥0) (e : ι → Bool) :
      (∏ i, ((bif e i then t else 1 : ℝ≥0) : ℝ≥0∞)) * c e ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top) (hc e)
  -- the real polynomials
  set φ : ((ι → Bool) → ℝ≥0∞) → ℝ → ℝ :=
    fun c x ↦ ∑ e : ι → Bool, (∏ i, bif e i then x else 1) * (c e).toReal
  have hφ_eq (c : (ι → Bool) → ℝ≥0∞) (hc : ∀ e, c e ≠ ∞) (t : ℝ≥0) :
      φ c t = (∑ e, (∏ i, ((bif e i then t else 1 : ℝ≥0) : ℝ≥0∞)) * c e).toReal := by
    rw [ENNReal.toReal_sum fun e _ ↦ hfin c hc t e]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases e i <;> simp
  have han (c : (ι → Bool) → ℝ≥0∞) : AnalyticOnNhd ℝ (φ c) Set.univ := fun x _ ↦
    Finset.analyticAt_fun_sum _ fun e _ ↦ (Finset.analyticAt_fun_prod _ fun i _ ↦ by
      cases e i
      · exact analyticAt_const
      · exact analyticAt_id).mul analyticAt_const
  -- they agree on `(1, ∞)`, hence everywhere
  have hφ : φ a = φ a' := (han a).eq_of_eventuallyEq (han a') (z₀ := 2) <| by
    filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with x hx
    have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ (by linarith)
    have h1 : 1 < x.toNNReal := by
      rw [← NNReal.coe_lt_coe, hx', NNReal.coe_one]
      exact hx
    rw [← hx', hφ_eq a ha, hφ_eq a' ha', h _ h1]
  have ht := congrFun hφ t
  rw [hφ_eq a ha, hφ_eq a' ha'] at ht
  exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.2 fun e _ ↦ hfin a ha t e)
    (ENNReal.sum_ne_top.2 fun e _ ↦ hfin a' ha' t e)).1 ht

/-- **Polarization.** Let `Q` be a probability measure and `P k` finite measures with
`Q + ∑ k, b k • P k = ∑ k, c k • P k`. If two functions on `ι → α` have equal integrals under the
product of copies of every convex combination of the `P k`, finite for the first function, then
they have equal integrals under the product of copies of `Q`. -/
lemma lintegral_pi_eq_of_add_sum_eq_sum {α κ : Type*} {mα : MeasurableSpace α} [Fintype κ]
    {P : κ → Measure α} [∀ k, IsFiniteMeasure (P k)] {b c : κ → ℝ≥0} {Q : Measure α}
    [IsProbabilityMeasure Q] (hQ : Q + ∑ k, b k • P k = ∑ k, c k • P k)
    {F G : (ι → α) → ℝ≥0∞}
    (hFG : ∀ w : κ → ℝ≥0, ∑ k, w k = 1 →
      ∫⁻ x, F x ∂Measure.pi (fun _ ↦ ∑ k, w k • P k) =
        ∫⁻ x, G x ∂Measure.pi (fun _ ↦ ∑ k, w k • P k))
    (hF : ∀ w : κ → ℝ≥0, ∑ k, w k = 1 →
      ∫⁻ x, F x ∂Measure.pi (fun _ ↦ ∑ k, w k • P k) ≠ ∞) :
    ∫⁻ x, F x ∂Measure.pi (fun _ : ι ↦ Q) = ∫⁻ x, G x ∂Measure.pi (fun _ : ι ↦ Q) := by
  classical
  set B := ∑ k, b k • P k with hB
  -- `Q + t • B` as the mixture of `R true = B` and `R false = Q` with weights `t` and `1`
  set R : Bool → Measure α := fun k ↦ bif k then B else Q with hR
  have : IsFiniteMeasure B := by rw [hB]; infer_instance
  have : ∀ k, IsFiniteMeasure (R k) := fun k ↦ by
    cases k <;> simp only [hR, Bool.cond_false, Bool.cond_true] <;> infer_instance
  set A : ((ι → α) → ℝ≥0∞) → (ι → Bool) → ℝ≥0∞ :=
    fun H e ↦ ∫⁻ x, H x ∂Measure.pi (fun i ↦ R (e i))
  have hpoly (H : (ι → α) → ℝ≥0∞) (t : ℝ≥0) :
      ∫⁻ x, H x ∂Measure.pi (fun _ : ι ↦ Q + t • B) =
        ∑ e : ι → Bool, (∏ i, ((bif e i then t else 1 : ℝ≥0) : ℝ≥0∞)) * A H e := by
    have hmix : Q + t • B = ∑ k, (bif k then t else 1 : ℝ≥0) • R k := by simp [hR, add_comm]
    rw [hmix, lintegral_pi_sum_smul]
  -- for `t ≥ 1`, `Q + t • B` is a positive multiple of a convex combination of the `P k`
  have hgood (t : ℝ≥0) (ht : 1 ≤ t) :
      ∫⁻ x, F x ∂Measure.pi (fun _ : ι ↦ Q + t • B) =
        ∫⁻ x, G x ∂Measure.pi (fun _ : ι ↦ Q + t • B) ∧
      ∫⁻ x, F x ∂Measure.pi (fun _ : ι ↦ Q + t • B) ≠ ∞ := by
    have hμ : Q + t • B = ∑ k, (c k + (t - 1) * b k) • P k := by
      calc Q + t • B = (Q + B) + (t - 1) • B := by
            conv_lhs => rw [← add_tsub_cancel_of_le ht, add_smul, one_smul]
            rw [add_assoc]
        _ = ∑ k, (c k + (t - 1) * b k) • P k := by
            rw [hQ, hB, Finset.smul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← add_smul]
    have hs : ∑ k, (c k + (t - 1) * b k) ≠ 0 := by
      intro h0
      have h : Q + t • B = 0 := by
        rw [hμ]
        exact Finset.sum_eq_zero fun k hk ↦ by rw [Finset.sum_eq_zero_iff.1 h0 k hk, zero_smul]
      have h' := congrArg (· Set.univ) h
      simp at h'
    have hv : ∑ k, (c k + (t - 1) * b k) / ∑ j, (c j + (t - 1) * b j) = 1 := by
      rw [← Finset.sum_div, div_self hs]
    rw [hμ, Finset.sum_smul_eq_smul_sum_div_smul hs, pi_const_smul, lintegral_smul_measure,
      lintegral_smul_measure, hFG _ hv]
    refine ⟨rfl, ?_⟩
    rw [ENNReal.smul_def, smul_eq_mul, ← hFG _ hv]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hF _ hv)
  -- the coefficients of the polynomials are finite, as the case `t = 1` shows
  have hA_ne (H : (ι → α) → ℝ≥0∞)
      (hH : ∫⁻ x, H x ∂Measure.pi (fun _ : ι ↦ Q + (1 : ℝ≥0) • B) ≠ ∞) (e : ι → Bool) :
      A H e ≠ ∞ := by
    have hw1 (k : Bool) : (bif k then (1 : ℝ≥0) else 1) = 1 := by cases k <;> rfl
    rw [hpoly] at hH
    simp only [hw1, ENNReal.coe_one, Finset.prod_const_one, one_mul] at hH
    exact ENNReal.sum_ne_top.1 hH e (Finset.mem_univ e)
  obtain ⟨h1eq, h1ne⟩ := hgood 1 le_rfl
  have h0 := sum_prod_bif_mul_eq_of_one_lt (hA_ne F h1ne) (hA_ne G (by rwa [← h1eq]))
    (fun t ht ↦ by rw [← hpoly, ← hpoly]; exact (hgood t ht.le).1) 0
  rw [← hpoly, ← hpoly] at h0
  simpa only [zero_smul, add_zero] using h0

/-- For probability measures, the product measure of the cylinder `eval i ⁻¹' s` of a set `s`,
measurable or not, is `μ i s`. -/
@[simp]
lemma pi_eval_preimage (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    (s : Set (Ω i)) : Measure.pi μ (Function.eval i ⁻¹' s) = μ i s := by
  classical
  rw [← Set.univ_pi_update_univ, Measure.pi_pi,
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Function.update_self]

/-- For measures that are zero or probability measures, the product measure of the cylinder
`eval i ⁻¹' s` of a set `s`, measurable or not, is at most `μ i s`. -/
lemma pi_eval_preimage_le {μ : ∀ i, Measure (Ω i)} [∀ i, IsZeroOrProbabilityMeasure (μ i)]
    (i : ι) (s : Set (Ω i)) :
    Measure.pi μ (Function.eval i ⁻¹' s) ≤ μ i s := by
  classical
  rw [← Set.univ_pi_update_univ, Measure.pi_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), Function.update_self]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j _ ↦ prob_le_one)

/-- The product of σ-finite measures gives to the set of the points whose coordinates are all at
most those of `c` the product of the measures of the intervals `Iic (c i)`. -/
lemma pi_setOf_forall_le [∀ i, Preorder (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (c : ∀ i, Ω i) :
    Measure.pi μ {x | ∀ i, x i ≤ c i} = ∏ i, μ i (Set.Iic (c i)) := by
  rw [← Measure.pi_pi]
  congr 1
  ext x
  simp [Pi.le_def]

/-- The product of σ-finite measures gives to the set of the points whose coordinate `j` exceeds `z`
and whose other coordinates are at most those of `c` the mass
`μ j (Ioi z) * ∏ i ≠ j, μ i (Iic (c i))`. -/
lemma pi_setOf_lt_and_forall_ne_le [DecidableEq ι] [∀ i, Preorder (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, SigmaFinite (μ i)] (j : ι) (z : Ω j) (c : ∀ i, Ω i) :
    Measure.pi μ {x | z < x j ∧ ∀ i ≠ j, x i ≤ c i} =
      μ j (Set.Ioi z) * ∏ i ∈ Finset.univ.erase j, μ i (Set.Iic (c i)) := by
  have hset : {x : ∀ i, Ω i | z < x j ∧ ∀ i ≠ j, x i ≤ c i} =
      Set.univ.pi (Function.update (fun i ↦ Set.Iic (c i)) j (Set.Ioi z)) := by
    ext x
    refine ⟨fun ⟨hj, h⟩ i _ ↦ ?_, fun h ↦ ⟨by simpa using h j (Set.mem_univ j), fun i hi ↦ by
      simpa [hi] using h i (Set.mem_univ i)⟩⟩
    rcases eq_or_ne i j with rfl | hi
    · simpa using hj
    · simpa [hi] using h i hi
  rw [hset, Measure.pi_pi, Finset.prod_apply_update_of_mem (Finset.mem_univ j) fun i ↦ μ i]

/-- **At most one coordinate in a given set.** Under a product of σ-finite measures, the set of the
points `x` with `x i ∈ C i` for at most one `i` has mass at most
`∏ i, μ i (C i)ᶜ + ∑ i, μ i (C i) * ∏ j ≠ i, μ j (C j)ᶜ`. The sets `C i` need not be measurable. -/
lemma pi_setOf_subsingleton_le [DecidableEq ι] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (C : ∀ i, Set (Ω i)) :
    Measure.pi μ {x | {i | x i ∈ C i}.Subsingleton} ≤
      ∏ i, μ i (C i)ᶜ + ∑ i, μ i (C i) * ∏ j ∈ Finset.univ.erase i, μ j (C j)ᶜ := by
  have hsub : {x : ∀ i, Ω i | {i | x i ∈ C i}.Subsingleton} ⊆ (Set.univ.pi fun i ↦ (C i)ᶜ) ∪
      ⋃ i, Set.univ.pi (Function.update (fun j ↦ (C j)ᶜ) i (C i)) := by
    intro x hx
    rcases {i | x i ∈ C i}.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact .inl fun i _ hi ↦ h.subset hi
    · refine .inr (Set.mem_iUnion.2 ⟨i, fun j _ ↦ ?_⟩)
      rcases eq_or_ne j i with rfl | hji
      · simpa using hi
      · simpa [hji] using fun hj ↦ hji (hx hj hi)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (pi_pi _ _).le ?_))
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [pi_pi, Finset.prod_apply_update_of_mem (Finset.mem_univ i) fun j ↦ μ j]

/-- **At least one coordinate in a given set.** Under a product of probability measures, the set of
the points `x` with `x i ∈ C i` for at least one `i` has mass `1 - ∏ i, (1 - μ i (C i))`, for
measurable sets `C i`. -/
lemma pi_setOf_exists_mem (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {C : ∀ i, Set (Ω i)} (hC : ∀ i, MeasurableSet (C i)) :
    Measure.pi μ {x | ∃ i, x i ∈ C i} = 1 - ∏ i, (1 - μ i (C i)) := by
  have hset : {x : ∀ i, Ω i | ∃ i, x i ∈ C i} = (Set.univ.pi fun i ↦ (C i)ᶜ)ᶜ := by
    ext x
    simp
  rw [hset, prob_compl_eq_one_sub (.univ_pi fun i ↦ (hC i).compl), pi_pi]
  simp_rw [prob_compl_eq_one_sub (hC _)]

/-- **Bounding a product measure by its lines.** Under a product of probability measures, a
measurable set `E` whose lines `{t | update x i t ∈ E}` along one coordinate `i` all have
`μ i`-measure at most `c` has measure at most `c`: resampling the coordinate `i` preserves the
product measure, and Fubini integrates the measures of the lines. -/
lemma pi_le_of_forall_measure_update_preimage_le [DecidableEq ι] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {E : Set (∀ i, Ω i)} (hE : MeasurableSet E) (i : ι)
    {c : ℝ≥0∞} (h : ∀ x, μ i (Function.update x i ⁻¹' E) ≤ c) :
    Measure.pi μ E ≤ c := by
  rw [← (TauCeti.measurePreserving_update_prod_pi μ i).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (measurable_update' hE)]
  exact (lintegral_mono fun x ↦ h x).trans_eq (by simp)

/-- **Uniform absolute continuity of a product on a box, at one scale.** For `i` in a finite type,
let `P i` and `ρ i` be σ-finite measures and let `A i` be measurable sets with `P i (A i) ≤ 1`,
which is automatic for probability measures `P i`. If every measurable subset of `A i` of
`ρ i`-measure at most `θ i` has `P i`-measure at most `η i`, then a subset `B` of the box of the
`A i`, measurable or not, has measure at most `∑ i, η i + (∏ i, (θ i)⁻¹) * Measure.pi ρ B` under the
product of the `P i`. For one `η` in place of the `η i`, the sum is `η` times the number of
factors. -/
theorem pi_le_sum_add_prod_inv_mul_pi {P ρ : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (P i)]
    [∀ i, SigmaFinite (ρ i)] {A : ∀ i, Set (Ω i)} (hA : ∀ i, MeasurableSet (A i))
    (hPA : ∀ i, P i (A i) ≤ 1) {θ η : ι → ℝ≥0∞}
    (h : ∀ i, ∀ B ⊆ A i, MeasurableSet B → ρ i B ≤ θ i → P i B ≤ η i) {B : Set (∀ i, Ω i)}
    (hBA : B ⊆ Set.univ.pi A) :
    Measure.pi P B ≤ ∑ i, η i + (∏ i, (θ i)⁻¹) * Measure.pi ρ B := by
  classical
  choose D hDA hD hDη g hg hgθ hPD using fun i ↦
    exists_measure_sdiff_le_restrict_eq_withDensity (hA i) (hPA i) (h i)
  have hsub : B ⊆ (⋃ i, Set.univ.pi (Function.update A i (A i \ D i))) ∪ (B ∩ Set.univ.pi D) := by
    intro x hx
    by_cases hxD : x ∈ Set.univ.pi D
    · exact .inr ⟨hx, hxD⟩
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ D i := by simpa [Set.mem_univ_pi] using hxD
      refine .inl (Set.mem_iUnion.2 ⟨i, fun j _ ↦ ?_⟩)
      obtain rfl | hj := eq_or_ne j i
      · simpa using ⟨hBA hx j (Set.mem_univ j), hi⟩
      · simpa [hj] using hBA hx j (Set.mem_univ j)
  -- Outside of the box of the `D i`, one coordinate is in `A i \ D i`.
  have h_out (i : ι) : Measure.pi P (Set.univ.pi (Function.update A i (A i \ D i))) ≤ η i := by
    calc Measure.pi P (Set.univ.pi (Function.update A i (A i \ D i)))
    _ = ∏ j, P j (Function.update A i (A i \ D i) j) := pi_pi _ _
    _ ≤ ∏ j, if j = i then η j else 1 := by
      gcongr with j
      obtain rfl | hj := eq_or_ne j i
      · simpa using hDη j
      · simpa [hj] using hPA j
    _ = η i := by simp
  -- On the box of the `D i`, the density of each `P i` is at most `(θ i)⁻¹`.
  have h_in : Measure.pi P (B ∩ Set.univ.pi D) ≤ (∏ i, (θ i)⁻¹) * Measure.pi ρ B := by
    have (i : ι) : SigmaFinite ((ρ i).withDensity (g i)) := by rw [← hPD i]; infer_instance
    have h_restrict : (Measure.pi P).restrict (Set.univ.pi D) =
        (Measure.pi ρ).withDensity fun x ↦ ∏ i, g i (x i) := by
      rw [restrict_pi_pi, funext hPD, TauCeti.pi_withDensity ρ hg]
    calc Measure.pi P (B ∩ Set.univ.pi D)
    _ = (Measure.pi ρ).withDensity (fun x ↦ ∏ i, g i (x i)) B := by
      rw [← h_restrict, restrict_apply' (.univ_pi hD)]
    _ ≤ (Measure.pi ρ).withDensity (fun _ ↦ ∏ i, (θ i)⁻¹) B :=
      withDensity_mono (.of_forall fun x ↦ Finset.prod_le_prod fun i _ ↦ hgθ i (x i)) B
    _ = (∏ i, (θ i)⁻¹) * Measure.pi ρ B := by simp [withDensity_const]
  calc Measure.pi P B
  _ ≤ Measure.pi P (⋃ i, Set.univ.pi (Function.update A i (A i \ D i)))
      + Measure.pi P (B ∩ Set.univ.pi D) := (measure_mono hsub).trans (measure_union_le _ _)
  _ ≤ ∑ i, η i + (∏ i, (θ i)⁻¹) * Measure.pi ρ B := by
    gcongr
    exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h_out i)

/-! ### Binds of products -/

/-- The product of the finite measures `G i (x i)` depends measurably on `x` when each `G i` is
measurable. -/
lemma measurable_pi_comp {G : ∀ i, Ω i → Measure (𝓨 i)} [∀ i x, IsFiniteMeasure (G i x)]
    (hG : ∀ i, Measurable (G i)) :
    Measurable fun x : ∀ i, Ω i ↦ Measure.pi fun i ↦ G i (x i) := by
  have h_box (s : ∀ i, Set (𝓨 i)) (hs : ∀ i, MeasurableSet (s i)) :
      Measurable fun x : ∀ i, Ω i ↦ Measure.pi (fun i ↦ G i (x i)) (Set.univ.pi s) := by
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ ↦
      ((measurable_coe (hs i)).comp (hG i)).comp (measurable_pi_apply i)
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact h_box s fun i ↦ hs i (Set.mem_univ i)
  · simpa using h_box (fun _ ↦ Set.univ) fun _ ↦ .univ

/-- The product of the finite measures `κ i b` depends measurably on `b` when each `κ i` is
measurable. -/
lemma measurable_pi {κ : ∀ i, β → Measure (𝓨 i)} [∀ i b, IsFiniteMeasure (κ i b)]
    (hκ : ∀ i, Measurable (κ i)) : Measurable fun b ↦ Measure.pi fun i ↦ κ i b :=
  (measurable_pi_comp (Ω := fun _ ↦ β) hκ).comp (.of_eval fun _ ↦ measurable_id)

/-- If the σ-finite measures `F x i` depend measurably on `x`, then so does the mass that their
product gives to the set of the points whose coordinates are all at most those of `c`. -/
lemma measurable_pi_setOf_forall_le [∀ i, Preorder (Ω i)] [∀ i, TopologicalSpace (Ω i)]
    [∀ i, ClosedIicTopology (Ω i)] [∀ i, OpensMeasurableSpace (Ω i)] {F : β → ∀ i, Measure (Ω i)}
    [∀ x i, SigmaFinite (F x i)] (hF : ∀ i, Measurable fun x ↦ F x i) (c : ∀ i, Ω i) :
    Measurable fun x ↦ Measure.pi (F x) {y | ∀ i, y i ≤ c i} := by
  simp_rw [pi_setOf_forall_le]
  exact Finset.measurable_fun_prod _ fun i _ ↦ (measurable_coe measurableSet_Iic).comp (hF i)

/-- The product of the measures `κ i b` depends almost everywhere measurably on `b` when each `κ i`
is measurable and almost every `κ i b` is finite. For instance, `μ ↦ Measure.pi fun _ ↦ μ` is
almost everywhere measurable for a measure on the measures that charges only finite ones. -/
lemma aemeasurable_pi {κ : ∀ i, β → Measure (𝓨 i)} (hκ : ∀ i, Measurable (κ i)) {ν : Measure β}
    (hfin : ∀ i, ∀ᵐ b ∂ν, IsFiniteMeasure (κ i b)) :
    AEMeasurable (fun b ↦ Measure.pi fun i ↦ κ i b) ν := by
  classical
  -- replace the infinite values by `0`
  set G : ∀ i, β → Measure (𝓨 i) := fun i b ↦ if κ i b .univ < ∞ then κ i b else 0
  have hG (i : ι) : Measurable (G i) :=
    Measurable.ite (measurableSet_lt ((measurable_coe .univ).comp (hκ i)) measurable_const) (hκ i)
      measurable_const
  have (i : ι) (b : β) : IsFiniteMeasure (G i b) := by
    by_cases h : κ i b .univ < ∞
    · simpa only [G, h, ite_true] using (⟨h⟩ : IsFiniteMeasure (κ i b))
    · simp only [G, h, ite_false]
      infer_instance
  refine ⟨fun b ↦ Measure.pi fun i ↦ G i b, measurable_pi hG, ?_⟩
  filter_upwards [ae_all_iff.2 hfin] with b hb
  simp only [G, measure_lt_top, ite_true]

/-- The power `Measure.pi fun _ ↦ μ` depends almost everywhere measurably on `μ` for a measure `ν`
on the measures that charges only finite ones. -/
lemma aemeasurable_pi_self {α : Type*} [MeasurableSpace α] {ν : Measure (Measure α)}
    (h : ∀ᵐ μ ∂ν, IsFiniteMeasure μ) : AEMeasurable (fun μ ↦ Measure.pi fun _ : ι ↦ μ) ν :=
  aemeasurable_pi (𝓨 := fun _ ↦ α) (κ := fun _ μ ↦ μ) (fun _ ↦ measurable_id) fun _ ↦ h

/-- The mass `∏ i, μ {x i}` of the point `x` under the product of copies of `μ`, as a measurable
function of the measure `μ`. -/
lemma measurable_prod_measure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : ι → α) : Measurable fun μ : Measure α ↦ ∏ i, μ {x i} :=
  Finset.measurable_prod _ fun _ _ ↦ measurable_coe (measurableSet_singleton _)

/-- On a countable space with measurable singletons, against a mixture over `ν` of products of
copies of finite measures, the integral of `f` is the sum over the points `x` of `f x` times the
mixture `∫⁻ μ, ∏ i, μ {x i} ∂ν` of the masses of `x`. -/
lemma tsum_mul_lintegral_prod_eq {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {ν : Measure (Measure α)} (hν : ∀ᵐ μ ∂ν, IsFiniteMeasure μ)
    (f : (ι → α) → ℝ≥0∞) :
    ∑' x, f x * ∫⁻ μ, ∏ i, μ {x i} ∂ν = ∫⁻ μ, ∫⁻ x, f x ∂(Measure.pi fun _ : ι ↦ μ) ∂ν := by
  rw [← lintegral_tsum_const_mul f fun x ↦ (measurable_prod_measure_singleton x).aemeasurable]
  refine lintegral_congr_ae (hν.mono fun μ hμ ↦ ?_)
  simp_rw [lintegral_countable', Measure.pi_singleton]

/-- **Binding a product measure coordinatewise.** Binding `Measure.pi μ` along the products of
the finite measures `G i (x i)` gives the product of the binds `(μ i).bind (G i)`: for probability
measures, an independent sample of the `μ i`, followed by independent draws from the
`G i (x i)`, is an independent sample of the mixtures. -/
lemma pi_bind_pi {μ : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (μ i)]
    {G : ∀ i, Ω i → Measure (𝓨 i)} [∀ i x, IsFiniteMeasure (G i x)]
    [∀ i, SigmaFinite ((μ i).bind (G i))] (hG : ∀ i, Measurable (G i)) :
    (Measure.pi μ).bind (fun x ↦ Measure.pi fun i ↦ G i (x i)) =
      Measure.pi fun i ↦ (μ i).bind (G i) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [bind_apply (.univ_pi hs) (measurable_pi_comp hG).aemeasurable]
  simp_rw [Measure.pi_pi]
  rw [TauCeti.lintegral_fintype_prod_eq_prod μ (f := fun i x ↦ G i x (s i))
    fun i ↦ (measurable_coe (hs i)).comp (hG i)]
  exact Finset.prod_congr rfl fun i _ ↦ (bind_apply (hs i) (hG i).aemeasurable).symm

/-! ### Replacing one factor of a product -/

section Update

variable [DecidableEq ι] (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)] (i : ι)

omit [Fintype ι] in
/-- A family of finite measures in which one measure is replaced by a finite measure is a family
of finite measures. -/
instance isFiniteMeasure_update (ν : Measure (Ω i)) [IsFiniteMeasure ν] (j : ι) :
    IsFiniteMeasure (Function.update μ i ν j) :=
  (Function.forall_update_iff μ fun _ m ↦ IsFiniteMeasure m).2 ⟨‹_›, fun _ _ ↦ inferInstance⟩ j

/-- The product of finite measures `μ j` in which the factor `i` is replaced by the point mass at
`x` depends measurably on `x`. -/
lemma measurable_pi_update_dirac :
    Measurable fun x ↦ Measure.pi (Function.update μ i (dirac x)) := by
  refine (measurable_pi_comp (Ω := fun _ ↦ Ω i)
    (G := fun j x ↦ Function.update μ i (dirac x) j) fun j ↦ ?_).comp
      (.of_eval fun _ ↦ measurable_id)
  rcases eq_or_ne j i with rfl | hj
  · simpa using measurable_dirac
  · simp [hj]

/-- **Tonelli's theorem at one factor.** For finite measures `μ j` and `ν`, the integral of `f`
under the product in which the factor `i` is `ν` is the integral, over `x` under `ν`, of the
integral of `f` under the product in which the factor `i` is the point mass at `x`. -/
lemma lintegral_lintegral_pi_update_dirac (ν : Measure (Ω i)) [IsFiniteMeasure ν]
    {f : (∀ i, Ω i) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f y ∂Measure.pi (Function.update μ i (dirac x)) ∂ν =
      ∫⁻ y, f y ∂Measure.pi (Function.update μ i ν) := by
  have hm := measurable_pi_update_dirac μ i
  rw [← lintegral_bind hm.aemeasurable hf.aemeasurable]
  congr 1
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  simp_rw [bind_apply (.univ_pi hs) hm.aemeasurable, Measure.pi_pi, prod_update_apply,
    dirac_apply' _ (hs i)]
  rw [lintegral_mul_const _ (measurable_one.indicator (hs i)), lintegral_indicator_one (hs i)]

end Update

/-- **Transforming one coordinate with an independent variable.** For σ-finite measures
`μ j`, an s-finite measure `ν` and a measurable map `g` whose law under `(μ i).prod ν` is σ-finite,
replacing the coordinate `x i` of `x` by `g (x i, y)`, for `(x, y)` of law `(Measure.pi μ).prod ν`,
gives the product in which the factor `i` is the law of `g` under `(μ i).prod ν`. -/
lemma map_update_prod_pi [DecidableEq ι] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {𝓩 : Type*} [MeasurableSpace 𝓩] (ν : Measure 𝓩) [SFinite ν] {g : Ω i × 𝓩 → Ω i}
    (hg : Measurable g) [SigmaFinite (((μ i).prod ν).map g)] :
    ((Measure.pi μ).prod ν).map (fun q ↦ Function.update q.1 i (g (q.1 i, q.2))) =
      Measure.pi (Function.update μ i (((μ i).prod ν).map g)) := by
  have (j : ι) : SigmaFinite (Function.update μ i (((μ i).prod ν).map g) j) :=
    (Function.forall_update_iff μ fun _ m ↦ SigmaFinite m).2 ⟨‹_›, fun _ _ ↦ inferInstance⟩ j
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have h_pre (y : 𝓩) : (fun x ↦ (x, y)) ⁻¹' ((fun q : (∀ j, Ω j) × 𝓩 ↦
      Function.update q.1 i (g (q.1 i, q.2))) ⁻¹' Set.univ.pi s) =
        Set.univ.pi (Function.update s i ((fun x ↦ g (x, y)) ⁻¹' s i)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hm := hg.update_prodMk i
  rw [map_apply hm (.univ_pi hs), prod_apply_symm (hm (.univ_pi hs)), prod_update_apply,
    map_apply hg (hs i), prod_apply_symm (hg (hs i))]
  simp_rw [h_pre, Measure.pi_pi, Finset.prod_apply_update_of_mem (Finset.mem_univ i) fun j ↦ μ j]
  exact lintegral_mul_const _ (measurable_measure_prodMk_right (hg (hs i)))

/-- On a space with measurable diagonal, two independent observations of a probability measure
`μ` differ with positive probability exactly when `μ` is not a point mass. -/
lemma pi_setOf_ne_ne_zero_iff {α : Type*} {mα : MeasurableSpace α} [MeasurableEq α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : Fin 2 ↦ μ) {y | y 0 ≠ y 1} ≠ 0 ↔ ∀ x, μ ≠ dirac x := by
  -- `{y | y 0 ≠ y 1}` is the preimage of the complement of the diagonal under `y ↦ (y 0, y 1)`
  have hB : {y : Fin 2 → α | y 0 ≠ y 1} = MeasurableEquiv.finTwoArrow ⁻¹' (Set.diagonal α)ᶜ := by
    ext y
    simp [MeasurableEquiv.finTwoArrow]
  rw [hB, (measurePreserving_finTwoArrow μ).measure_preimage
    measurableSet_diagonal.compl.nullMeasurableSet]
  exact prod_self_compl_diagonal_ne_zero_iff

end MeasureTheory.Measure

namespace MeasureTheory

/-- **One coordinate**: integrating a function of a tuple with one coordinate, under the product of
one copy of `μ`, is integrating over `x` under `μ` its value at the constant tuple `x`. -/
lemma lintegral_pi_unique {ι α : Type*} [Fintype ι] [Unique ι] {mα : MeasurableSpace α}
    (μ : Measure α) (f : (ι → α) → ℝ≥0∞) :
    ∫⁻ y, f y ∂(Measure.pi fun _ ↦ μ) = ∫⁻ x, f (fun _ ↦ x) ∂μ := by
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  rw [← (measurePreserving_funUnique μ ι).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun y ↦ congrArg f (funext fun i ↦ ?_)
  rw [MeasurableEquiv.funUnique_apply, Unique.eq_default i]

/-- A function `g fun i ↦ φ i (e i)` of the images of the coordinates under measurable maps `φ i`
to finite types is measurable. -/
lemma measurable_pi_comp_of_finite {ι : Type*} [Countable ι] {Ω κ : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [Finite (∀ i, κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] {β : Type*} [MeasurableSpace β] {φ : ∀ i, Ω i → κ i}
    (hφ : ∀ i, Measurable (φ i)) (g : (∀ i, κ i) → β) :
    Measurable fun e : ∀ i, Ω i ↦ g fun i ↦ φ i (e i) :=
  (measurable_of_finite g).comp (.of_eval fun i ↦ (hφ i).comp (measurable_pi_apply i))

/-- A product over a finite set `s` of functions `f i` of the coordinates `i ∈ s`, each almost
everywhere measurable for `μ i`, is almost everywhere measurable for the product of the σ-finite
measures `μ i`. -/
lemma aemeasurable_prod_comp_eval {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (μ i)] {M : Type*}
    [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M] {s : Finset ι} {f : ∀ i, Ω i → M}
    (hf : ∀ i ∈ s, AEMeasurable (f i) (μ i)) :
    AEMeasurable (fun x : ∀ i, Ω i ↦ ∏ i ∈ s, f i (x i)) (Measure.pi μ) :=
  Finset.aemeasurable_fun_prod _ fun i hi ↦
    (hf i hi).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval μ i)

/-- `n` blocks of `k` terms, as one tuple of `n * k` terms: the term `j` of the block `i` is the
term `finProdFinEquiv (i, j)`. -/
def _root_.MeasurableEquiv.piFinProdFin (X : Type*) [MeasurableSpace X] (n k : ℕ) :
    (Fin n → Fin k → X) ≃ᵐ (Fin (n * k) → X) :=
  (MeasurableEquiv.curry (Fin n) (Fin k) X).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ X) finProdFinEquiv)

@[simp]
lemma _root_.MeasurableEquiv.piFinProdFin_apply {X : Type*} [MeasurableSpace X] {n k : ℕ}
    (x : Fin n → Fin k → X) (q : Fin (n * k)) :
    MeasurableEquiv.piFinProdFin X n k x q =
      x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective q
  simp [MeasurableEquiv.piFinProdFin, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply,
    Function.uncurry]

@[simp]
lemma _root_.MeasurableEquiv.piFinProdFin_symm_apply {X : Type*} [MeasurableSpace X] {n k : ℕ}
    (y : Fin (n * k) → X) (i : Fin n) (j : Fin k) :
    (MeasurableEquiv.piFinProdFin X n k).symm y i j = y (finProdFinEquiv (i, j)) := by
  simp [MeasurableEquiv.piFinProdFin, MeasurableEquiv.piCongrLeft]

/-- `n` independent blocks of `k` independent terms of law `μ` are `n * k` independent terms of
law `μ`: the product of `n` copies of the product of `k` copies of a σ-finite measure `μ` is
carried by `MeasurableEquiv.piFinProdFin` to the product of `n * k` copies of `μ`. -/
lemma measurePreserving_piFinProdFin {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (n k : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinProdFin X n k)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ ↦ μ) := by
  rw [MeasurableEquiv.piFinProdFin]
  exact (TauCeti.measurePreserving_curry fun (_ : Fin n) (_ : Fin k) ↦ μ).symm.trans
    (measurePreserving_piCongrLeft (fun _ ↦ μ) finProdFinEquiv)

/-- A tuple of `m` terms followed by a tuple of `n` terms, as one tuple of `m + n` terms:
`Fin.appendEquiv` as a measurable equivalence. -/
def _root_.MeasurableEquiv.piFinAppend (X : Type*) [MeasurableSpace X] (m n : ℕ) :
    (Fin m → X) × (Fin n → X) ≃ᵐ (Fin (m + n) → X) where
  toEquiv := Fin.appendEquiv m n
  measurable_toFun := measurable_fst.finAppend measurable_snd
  measurable_invFun := by
    simp only [Fin.appendEquiv, Equiv.coe_fn_symm_mk]
    fun_prop

@[simp]
lemma _root_.MeasurableEquiv.piFinAppend_apply {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (p : (Fin m → X) × (Fin n → X)) :
    MeasurableEquiv.piFinAppend X m n p = Fin.append p.1 p.2 :=
  (rfl)

@[simp]
lemma _root_.MeasurableEquiv.piFinAppend_symm_apply {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (x : Fin (m + n) → X) :
    (MeasurableEquiv.piFinAppend X m n).symm x =
      (fun i ↦ x (Fin.castAdd n i), fun i ↦ x (Fin.natAdd m i)) :=
  (rfl)

/-- `m` independent terms of law `μ` followed by `n` independent terms of law `μ` are `m + n`
independent terms of law `μ`: `MeasurableEquiv.piFinAppend` carries the product of the products
of `m` and of `n` copies of a σ-finite measure `μ` to the product of `m + n` copies. -/
lemma measurePreserving_piFinAppend {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (m n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinAppend X m n)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ ↦ μ) := by
  -- `Fin.append` is the reindexing along `finSumFinEquiv` of the tuple on `Fin m ⊕ Fin n`
  have h : ⇑(MeasurableEquiv.piFinAppend X m n) =
      MeasurableEquiv.piCongrLeft (fun _ ↦ X) finSumFinEquiv ∘
        (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ X).symm := by
    ext ⟨p₁, p₂⟩ i
    simp only [Function.comp_apply, MeasurableEquiv.piFinAppend_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, MeasurableEquiv.coe_piCongrLeft]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left, ← finSumFinEquiv_apply_left, Equiv.piCongrLeft_sumInl]
    · rw [Fin.append_right, ← finSumFinEquiv_apply_right, Equiv.piCongrLeft_sumInr]
  rw [h]
  exact (measurePreserving_piCongrLeft (fun _ ↦ μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm fun _ ↦ μ)

/-- `n` independent terms of law `μ` and one more are `n + 1` independent terms of law `μ`:
`MeasurableEquiv.finSuccProd`, which splits off the last entry of a tuple, carries the product of
`n + 1` copies of a σ-finite measure `μ` to the product of the product of `n` copies and of `μ`. -/
lemma measurePreserving_finSuccProd {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.finSuccProd X n) (Measure.pi fun _ ↦ μ)
      ((Measure.pi fun _ ↦ μ).prod μ) := by
  have h : ⇑(MeasurableEquiv.finSuccProd X n) =
      Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) (Fin.last n) := by
    ext x : 1
    simp [Fin.init_def]
  rw [h]
  exact Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun _ ↦ μ) (Fin.last n))

/-- The product of `m + n` copies of a σ-finite measure `μ` gives to the set of the concatenations
of a point of `A` and of a point of `B` the product of the masses of `A` and `B`, for all sets `A`
and `B`. -/
lemma measure_piFinAppend_image_prod {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {m n : ℕ} (A : Set (Fin m → X)) (B : Set (Fin n → X)) :
    Measure.pi (fun _ : Fin (m + n) ↦ μ) (MeasurableEquiv.piFinAppend X m n '' (A ×ˢ B)) =
      Measure.pi (fun _ : Fin m ↦ μ) A * Measure.pi (fun _ : Fin n ↦ μ) B := by
  rw [MeasurableEquiv.image_eq_preimage_symm, ← Measure.prod_prod]
  exact (measurePreserving_piFinAppend μ m n).symm.measure_preimage_equiv _

/-- For `L * n = K`, the images under `f` of the `L` consecutive blocks of `n` terms, among `K`
independent terms of law `μ`, are `L` independent variables with the image law of `n` terms. -/
lemma map_pi_finProdFin_blocks {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {L n K : ℕ} (hK : L * n = K) {Y : Type*} [MeasurableSpace Y]
    {f : (Fin n → X) → Y} (hf : Measurable f) :
    (Measure.pi fun _ : Fin K ↦ μ).map
        (fun x l ↦ f fun r ↦ x (Fin.cast hK (finProdFinEquiv (l, r)))) =
      Measure.pi fun _ : Fin L ↦ (Measure.pi fun _ : Fin n ↦ μ).map f := by
  subst hK
  have h : (fun (x : Fin (L * n) → X) (l : Fin L) ↦
      f fun r ↦ x (Fin.cast rfl (finProdFinEquiv (l, r)))) =
      (fun y l ↦ f (y l)) ∘ (MeasurableEquiv.piFinProdFin X L n).symm := by
    funext x l
    refine congrArg f (funext fun r ↦ ?_)
    rw [MeasurableEquiv.piFinProdFin_symm_apply, Fin.cast_eq_self]
  rw [h, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),
    (measurePreserving_piFinProdFin μ L n).symm.map_eq]
  exact Measure.pi_map_pi fun _ ↦ hf.aemeasurable

/-- Let `F` be a jointly measurable random map, such that the joint law of its values at any
distinct points `z i`, for `i` in the finite type `ι`, is absolutely continuous with respect to `m`.
Let `ρ` be a finite measure that gives mass `0` to singletons. Then an `m`-null set `B` of tuples,
measurable or not, has mass `0` for the power of the image of `ρ` by almost every realization of
`F`. -/
theorem ae_pi_map_apply_eq_zero {Ω Z X : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableEq Z] [MeasurableSpace X] {P : Measure Ω} [SFinite P] {ρ : Measure Z}
    [IsFiniteMeasure ρ] [NullSingletonClass ρ] {F : Ω → Z → X} {ι : Type*} [Fintype ι]
    (hF : Measurable (Function.uncurry F)) {m : Measure (ι → X)}
    (hac : ∀ z : ι → Z, Function.Injective z → P.map (fun ω i ↦ F ω (z i)) ≪ m)
    {B : Set (ι → X)} (hB : m B = 0) :
    ∀ᵐ ω ∂P, Measure.pi (fun _ : ι ↦ ρ.map (F ω)) B = 0 := by
  have hF' : Measurable (Function.uncurry fun ω (z : ι → Z) i ↦ F ω (z i)) :=
    .of_eval fun i ↦ hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  filter_upwards [ae_map_apply_eq_zero hF' ((Measure.ae_injective_pi fun _ ↦ ρ).mono hac) hB]
    with ω hω
  rwa [← Measure.pi_map_pi fun _ ↦ hF.of_uncurry_left.aemeasurable]

end MeasureTheory
