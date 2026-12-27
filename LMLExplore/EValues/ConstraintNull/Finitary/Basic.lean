/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.InnerProductSpace.Dual
public import LMLExplore.EValues.ConstraintNull.Basic
public import LMLExplore.Probability.QuasiSure
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Metrizable.Basic
import LMLExplore.Algebra.Order.BigOperators.Ring.Finset
import LMLExplore.Analysis.Convex.Cone.Dual
import LMLExplore.Analysis.Convex.Simplex
import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.LinearAlgebra.FiniteDimensional.Lemmas
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finitary complete classes of constraint nulls

Let `X` be a set and `G` a set of real functions on `X`, the constraints. The finitely supported
probability laws `q` on `X` under which every constraint has a nonpositive mean,
`∑ x, q x * g x ≤ 0`, form `ProbabilityTheory.finSuppConstraintLaws G`, and the *finitary bets*
`ProbabilityTheory.finitaryBets G` are the functions `f : X → ℝ≥0∞`, measurable or not, whose mean
`∑ x, q x * f x` is at most `1` under each of these laws. When `X` is a measurable space and the
constraints are measurable, these laws give finitely supported members of the null
`ProbabilityTheory.constraintNull G` that they generate (all of them, when singletons are
measurable), so the e-variables for this null are finitary bets. For the one-sided sub-ψ null,
`LMLExplore.EValues.ConstraintNull.SubPsi` derives its complete class from the results below, and
so does `LMLExplore.EValues.SubGaussian.CompleteClass` for the two-sided sub-Gaussian null.

Assume (C): every point is charged by one of these laws, so that finitary bets are finite. The space
`X → ℝ` carries the topology of pointwise convergence. If a pointed convex cone `K` (containing `0`)
with `G ⊆ K` has a compact *box* `{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` for a finite set `A₀`, every
finitary bet is at most `1 + κ` at every point, for some `κ ∈ K` with `κ ≥ -1`
[EVR26, Note 56, Theorem 2]. No constraint qualification is needed. The domination of real
functions behind it, which does not use (C), is `PointedCone.exists_le_of_forall_sum_mul_nonpos` in
`LMLExplore.Analysis.Convex.Cone.Dual`. The box is compact for the cone of the integrals `∫ s t ∂ν`
of a family `s t`, `t ∈ T`, of *normalized generators* continuous in `t` on a compact Hausdorff
space `T` (with its Borel σ-algebra), against the finite measures `ν` on `T`, when every constraint
is a nonnegative multiple of a generator and a finitely supported probability law `p` is a uniform
Slater point, `∑ x, p x * s t x ≤ -1` for every `t`. Every finitary bet is then at most
`1 + ∫ s t ∂ν` for a measure `ν` of mass at most `1` [EVR26, Note 56, Theorem 4 (i), case
`L = {0}`].

In general [EVR26, Note 56, Theorem 4], every constraint is `ℓ + c • s t` with `c ≥ 0` and `ℓ` in
a vector space `L` of functions (compensators). Let `p` and `q'` be finitely supported probability
laws under which the members of `L` have mean zero, `p` a uniform Slater point and `L` restricting
injectively to the support of `q'`, so that `L` is finite-dimensional. Then the box of the cone
`{ℓ + ∫ s t ∂ν}` is compact. The functions `1 + ℓ + ∫ s t ∂ν`, over the parameters `(ℓ, ν)` that
make them nonnegative, are continuous in the parameters, which form a compact set (metrizable when
`T` is) with `ν T ≤ 1`, and every finitary bet is below one of them. When the members of `L` have
mean zero and every `s t` a nonpositive mean under the laws of `finSuppConstraintLaws G`, they are
finitary bets.

## Main definitions

* `ProbabilityTheory.finSuppConstraintLaws G`: the finitely supported probability laws under
  which every constraint of `G` has a nonpositive mean.
* `ProbabilityTheory.finitaryBets G`: the functions with mean at most `1` under these laws.
* `ProbabilityTheory.generatorMixture s ℓ ν`: the function `1 + ℓ + ∫ s t ∂ν`.
* `ProbabilityTheory.generatorParams L s`: the parameters `(ℓ, ν)`, `ℓ ∈ L`, for which
  `1 + ℓ + ∫ s t ∂ν` is nonnegative.

## Main statements

* `ProbabilityTheory.sum_mul_eq_zero_of_mem_finSuppConstraintLaws`: a constraint of `G` whose
  opposite is in `G` has mean zero under the laws of `finSuppConstraintLaws G`.
* `ProbabilityTheory.sum_ofReal_mul_le_one_of_mem_finitaryBets`: the mean of a finitary bet under
  nonnegative weights on a finite set, of total mass `1`, under which every constraint has a
  nonpositive mean, is at most `1`.
* `ProbabilityTheory.sum_mul_toReal_le_sum_of_mem_finitaryBets`: under nonnegative weights on a
  finite set under which every constraint has a nonpositive mean, the mean of the real values of a
  finitary bet is at most the total weight.
* `ProbabilityTheory.ne_top_of_mem_finitaryBets`: a finitary bet is finite at every point charged
  by a law of `finSuppConstraintLaws G`.
* `ProbabilityTheory.ofReal_one_add_mem_finitaryBets`: `1 + κ` is a finitary bet when `κ ≥ -1` has
  a nonpositive mean under every law of `finSuppConstraintLaws G`.
* `ProbabilityTheory.sum_smul_dirac_mem_constraintNull_of_mem_finSuppConstraintLaws`,
  `ProbabilityTheory.IsEVar.mem_finitaryBets`: for measurable constraints, the laws of
  `finSuppConstraintLaws G` are members of the null `constraintNull G`, so that the e-variables
  for this null are finitary bets.
* `ProbabilityTheory.mem_finitaryBets_of_forall_lintegral_le_one`: with measurable singletons and
  measurable constraints, every function with mean at most `1` under the members of the null
  carried by a finite set is a finitary bet.
* `ProbabilityTheory.exists_mem_finSuppConstraintLaws_of_mem_constraintNull`: with measurable
  singletons, a member of the null carried by a finite set is a law of `finSuppConstraintLaws G`.
* `ProbabilityTheory.exists_mem_finSuppConstraintLaws_submodule_pos`,
  `ProbabilityTheory.exists_mem_finSuppConstraintLaws_pos_of_sum_le_neg_one`: (C) holds for a vector
  space `L` that restricts injectively to the support of a law `q'` of `finSuppConstraintLaws L`,
  and for the constraints `ℓ + c • s t`, `ℓ ∈ L`, `c ≥ 0`, when moreover the `s t x` are bounded
  above in `t` and there is a uniform Slater point.
* `ProbabilityTheory.exists_le_one_add_of_mem_finitaryBets`: **domination from a compact box**
  [EVR26, Note 56, Theorem 2].
* `ProbabilityTheory.exists_le_one_add_integral_of_mem_finitaryBets`: **normalized generators**,
  continuous in the parameter `t` of a compact Hausdorff space: domination by `1 + ∫ s t ∂ν` with
  `ν` of mass at most `1` [EVR26, Note 56, Theorem 4 (i), case `L = {0}`].
* `ProbabilityTheory.isCompact_setOf_neg_one_le_add_integral`: the box of the cone
  `{ℓ + ∫ s t ∂ν}` is compact (the compactness step of the proof of [EVR26, Note 56, Theorem 4]).
* `ProbabilityTheory.continuous_generatorMixture`, `ProbabilityTheory.isClosed_generatorParams`,
  `ProbabilityTheory.mass_le_one_of_mem_generatorParams`,
  `ProbabilityTheory.isCompact_generatorParams`,
  `ProbabilityTheory.metrizableSpace_generatorParams`: the class is continuous in its parameters,
  which form a compact set, metrizable when `T` is, of measures of mass at most `1`
  [EVR26, Note 56, Theorem 4 (ii)].
* `ProbabilityTheory.continuous_generatorMixture_right`: on a topological space `X`, for jointly
  continuous generators and a continuous `ℓ`, the member `1 + ℓ + ∫ s t ∂ν` of the class is a
  continuous function on `X`.
* `ProbabilityTheory.exists_le_add_integral_of_forall_sum_mul_nonpos`: **domination by the cone of
  the normalized generators**: a real function with nonpositive means under the finitely supported
  laws of `L` and of the `s t` is at most `ℓ + ∫ s t ∂ν` for some `ℓ ∈ L` and `ν`.
* `ProbabilityTheory.exists_le_ofReal_generatorMixture_of_mem_finitaryBets`: **normalized
  generators**: every finitary bet is below a member of the class [EVR26, Note 56, Theorem 4 (i)].
* `ProbabilityTheory.ofReal_generatorMixture_mem_finitaryBets`,
  `ProbabilityTheory.mem_finitaryBets_iff_exists_le_ofReal_generatorMixture`: when the
  generators have nonpositive means, the members of the class are finitary bets, and the finitary
  bets are the functions below one of them [EVR26, Note 56, Theorem 4 (iii)].
* `ProbabilityTheory.single_zero_mem_finSuppConstraintLaws_innerFunctions`,
  `ProbabilityTheory.exists_mem_finSuppConstraintLaws_innerFunctions`: for the linear functions
  `x ↦ ⟪a, x⟫` on a real inner product space `E` as constraints, the point mass at `0` is a law of
  `finSuppConstraintLaws`, and, when `E` is finite-dimensional, so is a law on whose support a
  linear function vanishes only if it is zero: the laws `p` and `q'` above for these compensators.
* `MeasureTheory.FiniteMeasure.exists_continuous_injective_nat_nnreal` (in
  `LMLExplore.MeasureTheory.Measure.FiniteMeasure`) is the general fact behind the metrizability.
* `ProbabilityTheory.isClosed_finitaryBets`: the finitary bets form a closed set for the topology
  of pointwise convergence.
* `ProbabilityTheory.mem_effectiveDomain_constraintNull_of_mem_finSuppConstraintLaws`: for
  measurable constraints, the points charged by the laws of `finSuppConstraintLaws G` lie in the
  effective domain of the null, so that under (C) a quasi-sure property holds everywhere.
* `ProbabilityTheory.sum_le_iSup_lintegral_of_mem_finSuppConstraintLaws`: for measurable
  constraints, the mean of a measurable function under a law of `finSuppConstraintLaws G` is at
  most the supremum of its lower integrals under the members of the null.

## Implementation notes

*Domination from a compact box.* For a finitary bet `f`, the function `φ = f - 1` has a nonpositive
mean under every law of `finSuppConstraintLaws G`, so some `κ ∈ K` dominates it
(`PointedCone.exists_le_of_forall_sum_mul_nonpos`), and (C) makes `f` finite.

*Normalized generators.* If `ℓ + ∫ s t ∂ν ≥ -1` on the supports of `p` and `q'`, its mean under
`p`, that of `∫ s t ∂ν`, is at least `-1` and at most `-ν T`. Then `ℓ` is at least `-1` minus the
suprema of the `|s t x|` on the support of `q'`, and its mean zero under `q'` bounds it above there.
As `L` restricts injectively to that support, the restriction is a closed embedding of `L`
(`LinearMap.isClosedEmbedding_of_injective`), so these bounds and the compactness of the finite
measures of mass at most `1` (`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`) give a
compact set of parameters. It contains the parameters of the members of the box, which is then
compact (`PointedCone.isCompact_setOf_neg_one_le`), and the parameters of the class form a
closed subset of it. Theorem 2 applied to the cone `{ℓ + ∫ s t ∂ν}` gives the domination of the
finitary bets, and `PointedCone.exists_le_of_forall_sum_mul_nonpos` that of real functions, without
(C).

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {X : Type*} {G G' : Set (X → ℝ)} {f : X → ℝ≥0∞}

/-! ### Finitely supported laws and finitary bets -/

/-- The finitely supported probability laws on `X` under which every constraint of `G` has a
nonpositive mean [EVR26, Note 56, §1]. -/
def finSuppConstraintLaws (G : Set (X → ℝ)) : Set (X →₀ ℝ) :=
  {q | (∀ x, 0 ≤ q x) ∧ (q.sum fun _ a ↦ a) = 1 ∧ ∀ g ∈ G, (q.sum fun x a ↦ a * g x) ≤ 0}

/-- Membership in the finitely supported laws of the constraints `G`. -/
theorem mem_finSuppConstraintLaws_iff {q : X →₀ ℝ} :
    q ∈ finSuppConstraintLaws G ↔
      (∀ x, 0 ≤ q x) ∧ (q.sum fun _ a ↦ a) = 1 ∧ ∀ g ∈ G, (q.sum fun x a ↦ a * g x) ≤ 0 :=
  Iff.rfl

/-- The finitely supported laws shrink as constraints are added. -/
@[gcongr]
theorem finSuppConstraintLaws_anti (h : G ⊆ G') :
    finSuppConstraintLaws G' ⊆ finSuppConstraintLaws G :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, fun g hg ↦ hq.2.2 g (h hg)⟩

/-- If `g` and `-g` are constraints of `G`, for instance when `G` is a submodule containing `g`,
then `g` has mean zero under the laws of `finSuppConstraintLaws G`. -/
theorem sum_mul_eq_zero_of_mem_finSuppConstraintLaws {q : X →₀ ℝ}
    (hq : q ∈ finSuppConstraintLaws G) {g : X → ℝ} (hg : g ∈ G) (hg' : -g ∈ G) :
    (q.sum fun x a ↦ a * g x) = 0 := by
  have h := hq.2.2 (-g) hg'
  simp only [Finsupp.sum, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_nonpos] at h
  exact le_antisymm (hq.2.2 g hg) h

/-- The **finitary bets** of the constraints `G`: the functions, measurable or not, with mean at
most `1` under every finitely supported law of `finSuppConstraintLaws G`, with `0 * ∞ = 0`
[EVR26, Note 56, §1]. -/
def finitaryBets (G : Set (X → ℝ)) : Set (X → ℝ≥0∞) :=
  {f | ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ ENNReal.ofReal a * f x) ≤ 1}

/-- Membership in the finitary bets of the constraints `G`. -/
theorem mem_finitaryBets_iff :
    f ∈ finitaryBets G ↔
      ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ ENNReal.ofReal a * f x) ≤ 1 :=
  Iff.rfl

/-- The finitary bets grow as constraints are added. -/
@[gcongr]
theorem finitaryBets_mono (h : G ⊆ G') : finitaryBets G ⊆ finitaryBets G' :=
  fun _ hf q hq ↦ hf q (finSuppConstraintLaws_anti h hq)

/-- Nonnegative weights `w` on a finite set `A`, of total mass `1`, under which every constraint
has a nonpositive mean, give a law of `finSuppConstraintLaws G` with these weights, whose means are
the weighted sums on `A`. -/
theorem exists_mem_finSuppConstraintLaws_of_sum {A : Finset X} {w : X → ℝ}
    (hw : ∀ x ∈ A, 0 ≤ w x) (hw1 : ∑ x ∈ A, w x = 1)
    (hwG : ∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) :
    ∃ q ∈ finSuppConstraintLaws G, (∀ x ∈ A, q x = w x) ∧
      (∀ κ : X → ℝ, (q.sum fun x a ↦ a * κ x) = ∑ x ∈ A, w x * κ x) ∧
      ∀ e : X → ℝ≥0∞, (q.sum fun x a ↦ ENNReal.ofReal a * e x) =
        ∑ x ∈ A, ENNReal.ofReal (w x) * e x := by
  classical
  have hsum (κ : X → ℝ) : ((Finsupp.indicator A fun x _ ↦ w x).sum fun x a ↦ a * κ x) =
      ∑ x ∈ A, w x * κ x :=
    Finsupp.sum_indicator_index w fun _ _ ↦ zero_mul _
  refine ⟨Finsupp.indicator A fun x _ ↦ w x, ⟨fun x ↦ ?_, ?_, fun g hg ↦ ?_⟩,
    fun x hx ↦ Finsupp.indicator_of_mem hx _, hsum, fun e ↦ ?_⟩
  · rw [Finsupp.indicator_apply]
    split_ifs with hx
    exacts [hw x hx, le_rfl]
  · rwa [Finsupp.sum_indicator_index w fun _ _ ↦ rfl]
  · exact (hsum g).trans_le (hwG g hg)
  · exact Finsupp.sum_indicator_index w fun _ _ ↦ by simp

/-- The mean of a finitary bet under nonnegative weights `w` on a finite set, of total mass `1`,
under which every constraint has a nonpositive mean, is at most `1`. -/
theorem sum_ofReal_mul_le_one_of_mem_finitaryBets (hf : f ∈ finitaryBets G) {A : Finset X}
    {w : X → ℝ} (hw : ∀ x ∈ A, 0 ≤ w x) (hw1 : ∑ x ∈ A, w x = 1)
    (hwG : ∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) :
    ∑ x ∈ A, ENNReal.ofReal (w x) * f x ≤ 1 := by
  obtain ⟨q, hq, -, -, hqe⟩ := exists_mem_finSuppConstraintLaws_of_sum hw hw1 hwG
  rw [← hqe]
  exact hf q hq

/-- Under nonnegative weights `w` on a finite set `A`, under which every constraint has a
nonpositive mean, the mean of the real values `(f x).toReal` of a finitary bet is at most the total
weight. -/
theorem sum_mul_toReal_le_sum_of_mem_finitaryBets (hf : f ∈ finitaryBets G) {A : Finset X}
    {w : X → ℝ} (hw : ∀ x ∈ A, 0 ≤ w x) (hwG : ∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) :
    ∑ x ∈ A, w x * (f x).toReal ≤ ∑ x ∈ A, w x := by
  -- it suffices to treat the laws, for which the mean of `f` is at most `1` in `ℝ≥0∞`
  have h := Finset.sum_mul_nonpos_of_forall_sum_eq_one (φ := fun x ↦ (f x).toReal - 1)
    (fun v hv hv1 hvG ↦ by
      have hle := sum_ofReal_mul_le_one_of_mem_finitaryBets hf hv hv1 hvG
      rw [← Finset.sum_coe_sort] at hle hv1 ⊢
      exact LMLExplore.sum_mul_toReal_sub_one_nonpos_of_sum_ofReal_mul_le_one
        (LMLExplore.mem_simplex_iff.2 ⟨fun x ↦ hv x x.property, hv1⟩) hle) hw hwG
  simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_nonpos] using h

/-- A finitary bet is finite at every point charged by a law of `finSuppConstraintLaws G`. -/
theorem ne_top_of_mem_finitaryBets (hf : f ∈ finitaryBets G) {x : X} {q : X →₀ ℝ}
    (hq : q ∈ finSuppConstraintLaws G) (hqx : 0 < q x) : f x ≠ ⊤ := by
  have hle : ENNReal.ofReal (q x) * f x ≤ 1 := by
    refine le_trans ?_ (hf q hq)
    exact Finset.single_le_sum (f := fun y ↦ ENNReal.ofReal (q y) * f y)
      (fun _ _ ↦ zero_le) (Finsupp.mem_support_iff.2 hqx.ne')
  intro htop
  rw [htop, ENNReal.mul_top (by simpa using hqx)] at hle
  exact absurd hle (by simp)

/-- If `-1 ≤ κ` and `κ` has a nonpositive mean under every law of `finSuppConstraintLaws G`, then
`1 + κ` is a finitary bet of `G`. -/
theorem ofReal_one_add_mem_finitaryBets {κ : X → ℝ} (hκ : ∀ x, -1 ≤ κ x)
    (hκG : ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ a * κ x) ≤ 0) :
    (fun x ↦ ENNReal.ofReal (1 + κ x)) ∈ finitaryBets G := by
  refine mem_finitaryBets_iff.2 fun q hq ↦ ?_
  obtain ⟨hq0, hq1, -⟩ := mem_finSuppConstraintLaws_iff.1 hq
  calc q.sum (fun x a ↦ ENNReal.ofReal a * ENNReal.ofReal (1 + κ x))
      = ENNReal.ofReal (q.sum fun x a ↦ a * (1 + κ x)) := by
        simpa [Finsupp.sum] using (ENNReal.ofReal_sum_mul_add (s := q.support) (c := 0)
          (fun x _ ↦ hq0 x) (fun x _ ↦ by linarith [hκ x]) le_rfl).symm
    _ ≤ 1 := by
        refine ENNReal.ofReal_le_one.2 ?_
        simp only [mul_add, mul_one, Finsupp.sum_add, hq1]
        linarith [hκG q hq]

/-- A function below a finitary bet is a finitary bet. -/
theorem mem_finitaryBets_of_le {f' : X → ℝ≥0∞} (h : f ≤ f') (hf' : f' ∈ finitaryBets G) :
    f ∈ finitaryBets G :=
  mem_finitaryBets_iff.2 fun q hq ↦
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_right (h x) _).trans (mem_finitaryBets_iff.1 hf' q hq)

/-! ### The null generated by the constraints -/

section ConstraintNull

variable [MeasurableSpace X]

/-- For measurable constraints, a law `q` of `finSuppConstraintLaws G`, as the measure
`∑ x, q x • δ_x`, is a member of the null generated by `G`. -/
theorem sum_smul_dirac_mem_constraintNull_of_mem_finSuppConstraintLaws
    (hG : ∀ g ∈ G, Measurable g) {q : X →₀ ℝ} (hq : q ∈ finSuppConstraintLaws G) :
    ∑ x : q.support, ENNReal.ofReal (q x) • Measure.dirac (x : X) ∈ constraintNull G := by
  obtain ⟨hq0, hq1, hqG⟩ := mem_finSuppConstraintLaws_iff.1 hq
  refine (sum_smul_dirac_mem_constraintNull_iff hG fun x : q.support ↦ hq0 x).2
    ⟨(Finset.sum_coe_sort q.support q).trans hq1, fun g hg ↦ ?_⟩
  exact (Finset.sum_coe_sort q.support fun x ↦ q x * g x).trans_le (hqG g hg)

/-- For measurable constraints, the e-variables for the null generated by `G` are finitary bets of
`G`. -/
theorem IsEVar.mem_finitaryBets (hG : ∀ g ∈ G, Measurable g) (hf : IsEVar f (constraintNull G)) :
    f ∈ finitaryBets G := by
  refine mem_finitaryBets_iff.2 fun q hq ↦ ?_
  obtain ⟨hq0, hq1, hqG⟩ := mem_finSuppConstraintLaws_iff.1 hq
  rw [Finsupp.sum, ← Finset.sum_coe_sort q.support]
  refine sum_ofReal_mul_le_one_of_isEVar hG hf (LMLExplore.mem_simplex_iff.2
    ⟨fun x ↦ hq0 x, (Finset.sum_coe_sort q.support q).trans hq1⟩) fun g hg ↦ ?_
  exact (Finset.sum_coe_sort q.support fun x ↦ q x * g x).trans_le (hqG g hg)

/-- In a space with measurable singletons, for measurable constraints, a function whose mean is at
most `1` under every member of the null generated by `G` that is carried by a finite set is a
finitary bet of `G`. -/
theorem mem_finitaryBets_of_forall_lintegral_le_one [MeasurableSingletonClass X]
    (hG : ∀ g ∈ G, Measurable g)
    (hf : ∀ μ ∈ constraintNull G, (∃ s : Finset X, μ (↑s)ᶜ = 0) → ∫⁻ x, f x ∂μ ≤ 1) :
    f ∈ finitaryBets G := by
  refine mem_finitaryBets_iff.2 fun q hq ↦ ?_
  have h := hf _ (sum_smul_dirac_mem_constraintNull_of_mem_finSuppConstraintLaws hG hq)
    ⟨q.support, LMLExplore.sum_smul_dirac_compl_eq_zero fun x ↦ x.property⟩
  rwa [LMLExplore.lintegral_sum_smul_dirac,
    Finset.sum_coe_sort q.support fun x ↦ ENNReal.ofReal (q x) * f x] at h

/-- In a space with measurable singletons, a member `μ` of the null generated by `G` that is
carried by a finite set is a law of `finSuppConstraintLaws G`, with the weights `μ.real {x}`. -/
theorem exists_mem_finSuppConstraintLaws_of_mem_constraintNull [MeasurableSingletonClass X]
    {μ : Measure X} (hμ : μ ∈ constraintNull G) {s : Finset X} (hs : μ (↑s)ᶜ = 0) :
    ∃ q ∈ finSuppConstraintLaws G, ∀ x, q x = μ.real {x} := by
  have := isProbabilityMeasure_of_mem_constraintNull hμ
  have hsupp (x : X) (hx : μ.real {x} ≠ 0) : x ∈ s := by
    by_contra h
    exact hx ((measureReal_eq_zero_iff).2
      (measure_mono_null (singleton_subset_iff.2 (by simpa using h)) hs))
  refine ⟨Finsupp.onFinset s (fun x ↦ μ.real {x}) hsupp,
    ⟨fun x ↦ measureReal_nonneg, ?_, fun g hg ↦ ?_⟩, fun x ↦ Finsupp.onFinset_apply⟩
  · rw [Finsupp.onFinset_sum _ fun _ ↦ rfl, sum_measureReal_singleton]
    simp [measureReal_def, (prob_compl_eq_zero_iff s.measurableSet).1 hs]
  -- the mean of a constraint under the weights is its integral, as `μ` is carried by `s`
  rw [Finsupp.onFinset_sum _ fun _ ↦ zero_mul _]
  calc ∑ x ∈ s, μ.real {x} * g x = ∫ x in s, g x ∂μ :=
        (setIntegral_finset s (integrable_of_mem_constraintNull hμ hg).integrableOn).symm
    _ = ∫ x, g x ∂μ := by rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hs)]
    _ ≤ 0 := integral_nonpos_of_mem_constraintNull hμ hg

end ConstraintNull

/-! ### Points charged by the laws -/

section Charged

variable {T : Type*} {s : T → X → ℝ} {L : Submodule ℝ (X → ℝ)} {p q' : X →₀ ℝ}

/-- If a vector space `L` of functions restricts injectively to the support of a law `q'` of
`finSuppConstraintLaws L`, then every point is charged by a law of `finSuppConstraintLaws L`. -/
theorem exists_mem_finSuppConstraintLaws_submodule_pos
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) (x : X) :
    ∃ r ∈ finSuppConstraintLaws (L : Set (X → ℝ)), 0 < r x := by
  classical
  by_cases hx : x ∈ q'.support
  · exact ⟨q', hq', (hq'.1 x).lt_of_ne' (Finsupp.mem_support_iff.1 hx)⟩
  have hpos (y : X) (hy : y ∈ q'.support) : 0 < q' y :=
    (hq'.1 y).lt_of_ne' (Finsupp.mem_support_iff.1 hy)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_apply_eq_sum_mul hLq' x
  -- the weights `1` at `x` and `M * q' y - c y ≥ 0` on the support of `q'`, for a large `M`
  set M : ℝ := ∑ y ∈ q'.support, |c y| / q' y
  have hM (y : X) (hy : y ∈ q'.support) : 0 ≤ M * q' y - c y := by
    have h : |c y| / q' y ≤ M := Finset.single_le_sum (f := fun y ↦ |c y| / q' y)
      (fun z hz ↦ div_nonneg (abs_nonneg _) (hpos z hz).le) hy
    linarith [(div_le_iff₀ (hpos y hy)).1 h, le_abs_self (c y)]
  let w : X → ℝ := fun y ↦ if y = x then 1 else M * q' y - c y
  have hwx : w x = 1 := by simp [w]
  have hw (y : X) (hy : y ∈ q'.support) : w y = M * q' y - c y := by
    simp [w, ne_of_mem_of_not_mem hy hx]
  have hw0 : ∀ y ∈ insert x q'.support, 0 ≤ w y :=
    (Finset.forall_mem_insert _ _ _).2 ⟨by simp [hwx], fun y hy ↦ (hM y hy).trans_eq (hw y hy).symm⟩
  set Z : ℝ := ∑ y ∈ insert x q'.support, w y
  have hZ0 : 0 < Z := Finset.sum_pos' hw0 ⟨x, Finset.mem_insert_self _ _, by simp [hwx]⟩
  obtain ⟨r, hr, hrw, -⟩ := exists_mem_finSuppConstraintLaws_of_sum (G := (L : Set (X → ℝ)))
    (A := insert x q'.support) (w := fun y ↦ Z⁻¹ * w y)
    (fun y hy ↦ mul_nonneg (inv_nonneg.2 hZ0.le) (hw0 y hy))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hZ0.ne']) fun ℓ hℓ ↦ by
      -- the mean of `ℓ` is `ℓ x + M * 0 - ℓ x`
      have h0 : ∑ y ∈ q'.support, q' y * ℓ y = 0 :=
        sum_mul_eq_zero_of_mem_finSuppConstraintLaws hq' hℓ (L.neg_mem hℓ)
      have h1 : ∑ y ∈ q'.support, w y * ℓ y = -ℓ x := by
        rw [Finset.sum_congr rfl fun y hy ↦ by rw [hw y hy], hc ℓ hℓ]
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h0, mul_comm (c _)]
        ring
      simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_insert hx, hwx, h1]
      simp
  refine ⟨r, hr, ?_⟩
  rw [hrw x (Finset.mem_insert_self _ _)]
  simpa [hwx] using hZ0

/-- **Every point is charged by a law under a uniform Slater condition.** Let every constraint of
`G` be `ℓ + c • s t`, for some `ℓ` in a vector space `L` of functions, `c ≥ 0` and `t`, with
`t ↦ s t x` bounded above for every `x`. Let `p` and `q'` be laws of `finSuppConstraintLaws L`, with
`∑ x, p x * s t x ≤ -1` for every `t` and `L` restricting injectively to the support of `q'`. Then
every point is charged by a law of `finSuppConstraintLaws G`. -/
theorem exists_mem_finSuppConstraintLaws_pos_of_sum_le_neg_one
    (hs : ∀ x, BddAbove (range fun t ↦ s t x))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) (x : X) :
    ∃ q ∈ finSuppConstraintLaws G, 0 < q x := by
  obtain ⟨r, hr, hrx⟩ := exists_mem_finSuppConstraintLaws_submodule_pos hq' hLq' x
  obtain ⟨hp0, hp1, -⟩ := mem_finSuppConstraintLaws_iff.1 hp
  obtain ⟨hr0, hr1, -⟩ := mem_finSuppConstraintLaws_iff.1 hr
  -- the means of the `s t` under `r` are at most some `C ≥ 0`
  choose B hB using hs
  set C : ℝ := max (r.sum fun y a ↦ a * B y) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC (t : T) : (r.sum fun y a ↦ a * s t y) ≤ C :=
    (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hB y (mem_range_self t))
      (hr0 y)).trans (le_max_left _ _)
  -- so they are nonpositive under `(1 + C)⁻¹ * (C * p + r)`
  have hsum (F : X → ℝ) : (((1 + C)⁻¹ • (C • p + r)).sum fun y a ↦ a * F y) =
      (1 + C)⁻¹ * (C * (p.sum fun y a ↦ a * F y) + r.sum fun y a ↦ a * F y) := by
    simp only [← Finsupp.linearCombination_apply, ← smul_eq_mul, map_smul, map_add]
  refine ⟨(1 + C)⁻¹ • (C • p + r), mem_finSuppConstraintLaws_iff.2 ⟨fun y ↦ ?_, ?_, ?_⟩, ?_⟩
  · simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hC0 (hp0 y)) (hr0 y))
  · have h := hsum fun _ ↦ 1
    simp only [mul_one, hp1, hr1] at h
    rw [h]
    field_simp
    ring
  · intro g hg
    obtain ⟨ℓ, hℓ, c, t, rfl⟩ := hG g hg
    have hmean {q : X →₀ ℝ} (hq : q ∈ finSuppConstraintLaws (L : Set (X → ℝ))) :
        (q.sum fun y a ↦ a * (ℓ + c • s t) y) = c * q.sum fun y a ↦ a * s t y := by
      have h0 := sum_mul_eq_zero_of_mem_finSuppConstraintLaws hq hℓ (L.neg_mem hℓ)
      simp only [Pi.add_apply, Pi.smul_apply, NNReal.smul_def, smul_eq_mul, mul_add,
        Finsupp.sum_add, h0, zero_add, Finsupp.mul_sum, mul_left_comm]
    rw [hsum, hmean hp, hmean hr]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have h1 : C * (p.sum fun y a ↦ a * s t y) + (r.sum fun y a ↦ a * s t y) ≤ 0 := by
      nlinarith [hps t, hC t]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg h1]
  · simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos (mul_nonneg hC0 (hp0 x)) hrx)

end Charged

/-! ### Domination from a compact box -/

section Box

variable {K : PointedCone ℝ (X → ℝ)} {A₀ : Finset X}

/-- **Domination from a compact box** [EVR26, Note 56, Theorem 2]. Let every point be charged by a
law of `finSuppConstraintLaws G`, and let `K ⊇ G` be a pointed convex cone (containing `0`)
whose box `{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` is compact for the topology of pointwise convergence, for
a finite set `A₀`. Then every finitary bet `f` of `G` is at most `1 + κ` at every point, for some
`κ ∈ K` with `κ ≥ -1`, in particular in the box. -/
theorem exists_le_one_add_of_mem_finitaryBets
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hGK : G ⊆ K)
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) (hf : f ∈ finitaryBets G) :
    ∃ κ ∈ K, (∀ x, -1 ≤ κ x) ∧ ∀ x, f x ≤ ENNReal.ofReal (1 + κ x) := by
  -- `f - 1` has a nonpositive mean under every law
  obtain ⟨κ, hκ, hκf⟩ := PointedCone.exists_le_of_forall_sum_mul_nonpos hGK hbox
    (φ := fun x ↦ (f x).toReal - 1) fun A w hw hw1 hwG ↦ by
      have h := sum_mul_toReal_le_sum_of_mem_finitaryBets hf hw hwG
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
  refine ⟨κ, hκ, fun x ↦ by linarith [hκf x, ENNReal.toReal_nonneg (a := f x)], fun x ↦ ?_⟩
  -- `f` is finite, at every point charged by a law
  obtain ⟨q, hq, hqx⟩ := hC x
  rw [← ENNReal.ofReal_toReal (ne_top_of_mem_finitaryBets hf hq hqx)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hκf x])

end Box

/-! ### Normalized generators -/

section Generators

variable {T : Type*} [MeasurableSpace T] {s : T → X → ℝ} {L : Submodule ℝ (X → ℝ)}
  {p q' : X →₀ ℝ}

/-- The function `1 + ℓ + ∫ s t ∂ν` of the class of the normalized generators `s t`, `t ∈ T`, for
a function `ℓ` (a compensator) and a finite measure `ν` on `T` [EVR26, Note 56, §4]. -/
noncomputable def generatorMixture (s : T → X → ℝ) (ℓ : X → ℝ) (ν : FiniteMeasure T) : X → ℝ :=
  fun x ↦ 1 + ℓ x + ∫ t, s t x ∂(ν : Measure T)

@[simp]
theorem generatorMixture_apply (ℓ : X → ℝ) (ν : FiniteMeasure T) (x : X) :
    generatorMixture s ℓ ν x = 1 + ℓ x + ∫ t, s t x ∂(ν : Measure T) :=
  (rfl)

/-- If every generator `s t` takes the value `c` at `x`, then `1 + ℓ + ∫ s t ∂ν` is
`1 + ℓ x + ν(T) c` at `x`. -/
theorem generatorMixture_apply_of_forall_eq {ℓ : X → ℝ} {ν : FiniteMeasure T} {x : X} {c : ℝ}
    (h : ∀ t, s t x = c) : generatorMixture s ℓ ν x = 1 + ℓ x + ν.mass * c := by
  rw [generatorMixture_apply, integral_congr_ae (ae_of_all _ h), integral_const]
  simp only [smul_eq_mul, FiniteMeasure.measureReal_univ_eq_mass]

/-- The parameters `(ℓ, ν)`, with `ℓ ∈ L` and `ν` a finite measure on `T`, for which
`1 + ℓ + ∫ s t ∂ν` is nonnegative [EVR26, Note 56, §4]. -/
def generatorParams (L : Submodule ℝ (X → ℝ)) (s : T → X → ℝ) : Set (L × FiniteMeasure T) :=
  {θ | ∀ x, 0 ≤ generatorMixture s θ.1 θ.2 x}

/-- Membership in the parameters of the class of the normalized generators. -/
theorem mem_generatorParams_iff {θ : L × FiniteMeasure T} :
    θ ∈ generatorParams L s ↔ ∀ x, 0 ≤ generatorMixture s θ.1 θ.2 x :=
  Iff.rfl

/-- **The class of the normalized generators consists of finitary bets** [EVR26, Note 56,
Theorem 4 (iii)]. If the members of `L` have mean zero and the functions `s t` have nonpositive
means under the laws of `finSuppConstraintLaws G`, then `1 + ℓ + ∫ s t ∂ν` is a finitary bet of `G`
for every parameter `(ℓ, ν)` of `generatorParams L s` such that every `t ↦ s t x` is
`ν`-integrable. -/
theorem ofReal_generatorMixture_mem_finitaryBets
    (hL : ∀ ℓ ∈ L, ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ a * ℓ x) = 0)
    (hsG : ∀ t, ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ a * s t x) ≤ 0)
    {θ : L × FiniteMeasure T} (hθ : θ ∈ generatorParams L s)
    (hint : ∀ x, Integrable (fun t ↦ s t x) (θ.2 : Measure T)) :
    (fun x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)) ∈ finitaryBets G := by
  have h := ofReal_one_add_mem_finitaryBets (G := G)
    (κ := fun x ↦ (θ.1 : X → ℝ) x + ∫ t, s t x ∂(θ.2 : Measure T)) (fun x ↦ by
      have hx := mem_generatorParams_iff.1 hθ x
      rw [generatorMixture_apply] at hx
      linarith) fun q hq ↦ ?_
  · simpa only [generatorMixture_apply, add_assoc] using h
  -- the mean of `ℓ + ∫ s t ∂ν` is the mean of `ℓ`, zero, plus the integral of the means of `s t`
  calc (q.sum fun x a ↦ a * ((θ.1 : X → ℝ) x + ∫ t, s t x ∂(θ.2 : Measure T)))
      = (q.sum fun x a ↦ a * (θ.1 : X → ℝ) x) +
          ∫ t, (q.sum fun x a ↦ a * s t x) ∂(θ.2 : Measure T) := by
        rw [integral_finsuppSum_mul q fun x _ ↦ hint x, ← Finsupp.sum_add]
        simp only [mul_add]
    _ ≤ 0 := by
        rw [hL _ θ.1.property q hq, zero_add]
        exact integral_nonpos fun t ↦ hsG t q hq

/-- The integrals of the generators against a finite measure. -/
private noncomputable def integralVec (s : T → X → ℝ) (ν : FiniteMeasure T) : X → ℝ :=
  fun x ↦ ∫ t, s t x ∂(ν : Measure T)

private lemma integralVec_apply (ν : FiniteMeasure T) (x : X) :
    integralVec s ν x = ∫ t, s t x ∂(ν : Measure T) :=
  rfl

/-- A lower bound `0` on `1 + ℓ + ∫ s t ∂ν`, read as a lower bound `-1` on `ℓ + ∫ s t ∂ν`. -/
private lemma neg_one_le_of_mem_generatorParams {θ : L × FiniteMeasure T}
    (hθ : θ ∈ generatorParams L s) (x : X) : -1 ≤ (θ.1 : X → ℝ) x + integralVec s θ.2 x := by
  have hx := mem_generatorParams_iff.1 hθ x
  rw [generatorMixture_apply] at hx
  rw [integralVec_apply]
  linarith

/-- A lower bound `-1` on the support of the Slater point `p`, for `ℓ + ∫ s t ∂ν` with `ℓ` of mean
zero under `p`, bounds the mass of `ν` by `1`. -/
private lemma mass_le_one_of_neg_one_le (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1) {ℓ : X → ℝ} (hℓ : ℓ ∈ L) {ν : FiniteMeasure T}
    (hint : ∀ x, Integrable (fun t ↦ s t x) (ν : Measure T))
    (hκ : ∀ x ∈ p.support, -1 ≤ ℓ x + integralVec s ν x) : ν.mass ≤ 1 := by
  -- the mean of `ℓ + ∫ s t ∂ν` under `p` is at least `-1`, and at most `-ν T`
  have hlow : -1 ≤ p.sum fun x a ↦ a * (ℓ x + integralVec s ν x) := by
    calc (-1 : ℝ) = p.sum fun x a ↦ a * (-1) := by rw [← Finsupp.sum_mul, hp.2.1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hκ x hx) (hp.1 x)
  have hup : (p.sum fun x a ↦ a * (ℓ x + integralVec s ν x)) ≤ -(ν.mass : ℝ) := by
    calc (p.sum fun x a ↦ a * (ℓ x + integralVec s ν x))
        = ∫ t, (p.sum fun x a ↦ a * s t x) ∂(ν : Measure T) := by
          simp only [mul_add, Finsupp.sum_add, integralVec_apply, zero_add,
            sum_mul_eq_zero_of_mem_finSuppConstraintLaws hp hℓ (L.neg_mem hℓ),
            integral_finsuppSum_mul p fun x _ ↦ hint x]
      _ ≤ ∫ _, (-1 : ℝ) ∂(ν : Measure T) := integral_mono
          (integrable_finsetSum _ fun x _ ↦ (hint x).const_mul _)
          (integrable_const _) hps
      _ = -(ν.mass : ℝ) := by simp
  exact_mod_cast (by linarith : (ν.mass : ℝ) ≤ 1)

/-- **The mass bound of the class** (part of [EVR26, Note 56, Theorem 4 (ii)]). If `p` is a law of
`finSuppConstraintLaws L` (under which the members of `L` have mean zero) with
`∑ x, p x * s t x ≤ -1` for every `t`, every parameter `(ℓ, ν)` of `generatorParams L s` such
that every `t ↦ s t x` is `ν`-integrable has `ν T ≤ 1`. -/
theorem mass_le_one_of_mem_generatorParams (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1) {θ : L × FiniteMeasure T}
    (hθ : θ ∈ generatorParams L s) (hint : ∀ x, Integrable (fun t ↦ s t x) (θ.2 : Measure T)) :
    θ.2.mass ≤ 1 :=
  mass_le_one_of_neg_one_le hp hps θ.1.property hint fun x _ ↦
    neg_one_le_of_mem_generatorParams hθ x

variable [TopologicalSpace T] [CompactSpace T] [BorelSpace T]

/-- A section `t ↦ s t x` of the generators, as a bounded continuous function. -/
private noncomputable def sectionBCF (hs : ∀ x, Continuous fun t ↦ s t x) (x : X) :
    BoundedContinuousFunction T ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ s t x, hs x⟩

omit [MeasurableSpace T] [BorelSpace T] in
private lemma sectionBCF_apply (hs : ∀ x, Continuous fun t ↦ s t x) (x : X) (t : T) :
    sectionBCF hs x t = s t x :=
  rfl

private lemma integrable_section (hs : ∀ x, Continuous fun t ↦ s t x) (ν : FiniteMeasure T)
    (x : X) : Integrable (fun t ↦ s t x) (ν : Measure T) :=
  (sectionBCF hs x).integrable _

private lemma continuous_integralVec (hs : ∀ x, Continuous fun t ↦ s t x) :
    Continuous (integralVec s) :=
  continuous_pi fun x ↦ FiniteMeasure.continuous_integral_boundedContinuousFunction
    (sectionBCF hs x)

/-- Against a measure of mass at most `1`, the integral of a generator section is at most its
supremum. -/
private lemma abs_integralVec_le (hs : ∀ x, Continuous fun t ↦ s t x) {ν : FiniteMeasure T}
    (hν : ν.mass ≤ 1) (x : X) : |integralVec s ν x| ≤ ‖sectionBCF hs x‖ := by
  have h := (sectionBCF hs x).norm_integral_le_mul_norm (μ := (ν : Measure T))
  simp only [sectionBCF_apply, FiniteMeasure.measureReal_univ_eq_mass, Real.norm_eq_abs] at h
  rw [integralVec_apply]
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hν))

/-- **Continuity of the class in its parameters** (part of [EVR26, Note 56, Theorem 4 (ii)]). If
`t ↦ s t x` is continuous for every `x`, then `1 + ℓ + ∫ s t ∂ν` is continuous in `(ℓ, ν)`, for
the topology of pointwise convergence and the topology of weak convergence of the finite measures
on `T`. -/
theorem continuous_generatorMixture (hs : ∀ x, Continuous fun t ↦ s t x) :
    Continuous fun θ : (X → ℝ) × FiniteMeasure T ↦ generatorMixture s θ.1 θ.2 := by
  refine continuous_pi fun x ↦ ?_
  simp only [generatorMixture_apply]
  exact (continuous_const.add ((continuous_apply x).comp continuous_fst)).add
    ((continuous_apply x).comp ((continuous_integralVec hs).comp continuous_snd))

/-- **The members of the class are continuous functions.** If `X` is a topological space,
`(t, x) ↦ s t x` is jointly continuous and `ℓ` is continuous, then `1 + ℓ + ∫ s t ∂ν` is
continuous, for every finite measure `ν` on the compact space `T`. -/
theorem continuous_generatorMixture_right [TopologicalSpace X]
    (hs : Continuous (Function.uncurry s)) {ℓ : X → ℝ} (hℓ : Continuous ℓ) (ν : FiniteMeasure T) :
    Continuous (generatorMixture s ℓ ν) := by
  -- `x ↦ s · x` is continuous into `C(T, ℝ)`, on which the integral is continuous
  let F : C(X, C(T, ℝ)) := ContinuousMap.curry ⟨fun p ↦ s p.2 p.1, hs.comp continuous_swap⟩
  have hF : Continuous fun x ↦ ∫ t, s t x ∂(ν : Measure T) := by
    refine (continuous_integral.comp
      ((ContinuousMap.toLp 1 (ν : Measure T) ℝ).continuous.comp F.continuous)).congr fun x ↦ ?_
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (ν : Measure T) (F x))
  exact ((continuous_const.add hℓ).add hF).congr fun x ↦ (generatorMixture_apply ℓ ν x).symm

/-- The parameters of the class of the normalized generators form a closed set. -/
theorem isClosed_generatorParams (hs : ∀ x, Continuous fun t ↦ s t x) :
    IsClosed (generatorParams L s) := by
  rw [generatorParams, ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_le continuous_const ((continuous_apply x).comp
    ((continuous_generatorMixture hs).comp (continuous_subtypeVal.prodMap continuous_id)))

/-- A lower bound `-1` on the support of `q'`, for `ℓ + ∫ s t ∂ν` with `ℓ` of mean zero under `q'`
and `ν` of mass at most `1`, bounds `ℓ` on that support. -/
private lemma mem_Icc_of_neg_one_le (hs : ∀ x, Continuous fun t ↦ s t x)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ))) {ℓ : X → ℝ} (hℓ : ℓ ∈ L)
    {ν : FiniteMeasure T} (hν : ν.mass ≤ 1) (hκ : ∀ x ∈ q'.support, -1 ≤ ℓ x + integralVec s ν x)
    {y : X} (hy : y ∈ q'.support) :
    ℓ y ∈ Icc (-(1 + ∑ x ∈ q'.support, ‖sectionBCF hs x‖))
      ((1 + ∑ x ∈ q'.support, ‖sectionBCF hs x‖) / q' y) := by
  have hC : 0 ≤ 1 + ∑ x ∈ q'.support, ‖sectionBCF hs x‖ :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  set C := 1 + ∑ x ∈ q'.support, ‖sectionBCF hs x‖
  -- `ℓ ≥ -C` on the support, as `∫ s t ∂ν` is at most the supremum of the section
  have hlow : ∀ x ∈ q'.support, -C ≤ ℓ x := fun x hx ↦ by
    linarith [hκ x hx, (le_abs_self _).trans (abs_integralVec_le hs hν x),
      Finset.single_le_sum (fun x _ ↦ norm_nonneg (sectionBCF hs x)) hx]
  -- and `ℓ + C ≥ 0` has mean `C` under `q'`, as `ℓ` has mean zero
  have hsum : ∑ x ∈ q'.support, q' x * (ℓ x + C) = C := by
    have h0 := sum_mul_eq_zero_of_mem_finSuppConstraintLaws hq' hℓ (L.neg_mem hℓ)
    have h1 := hq'.2.1
    simp only [Finsupp.sum] at h0 h1
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, h1, zero_add, one_mul]
  have hqy : 0 < q' y := (hq'.1 y).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.1 hy))
  have hterm : q' y * (ℓ y + C) ≤ C :=
    le_of_le_of_eq (Finset.single_le_sum (f := fun x ↦ q' x * (ℓ x + C))
      (fun x hx ↦ mul_nonneg (hq'.1 x) (by linarith [hlow x hx])) hy) hsum
  refine ⟨hlow y hy, (le_div_iff₀ hqy).2 ?_⟩
  nlinarith [mul_nonneg hqy.le hC]

/-- The restriction of the compensators to the support of `q'`. -/
private def supportRestrict (L : Submodule ℝ (X → ℝ)) (q' : X →₀ ℝ) : L →ₗ[ℝ] q'.support → ℝ :=
  LinearMap.funLeft ℝ ℝ ((↑) : q'.support → X) ∘ₗ L.subtype

private lemma supportRestrict_apply (ℓ : L) (y : q'.support) :
    supportRestrict L q' ℓ y = (ℓ : X → ℝ) y :=
  rfl

/-- When `L` is determined by its values on the support of `q'`, the restriction to this support is
a closed embedding of `L`, which is then finite-dimensional. -/
private lemma isClosedEmbedding_supportRestrict
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    IsClosedEmbedding (supportRestrict L q') := by
  have := Submodule.finiteDimensional_of_forall_eq_zero q'.support.finite_toSet hLq'
  -- `supportRestrict L q'` is by definition the restriction in the lemma on the kernel
  exact LinearMap.isClosedEmbedding_of_injective
    (Submodule.ker_funLeft_coe_comp_subtype_eq_bot (A := {x | x ∈ q'.support}) hLq')

/-- The parameters with a compensator in given intervals on the support of `q'` and a measure of
mass at most `1` form a compact set, when `L` restricts injectively to the support of `q'`. -/
private lemma isCompact_setOf_mem_Icc_mass_le_one [T2Space T]
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) (C : ℝ) :
    IsCompact {θ : L × FiniteMeasure T |
      (∀ y ∈ q'.support, (θ.1 : X → ℝ) y ∈ Icc (-C) (C / q' y)) ∧ θ.2.mass ≤ 1} := by
  have h := ((isClosedEmbedding_supportRestrict hLq').isCompact_preimage
    (isCompact_univ_pi fun y : q'.support ↦ isCompact_Icc (a := -C) (b := C / q' y))).prod
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace T 1)
  convert h using 1
  ext θ
  simp only [mem_ofPred_eq, mem_prod, mem_preimage, mem_univ_pi, Subtype.forall,
    supportRestrict_apply]

/-- The cone of the integrals of the generators against the finite measures. -/
private noncomputable def integralCone (hs : ∀ x, Continuous fun t ↦ s t x) :
    PointedCone ℝ (X → ℝ) where
  carrier := range (integralVec s)
  add_mem' := by
    rintro _ _ ⟨ν₁, rfl⟩ ⟨ν₂, rfl⟩
    refine ⟨ν₁ + ν₂, funext fun x ↦ ?_⟩
    simp only [integralVec, FiniteMeasure.toMeasure_add, Pi.add_apply]
    exact integral_add_measure (integrable_section hs ν₁ x) (integrable_section hs ν₂ x)
  zero_mem' := ⟨0, funext fun x ↦ by simp [integralVec]⟩
  smul_mem' := by
    rintro c _ ⟨ν, rfl⟩
    refine ⟨(c : ℝ).toNNReal • ν, funext fun x ↦ ?_⟩
    simp only [integralVec_apply, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
      ← Nonneg.coe_smul, Pi.smul_apply, NNReal.smul_def, Real.coe_toNNReal _ c.property]

/-- The cone `{ℓ + ∫ s t ∂ν}` of the members `ℓ` of `L` plus the integrals of the generators. -/
private noncomputable def generatorCone (L : Submodule ℝ (X → ℝ))
    (hs : ∀ x, Continuous fun t ↦ s t x) : PointedCone ℝ (X → ℝ) :=
  (L : PointedCone ℝ (X → ℝ)) ⊔ integralCone hs

private lemma mem_generatorCone_iff {hs : ∀ x, Continuous fun t ↦ s t x} {κ : X → ℝ} :
    κ ∈ generatorCone L hs ↔
      ∃ ℓ ∈ L, ∃ ν : FiniteMeasure T, (fun x ↦ ℓ x + ∫ t, s t x ∂(ν : Measure T)) = κ := by
  rw [generatorCone, Submodule.mem_sup]
  constructor
  · rintro ⟨ℓ, hℓ, _, ⟨ν, rfl⟩, rfl⟩
    exact ⟨ℓ, hℓ, ν, rfl⟩
  · rintro ⟨ℓ, hℓ, ν, rfl⟩
    exact ⟨ℓ, hℓ, integralVec s ν, ⟨ν, rfl⟩, rfl⟩

/-- **The box of the normalized generators is compact** (the compactness step of the proof of
[EVR26, Note 56, Theorem 4]). Let `L` be a vector space of real functions on `X`, and
`s t`, `t` in a compact Hausdorff space `T` with its Borel σ-algebra, real functions on `X` with
`t ↦ s t x` continuous for every `x`. Let `p` and `q'` be laws of `finSuppConstraintLaws L`, that is
finitely supported probability laws under which the members of `L` have nonpositive, hence zero,
means, with `∑ x, p x * s t x ≤ -1` for every `t` (a uniform Slater point) and `L` restricting
injectively to the support of `q'`, which implies that `L` is finite-dimensional. Then for every
finite set `A₀` containing their supports, the functions `ℓ + ∫ s t ∂ν`, with `ℓ ∈ L` and `ν` a
finite measure on `T`, that are at least `-1` on `A₀` form a compact set for the topology of
pointwise convergence. -/
theorem isCompact_setOf_neg_one_le_add_integral [T2Space T]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) {A₀ : Finset X}
    (hpA : p.support ⊆ A₀) (hqA : q'.support ⊆ A₀) :
    IsCompact {κ : X → ℝ | (∃ ℓ ∈ L, ∃ ν : FiniteMeasure T,
      (fun x ↦ ℓ x + ∫ t, s t x ∂(ν : Measure T)) = κ) ∧ ∀ x ∈ A₀, -1 ≤ κ x} := by
  -- the members of the box have their parameters in a compact set
  have h := PointedCone.isCompact_setOf_neg_one_le (K := generatorCone L hs) (A₀ := A₀)
    (F := fun θ : L × FiniteMeasure T ↦ fun x ↦ (θ.1 : X → ℝ) x + integralVec s θ.2 x)
    (fun κ ↦ by simp [mem_generatorCone_iff, integralVec_apply]) (continuous_pi fun x ↦
      ((continuous_apply x).comp (continuous_subtypeVal.comp continuous_fst)).add
        ((continuous_apply x).comp ((continuous_integralVec hs).comp continuous_snd)))
    (isCompact_setOf_mem_Icc_mass_le_one hLq' (1 + ∑ x ∈ q'.support, ‖sectionBCF hs x‖))
    fun θ hθ ↦ by
      have hν := mass_le_one_of_neg_one_le hp hps θ.1.property (integrable_section hs θ.2)
        fun x hx ↦ hθ x (hpA hx)
      exact ⟨fun y hy ↦ mem_Icc_of_neg_one_le hs hq' θ.1.property hν
        (fun x hx ↦ hθ x (hqA hx)) hy, hν⟩
  simpa only [SetLike.mem_coe, mem_generatorCone_iff] using h

/-- **The parameters of the class form a compact set** (part of [EVR26, Note 56,
Theorem 4 (ii)]). For `T`, `L`, `s`, `p` and `q'` as in `isCompact_setOf_neg_one_le_add_integral`,
the parameters `generatorParams L s` form a compact set for the product of the topology of `L`
and the topology of weak convergence of the finite measures on `T`. -/
theorem isCompact_generatorParams [T2Space T]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    IsCompact (generatorParams L s) := by
  refine (isCompact_setOf_mem_Icc_mass_le_one hLq'
    (1 + ∑ x ∈ q'.support, ‖sectionBCF hs x‖)).of_isClosed_subset (isClosed_generatorParams hs)
    fun θ hθ ↦ ?_
  have hν := mass_le_one_of_mem_generatorParams hp hps hθ (integrable_section hs θ.2)
  exact ⟨fun y hy ↦ mem_Icc_of_neg_one_le hs hq' θ.1.property hν
    (fun x _ ↦ neg_one_le_of_mem_generatorParams hθ x) hy, hν⟩

/-- **The parameters of the class form a metrizable space** (part of [EVR26, Note 56,
Theorem 4 (ii)]). For `T`, `L`, `s`, `p` and `q'` as in `isCompact_setOf_neg_one_le_add_integral`,
with `T` moreover metrizable, the compact space `generatorParams L s` is metrizable. -/
theorem metrizableSpace_generatorParams [TopologicalSpace.MetrizableSpace T]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    TopologicalSpace.MetrizableSpace (generatorParams L s) := by
  have := isCompact_iff_compactSpace.1 (isCompact_generatorParams hs hp hps hq' hLq')
  obtain ⟨Φ, hΦ, hΦi⟩ := FiniteMeasure.exists_continuous_injective_nat_nnreal (Ω := T)
  -- the restriction of `ℓ` to the support of `q'` and the image of `ν` by `Φ` determine `(ℓ, ν)`
  have hφ := isClosedEmbedding_supportRestrict hLq'
  exact (((hφ.continuous.prodMap hΦ).comp continuous_subtypeVal).isClosedEmbedding
    ((hφ.injective.prodMap hΦi).comp Subtype.val_injective)).isEmbedding.metrizableSpace

open scoped Classical in
/-- The box of `isCompact_setOf_neg_one_le_add_integral` for the union of the supports of `p` and
`q'`, as a set of members of the cone. -/
private lemma isCompact_box_generatorCone [T2Space T]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    IsCompact {κ ∈ (generatorCone L hs : Set (X → ℝ)) |
      ∀ x ∈ p.support ∪ q'.support, -1 ≤ κ x} := by
  simp only [SetLike.mem_coe, mem_generatorCone_iff]
  exact isCompact_setOf_neg_one_le_add_integral hs hp hps hq' hLq' Finset.subset_union_left
    Finset.subset_union_right

/-- **Domination by the cone of the normalized generators.** For `T`, `L`, `s`, `p` and `q'` as in
`isCompact_setOf_neg_one_le_add_integral`, a function `φ : X → ℝ` with a nonpositive mean under
every finitely supported probability law under which the members of `L` and the `s t` have
nonpositive means is at most `ℓ + ∫ s t ∂ν` at every point, for some `ℓ ∈ L` and some finite measure
`ν` on `T`. -/
theorem exists_le_add_integral_of_forall_sum_mul_nonpos [T2Space T]
    (hs : ∀ x, Continuous fun t ↦ s t x) (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) {φ : X → ℝ}
    (hφ : ∀ q ∈ finSuppConstraintLaws ((L : Set (X → ℝ)) ∪ range s),
      (q.sum fun x a ↦ a * φ x) ≤ 0) :
    ∃ ℓ ∈ L, ∃ ν : FiniteMeasure T, ∀ x, φ x ≤ ℓ x + ∫ t, s t x ∂(ν : Measure T) := by
  have hGK : (L : Set (X → ℝ)) ∪ range s ⊆ generatorCone L hs := by
    rintro g (hg | ⟨t, rfl⟩)
    · exact mem_generatorCone_iff.2 ⟨g, hg, 0, by simp⟩
    · exact mem_generatorCone_iff.2
        ⟨0, L.zero_mem, ⟨Measure.dirac t, inferInstance⟩, funext fun x ↦ by simp⟩
  obtain ⟨κ, hκ, hφκ⟩ := PointedCone.exists_le_of_forall_sum_mul_nonpos hGK
    (isCompact_box_generatorCone hs hp hps hq' hLq') (φ := φ) fun A w hw hw1 hwG ↦ by
      obtain ⟨q, hq, -, hqφ, -⟩ := exists_mem_finSuppConstraintLaws_of_sum hw hw1 hwG
      exact (hqφ φ).symm.trans_le (hφ q hq)
  obtain ⟨ℓ, hℓ, ν, rfl⟩ := mem_generatorCone_iff.1 hκ
  exact ⟨ℓ, hℓ, ν, hφκ⟩

/-- **Normalized generators** [EVR26, Note 56, Theorem 4 (i)]. Let every point be charged by a law
of `finSuppConstraintLaws G`. Let `L` be a vector space of real functions on `X`, and
`s t`, `t` in a compact Hausdorff space `T` with its Borel σ-algebra, real functions on `X` with
`t ↦ s t x` continuous for every `x`, such that every constraint of `G` is `ℓ + c • s t` for some
`ℓ ∈ L`, `c ≥ 0` and `t`. Let `p` and `q'` be laws of `finSuppConstraintLaws L`, that is finitely
supported probability laws under which the members of `L` have nonpositive, hence zero, means
(for instance laws of `finSuppConstraintLaws G`, when the members of `L` have mean zero under
these), with `∑ x, p x * s t x ≤ -1` for every `t` (a uniform Slater point) and `L` restricting
injectively to the support of `q'`, which implies that `L` is finite-dimensional. Then every
finitary bet `f` of `G` is at most `1 + ℓ + ∫ s t ∂ν` at every point, for some parameter `(ℓ, ν)` of
`generatorParams L s`. -/
theorem exists_le_ofReal_generatorMixture_of_mem_finitaryBets [T2Space T]
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) (hf : f ∈ finitaryBets G) :
    ∃ θ ∈ generatorParams L s, ∀ x, f x ≤ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) := by
  -- every constraint `ℓ + c • s t` is `ℓ + ∫ s ∂(c • δ_t)`
  have hGK : G ⊆ generatorCone L hs := by
    rintro g hg
    obtain ⟨ℓ, hℓ, c, t, rfl⟩ := hG g hg
    obtain ⟨δ, hδ⟩ : ∃ δ : FiniteMeasure T, (δ : Measure T) = c • Measure.dirac t :=
      ⟨⟨c • Measure.dirac t, inferInstance⟩, rfl⟩
    refine mem_generatorCone_iff.2 ⟨ℓ, hℓ, δ, funext fun x ↦ ?_⟩
    simp only [hδ, integral_smul_nnreal_measure, integral_dirac, Pi.add_apply, Pi.smul_apply]
  obtain ⟨κ, hκK, hκ1, hκf⟩ := exists_le_one_add_of_mem_finitaryBets hC hGK
    (isCompact_box_generatorCone hs hp hps hq' hLq') hf
  obtain ⟨ℓ, hℓ, ν, rfl⟩ := mem_generatorCone_iff.1 hκK
  refine ⟨(⟨ℓ, hℓ⟩, ν), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [generatorMixture_apply, add_assoc]
    linarith [hκ1 x]
  · rw [generatorMixture_apply, add_assoc]
    exact hκf x

/-- **The finitary bets are the functions below the class of the normalized generators**
[EVR26, Note 56, Theorem 4 (iii)]. Under the hypotheses of
`exists_le_ofReal_generatorMixture_of_mem_finitaryBets`, if moreover the members of `L` have mean
zero and every `s t` has a nonpositive mean under the laws of `finSuppConstraintLaws G`, a function
`f : X → ℝ≥0∞` is a finitary bet of `G` if and only if it is at most `1 + ℓ + ∫ s t ∂ν` at every
point, for some parameter `(ℓ, ν)` of `generatorParams L s`. -/
theorem mem_finitaryBets_iff_exists_le_ofReal_generatorMixture [T2Space T]
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hL : ∀ ℓ ∈ L, ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ a * ℓ x) = 0)
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : ∀ t, ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ a * s t x) ≤ 0)
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    f ∈ finitaryBets G ↔
      ∃ θ ∈ generatorParams L s, ∀ x, f x ≤ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) :=
  ⟨exists_le_ofReal_generatorMixture_of_mem_finitaryBets hC hs hG hp hps hq' hLq',
    fun ⟨θ, hθ, hfθ⟩ ↦ mem_finitaryBets_of_le hfθ
      (ofReal_generatorMixture_mem_finitaryBets hL hsG hθ (integrable_section hs θ.2))⟩

/-- **Normalized generators without compensator** [EVR26, Note 56, Theorem 4 (i), case
`L = {0}`]. Let every point be charged by a law of `finSuppConstraintLaws G`. Let `s t`, `t` in a
compact Hausdorff space `T` with its Borel σ-algebra, be functions on `X` with `t ↦ s t x`
continuous for every `x`, such that every constraint of `G` is a nonnegative multiple of some
`s t`, and let `p` be a finitely supported probability law with `∑ x, p x * s t x ≤ -1` for every
`t` (a uniform Slater point). Then every finitary bet `f` of `G` is at most `1 + ∫ s t ∂ν` at every
point, for a measure `ν` on `T` of mass at most `1` with `∫ s t ∂ν ≥ -1`. -/
theorem exists_le_one_add_integral_of_mem_finitaryBets [T2Space T]
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hG : ∀ g ∈ G, ∃ (c : ℝ≥0) (t : T), g = c • s t) {p : X →₀ ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : (p.sum fun _ a ↦ a) = 1) (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hf : f ∈ finitaryBets G) :
    ∃ ν : Measure T, IsFiniteMeasure ν ∧ ν univ ≤ 1 ∧ (∀ x, -1 ≤ ∫ t, s t x ∂ν) ∧
      ∀ x, f x ≤ ENNReal.ofReal (1 + ∫ t, s t x ∂ν) := by
  -- the case `L = {0}`, where `p` serves as `q'` too
  have hbot (ℓ : X → ℝ) (hℓ : ℓ ∈ (⊥ : Submodule ℝ (X → ℝ))) : ℓ = 0 := (Submodule.mem_bot ℝ).1 hℓ
  have hp : p ∈ finSuppConstraintLaws ((⊥ : Submodule ℝ (X → ℝ)) : Set (X → ℝ)) :=
    ⟨hp0, hp1, fun ℓ hℓ ↦ by simp [hbot ℓ hℓ]⟩
  obtain ⟨⟨ℓ, ν⟩, hθ, hθf⟩ := exists_le_ofReal_generatorMixture_of_mem_finitaryBets hC hs
    (fun g hg ↦ let ⟨c, t, h⟩ := hG g hg; ⟨0, zero_mem _, c, t, by rw [h, zero_add]⟩)
    hp hps hp (fun ℓ hℓ _ ↦ hbot ℓ hℓ) hf
  have hℓ : (ℓ : X → ℝ) = 0 := hbot ℓ ℓ.property
  have hν : ν.mass ≤ 1 := mass_le_one_of_mem_generatorParams hp hps hθ (integrable_section hs ν)
  refine ⟨ν, inferInstance, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← FiniteMeasure.ennreal_mass]
    exact_mod_cast hν
  · have hx := mem_generatorParams_iff.1 hθ x
    rw [generatorMixture_apply, hℓ, Pi.zero_apply, add_zero] at hx
    linarith
  · have hx := hθf x
    rwa [generatorMixture_apply, hℓ, Pi.zero_apply, add_zero] at hx

end Generators

/-! ### Pointwise limits and the effective domain -/

/-- The finitary bets form a closed set for the topology of pointwise convergence on
`X → ℝ≥0∞`. -/
theorem isClosed_finitaryBets : IsClosed (finitaryBets G) := by
  have h : finitaryBets G = ⋂ q ∈ finSuppConstraintLaws G,
      {f : X → ℝ≥0∞ | (q.sum fun x a ↦ ENNReal.ofReal a * f x) ≤ 1} := by
    ext f
    simp only [mem_finitaryBets_iff, mem_iInter, mem_ofPred_eq]
  rw [h]
  refine isClosed_biInter fun q _ ↦ isClosed_le ?_ continuous_const
  exact continuous_finsetSum _ fun x _ ↦
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_apply x)

/-- For measurable constraints `G`, a point charged by a law of `finSuppConstraintLaws G` lies in
the effective domain of the null generated by `G`. -/
theorem mem_effectiveDomain_constraintNull_of_mem_finSuppConstraintLaws [MeasurableSpace X]
    (hG : ∀ g ∈ G, Measurable g) {q : X →₀ ℝ} (hq : q ∈ finSuppConstraintLaws G) {x : X}
    (hqx : 0 < q x) : x ∈ effectiveDomain (constraintNull G) :=
  mem_effectiveDomain_of_sum_smul_dirac_mem
    (sum_smul_dirac_mem_constraintNull_of_mem_finSuppConstraintLaws hG hq)
    (k := ⟨x, Finsupp.mem_support_iff.2 hqx.ne'⟩) (ENNReal.ofReal_pos.2 hqx).ne'

/-- For measurable constraints `G` and a measurable `f : X → ℝ≥0∞`, the mean of `f` under a law of
`finSuppConstraintLaws G` is at most the supremum of the lower integrals of `f` under the members of
the null generated by `G`. -/
theorem sum_le_iSup_lintegral_of_mem_finSuppConstraintLaws [MeasurableSpace X]
    (hG : ∀ g ∈ G, Measurable g) (hf : Measurable f) {q : X →₀ ℝ}
    (hq : q ∈ finSuppConstraintLaws G) :
    (q.sum fun x a ↦ ENNReal.ofReal a * f x) ≤ ⨆ μ ∈ constraintNull G, ∫⁻ x, f x ∂μ := by
  refine le_iSup₂_of_le _ (sum_smul_dirac_mem_constraintNull_of_mem_finSuppConstraintLaws hG hq)
    (le_of_eq ?_)
  rw [lintegral_finsetSum_measure, Finsupp.sum, ← Finset.sum_coe_sort q.support]
  simp [lintegral_smul_measure, lintegral_dirac' _ hf]

/-! ### Linear compensators on an inner product space -/

section InnerFunctions

open LMLExplore
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The point mass at `0` is a law of `finSuppConstraintLaws` for the linear functions
`x ↦ ⟪a, x⟫`. -/
theorem single_zero_mem_finSuppConstraintLaws_innerFunctions :
    Finsupp.single (0 : E) 1 ∈ finSuppConstraintLaws (innerFunctions E : Set (E → ℝ)) := by
  classical
  refine mem_finSuppConstraintLaws_iff.2 ⟨fun x ↦ ?_, by simp [Finsupp.sum_single_index],
    fun ℓ hℓ ↦ ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · obtain ⟨a, rfl⟩ := mem_innerFunctions_iff.1 hℓ
    simp [Finsupp.sum_single_index]

/-- On a finite-dimensional `E`, there is a law of `finSuppConstraintLaws` for the linear
functions `x ↦ ⟪a, x⟫` on whose support a linear function vanishes only if it is zero (condition (I)
of [EVR26, Note 56, Theorem 4]). -/
theorem exists_mem_finSuppConstraintLaws_innerFunctions [FiniteDimensional ℝ E] :
    ∃ q' ∈ finSuppConstraintLaws (innerFunctions E : Set (E → ℝ)),
      ∀ ℓ ∈ innerFunctions E, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0 := by
  classical
  set b := stdOrthonormalBasis ℝ E
  set A : Finset E := insert 0 (Finset.univ.image b ∪ Finset.univ.image fun i ↦ -b i)
  have hA : (0 : ℝ) < A.card := by exact_mod_cast (Finset.insert_nonempty _ _).card_pos
  have hneg : ∀ x ∈ A, -x ∈ A := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl neg_zero
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, (neg_neg _).symm⟩)
  have hsum (ℓ : E → ℝ) (hℓ : ℓ ∈ innerFunctions E) : ∑ x ∈ A, ℓ x = 0 := by
    obtain ⟨a, rfl⟩ := mem_innerFunctions_iff.1 hℓ
    have h : ∑ x ∈ A, ⟪a, x⟫ = ∑ x ∈ A, ⟪a, -x⟫ :=
      Finset.sum_nbij' (fun x ↦ -x) (fun x ↦ -x) hneg hneg (by simp) (by simp) (by simp)
    simp only [inner_neg_right, Finset.sum_neg_distrib] at h
    linarith
  obtain ⟨q, hq, hqA, -, -⟩ := exists_mem_finSuppConstraintLaws_of_sum (G := innerFunctions E)
    (A := A) (w := fun _ ↦ 1 / A.card) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun ℓ hℓ ↦ by rw [← Finset.mul_sum, hsum ℓ hℓ, mul_zero])
  refine ⟨q, hq, fun ℓ hℓ hℓq ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_innerFunctions_iff.1 hℓ
  -- `⟪a, b i⟫ = 0` for every vector `b i` of the basis, so `a = 0`
  have hb (i) : ⟪b i, a⟫ = 0 := by
    have hi : b i ∈ A := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [real_inner_comm]
    exact hℓq _ (Finsupp.mem_support_iff.2 (by rw [hqA _ hi]; positivity))
  have ha : a = 0 := by
    rw [← b.sum_repr' a]
    simp [hb]
  subst ha
  exact funext fun x ↦ inner_zero_left x

end InnerFunctions

end ProbabilityTheory
