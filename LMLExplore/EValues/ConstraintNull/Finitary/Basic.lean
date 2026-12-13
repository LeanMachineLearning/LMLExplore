/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Basic
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Metrizable.Basic
import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.LinearAlgebra.Pi
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import LMLExplore.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Convex.Cone.Dual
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
[EVR26, Note 56, Theorem 2]. No constraint qualification is needed. The box is compact for the cone
of the integrals `∫ s t ∂ν` of a family `s t`, `t ∈ T`, of *normalized generators* continuous in
`t` on a compact Hausdorff space `T` (with its Borel σ-algebra), against the finite measures `ν` on
`T`, when every constraint is a nonnegative multiple of a generator and a finitely supported
probability law `p` is a uniform Slater point, `∑ x, p x * s t x ≤ -1` for every `t`. Every
finitary bet is then at most `1 + ∫ s t ∂ν` for a measure `ν` of mass at most `1`
[EVR26, Note 56, Theorem 4 (i), case `L = {0}`].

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
* `ProbabilityTheory.isCompact_setOf_neg_one_le`: the box of a cone parametrized by a continuous map
  is compact when its members have their parameters in a compact set.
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
* `ProbabilityTheory.exists_le_ofReal_generatorMixture_of_mem_finitaryBets`: **normalized
  generators**: every finitary bet is below a member of the class [EVR26, Note 56, Theorem 4 (i)].
* `ProbabilityTheory.ofReal_generatorMixture_mem_finitaryBets`,
  `ProbabilityTheory.mem_finitaryBets_iff_exists_le_ofReal_generatorMixture`: when the
  generators have nonpositive means, the members of the class are finitary bets, and the finitary
  bets are the functions below one of them [EVR26, Note 56, Theorem 4 (iii)].
* `MeasureTheory.FiniteMeasure.exists_continuous_injective_nat_nnreal` (in
  `LMLExplore.MeasureTheory.Measure.FiniteMeasure`) is the general fact behind the metrizability.

## Implementation notes

*Domination from a compact box.* On a finite set `A ⊇ A₀`, the restrictions to `A` of the members
of `K`, minus the nonnegative vectors, form a pointed convex cone, closed because lower bounds on
`A₀` confine the members to multiples of the compact box (`LMLExplore.isClosed_setOf_exists_le`).
If the restriction of `f - 1` is not in it, Mathlib's `ProperCone.hyperplane_separation_point` gives
a separating functional, whose weights at the points of `A` are nonnegative, and after
normalization a law of `finSuppConstraintLaws G` under which `f` has mean above `1`. The finite
intersection property in the compact box then gives one `κ` for all points.

*Normalized generators.* If `ℓ + ∫ s t ∂ν ≥ -1` on the supports of `p` and `q'`, its mean under
`p`, that of `∫ s t ∂ν`, is at least `-1` and at most `-ν T`. Then `ℓ` is at least `-1` minus the
suprema of the `|s t x|` on the support of `q'`, and its mean zero under `q'` bounds it above there.
As `L` restricts injectively to that support, the restriction is a closed embedding of `L`
(`LinearMap.isClosedEmbedding_of_injective`), so these bounds and the compactness of the finite
measures of mass at most `1` (`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`) give a
compact set of parameters. It contains the parameters of the members of the box, which is then
compact (`ProbabilityTheory.isCompact_setOf_neg_one_le`), and the parameters of the class form a
closed subset of it. Theorem 2 applied to the cone `{ℓ + ∫ s t ∂ν}` gives the domination.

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
has a nonpositive mean, give a law of `finSuppConstraintLaws G` with these weights. -/
theorem exists_mem_finSuppConstraintLaws_of_sum {A : Finset X} {w : X → ℝ}
    (hw : ∀ x ∈ A, 0 ≤ w x) (hw1 : ∑ x ∈ A, w x = 1)
    (hwG : ∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) :
    ∃ q ∈ finSuppConstraintLaws G, (∀ x ∈ A, q x = w x) ∧
      ∀ e : X → ℝ≥0∞, (q.sum fun x a ↦ ENNReal.ofReal a * e x) =
        ∑ x ∈ A, ENNReal.ofReal (w x) * e x := by
  classical
  refine ⟨Finsupp.indicator A fun x _ ↦ w x, ⟨fun x ↦ ?_, ?_, fun g hg ↦ ?_⟩,
    fun x hx ↦ Finsupp.indicator_of_mem hx _, fun e ↦ ?_⟩
  · rw [Finsupp.indicator_apply]
    split_ifs with hx
    exacts [hw x hx, le_rfl]
  · rwa [Finsupp.sum_indicator_index w fun _ _ ↦ rfl]
  · rw [Finsupp.sum_indicator_index (h := fun x a ↦ a * g x) w fun _ _ ↦ zero_mul _]
    exact hwG g hg
  · exact Finsupp.sum_indicator_index w fun _ _ ↦ by simp

/-- The mean of a finitary bet under nonnegative weights `w` on a finite set, of total mass `1`,
under which every constraint has a nonpositive mean, is at most `1`. -/
theorem sum_ofReal_mul_le_one_of_mem_finitaryBets (hf : f ∈ finitaryBets G) {A : Finset X}
    {w : X → ℝ} (hw : ∀ x ∈ A, 0 ≤ w x) (hw1 : ∑ x ∈ A, w x = 1)
    (hwG : ∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) :
    ∑ x ∈ A, ENNReal.ofReal (w x) * f x ≤ 1 := by
  obtain ⟨q, hq, -, hqe⟩ := exists_mem_finSuppConstraintLaws_of_sum hw hw1 hwG
  rw [← hqe]
  exact hf q hq

/-- Under nonnegative weights `w` on a finite set `A`, under which every constraint has a
nonpositive mean, the mean of the real values `(f x).toReal` of a finitary bet is at most the total
weight. -/
theorem sum_mul_toReal_le_sum_of_mem_finitaryBets (hf : f ∈ finitaryBets G) {A : Finset X}
    {w : X → ℝ} (hw : ∀ x ∈ A, 0 ≤ w x) (hwG : ∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) :
    ∑ x ∈ A, w x * (f x).toReal ≤ ∑ x ∈ A, w x := by
  rcases (Finset.sum_nonneg hw).eq_or_lt with hW0 | hW0
  · -- all the weights vanish
    rw [← hW0]
    refine (Finset.sum_eq_zero fun x hx ↦ ?_).le
    rw [(Finset.sum_eq_zero_iff_of_nonneg hw).1 hW0.symm x hx, zero_mul]
  set W := ∑ x ∈ A, w x
  -- the normalized weights `w / W` are a law of `finSuppConstraintLaws G`
  have hle := sum_ofReal_mul_le_one_of_mem_finitaryBets hf (w := fun x ↦ w x / W)
    (fun x hx ↦ div_nonneg (hw x hx) hW0.le) (by rw [← Finset.sum_div, div_self hW0.ne'])
    (fun g hg ↦ by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (hwG g hg) hW0.le)
  -- every term of the mean is at most `1`, hence finite
  have heq : ∑ x ∈ A, w x / W * (f x).toReal =
      (∑ x ∈ A, ENNReal.ofReal (w x / W) * f x).toReal := by
    rw [ENNReal.toReal_sum fun x hx ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) hx).trans hle)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hw x hx) hW0.le)]
  have h : ∑ x ∈ A, w x / W * (f x).toReal ≤ 1 := by
    rw [heq]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (hle.trans ENNReal.ofReal_one.ge)
  rw [← div_le_one hW0, Finset.sum_div]
  exact le_of_eq_of_le (Finset.sum_congr rfl fun x _ ↦ by ring) h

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

/-! ### Domination from a compact box -/

section Box

variable {K : PointedCone ℝ (X → ℝ)} {A₀ : Finset X}

/-- **Compactness of the box of a parametrized cone.** Let the members of `K` be the functions
`F θ`, for a map `F` continuous for the topology of pointwise convergence, and let a compact set `S`
contain every parameter `θ` with `F θ ≥ -1` on the finite set `A₀`. Then the box
`{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` is compact. -/
theorem isCompact_setOf_neg_one_le {Θ : Type*} [TopologicalSpace Θ] {F : Θ → X → ℝ} {S : Set Θ}
    (hK : ∀ κ, κ ∈ K ↔ ∃ θ, F θ = κ) (hF : Continuous F) (hS : IsCompact S)
    (h : ∀ θ, (∀ x ∈ A₀, -1 ≤ F θ x) → θ ∈ S) :
    IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x} := by
  -- the box is the image of a closed subset of `S`
  have heq : {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x} =
      F '' {θ | ∀ x ∈ A₀, -1 ≤ F θ x} := by
    ext κ
    simp only [SetLike.mem_coe, hK, mem_ofPred_eq, mem_image]
    grind
  rw [heq]
  refine (hS.of_isClosed_subset ?_ fun θ hθ ↦ h θ (mem_ofPred.1 hθ)).image hF
  simp only [ofPred_forall]
  exact isClosed_biInter fun x _ ↦ isClosed_le continuous_const ((continuous_apply x).comp hF)

/-- Lower bounds on a finite set `A₀` put the members of `K` in a multiple of the compact box. -/
private lemma isCompact_setOf_neg_le
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) {R : ℝ} (hR : 1 ≤ R) :
    IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -R ≤ κ x} := by
  have hR0 : 0 < R := by linarith
  have heq : {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -R ≤ κ x} =
      (fun κ ↦ R • κ) '' {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x} := by
    ext κ
    constructor
    · rintro ⟨hκ, hκA⟩
      refine ⟨R⁻¹ • κ, ⟨K.smul_mem (inv_nonneg.2 hR0.le) hκ, fun x hx ↦ ?_⟩, ?_⟩
      · have := hκA x hx
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [le_inv_mul_iff₀ hR0]
        linarith
      · simp [smul_smul, hR0.ne']
    · rintro ⟨β, ⟨hβ, hβA⟩, rfl⟩
      refine ⟨K.smul_mem hR0.le hβ, fun x hx ↦ ?_⟩
      have := hβA x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
  rw [heq]
  exact hbox.image (continuous_const_smul R)

/-- On a finite set `A`, the restrictions of the members of `K` minus the nonnegative vectors
form a closed pointed convex cone, when the box of `K` on `A₀ ⊆ A` is compact. -/
private noncomputable def boxCone (K : PointedCone ℝ (X → ℝ)) (A : Finset X) :
    PointedCone ℝ (A → ℝ) where
  carrier := {v | ∃ κ ∈ K, ∀ i, v i ≤ κ i}
  add_mem' := by
    rintro v₁ v₂ ⟨κ₁, hκ₁, h₁⟩ ⟨κ₂, hκ₂, h₂⟩
    exact ⟨κ₁ + κ₂, K.add_mem hκ₁ hκ₂, fun i ↦ add_le_add (h₁ i) (h₂ i)⟩
  zero_mem' := ⟨0, K.zero_mem, fun _ ↦ le_rfl⟩
  smul_mem' := by
    rintro c v ⟨κ, hκ, h⟩
    refine ⟨c • κ, K.smul_mem' c hκ, fun i ↦ ?_⟩
    simp only [← Nonneg.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h i) c.property

private lemma mem_boxCone_iff {A : Finset X} {v : A → ℝ} :
    v ∈ boxCone K A ↔ ∃ κ ∈ K, ∀ i, v i ≤ κ i :=
  Iff.rfl

private lemma isClosed_boxCone
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) {A : Finset X}
    (hA : A₀ ⊆ A) : IsClosed (boxCone K A : Set (A → ℝ)) := by
  have heq : (boxCone K A : Set (A → ℝ)) =
      {v : A → ℝ | ∃ κ : (K : Set (X → ℝ)), v ≤ fun i : A ↦ (κ : X → ℝ) i} := by
    ext v
    exact ⟨fun ⟨κ, hκ, h⟩ ↦ ⟨⟨κ, hκ⟩, h⟩, fun ⟨κ, h⟩ ↦ ⟨κ, κ.property, h⟩⟩
  rw [heq]
  refine LMLExplore.isClosed_setOf_exists_le
    (continuous_pi fun i : A ↦ (continuous_apply (i : X)).comp continuous_subtypeVal) fun R ↦ ?_
  refine ⟨Subtype.val ⁻¹' {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -max R 1 ≤ κ x},
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_setOf_neg_le hbox (le_max_right R 1)) (fun κ hκ ↦ ⟨⟨κ, hκ.1⟩, rfl⟩),
    fun κ v hv hκ ↦ ⟨κ.property, fun x hx ↦ ?_⟩⟩
  have h1 := neg_le_of_abs_le (hv ⟨x, hA hx⟩)
  have h2 := hκ ⟨x, hA hx⟩
  have h3 := le_max_left R 1
  simp only at h2
  linarith

/-- **Separation on a finite set.** On a finite set `A ⊇ A₀`, a finitary bet is dominated by
`1 + κ` for some `κ ∈ K`. -/
private lemma exists_toReal_le_one_add_on_finset (hGK : G ⊆ K)
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) (hf : f ∈ finitaryBets G)
    {A : Finset X} (hA : A₀ ⊆ A) :
    ∃ κ ∈ K, ∀ x ∈ A, (f x).toReal ≤ 1 + κ x := by
  classical
  set C : ProperCone ℝ (A → ℝ) := ⟨boxCone K A, isClosed_boxCone hbox hA⟩
  by_cases hv : (fun i : A ↦ (f i).toReal - 1) ∈ C
  · obtain ⟨κ, hκ, h⟩ := hv
    exact ⟨κ, hκ, fun x hx ↦ by linarith [h ⟨x, hx⟩]⟩
  exfalso
  obtain ⟨φ, hφC, hφv⟩ := C.hyperplane_separation_point hv
  -- the weights `w x = -φ (Pi.single x 1)` of the separating functional at the points of `A`
  set w : X → ℝ := fun x ↦ if hx : x ∈ A then -φ (Pi.single ⟨x, hx⟩ 1) else 0 with hw
  have hφsum (κ : X → ℝ) : φ (fun i : A ↦ κ i) = -∑ x ∈ A, w x * κ x := by
    have h := LinearMap.apply_eq_sum_smul_apply_single (φ : (A → ℝ) →ₗ[ℝ] ℝ) fun i : A ↦ κ i
    rw [ContinuousLinearMap.coe_coe] at h
    rw [h, ← Finset.sum_coe_sort A, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hw, mul_comm]
  have hw0 : ∀ x ∈ A, 0 ≤ w x := fun x hx ↦ by
    have h := hφC (x := -Pi.single ⟨x, hx⟩ 1) ⟨0, K.zero_mem, fun j ↦ by
      simp only [Pi.neg_apply, Pi.zero_apply, neg_nonpos, Pi.single_apply]
      split_ifs <;> norm_num⟩
    simpa [hw, hx] using h
  -- every member of `K`, hence every constraint, has a nonpositive mean under the weights
  have hwK : ∀ κ ∈ K, ∑ x ∈ A, w x * κ x ≤ 0 := fun κ hκ ↦ by
    have h := hφC (x := fun i : A ↦ κ i) ⟨κ, hκ, fun _ ↦ le_rfl⟩
    linarith [hφsum κ]
  -- and `f - 1` has a positive mean, which the finitary bet rules out
  have hpos : 0 < ∑ x ∈ A, w x * ((f x).toReal - 1) := by
    linarith [hφsum fun x ↦ (f x).toReal - 1]
  have hle := sum_mul_toReal_le_sum_of_mem_finitaryBets hf hw0 fun g hg ↦ hwK g (hGK hg)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hpos
  linarith

/-- **Domination from a compact box** [EVR26, Note 56, Theorem 2]. Let every point be charged by a
law of `finSuppConstraintLaws G`, and let `K ⊇ G` be a pointed convex cone (containing `0`)
whose box `{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` is compact for the topology of pointwise convergence, for
a finite set `A₀`. Then every finitary bet `f` of `G` is at most `1 + κ` at every point, for some
`κ ∈ K` with `κ ≥ -1`, in particular in the box. -/
theorem exists_le_one_add_of_mem_finitaryBets
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hGK : G ⊆ K)
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) (hf : f ∈ finitaryBets G) :
    ∃ κ ∈ K, (∀ x, -1 ≤ κ x) ∧ ∀ x, f x ≤ ENNReal.ofReal (1 + κ x) := by
  classical
  have hfin : ∀ x, f x ≠ ⊤ := fun x ↦
    let ⟨_, hq, hqx⟩ := hC x
    ne_top_of_mem_finitaryBets hf hq hqx
  set t : X → Set (X → ℝ) := fun x ↦ {κ | (f x).toReal ≤ 1 + κ x}
  have ht : ∀ x, IsClosed (t x) := fun x ↦
    isClosed_le continuous_const (continuous_const.add (continuous_apply x))
  have hfip : ∀ u : Finset X,
      ({κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x} ∩ ⋂ x ∈ u, t x).Nonempty := by
    intro u
    obtain ⟨κ, hκ, h⟩ :=
      exists_toReal_le_one_add_on_finset hGK hbox hf (Finset.subset_union_left (s₂ := u))
    refine ⟨κ, ⟨hκ, fun x hx ↦ ?_⟩, mem_iInter₂.2 fun x hx ↦ h x (Finset.mem_union_right _ hx)⟩
    linarith [h x (Finset.mem_union_left _ hx), ENNReal.toReal_nonneg (a := f x)]
  obtain ⟨κ, ⟨hκ, -⟩, hκt⟩ := hbox.inter_iInter_nonempty t ht hfip
  have hκx (x : X) : (f x).toReal ≤ 1 + κ x := mem_iInter.1 hκt x
  refine ⟨κ, hκ, fun x ↦ by linarith [hκx x, ENNReal.toReal_nonneg (a := f x)], fun x ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin x)]
  exact ENNReal.ofReal_le_ofReal (hκx x)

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
  have hker : LinearMap.ker (supportRestrict L q') = ⊥ := LinearMap.ker_eq_bot'.2 fun ℓ hℓ ↦
    Subtype.ext <| hLq' ℓ ℓ.property fun x hx ↦ congrFun hℓ ⟨x, hx⟩
  -- `L` injects into the functions on a finite set
  have : FiniteDimensional ℝ L := .of_injective _ (LinearMap.ker_eq_bot.1 hker)
  exact LinearMap.isClosedEmbedding_of_injective hker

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
  have h := isCompact_setOf_neg_one_le (K := generatorCone L hs) (A₀ := A₀)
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
  classical
  -- every constraint `ℓ + c • s t` is `ℓ + ∫ s ∂(c • δ_t)`
  have hGK : G ⊆ generatorCone L hs := by
    rintro g hg
    obtain ⟨ℓ, hℓ, c, t, rfl⟩ := hG g hg
    obtain ⟨δ, hδ⟩ : ∃ δ : FiniteMeasure T, (δ : Measure T) = c • Measure.dirac t :=
      ⟨⟨c • Measure.dirac t, inferInstance⟩, rfl⟩
    refine mem_generatorCone_iff.2 ⟨ℓ, hℓ, δ, funext fun x ↦ ?_⟩
    simp only [hδ, integral_smul_nnreal_measure, integral_dirac, Pi.add_apply, Pi.smul_apply]
  have hbox : IsCompact {κ ∈ (generatorCone L hs : Set (X → ℝ)) |
      ∀ x ∈ p.support ∪ q'.support, -1 ≤ κ x} := by
    simp only [SetLike.mem_coe, mem_generatorCone_iff]
    exact isCompact_setOf_neg_one_le_add_integral hs hp hps hq' hLq' Finset.subset_union_left
      Finset.subset_union_right
  obtain ⟨κ, hκK, hκ1, hκf⟩ := exists_le_one_add_of_mem_finitaryBets hC hGK hbox hf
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

end ProbabilityTheory
