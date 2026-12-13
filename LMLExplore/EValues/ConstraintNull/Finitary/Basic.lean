/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Basic
public import LMLExplore.Probability.QuasiSure
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Algebra.Order.BigOperators.Ring.Finset
import LMLExplore.Analysis.Convex.Cone.Dual
import LMLExplore.Analysis.Convex.Simplex
import LMLExplore.Basic.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Prokhorov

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

## Main definitions

* `ProbabilityTheory.finSuppConstraintLaws G`: the finitely supported probability laws under
  which every constraint of `G` has a nonpositive mean.
* `ProbabilityTheory.finitaryBets G`: the functions with mean at most `1` under these laws.

## Main statements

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
* `ProbabilityTheory.exists_le_one_add_of_mem_finitaryBets`: **domination from a compact box**
  [EVR26, Note 56, Theorem 2].
* `ProbabilityTheory.exists_le_one_add_integral_of_mem_finitaryBets`: **normalized generators**,
  continuous in the parameter `t` of a compact Hausdorff space: domination by `1 + ∫ s t ∂ν` with
  `ν` of mass at most `1` [EVR26, Note 56, Theorem 4 (i), case `L = {0}`].
* `ProbabilityTheory.isClosed_finitaryBets`: the finitary bets form a closed set for the topology
  of pointwise convergence.
* `ProbabilityTheory.mem_effectiveDomain_constraintNull_of_mem_finSuppConstraintLaws`: for
  measurable constraints, the points charged by the laws of `finSuppConstraintLaws G` lie in the
  effective domain of the null, so that under (C) a quasi-sure property holds everywhere.

## Implementation notes

*Domination from a compact box.* For a finitary bet `f`, the function `φ = f - 1` has a nonpositive
mean under every law of `finSuppConstraintLaws G`, so some `κ ∈ K` dominates it
(`PointedCone.exists_le_of_forall_sum_mul_nonpos`), and (C) makes `f` finite.

*Normalized generators.* If `∫ s t ∂ν ≥ -1` on the support of `p`, its mean under `p` is at least
`-1` and at most `-ν T`, so the members of the box have their parameters `ν` in the compact set of
the finite measures of mass at most `1` (`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`),
and the box is compact (`PointedCone.isCompact_setOf_neg_one_le`).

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

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  {s : T → X → ℝ}

/-- A section `t ↦ s t x` of the generators, as a bounded continuous function. -/
private noncomputable def sectionBCF (hs : ∀ x, Continuous fun t ↦ s t x) (x : X) :
    BoundedContinuousFunction T ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ s t x, hs x⟩

/-- The integrals of the generators against a finite measure. -/
private noncomputable def integralVec (s : T → X → ℝ) (ν : FiniteMeasure T) : X → ℝ :=
  fun x ↦ ∫ t, s t x ∂(ν : Measure T)

omit [TopologicalSpace T] [CompactSpace T] [BorelSpace T] in
private lemma integralVec_apply (ν : FiniteMeasure T) (x : X) :
    integralVec s ν x = ∫ t, s t x ∂(ν : Measure T) :=
  rfl

private lemma integrable_section (hs : ∀ x, Continuous fun t ↦ s t x) (ν : FiniteMeasure T)
    (x : X) : Integrable (fun t ↦ s t x) (ν : Measure T) :=
  (sectionBCF hs x).integrable _

private lemma continuous_integralVec (hs : ∀ x, Continuous fun t ↦ s t x) :
    Continuous (integralVec s) :=
  continuous_pi fun x ↦ FiniteMeasure.continuous_integral_boundedContinuousFunction
    (sectionBCF hs x)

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

private lemma mem_integralCone_iff {hs : ∀ x, Continuous fun t ↦ s t x} {κ : X → ℝ} :
    κ ∈ integralCone hs ↔ ∃ ν : FiniteMeasure T, integralVec s ν = κ :=
  Iff.rfl

/-- A lower bound `-1` on the support of the Slater point bounds the mass of the measure by `1`. -/
private lemma mass_le_one_of_neg_one_le (hs : ∀ x, Continuous fun t ↦ s t x) {p : X →₀ ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : (p.sum fun _ a ↦ a) = 1)
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1) {ν : FiniteMeasure T}
    (hν : ∀ x ∈ p.support, -1 ≤ integralVec s ν x) : ν.mass ≤ 1 := by
  -- the mean of `∫ s t ∂ν` under `p` is at least `-1` and at most `-ν T`
  have hlow : -1 ≤ p.sum fun x a ↦ a * integralVec s ν x := by
    calc (-1 : ℝ) = p.sum fun x a ↦ a * (-1) := by rw [← Finsupp.sum_mul, hp1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hν x hx) (hp0 x)
  have hint : Integrable (fun t ↦ p.sum fun x a ↦ a * s t x) (ν : Measure T) :=
    integrable_finsetSum _ fun x _ ↦ (integrable_section hs ν x).const_mul _
  have hup : (p.sum fun x a ↦ a * integralVec s ν x) ≤ -(ν.mass : ℝ) := by
    calc (p.sum fun x a ↦ a * integralVec s ν x)
        = ∫ t, (p.sum fun x a ↦ a * s t x) ∂(ν : Measure T) := by
          simp only [Finsupp.sum, integralVec_apply]
          rw [integral_finsetSum _ fun x _ ↦ (integrable_section hs ν x).const_mul _]
          simp_rw [integral_const_mul]
      _ ≤ ∫ _, (-1 : ℝ) ∂(ν : Measure T) := integral_mono hint (integrable_const _) hps
      _ = -(ν.mass : ℝ) := by
          simp [measureReal_def, ← FiniteMeasure.ennreal_mass]
  exact_mod_cast (by linarith : (ν.mass : ℝ) ≤ 1)

/-- **Normalized generators** [EVR26, Note 56, Theorem 4 (i), case `L = {0}`]. Let every point be
charged by a law of `finSuppConstraintLaws G`. Let `s t`, `t` in a compact Hausdorff space `T` with
its Borel σ-algebra, be functions on `X` with `t ↦ s t x` continuous for every `x`, such that every
constraint of `G` is a nonnegative multiple of some `s t`, and let `p` be a finitely supported
probability law with `∑ x, p x * s t x ≤ -1` for every `t` (a uniform Slater point). Then every
finitary bet `f` of `G` is at most `1 + ∫ s t ∂ν` at every point, for a measure `ν` on `T` of mass
at most `1` with `∫ s t ∂ν ≥ -1`. -/
theorem exists_le_one_add_integral_of_mem_finitaryBets [T2Space T]
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hG : ∀ g ∈ G, ∃ (c : ℝ≥0) (t : T), g = c • s t) {p : X →₀ ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : (p.sum fun _ a ↦ a) = 1) (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hf : f ∈ finitaryBets G) :
    ∃ ν : Measure T, IsFiniteMeasure ν ∧ ν univ ≤ 1 ∧ (∀ x, -1 ≤ ∫ t, s t x ∂ν) ∧
      ∀ x, f x ≤ ENNReal.ofReal (1 + ∫ t, s t x ∂ν) := by
  set K := integralCone hs
  have hGK : G ⊆ K := by
    rintro g hg
    obtain ⟨c, t, rfl⟩ := hG g hg
    obtain ⟨δ, hδ⟩ : ∃ δ : FiniteMeasure T, (δ : Measure T) = c • Measure.dirac t :=
      ⟨⟨c • Measure.dirac t, inferInstance⟩, rfl⟩
    refine mem_integralCone_iff.2 ⟨δ, funext fun x ↦ ?_⟩
    simp only [integralVec_apply, hδ, integral_smul_nnreal_measure, integral_dirac,
      Pi.smul_apply]
  have hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ p.support, -1 ≤ κ x} :=
    PointedCone.isCompact_setOf_neg_one_le (fun _ ↦ mem_integralCone_iff)
      (continuous_integralVec hs) (isCompact_setOfPred_finiteMeasure_le_of_compactSpace T 1)
      fun _ ↦ mass_le_one_of_neg_one_le hs hp0 hp1 hps
  obtain ⟨κ, ⟨ν, rfl⟩, hκ1, hκf⟩ := exists_le_one_add_of_mem_finitaryBets hC hGK hbox hf
  refine ⟨ν, inferInstance, ?_, hκ1, hκf⟩
  rw [← FiniteMeasure.ennreal_mass]
  exact_mod_cast mass_le_one_of_neg_one_le hs hp0 hp1 hps fun x _ ↦ hκ1 x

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

end ProbabilityTheory
