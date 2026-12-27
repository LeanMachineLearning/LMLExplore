/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Finitary.CompleteClass
public import LMLExplore.EValues.ConstraintNull.TwoSidedSubPsi.Basic
public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.Analysis.InnerProductSpace.Dual
import LMLExplore.EValues.ConstraintNull.Finitary.KLInf
import LMLExplore.EValues.ConstraintNull.TwoSidedSubPsi.Moments

/-!
# The complete class of the two-sided sub-ψ nulls

Let `E` be a finite-dimensional real inner product space, `ψ : E → ℝ` and `D ⊆ E`, with the
conditions (A1) (with `c₁ > 0`), (A2) and (A3) of
`LMLExplore.EValues.ConstraintNull.TwoSidedSubPsi.Basic` for some `r > 0`. For `a ∈ E` and a
finite measure `ν` on the parameter space `T`, let `h_{a, ν} x = 1 + ⟪a, x⟫ + ∫ k ω x ∂ν(ω)`,
with the kernel `k = subPsiKernel` (`generatorMixture` of
`LMLExplore.EValues.ConstraintNull.Finitary.Basic`). The parameters `(a, ν)` for which `h_{a, ν}`
is nonnegative (`ProbabilityTheory.subPsiClassParams ψ D r`) form a compact metrizable set, with
`ν T ≤ 1` and `a` bounded [EVR26, Note 56, Theorem 9 (2)], and `h_{a, ν} x` is continuous in
`(a, ν)` (`continuous_generatorMixture` with `continuous_subPsiKernel`). Every function
`f : E → ℝ≥0∞`, measurable or not, with mean at most `1` under the members of the two-sided sub-ψ
null carried by finite sets is at most `h_{a, ν}` at every point, for some of these parameters
[EVR26, Note 56, Theorem 9 (3), finitary form].

When `D` contains the closed ball of radius `r` around `0`, the functions `h_{a, ν}` of the class
are continuous e-variables of the null [EVR26, Note 56, Theorem 9 (1)], and the e-variables are the
measurable functions below one of them. The class consists of e-variables without (A3), which gives
the continuity. The admissible members of the class form a minimal complete class, and their
measures `ν` put no mass where the kernel is the constant `-1` [EVR26, Note 56, Theorem 9 (4)].
Under every finite measure, some member of the class has the largest e-power of the null (part of
[EVR26, Note 72, Corollary 6]).

## Main definitions

* `ProbabilityTheory.subPsiClassParams ψ D r`: the parameters `(a, ν)` of the class.

## Main statements

* `ProbabilityTheory.isCompact_subPsiClassParams`,
  `ProbabilityTheory.metrizableSpace_subPsiClassParams`,
  `ProbabilityTheory.mass_le_one_of_mem_subPsiClassParams`,
  `ProbabilityTheory.exists_forall_norm_le_of_mem_subPsiClassParams`: the parameters form a compact
  metrizable set, with `ν T ≤ 1` and `a` bounded [EVR26, Note 56, Theorem 9 (2)].
* `ProbabilityTheory.exists_le_ofReal_generatorMixture_subPsiKernel`: **completeness, finitary
  form** [EVR26, Note 56, Theorem 9 (3)].
* `ProbabilityTheory.continuous_generatorMixture_subPsiKernel`,
  `ProbabilityTheory.isEVar_ofReal_generatorMixture_subPsiKernel`: **the class consists of
  continuous e-variables** [EVR26, Note 56, Theorem 9 (1)].
* `ProbabilityTheory.isEVar_iff_exists_le_ofReal_generatorMixture_subPsiKernel`: the e-variables
  are the measurable functions below a member of the class.
* `ProbabilityTheory.IsEVar.exists_mem_subPsiClassParams_isAdmissibleEVar_le`,
  `isMinimalCompleteClass_isAdmissibleEVar_inter_ofReal_generatorMixture_subPsiKernel` (in the same
  namespace): every e-variable is below an admissible member of the class, and the admissible
  members form a **minimal complete class** [EVR26, Note 56, Theorem 9 (4)].
* `ProbabilityTheory.measure_setOf_subPsiKernel_eq_neg_one_eq_zero_of_isAdmissibleEVar`: the
  admissible members put no mass where the kernel is the constant `-1` [EVR26, Note 56,
  Theorem 9 (4)].
* `ProbabilityTheory.isGreatest_maxEPower_generatorMixture_subPsiKernel`: **the largest e-power is
  attained in the class** (part of [EVR26, Note 72, Corollary 6]).

## Implementation notes

These are conclusions of the normalized generators theorem [EVR26, Note 56, Theorem 4] of
`LMLExplore.EValues.ConstraintNull.Finitary.Basic`, with `X = E`, the constraints
`subPsiConstraints ψ D` without the zero function, the compensators `L` the linear functions
`x ↦ ⟪a, x⟫`, and the generators the kernel at the points of `T`:
* every nonzero constraint is a nonnegative multiple of the kernel plus a member of `L`
  (`exp_inner_sub_sub_one_eq_ite_add_mul_subPsiKernel`), the constraint of the parameter `0` being
  zero by (A1);
* the kernel is continuous in the parameter (`continuous_subPsiKernel`) on the compact space `T`;
* the point mass at `0` is a uniform Slater point, as the kernel is `-1` at `0`
  (`subPsiKernel_zero_right`), and the members of `L` have mean zero under it;
* the uniform law on `{0} ∪ {± b i}`, for an orthonormal basis `b`, gives the members of `L` mean
  zero, and they are determined by their values on its support;
* every point is charged by a finitely supported law of the null
  (`exists_mem_finSuppConstraintLaws_subPsiConstraints_pos`).

The parameters `(ℓ, ν)` of the theorem, with `ℓ ∈ L = LMLExplore.innerFunctions E`, are those
`(a, ν)` here through the linear isomorphism `LMLExplore.innerEquiv` of `E` onto `L`.

The statements on the null use the results on normalized generators of
`LMLExplore.EValues.ConstraintNull.Finitary.CompleteClass`: under the laws of the null, the linear
functions have mean zero (`integral_inner_eq_zero_of_mem_polarNull`) and the kernel has nonpositive
means (`integrable_subPsiKernel_and_integral_nonpos`), which needs the parameters of a ball. The
sequential complete class of [EVR26, Note 56, Theorem 9 (5)] and Corollaries 9.4 and 9.5 are not
here. The proof that the class consists of e-variables is adapted from
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/TwoSidedSubPsi/Validity.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*, and Note 72,
  *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Filter Topology Set Real Function Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

open LMLExplore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ψ : E → ℝ} {D : Set E}
  {r c₁ c₂ : ℝ}

/-! ### The complete class -/

/-- The **parameters of the complete class** of the two-sided sub-ψ null [EVR26, Note 56, §7]: the
pairs `(a, ν)` of a vector and a finite measure on the parameter space for which
`1 + ⟪a, x⟫ + ∫ k ω x ∂ν(ω)` (`generatorMixture` with the kernel `subPsiKernel`) is nonnegative at
every point `x`. -/
noncomputable def subPsiClassParams (ψ : E → ℝ) (D : Set E) (r : ℝ) :
    Set (E × FiniteMeasure (subPsiParams ψ D r)) :=
  {θ | ∀ x, 0 ≤ generatorMixture ((subPsiParams ψ D r).domRestrict subPsiKernel)
    (fun x ↦ ⟪θ.1, x⟫) θ.2 x}

/-- Membership in the parameters of the complete class. -/
theorem mem_subPsiClassParams_iff {θ : E × FiniteMeasure (subPsiParams ψ D r)} :
    θ ∈ subPsiClassParams ψ D r ↔
      ∀ x, 0 ≤ generatorMixture ((subPsiParams ψ D r).domRestrict subPsiKernel)
        (fun x ↦ ⟪θ.1, x⟫) θ.2 x :=
  Iff.rfl

section CompleteClass

variable [FiniteDimensional ℝ E]

/-- The parameters of the class are the preimage of those of the normalized generators. -/
private lemma subPsiClassParams_eq_preimage :
    subPsiClassParams ψ D r = (fun θ ↦ (innerEquiv θ.1, θ.2)) ⁻¹'
      generatorParams (innerFunctions E) ((subPsiParams ψ D r).domRestrict subPsiKernel) := by
  ext θ
  rw [mem_preimage, mem_generatorParams_iff, mem_subPsiClassParams_iff, coe_innerEquiv_apply]

/-- The values of a function `F` at the members of the class are its values at the members of the
class of the normalized generators. -/
private lemma image_subPsiClassParams {β : Type*} (F : (E → ℝ) → β) :
    (fun θ : E × FiniteMeasure (subPsiParams ψ D r) ↦ F (generatorMixture
        ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2)) ''
        subPsiClassParams ψ D r =
      (fun θ : innerFunctions E × FiniteMeasure (subPsiParams ψ D r) ↦ F (generatorMixture
        ((subPsiParams ψ D r).domRestrict subPsiKernel) θ.1 θ.2)) ''
        generatorParams (innerFunctions E) ((subPsiParams ψ D r).domRestrict subPsiKernel) := by
  have hsurj : Surjective fun θ : E × FiniteMeasure (subPsiParams ψ D r) ↦
      ((innerEquiv θ.1 : innerFunctions E), θ.2) :=
    (innerEquiv (E := E)).surjective.prodMap surjective_id
  rw [subPsiClassParams_eq_preimage]
  conv_rhs => rw [← image_preimage_eq (generatorParams _ _) hsurj, image_image]
  simp only [coe_innerEquiv_apply]

/-- The hypotheses of the normalized generators theorem [EVR26, Note 56, Theorem 4] on the
parameter space: it is compact, the kernel is continuous in the parameter, and the point mass at
`0` is a uniform Slater point. -/
private lemma generators_spec (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    CompactSpace (subPsiParams ψ D r) ∧
      (∀ x, Continuous fun t ↦ (subPsiParams ψ D r).domRestrict subPsiKernel t x) ∧
      ∀ t, ((Finsupp.single (0 : E) 1).sum fun x a ↦
        a * (subPsiParams ψ D r).domRestrict subPsiKernel t x) ≤ -1 := by
  have hψ₁' : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l := fun l hl h ↦ (hψ₁ l hl h).1
  refine ⟨isCompact_iff_compactSpace.1 (isCompact_subPsiParams hr hψ₁ hψ₂), fun x ↦
    (continuous_subPsiKernel hr hc₁ hψ₁' hψ₂ hψ₃).comp (continuous_id.prodMk continuous_const),
    fun t ↦ ?_⟩
  rw [Finsupp.sum_single_index (zero_mul _), one_mul, domRestrict_apply,
    subPsiKernel_zero_right hr hc₁ hψ₁' hψ₂ t.property]

omit [FiniteDimensional ℝ E] in
/-- The nonzero constraints are `1 - exp (-ψ l)` times the kernel at a point of the parameter space,
plus a linear function. -/
private lemma exists_eq_add_smul_subPsiKernel (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l) :
    ∀ g ∈ subPsiConstraints ψ D \ {0}, ∃ ℓ ∈ innerFunctions E, ∃ (c : ℝ≥0)
      (t : subPsiParams ψ D r), g = ℓ + c • (subPsiParams ψ D r).domRestrict subPsiKernel t := by
  rintro g ⟨hg, hg0⟩
  obtain ⟨l, hl, rfl⟩ := mem_subPsiConstraints_iff.1 hg
  have hl0 : l ≠ 0 := by
    rintro rfl
    have h := hψ₁ 0 hl (by rw [norm_zero]; exact hr.le)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h
    have hψ0 : ψ 0 = 0 := le_antisymm h.2 h.1
    exact hg0 (funext fun x ↦ by simp [hψ0])
  have hψl : 0 < ψ l := by
    rcases le_or_gt ‖l‖ r with h | h
    · exact (by positivity : 0 < c₁ * ‖l‖ ^ 2).trans_le (hψ₁ l hl h).1
    · obtain ⟨m, hm, hψm⟩ := hψ₂ r hr
      exact hm.trans_le (hψm l hl h.le)
  refine ⟨fun x ↦ if ‖l‖ < r then ⟪l, x⟫ else 0, mem_innerFunctions_iff.2
    ⟨if ‖l‖ < r then l else 0, by split_ifs <;> simp⟩, (1 - exp (-ψ l)).toNNReal,
    ⟨subPsiCoord ψ r l, subPsiCoord_mem_subPsiParams hl hl0⟩, funext fun x ↦ ?_⟩
  rw [exp_inner_sub_sub_one_eq_ite_add_mul_subPsiKernel (r := r) hl0 hψl.ne' x]
  simp only [Pi.add_apply, Pi.smul_apply, domRestrict_apply, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hψl.le)))]

omit [FiniteDimensional ℝ E] in
/-- Every point is charged by a finitely supported law of the nonzero constraints. -/
private lemma exists_mem_finSuppConstraintLaws_sdiff_pos [MeasurableSpace E] [BorelSpace E]
    (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) (y : E) :
    ∃ q ∈ finSuppConstraintLaws (subPsiConstraints ψ D \ {0}), 0 < q y := by
  obtain ⟨q, hq, hqy⟩ := exists_mem_finSuppConstraintLaws_subPsiConstraints_pos hr hc₁
    (fun l hl h ↦ (hψ₁ l hl h).1) hψ₂ hψ₃ y
  exact ⟨q, finSuppConstraintLaws_anti sdiff_subset hq, hqy⟩

/-- **The parameters of the class form a compact set** (part of [EVR26, Note 56, Theorem 9 (2)]),
for the product of the topology of `E` and the topology of weak convergence of the finite
measures on the parameter space, under (A1) with `c₁ > 0`, (A2) and (A3). -/
theorem isCompact_subPsiClassParams (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    IsCompact (subPsiClassParams ψ D r) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  rw [subPsiClassParams_eq_preimage]
  exact ((innerEquiv (E := E)).toHomeomorph.prodCongr (Homeomorph.refl _)).isCompact_preimage.2
    (isCompact_generatorParams hs single_zero_mem_finSuppConstraintLaws_innerFunctions hps hq'
      hLq')

/-- **The parameters of the class form a metrizable space** (part of [EVR26, Note 56,
Theorem 9 (2)]), under (A1) with `c₁ > 0`, (A2) and (A3). -/
theorem metrizableSpace_subPsiClassParams (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    TopologicalSpace.MetrizableSpace (subPsiClassParams ψ D r) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  have := metrizableSpace_generatorParams hs single_zero_mem_finSuppConstraintLaws_innerFunctions
    hps hq' hLq'
  set Φ := (innerEquiv (E := E)).toHomeomorph.prodCongr
    (Homeomorph.refl (FiniteMeasure (subPsiParams ψ D r)))
  have hΦ : ∀ θ ∈ subPsiClassParams ψ D r,
      Φ θ ∈ generatorParams (innerFunctions E) ((subPsiParams ψ D r).domRestrict subPsiKernel) :=
    fun θ hθ ↦ by rwa [subPsiClassParams_eq_preimage] at hθ
  exact ((Φ.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _
    fun θ ↦ hΦ θ θ.property).metrizableSpace

/-- **The measures of the class have mass at most `1`** (part of [EVR26, Note 56,
Theorem 9 (2)]), under (A1) with `c₁ > 0`, (A2) and (A3). -/
theorem mass_le_one_of_mem_subPsiClassParams (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot)
    {θ : E × FiniteMeasure (subPsiParams ψ D r)} (hθ : θ ∈ subPsiClassParams ψ D r) :
    θ.2.mass ≤ 1 := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  exact mass_le_one_of_mem_generatorParams (θ := (innerEquiv θ.1, θ.2))
    single_zero_mem_finSuppConstraintLaws_innerFunctions hps
    (by rwa [subPsiClassParams_eq_preimage] at hθ)
    fun x ↦
      (BoundedContinuousFunction.mkOfCompact ⟨_, hs x⟩).integrable _

/-- **The vectors of the class are bounded** (part of [EVR26, Note 56, Theorem 9 (2)]), under
(A1) with `c₁ > 0`, (A2) and (A3). -/
theorem exists_forall_norm_le_of_mem_subPsiClassParams (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    ∃ R, ∀ θ ∈ subPsiClassParams ψ D r, ‖θ.1‖ ≤ R :=
  (isCompact_subPsiClassParams hr hc₁ hψ₁ hψ₂ hψ₃).exists_bound_of_continuousOn
    continuous_fst.continuousOn

/-- **Every function with mean at most `1` under the finitely supported members of the
two-sided sub-ψ null is below a member of the class** [EVR26, Note 56, Theorem 9 (3), finitary
form]. Let `E` be a finite-dimensional real inner product space with its Borel σ-algebra, `r > 0`,
and `ψ : E → ℝ` with (A1) `c₁ ‖l‖ ^ 2 ≤ ψ l ≤ c₂ ‖l‖ ^ 2` for the parameters `l ∈ D` with
`‖l‖ ≤ r`, where `c₁ > 0`, (A2) `ψ` bounded below by a positive constant on the parameters of
`D` of norm at least `δ`, for every `δ > 0`, and (A3) `⟪l, x⟫ - ψ l → -∞` as `l ∈ D` leaves the
compact subsets of `E`, for every `x`. If `f : E → ℝ≥0∞`, measurable or not, has mean at most `1`
under every probability measure carried by a finite set under which every sub-ψ bet
`exp (⟪l, x⟫ - ψ l)`, `l ∈ D`, has mean at most `1`, then `f x ≤ 1 + ⟪a, x⟫ + ∫ k ω x ∂ν(ω)` at
every point `x`, for some `(a, ν)` in the parameters of the class. -/
theorem exists_le_ofReal_generatorMixture_subPsiKernel [MeasurableSpace E] [BorelSpace E]
    (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) {f : E → ℝ≥0∞}
    (hf : ∀ μ ∈ polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ},
      (∃ s : Finset E, μ (↑s)ᶜ = 0) → ∫⁻ x, f x ∂μ ≤ 1) :
    ∃ θ ∈ subPsiClassParams ψ D r, ∀ x, f x ≤ ENNReal.ofReal (generatorMixture
      ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  -- Step 1: `f` is a finitary bet of the nonzero constraints
  have hfG : f ∈ finitaryBets (subPsiConstraints ψ D \ {0}) := by
    refine mem_finitaryBets_iff.2 fun q hq ↦ ?_
    obtain ⟨hq0, hq1, hqG⟩ := mem_finSuppConstraintLaws_iff.1 hq
    refine mem_finitaryBets_iff.1 (mem_finitaryBets_of_forall_lintegral_le_one
      (fun _ hg ↦ measurable_of_mem_subPsiConstraints hg)
      (by rwa [constraintNull_subPsiConstraints])) q
      (mem_finSuppConstraintLaws_iff.2 ⟨hq0, hq1, fun g hg ↦ ?_⟩)
    by_cases hg0 : g = 0
    · simp [hg0, Finsupp.sum]
    · exact hqG g ⟨hg, hg0⟩
  -- Step 2: the normalized generators theorem
  obtain ⟨θ, hθ, hfθ⟩ := exists_le_ofReal_generatorMixture_of_mem_finitaryBets
    (exists_mem_finSuppConstraintLaws_sdiff_pos hr hc₁ hψ₁ hψ₂ hψ₃) hs
    (exists_eq_add_smul_subPsiKernel hr hc₁ hψ₁ hψ₂)
    single_zero_mem_finSuppConstraintLaws_innerFunctions hps hq' hLq' hfG
  obtain ⟨a, ha⟩ := mem_innerFunctions_iff.1 θ.1.property
  refine ⟨(a, θ.2), fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [ha] using mem_generatorParams_iff.1 hθ x
  · simpa only [ha] using hfθ x

/-! ### The members of the class are e-variables -/

/-- **The members of the class are continuous functions** (part of [EVR26, Note 56,
Theorem 9 (1)]), under (A1) with `c₁ > 0`, (A2) and (A3), for all parameters `(a, ν)`. -/
theorem continuous_generatorMixture_subPsiKernel (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot)
    (θ : E × FiniteMeasure (subPsiParams ψ D r)) :
    Continuous (generatorMixture ((subPsiParams ψ D r).domRestrict subPsiKernel)
      (fun x ↦ ⟪θ.1, x⟫) θ.2) := by
  have := (generators_spec hr hc₁ hψ₁ hψ₂ hψ₃).1
  exact continuous_generatorMixture_right
    (continuous_subPsiKernel hr hc₁ (fun l hl h ↦ (hψ₁ l hl h).1) hψ₂ hψ₃)
    (continuous_const.inner continuous_id) θ.2

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- The nonzero constraints generate the two-sided sub-ψ null. -/
private lemma constraintNull_subPsiConstraints_sdiff :
    constraintNull (subPsiConstraints ψ D \ {0}) =
      polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ} := by
  rw [constraintNull_sdiff_singleton_zero, constraintNull_subPsiConstraints]

/-- The hypotheses on the kernel and on the null under which the class of the normalized generators
consists of e-variables [EVR26, Note 56, Proposition 5]: the kernel is measurable and bounded
below, the linear functions are measurable, and under the laws of the null, the linear functions
have mean zero and the kernel has nonpositive means. -/
private lemma null_spec (hr : 0 < r) (hD : closedBall 0 r ⊆ D) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l) :
    Measurable (uncurry ((subPsiParams ψ D r).domRestrict subPsiKernel)) ∧
      (∃ m, ∀ t x, m ≤ (subPsiParams ψ D r).domRestrict subPsiKernel t x) ∧
      (∀ ℓ ∈ innerFunctions E, Measurable ℓ) ∧
      constraintNull (subPsiConstraints ψ D \ {0}) ⊆
        constraintNull (innerFunctions E : Set (E → ℝ)) ∧
      constraintNull (subPsiConstraints ψ D \ {0}) ⊆
        constraintNull (range ((subPsiParams ψ D r).domRestrict subPsiKernel)) := by
  obtain ⟨M, hM⟩ := exists_forall_neg_le_subPsiKernel hr hc₁ hψ₁ hψ₂
  rw [constraintNull_subPsiConstraints_sdiff]
  refine ⟨measurable_subPsiKernel, ⟨-M, fun t ↦ hM t t.property⟩,
    fun _ hℓ ↦ (continuous_of_mem_innerFunctions hℓ).measurable, ?_, ?_⟩
  · rintro μ ⟨hμ, hμ1 : IsProbabilityMeasure μ⟩
    refine mem_constraintNull_iff.2 ⟨hμ1, fun ℓ hℓ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := mem_innerFunctions_iff.1 hℓ
    have hnorm : Integrable (fun x : E ↦ ‖x‖) μ := by
      simpa using integrable_norm_pow_of_mem_polarNull hr hD hμ 1
    exact ⟨(hnorm.const_mul ‖a‖).mono' (by fun_prop) (ae_of_all _ fun x ↦ norm_inner_le_norm a x),
      (integral_inner_eq_zero_of_mem_polarNull hr hD
        (fun l hl ↦ (hψ₁ l (hD (mem_closedBall_zero_iff.2 hl)) hl).2) hμ a).le⟩
  · rintro μ ⟨hμ, hμ1 : IsProbabilityMeasure μ⟩
    exact mem_constraintNull_range_iff.2 ⟨hμ1, fun t ↦
      integrable_subPsiKernel_and_integral_nonpos hr hD hc₁ hψ₁ hψ₂ hμ t.property⟩

/-- **The class of the two-sided sub-ψ null consists of e-variables** [EVR26, Note 56,
Theorem 9 (1)]. Let `E` be a finite-dimensional real inner product space, `r > 0`, and `D ⊆ E` a
set of parameters that contains the closed ball of radius `r` around `0`. Let `ψ` satisfy (A1) with
`c₁ > 0` and (A2); (A3) is not needed. If `1 + ⟪a, x⟫ + ∫ k ω x ∂ν(ω)` is nonnegative at every
point `x`, then it is an e-variable for the null of the probability measures under which every sub-ψ
bet `exp (⟪l, x⟫ - ψ l)`, `l ∈ D`, has mean at most `1`. -/
theorem isEVar_ofReal_generatorMixture_subPsiKernel (hr : 0 < r) (hD : closedBall 0 r ⊆ D)
    (hc₁ : 0 < c₁) (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    {θ : E × FiniteMeasure (subPsiParams ψ D r)} (hθ : θ ∈ subPsiClassParams ψ D r) :
    IsEVar (fun x ↦ ENNReal.ofReal (generatorMixture
        ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x))
      (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ}) := by
  obtain ⟨hsm, ⟨m, hm⟩, hLm, hL, hsG⟩ := null_spec hr hD hc₁ hψ₁ hψ₂
  rw [subPsiClassParams_eq_preimage] at hθ
  simpa only [coe_innerEquiv_apply, constraintNull_subPsiConstraints_sdiff] using
    isEVar_ofReal_generatorMixture hsm hm hLm hL hsG hθ

/-- **The e-variables of the two-sided sub-ψ null are the measurable functions below a member of
the class** (from [EVR26, Note 56, Theorem 9 (1) and (3)]), under (A1) with `c₁ > 0`, (A2) and
(A3), for a set `D` of parameters that contains the closed ball of radius `r` around `0`. -/
theorem isEVar_iff_exists_le_ofReal_generatorMixture_subPsiKernel (hr : 0 < r)
    (hD : closedBall 0 r ⊆ D) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) {f : E → ℝ≥0∞} :
    IsEVar f (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ}) ↔
      Measurable f ∧ ∃ θ ∈ subPsiClassParams ψ D r, ∀ x, f x ≤ ENNReal.ofReal (generatorMixture
        ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x) :=
  ⟨fun hf ↦ ⟨hf.measurable, exists_le_ofReal_generatorMixture_subPsiKernel hr hc₁ hψ₁ hψ₂ hψ₃
    fun _ hμ _ ↦ hf.lintegral_le_one hμ⟩, fun ⟨hfm, _, hθ, hfθ⟩ ↦
    (isEVar_ofReal_generatorMixture_subPsiKernel hr hD hc₁ hψ₁ hψ₂ hθ).mono hfm hfθ⟩

/-! ### Admissible members and the largest e-power -/

/-- **Every e-variable of the two-sided sub-ψ null is below an admissible member of the class**
(part of [EVR26, Note 56, Theorem 9 (4)]), under (A1) with `c₁ > 0`, (A2) and (A3), for a set `D`
of parameters that contains the closed ball of radius `r` around `0`. -/
theorem IsEVar.exists_mem_subPsiClassParams_isAdmissibleEVar_le (hr : 0 < r)
    (hD : closedBall 0 r ⊆ D) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) {f : E → ℝ≥0∞}
    (hf : IsEVar f (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ})) :
    ∃ θ ∈ subPsiClassParams ψ D r,
      IsAdmissibleEVar (fun x ↦ ENNReal.ofReal (generatorMixture
          ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x))
        (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ}) ∧
      ∀ x, f x ≤ ENNReal.ofReal (generatorMixture
        ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨hsm, ⟨m, hm⟩, hLm, hL, hsG⟩ := null_spec hr hD hc₁ hψ₁ hψ₂
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  rw [← constraintNull_subPsiConstraints_sdiff] at hf ⊢
  obtain ⟨θ, hθ, hadm, hle⟩ := hf.exists_mem_generatorParams_isAdmissibleEVar_le
    (exists_mem_finSuppConstraintLaws_sdiff_pos hr hc₁ hψ₁ hψ₂ hψ₃) hs hsm hm hLm hL
    (exists_eq_add_smul_subPsiKernel hr hc₁ hψ₁ hψ₂) hsG
    single_zero_mem_finSuppConstraintLaws_innerFunctions hps hq' hLq'
  have hθ' : ((innerEquiv (E := E)).symm θ.1, θ.2) ∈ subPsiClassParams ψ D r := by
    rw [subPsiClassParams_eq_preimage, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact hθ
  have ha : (fun x ↦ ⟪(innerEquiv (E := E)).symm θ.1, x⟫) = (θ.1 : E → ℝ) := by
    rw [← coe_innerEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨_, hθ', by simpa only [ha] using hadm, by simpa only [ha] using hle⟩

/-- **The admissible members of the class form a minimal complete class** (part of [EVR26, Note 56,
Theorem 9 (4)]): under (A1) with `c₁ > 0`, (A2) and (A3), for a set `D` of parameters that contains
the closed ball of radius `r` around `0`, they dominate every e-variable of the two-sided sub-ψ
null quasi-surely, and none of them can be removed with its versions. -/
theorem isMinimalCompleteClass_isAdmissibleEVar_inter_ofReal_generatorMixture_subPsiKernel
    (hr : 0 < r) (hD : closedBall 0 r ⊆ D) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    (quasiSure (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ})).IsMinimalCompleteClass
      {f | IsEVar f (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ})}
      ({f | IsAdmissibleEVar f (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ})} ∩
        (fun (θ : E × FiniteMeasure (subPsiParams ψ D r)) x ↦ ENNReal.ofReal (generatorMixture
          ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x)) ''
          subPsiClassParams ψ D r) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨hsm, ⟨m, hm⟩, hLm, hL, hsG⟩ := null_spec hr hD hc₁ hψ₁ hψ₂
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  rw [← constraintNull_subPsiConstraints_sdiff,
    image_subPsiClassParams fun h x ↦ ENNReal.ofReal (h x)]
  exact isMinimalCompleteClass_isAdmissibleEVar_inter_ofReal_generatorMixture
    (exists_mem_finSuppConstraintLaws_sdiff_pos hr hc₁ hψ₁ hψ₂ hψ₃) hs hsm hm hLm hL
    (exists_eq_add_smul_subPsiKernel hr hc₁ hψ₁ hψ₂) hsG
    single_zero_mem_finSuppConstraintLaws_innerFunctions hps hq' hLq'

/-- **The admissible members of the class put no mass where the kernel is the constant `-1`** (part
of [EVR26, Note 56, Theorem 9 (4)]), under (A1) with `c₁ > 0`, (A2) and (A3), for a set `D` of
parameters that contains the closed ball of radius `r` around `0`. The kernel is the constant `-1`
at the points at infinity in particular (`subPsiKernel_inr_infty`). -/
theorem measure_setOf_subPsiKernel_eq_neg_one_eq_zero_of_isAdmissibleEVar (hr : 0 < r)
    (hD : closedBall 0 r ⊆ D) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot)
    {θ : E × FiniteMeasure (subPsiParams ψ D r)} (hθ : θ ∈ subPsiClassParams ψ D r)
    (hadm : IsAdmissibleEVar (fun x ↦ ENNReal.ofReal (generatorMixture
        ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x))
      (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ})) :
    (θ.2 : Measure (subPsiParams ψ D r))
      {t | ∀ x : E, subPsiKernel (t : (ℝ × E × ℝ) ⊕ (OnePoint E × ℝ)) x = -1} = 0 := by
  obtain ⟨_, hs, -⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨hsm, ⟨m, hm⟩, hLm, hL, hsG⟩ := null_spec hr hD hc₁ hψ₁ hψ₂
  obtain ⟨q, hq, -⟩ := exists_mem_finSuppConstraintLaws_sdiff_pos hr hc₁ hψ₁ hψ₂ hψ₃ 0
  have hne : (constraintNull (subPsiConstraints ψ D \ {0})).Nonempty :=
    ⟨_, sum_smul_dirac_mem_constraintNull_of_mem_finSuppConstraintLaws
      (fun _ hg ↦ measurable_of_mem_subPsiConstraints (sdiff_subset hg)) hq⟩
  rw [subPsiClassParams_eq_preimage] at hθ
  rw [← constraintNull_subPsiConstraints_sdiff] at hadm
  refine IsAdmissibleEVar.measure_eq_zero_of_forall_neg (θ := (innerEquiv θ.1, θ.2)) hsm hm
    hLm hL hsG hne (fun x ↦ (BoundedContinuousFunction.mkOfCompact ⟨_, hs x⟩).integrable _) hθ
    (by simpa only [coe_innerEquiv_apply] using hadm) ?_ fun t ht x ↦ (ht x).trans_lt (by norm_num)
  rw [ofPred_forall]
  exact (isClosed_iInter fun x ↦ isClosed_eq (hs x) continuous_const).measurableSet

/-- **The largest e-power of the two-sided sub-ψ null is attained in the class** (part of
[EVR26, Note 72, Corollary 6]), under (A1) with `c₁ > 0`, (A2) and (A3), for a set `D` of parameters
that contains the closed ball of radius `r` around `0`: for every finite measure `Q`, it is the
maximum of the expected logarithm of `1 + ⟪a, x⟫ + ∫ k ω x ∂ν(ω)` under `Q`, over the parameters
`(a, ν)` of the class. No integrability under `Q` is assumed, and the value may be `⊤`. -/
theorem isGreatest_maxEPower_generatorMixture_subPsiKernel (hr : 0 < r) (hD : closedBall 0 r ⊆ D)
    (hc₁ : 0 < c₁) (hψ₁ : ∀ l ∈ D, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot)
    (Q : Measure E) [IsFiniteMeasure Q] :
    IsGreatest ((fun θ : E × FiniteMeasure (subPsiParams ψ D r) ↦
        ∫ᵉ x, ENNReal.log (ENNReal.ofReal (generatorMixture
          ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x)) ∂Q) ''
        subPsiClassParams ψ D r)
      (maxEPower Q (polarNull (subPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ})) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨hsm, ⟨m, hm⟩, hLm, hL, hsG⟩ := null_spec hr hD hc₁ hψ₁ hψ₂
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  rw [← constraintNull_subPsiConstraints_sdiff,
    image_subPsiClassParams fun h ↦ ∫ᵉ x, ENNReal.log (ENNReal.ofReal (h x)) ∂Q]
  exact isGreatest_maxEPower_generatorMixture
    (exists_mem_finSuppConstraintLaws_sdiff_pos hr hc₁ hψ₁ hψ₂ hψ₃) hs hsm hm hLm hL
    (exists_eq_add_smul_subPsiKernel hr hc₁ hψ₁ hψ₂) hsG
    single_zero_mem_finSuppConstraintLaws_innerFunctions hps hq' hLq' Q

end CompleteClass

end ProbabilityTheory
