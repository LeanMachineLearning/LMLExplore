/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.TwoSidedSubPsi.Basic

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

## Implementation notes

These are conclusions of the normalized generators theorem [EVR26, Note 56, Theorem 4] of
`LMLExplore.EValues.ConstraintNull.Finitary.Basic`, with `X = E`, the constraints
`innerSubPsiConstraints ψ D` without the zero function, the compensators `L` the linear functions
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
  (`exists_mem_finSuppConstraintLaws_innerSubPsiConstraints_pos`).

The parameters `(ℓ, ν)` of the theorem, with `ℓ ∈ L`, are those `(a, ν)` here through the linear
isomorphism `a ↦ (x ↦ ⟪a, x⟫)` of `E` onto `L`. The remaining items of [EVR26, Note 56, Theorem 9]
(the members of the class are e-variables; the e-variables of the null are the measurable functions
below one of them; the minimal complete class; the sequential complete class) and Corollaries 9.4
and 9.5 are not here.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*.
-/

public section

open MeasureTheory Filter Topology Set Real Function Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ψ : E → ℝ} {D : Set E}
  {r c₁ c₂ : ℝ}

/-! ### The complete class -/

/-- The linear functions `x ↦ ⟪a, x⟫` on `E`, the compensators of the class. -/
private noncomputable def innerFunctions (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Submodule ℝ (E → ℝ) :=
  LinearMap.range (LinearMap.ltoFun ℝ E ℝ ℝ ∘ₗ innerₗ E)

private lemma mem_innerFunctions_iff {ℓ : E → ℝ} :
    ℓ ∈ innerFunctions E ↔ ∃ a, (fun x ↦ ⟪a, x⟫) = ℓ := by
  have h (a : E) : ⇑(innerₗ E a) = fun x ↦ ⟪a, x⟫ := funext (innerₗ_apply_apply a)
  simp only [innerFunctions, LinearMap.mem_range, LinearMap.coe_comp, comp_apply,
    LinearMap.ltoFun_apply, h]

/-- The point mass at `0` is a uniform Slater point for the linear functions. -/
private lemma single_zero_mem_finSuppConstraintLaws :
    Finsupp.single (0 : E) 1 ∈ finSuppConstraintLaws (innerFunctions E : Set (E → ℝ)) := by
  classical
  refine mem_finSuppConstraintLaws_iff.2 ⟨fun x ↦ ?_, by simp [Finsupp.sum_single_index],
    fun ℓ hℓ ↦ ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · obtain ⟨a, rfl⟩ := mem_innerFunctions_iff.1 hℓ
    simp [Finsupp.sum_single_index]

/-- A finitely supported symmetric law, with mean zero for the linear functions, on whose support
the linear functions are determined (condition (I) of [EVR26, Note 56, Theorem 4]). -/
private lemma exists_mem_finSuppConstraintLaws_innerFunctions [FiniteDimensional ℝ E] :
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

/-- The linear isomorphism `a ↦ (x ↦ ⟪a, x⟫)` of `E` onto the linear functions. -/
private noncomputable def innerEquiv [FiniteDimensional ℝ E] : E ≃L[ℝ] innerFunctions E :=
  (LinearEquiv.ofInjective (LinearMap.ltoFun ℝ E ℝ ℝ ∘ₗ innerₗ E) fun _ _ h ↦
    ext_inner_right ℝ fun v ↦ congrFun h v).toContinuousLinearEquiv

private lemma coe_innerEquiv_apply [FiniteDimensional ℝ E] (a : E) :
    ((innerEquiv a : innerFunctions E) : E → ℝ) = fun x ↦ ⟪a, x⟫ :=
  rfl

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

/-- The hypotheses of the normalized generators theorem [EVR26, Note 56, Theorem 4] on the
parameter space: it is compact, the kernel is continuous in the parameter, and the point mass at
`0` is a uniform Slater point. -/
private lemma generators_spec (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    CompactSpace (subPsiParams ψ D r) ∧
      (∀ x, Continuous fun t ↦ (subPsiParams ψ D r).domRestrict subPsiKernel t x) ∧
      ∀ t, ((Finsupp.single (0 : E) 1).sum fun x a ↦
        a * (subPsiParams ψ D r).domRestrict subPsiKernel t x) ≤ -1 := by
  refine ⟨isCompact_iff_compactSpace.1 (isCompact_subPsiParams hr hψ₁ hψ₂), fun x ↦
    (continuous_subPsiKernel hr hc₁ hψ₁ hψ₂ hψ₃).comp (continuous_id.prodMk continuous_const),
    fun t ↦ ?_⟩
  rw [Finsupp.sum_single_index (zero_mul _), one_mul, domRestrict_apply,
    subPsiKernel_zero_right hr hc₁ hψ₁ hψ₂ t.property]

/-- **The parameters of the class form a compact set** (part of [EVR26, Note 56, Theorem 9 (2)]),
for the product of the topology of `E` and the topology of weak convergence of the finite
measures on the parameter space, under (A1) with `c₁ > 0`, (A2) and (A3). -/
theorem isCompact_subPsiClassParams (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    IsCompact (subPsiClassParams ψ D r) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  rw [subPsiClassParams_eq_preimage]
  exact ((innerEquiv (E := E)).toHomeomorph.prodCongr (Homeomorph.refl _)).isCompact_preimage.2
    (isCompact_generatorParams hs single_zero_mem_finSuppConstraintLaws hps hq' hLq')

/-- **The parameters of the class form a metrizable space** (part of [EVR26, Note 56,
Theorem 9 (2)]), under (A1) with `c₁ > 0`, (A2) and (A3). -/
theorem metrizableSpace_subPsiClassParams (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    TopologicalSpace.MetrizableSpace (subPsiClassParams ψ D r) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  have := metrizableSpace_generatorParams hs single_zero_mem_finSuppConstraintLaws hps hq' hLq'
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
    (hψ₁ : ∀ l, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot)
    {θ : E × FiniteMeasure (subPsiParams ψ D r)} (hθ : θ ∈ subPsiClassParams ψ D r) :
    θ.2.mass ≤ 1 := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  exact mass_le_one_of_mem_generatorParams (θ := (innerEquiv θ.1, θ.2))
    single_zero_mem_finSuppConstraintLaws hps (by rwa [subPsiClassParams_eq_preimage] at hθ)
    fun x ↦
      (BoundedContinuousFunction.mkOfCompact ⟨_, hs x⟩).integrable _

/-- **The vectors of the class are bounded** (part of [EVR26, Note 56, Theorem 9 (2)]), under
(A1) with `c₁ > 0`, (A2) and (A3). -/
theorem exists_forall_norm_le_of_mem_subPsiClassParams (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) :
    ∃ R, ∀ θ ∈ subPsiClassParams ψ D r, ‖θ.1‖ ≤ R :=
  (isCompact_subPsiClassParams hr hc₁ hψ₁ hψ₂ hψ₃).exists_bound_of_continuousOn
    continuous_fst.continuousOn

/-- **Every function with mean at most `1` under the finitely supported members of the
two-sided sub-ψ null is below a member of the class** [EVR26, Note 56, Theorem 9 (3), finitary
form]. Let `E` be a finite-dimensional real inner product space with its Borel σ-algebra, `r > 0`,
and `ψ : E → ℝ` with (A1) `c₁ ‖l‖ ^ 2 ≤ ψ l ≤ c₂ ‖l‖ ^ 2` for `‖l‖ ≤ r`, where `c₁ > 0`, (A2)
`ψ` bounded below by a positive constant on the parameters of `D` of norm at least `δ`, for every
`δ > 0`, and (A3) `⟪l, x⟫ - ψ l → -∞` as `l ∈ D` leaves the compact subsets of `E`, for every `x`.
If `f : E → ℝ≥0∞`, measurable or not, has mean at most `1` under every probability measure carried
by a finite set under which every sub-ψ bet `exp (⟪l, x⟫ - ψ l)`, `l ∈ D`, has mean at most `1`,
then `f x ≤ 1 + ⟪a, x⟫ + ∫ k ω x ∂ν(ω)` at every point `x`, for some `(a, ν)` in the parameters
of the class. -/
theorem exists_le_ofReal_generatorMixture_subPsiKernel [MeasurableSpace E] [BorelSpace E]
    (hr : 0 < r) (hc₁ : 0 < c₁)
    (hψ₁ : ∀ l, ‖l‖ ≤ r → c₁ * ‖l‖ ^ 2 ≤ ψ l ∧ ψ l ≤ c₂ * ‖l‖ ^ 2)
    (hψ₂ : ∀ δ > 0, ∃ m > 0, ∀ l ∈ D, δ ≤ ‖l‖ → m ≤ ψ l)
    (hψ₃ : ∀ x, Tendsto (fun l ↦ ⟪l, x⟫ - ψ l) (cocompact E ⊓ 𝓟 D) atBot) {f : E → ℝ≥0∞}
    (hf : ∀ μ ∈ polarNull (innerSubPsiBets ψ D) ∩ {μ | IsProbabilityMeasure μ},
      (∃ s : Finset E, μ (↑s)ᶜ = 0) → ∫⁻ x, f x ∂μ ≤ 1) :
    ∃ θ ∈ subPsiClassParams ψ D r, ∀ x, f x ≤ ENNReal.ofReal (generatorMixture
      ((subPsiParams ψ D r).domRestrict subPsiKernel) (fun x ↦ ⟪θ.1, x⟫) θ.2 x) := by
  obtain ⟨_, hs, hps⟩ := generators_spec hr hc₁ hψ₁ hψ₂ hψ₃
  obtain ⟨q', hq', hLq'⟩ := exists_mem_finSuppConstraintLaws_innerFunctions (E := E)
  -- Step 1: `f` is a finitary bet of the nonzero constraints
  have hψ0 : ψ 0 = 0 := by
    have h := hψ₁ 0 (by rw [norm_zero]; exact hr.le)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h
    linarith [h.1, h.2]
  have hfG : f ∈ finitaryBets (innerSubPsiConstraints ψ D \ {0}) := by
    refine mem_finitaryBets_iff.2 fun q hq ↦ ?_
    obtain ⟨hq0, hq1, hqG⟩ := mem_finSuppConstraintLaws_iff.1 hq
    refine mem_finitaryBets_iff.1 (mem_finitaryBets_of_forall_lintegral_le_one
      (fun _ hg ↦ measurable_of_mem_innerSubPsiConstraints hg)
      (by rwa [constraintNull_innerSubPsiConstraints])) q
      (mem_finSuppConstraintLaws_iff.2 ⟨hq0, hq1, fun g hg ↦ ?_⟩)
    by_cases hg0 : g = 0
    · simp [hg0, Finsupp.sum]
    · exact hqG g ⟨hg, hg0⟩
  -- Step 2: the nonzero constraints are `1 - exp (-ψ l)` times the kernel, plus a linear function
  have hG : ∀ g ∈ innerSubPsiConstraints ψ D \ {0}, ∃ ℓ ∈ innerFunctions E, ∃ (c : ℝ≥0)
      (t : subPsiParams ψ D r), g = ℓ + c • (subPsiParams ψ D r).domRestrict subPsiKernel t := by
    rintro g ⟨hg, hg0⟩
    obtain ⟨l, hl, rfl⟩ := mem_innerSubPsiConstraints_iff.1 hg
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hg0 (funext fun x ↦ by simp [hψ0])
    have hψl : 0 < ψ l := by
      rcases le_or_gt ‖l‖ r with h | h
      · exact (by positivity : 0 < c₁ * ‖l‖ ^ 2).trans_le (hψ₁ l h).1
      · obtain ⟨m, hm, hψm⟩ := hψ₂ r hr
        exact hm.trans_le (hψm l hl h.le)
    refine ⟨fun x ↦ if ‖l‖ < r then ⟪l, x⟫ else 0, mem_innerFunctions_iff.2
      ⟨if ‖l‖ < r then l else 0, by split_ifs <;> simp⟩, (1 - exp (-ψ l)).toNNReal,
      ⟨subPsiCoord ψ r l, subPsiCoord_mem_subPsiParams hl hl0⟩, funext fun x ↦ ?_⟩
    rw [exp_inner_sub_sub_one_eq_ite_add_mul_subPsiKernel (r := r) hl0 hψl.ne' x]
    simp only [Pi.add_apply, Pi.smul_apply, domRestrict_apply, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hψl.le)))]
  -- Step 3: the normalized generators theorem
  obtain ⟨θ, hθ, hfθ⟩ := exists_le_ofReal_generatorMixture_of_mem_finitaryBets (fun y ↦ by
      obtain ⟨q, hq, hqy⟩ := exists_mem_finSuppConstraintLaws_innerSubPsiConstraints_pos hr hc₁
        (fun l hl ↦ (hψ₁ l hl).1) hψ₂ hψ₃ y
      exact ⟨q, finSuppConstraintLaws_anti sdiff_subset hq, hqy⟩) hs hG
    single_zero_mem_finSuppConstraintLaws hps hq' hLq' hfG
  obtain ⟨a, ha⟩ := mem_innerFunctions_iff.1 θ.1.property
  refine ⟨(a, θ.2), fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [ha] using mem_generatorParams_iff.1 hθ x
  · simpa only [ha] using hfθ x

end CompleteClass

end ProbabilityTheory
