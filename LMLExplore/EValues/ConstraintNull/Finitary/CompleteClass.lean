/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Admissible
public import LMLExplore.EValues.ConstraintNull.Finitary.Basic
import LMLExplore.MeasureTheory.Integral.Prod
import LMLExplore.Topology.Order.Compact

/-!
# From finitely supported laws to the null: complete classes of normalized generators

Let `X` be a set, `G` a set of real functions on `X` (the constraints), and let normalized
generators `s t`, `t ∈ T`, and compensators `L` satisfy the hypotheses of [EVR26, Note 56,
Theorem 4], as in `LMLExplore.EValues.ConstraintNull.Finitary.Basic`. That is, every point is
charged by a law of `ProbabilityTheory.finSuppConstraintLaws G`, `T` is a compact Hausdorff space
with its Borel σ-algebra, `t ↦ s t x` is continuous for every `x`, every constraint is `ℓ + c • s t`
with `ℓ ∈ L` and `c ≥ 0`, some law `p` is a uniform Slater point and `L` restricts injectively to
the support of some law `q'`. Every finitary bet is then at most a member `1 + ℓ + ∫ s t ∂ν` of the
class `ProbabilityTheory.generatorMixture s ℓ ν`, for a parameter `(ℓ, ν)` of the compact set
`ProbabilityTheory.generatorParams L s`. A function whose means under these laws are at most `c` is
at most `c` times a member of the class. Every member of the class is below a member `h` that is
admissible among the finitary bets in the strong sense: every finitary bet above `h` is equal to
`h` (part of [EVR26, Note 56, Corollary 6]).

On a measurable space `X`, this file passes from the finitely supported laws to the null
`ProbabilityTheory.constraintNull G` that the constraints generate [EVR26, Note 56, Proposition 5].
Assume that `(t, x) ↦ s t x` is jointly measurable and bounded below, that the members of `L` are
measurable, and that under every member of the null, the members of `L` are integrable with mean
zero (V1) and every `s t` is integrable with a nonpositive mean (V2). Then every member of the class
is an e-variable for the null, the e-variables for the null are the measurable finitary bets, that
is the measurable functions below a member of the class at every point, and for a measurable
`f : X → ℝ≥0∞`, the supremum of `∫⁻ f` over the null is the supremum over the laws of
`finSuppConstraintLaws G` and the least `c` such that `f ≤ c * (1 + ℓ + ∫ s t ∂ν)` for a member of
the class. The admissible members of the class then form a minimal complete class of the
e-variables (part of [EVR26, Note 56, Corollary 6]).

## Main statements

* `ProbabilityTheory.exists_le_mul_ofReal_generatorMixture`: a function whose means under the laws
  of `finSuppConstraintLaws G` are at most `c` is at most `c` times a member of the class (a step
  of the proof of [EVR26, Note 56, Proposition 5 (c)]).
* `ProbabilityTheory.exists_le_generatorMixture_forall_mem_finitaryBets_eq`: every member of the
  class is below a member such that every finitary bet above it is equal to it (part of
  [EVR26, Note 56, Corollary 6]).
* `ProbabilityTheory.measurable_generatorMixture`: the members of the class are measurable.
* `ProbabilityTheory.integral_generatorMixture`: the integral of a member of the class under a
  finite measure that integrates `ℓ` and, with `ν`, the generators.
* `ProbabilityTheory.isEVar_ofReal_generatorMixture`: **the class consists of e-variables**
  [EVR26, Note 56, Proposition 5 (a)].
* `ProbabilityTheory.isEVar_constraintNull_iff_measurable_and_mem_finitaryBets`,
  `ProbabilityTheory.isEVar_constraintNull_iff_measurable_and_exists_le_ofReal_generatorMixture`:
  **the e-variables are the measurable finitary bets**, that is the measurable functions below a
  member of the class at every point [EVR26, Note 56, Proposition 5 (b)].
* `ProbabilityTheory.iSup_lintegral_constraintNull_eq_iSup_sum`,
  `ProbabilityTheory.isLeast_iSup_lintegral_constraintNull`: **the worst-case mean** of a
  measurable function is its worst-case mean under the finitely supported laws, and the least `c`
  such that the function is at most `c` times a member of the class
  [EVR26, Note 56, Proposition 5 (c)].
* `ProbabilityTheory.IsEVar.isAdmissibleEVar_of_forall_mem_finitaryBets_eq`: an e-variable for the
  null such that every finitary bet above it is equal to it is admissible.
* `ProbabilityTheory.IsAdmissibleEVar.measure_eq_zero_of_forall_neg`: the measure `ν` of an
  admissible member of the class does not charge the generators that are negative everywhere (part
  of [EVR26, Note 56, Corollary 6]).
* `ProbabilityTheory.IsEVar.exists_mem_generatorParams_isAdmissibleEVar_le`,
  `ProbabilityTheory.isMinimalCompleteClass_isAdmissibleEVar_inter_ofReal_generatorMixture`: every
  e-variable is at most an admissible member of the class at every point, and the admissible
  members form a minimal complete class (part of [EVR26, Note 56, Corollary 6]).

## Implementation notes

The validity hypotheses (V1) and (V2) of [EVR26, Note 56, Proposition 5] are stated as the
inclusions of the null in `constraintNull L` and in `constraintNull (range s)`. Membership in
`constraintNull L` asks for a nonpositive mean of every member of `L`, which is a zero mean since
`L` is a vector space. The Note assumes `T` metrizable and every `s t` measurable, which with the
continuity in `t` make `(t, x) ↦ s t x` jointly measurable
(`measurable_uncurry_of_continuous_of_measurable`); the statements here assume the joint
measurability instead. The lower bound on the generators makes them integrable for the product of
`ν` and a member of the null (`MeasureTheory.integrable_uncurry_of_le_of_integral_le`), so that
Fubini's theorem computes the mean of `∫ s t ∂ν`.

The Note proves Corollary 6 on a separable metric space `X`, for continuous members of `L` and a
jointly continuous `(t, x) ↦ s t x`, by maximizing a weighted sum of the values of the members at a
dense sequence of points. These hypotheses are not needed: the members of the class form a compact
set of functions for the topology of pointwise convergence, the image of the compact parameter set
`generatorParams L s` by the continuous map `(ℓ, ν) ↦ 1 + ℓ + ∫ s t ∂ν`, and every member of a
compact set of functions is below a maximal one, by Zorn's lemma
(`IsCompact.exists_le_maximal`). The Note's remark that a member whose measure charges the
parameters of the negative constant generators is not admissible is not formalized.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {X T : Type*} [MeasurableSpace T] {G : Set (X → ℝ)} {f : X → ℝ≥0∞} {s : T → X → ℝ}
  {L : Submodule ℝ (X → ℝ)} {p q' : X →₀ ℝ}

/-! ### Against the finitely supported laws -/

section Finitary

variable [TopologicalSpace T] [CompactSpace T] [BorelSpace T] [T2Space T]

/-- **Scaled domination by the class** (a step of the proof of [EVR26, Note 56,
Proposition 5 (c)]). Under the hypotheses of
`exists_le_ofReal_generatorMixture_of_mem_finitaryBets`, a function `f : X → ℝ≥0∞` whose mean under
every law of `finSuppConstraintLaws G` is at most `c` is at most `c * (1 + ℓ + ∫ s t ∂ν)` at every
point, for some parameter `(ℓ, ν)` of `generatorParams L s`. -/
theorem exists_le_mul_ofReal_generatorMixture
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) {c : ℝ≥0∞}
    (hfc : ∀ q ∈ finSuppConstraintLaws G, (q.sum fun x a ↦ ENNReal.ofReal a * f x) ≤ c) :
    ∃ θ ∈ generatorParams L s, ∀ x, f x ≤ c * ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · -- for `c = ⊤`, the member `1` of the class works
    exact ⟨0, mem_generatorParams_iff.2 fun x ↦ by simp, fun x ↦ by simp⟩
  -- `c⁻¹ * f` is a finitary bet, hence below a member of the class
  have hbet : (fun x ↦ c⁻¹ * f x) ∈ finitaryBets G := mem_finitaryBets_iff.2 fun q hq ↦ by
    calc (q.sum fun x a ↦ ENNReal.ofReal a * (c⁻¹ * f x))
        = c⁻¹ * q.sum fun x a ↦ ENNReal.ofReal a * f x := by
          simp only [Finsupp.sum, Finset.mul_sum, mul_left_comm]
      _ ≤ c⁻¹ * c := by gcongr; exact hfc q hq
      _ ≤ 1 := ENNReal.inv_mul_le_one c
  obtain ⟨θ, hθ, hle⟩ := exists_le_ofReal_generatorMixture_of_mem_finitaryBets hC hs hG hp hps hq'
    hLq' hbet
  refine ⟨θ, hθ, fun x ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · -- for `c = 0`, `⊤ * f x` is finite, so `f x = 0`
    have hfx : f x = 0 := by
      by_contra hfx
      have h := hle x
      rw [ENNReal.inv_zero, ENNReal.top_mul hfx] at h
      exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
    simp [hfx]
  exact (ENNReal.inv_mul_le_iff hc0 hc).1 (hle x)

/-- **Admissible members of the class** (part of [EVR26, Note 56, Corollary 6], without its
topological hypotheses on `X`). Under the hypotheses of
`exists_le_ofReal_generatorMixture_of_mem_finitaryBets`, every member `1 + ℓ₀ + ∫ s t ∂ν₀` of the
class, for a parameter `(ℓ₀, ν₀)` of `generatorParams L s`, is at most a member
`h = 1 + ℓ + ∫ s t ∂ν`, for a parameter `(ℓ, ν)` of `generatorParams L s`, such that every finitary
bet of `G` that is at least `h` at every point is equal to `h`: the member `h` is admissible among
the finitary bets in the strong sense. -/
theorem exists_le_generatorMixture_forall_mem_finitaryBets_eq
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) {θ₀ : L × FiniteMeasure T}
    (hθ₀ : θ₀ ∈ generatorParams L s) :
    ∃ θ ∈ generatorParams L s, generatorMixture s θ₀.1 θ₀.2 ≤ generatorMixture s θ.1 θ.2 ∧
      ∀ f ∈ finitaryBets G, (fun x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)) ≤ f →
        f = fun x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) := by
  -- the members of the class form a compact set of functions, with a maximal member above that of
  -- `θ₀`
  have hcomp : IsCompact ((fun θ : L × FiniteMeasure T ↦ generatorMixture s θ.1 θ.2) ''
      generatorParams L s) :=
    (isCompact_generatorParams hs hp hps hq' hLq').image
      ((continuous_generatorMixture hs).comp (continuous_subtypeVal.prodMap continuous_id))
  obtain ⟨_, hle, ⟨θ, hθ, rfl⟩, hmax⟩ := hcomp.exists_le_maximal (mem_image_of_mem _ hθ₀)
  refine ⟨θ, hθ, hle, fun f hf hθf ↦ ?_⟩
  -- a member above the finitary bet `f`, hence above the maximal member, is equal to it
  obtain ⟨θ', hθ', hfθ'⟩ := exists_le_ofReal_generatorMixture_of_mem_finitaryBets hC hs hG hp hps
    hq' hLq' hf
  have h := hmax (mem_image_of_mem _ hθ') fun x ↦ (ENNReal.ofReal_le_ofReal_iff
    (mem_generatorParams_iff.1 hθ' x)).1 ((hθf x).trans (hfθ' x))
  exact funext fun x ↦ le_antisymm ((hfθ' x).trans (ENNReal.ofReal_le_ofReal (h x))) (hθf x)

end Finitary

/-! ### Against the members of the null -/

section Null

variable [MeasurableSpace X] {m : ℝ}

/-- The members `1 + ℓ + ∫ s t ∂ν` of the class are measurable when `(t, x) ↦ s t x` and `ℓ` are
measurable. -/
theorem measurable_generatorMixture (hsm : Measurable (uncurry s)) {ℓ : X → ℝ} (hℓ : Measurable ℓ)
    (ν : FiniteMeasure T) : Measurable (generatorMixture s ℓ ν) := by
  have h : generatorMixture s ℓ ν = fun x ↦ 1 + ℓ x + ∫ t, s t x ∂(ν : Measure T) :=
    funext (generatorMixture_apply ℓ ν)
  rw [h]
  exact (measurable_const.add hℓ).add
    (hsm.stronglyMeasurable.integral_prod_left (μ := (ν : Measure T))).measurable

/-- If a finite measure `μ` integrates `ℓ`, and `(t, x) ↦ s t x` is integrable under `ν.prod μ`,
then `μ` integrates `1 + ℓ + ∫ s t ∂ν`. -/
theorem integrable_generatorMixture {μ : Measure X} [IsFiniteMeasure μ] {ℓ : X → ℝ}
    (hℓ : Integrable ℓ μ) {ν : FiniteMeasure T}
    (hint : Integrable (uncurry s) ((ν : Measure T).prod μ)) :
    Integrable (generatorMixture s ℓ ν) μ :=
  (((integrable_const 1).add hℓ).add hint.integral_prod_right).congr
    (ae_of_all _ fun x ↦ (generatorMixture_apply _ _ x).symm)

/-- **The mean of a member of the class**: if a finite measure `μ` integrates `ℓ`, and
`(t, x) ↦ s t x` is integrable under `ν.prod μ`, the integral of `1 + ℓ + ∫ s t ∂ν` under `μ` is the
mass of `μ`, plus the integral of `ℓ`, plus the integral under `ν` of the integrals of the `s t`. -/
theorem integral_generatorMixture {μ : Measure X} [IsFiniteMeasure μ] {ℓ : X → ℝ}
    (hℓ : Integrable ℓ μ) {ν : FiniteMeasure T}
    (hint : Integrable (uncurry s) ((ν : Measure T).prod μ)) :
    ∫ x, generatorMixture s ℓ ν x ∂μ =
      μ.real univ + ∫ x, ℓ x ∂μ + ∫ t, ∫ x, s t x ∂μ ∂(ν : Measure T) := by
  have h1ℓ : Integrable (fun x ↦ 1 + ℓ x) μ := (integrable_const 1).add hℓ
  have hF : Integrable (fun x ↦ ∫ t, s t x ∂(ν : Measure T)) μ := hint.integral_prod_right
  simp only [generatorMixture_apply]
  rw [integral_add h1ℓ hF, integral_add (integrable_const 1) hℓ, ← integral_integral_swap hint]
  simp

/-- **The class consists of e-variables** [EVR26, Note 56, Proposition 5 (a)]. Let
`(t, x) ↦ s t x` be measurable and bounded below by `m`, and let the members of `L` be measurable.
Assume that under every member of the null `constraintNull G`, the members of `L` are integrable
with a nonpositive, hence zero, mean (the null is contained in `constraintNull L`) and every `s t`
is integrable with a nonpositive mean (the null is contained in `constraintNull (range s)`). Then
`1 + ℓ + ∫ s t ∂ν` is an e-variable for the null, for every parameter `(ℓ, ν)` of
`generatorParams L s`. -/
theorem isEVar_ofReal_generatorMixture (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x)
    (hLm : ∀ ℓ ∈ L, Measurable ℓ) (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hsG : constraintNull G ⊆ constraintNull (range s)) {θ : L × FiniteMeasure T}
    (hθ : θ ∈ generatorParams L s) :
    IsEVar (fun x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)) (constraintNull G) := by
  refine ⟨(measurable_generatorMixture hsm (hLm _ θ.1.property) θ.2).ennreal_ofReal,
    fun μ hμ ↦ ?_⟩
  have := isProbabilityMeasure_of_mem_constraintNull hμ
  have hLμ := hL hμ
  have hsμ := hsG hμ
  -- by the lower bound `m`, Fubini's theorem applies to the generators under `ν.prod μ`
  have hint : Integrable (uncurry s) ((θ.2 : Measure T).prod μ) :=
    integrable_uncurry_of_le_of_integral_le hsm.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ae_of_all _ (hm t))
      (ae_of_all _ fun t ↦ integrable_of_mem_constraintNull hsμ (mem_range_self t))
      (ae_of_all _ fun t ↦ integral_nonpos_of_mem_constraintNull hsμ (mem_range_self t))
  have hℓ : Integrable (θ.1 : X → ℝ) μ := integrable_of_mem_constraintNull hLμ θ.1.property
  -- the mean of `ℓ` and that of `∫ s t ∂ν`, the integral of the means of the `s t`, are nonpositive
  have hle : ∫ x, generatorMixture s θ.1 θ.2 x ∂μ ≤ 1 := by
    rw [integral_generatorMixture hℓ hint, probReal_univ]
    linarith [integral_nonpos_of_mem_constraintNull hLμ θ.1.property,
      integral_nonpos (μ := (θ.2 : Measure T)) fun t ↦
        integral_nonpos_of_mem_constraintNull hsμ (mem_range_self t)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_generatorMixture hℓ hint)
    (ae_of_all _ (mem_generatorParams_iff.1 hθ))]
  exact ENNReal.ofReal_le_one.2 hle

/-- The constraints `ℓ + c • s t` are measurable when `(t, x) ↦ s t x` and the members of `L`
are. -/
private lemma measurable_of_mem_constraints (hsm : Measurable (uncurry s))
    (hLm : ∀ ℓ ∈ L, Measurable ℓ) (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t) :
    ∀ g ∈ G, Measurable g := by
  intro g hg
  obtain ⟨ℓ, hℓ, c, t, rfl⟩ := hG g hg
  exact (hLm ℓ hℓ).add ((hsm.comp measurable_prodMk_left).const_smul c)

variable [TopologicalSpace T] [CompactSpace T] [BorelSpace T] [T2Space T]

/-- **The e-variables are the measurable finitary bets** [EVR26, Note 56, Proposition 5 (b)].
Under the hypotheses of `exists_le_ofReal_generatorMixture_of_mem_finitaryBets` and of
`isEVar_ofReal_generatorMixture`, a function `f : X → ℝ≥0∞` is an e-variable for the null
`constraintNull G` if and only if it is measurable and a finitary bet of `G`. -/
theorem isEVar_constraintNull_iff_measurable_and_mem_finitaryBets
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : constraintNull G ⊆ constraintNull (range s))
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    IsEVar f (constraintNull G) ↔ Measurable f ∧ f ∈ finitaryBets G := by
  refine ⟨fun hf ↦ ⟨hf.measurable, hf.mem_finitaryBets (measurable_of_mem_constraints hsm hLm hG)⟩,
    fun ⟨hfm, hf⟩ ↦ ?_⟩
  obtain ⟨θ, hθ, hfθ⟩ := exists_le_ofReal_generatorMixture_of_mem_finitaryBets hC hs hG hp hps hq'
    hLq' hf
  exact (isEVar_ofReal_generatorMixture hsm hm hLm hL hsG hθ).mono hfm hfθ

/-- **The e-variables are the measurable functions below a member of the class** (part of
[EVR26, Note 56, Proposition 5 (b)]). Under the hypotheses of
`isEVar_constraintNull_iff_measurable_and_mem_finitaryBets`, a function `f : X → ℝ≥0∞` is an
e-variable for the null `constraintNull G` if and only if it is measurable and at most
`1 + ℓ + ∫ s t ∂ν` at every point, for some parameter `(ℓ, ν)` of `generatorParams L s`. -/
theorem isEVar_constraintNull_iff_measurable_and_exists_le_ofReal_generatorMixture
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : constraintNull G ⊆ constraintNull (range s))
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    IsEVar f (constraintNull G) ↔ Measurable f ∧
      ∃ θ ∈ generatorParams L s, ∀ x, f x ≤ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) := by
  refine ⟨fun hf ↦ ⟨hf.measurable, exists_le_ofReal_generatorMixture_of_mem_finitaryBets hC hs hG hp
    hps hq' hLq' (hf.mem_finitaryBets (measurable_of_mem_constraints hsm hLm hG))⟩,
    fun ⟨hfm, θ, hθ, hfθ⟩ ↦ ?_⟩
  exact (isEVar_ofReal_generatorMixture hsm hm hLm hL hsG hθ).mono hfm hfθ

/-- **The worst-case mean is the least multiple of a member of the class** (part of
[EVR26, Note 56, Proposition 5 (c)]). Under the hypotheses of
`isEVar_constraintNull_iff_measurable_and_mem_finitaryBets`, the supremum of the lower integrals of
a measurable `f : X → ℝ≥0∞` under the members of the null `constraintNull G` is the least `c` such
that `f ≤ c * (1 + ℓ + ∫ s t ∂ν)` at every point, for some parameter `(ℓ, ν)` of
`generatorParams L s`. -/
theorem isLeast_iSup_lintegral_constraintNull
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : constraintNull G ⊆ constraintNull (range s))
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) (hf : Measurable f) :
    IsLeast {c | ∃ θ ∈ generatorParams L s,
        ∀ x, f x ≤ c * ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)}
      (⨆ μ ∈ constraintNull G, ∫⁻ x, f x ∂μ) := by
  refine ⟨exists_le_mul_ofReal_generatorMixture hC hs hG hp hps hq' hLq' fun _ hq ↦
    sum_le_iSup_lintegral_of_mem_finSuppConstraintLaws (measurable_of_mem_constraints hsm hLm hG)
      hf hq, fun c ⟨θ, hθ, hfθ⟩ ↦ iSup₂_le fun μ hμ ↦ ?_⟩
  -- a function at most `c` times an e-variable has mean at most `c`
  have hE := isEVar_ofReal_generatorMixture hsm hm hLm hL hsG hθ
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, c * ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) ∂μ :=
        lintegral_mono hfθ
    _ = c * ∫⁻ x, ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) ∂μ :=
        lintegral_const_mul c hE.measurable
    _ ≤ c * 1 := by gcongr; exact hE.lintegral_le_one hμ
    _ = c := mul_one c

/-- **The worst-case mean against the finitely supported laws** (part of [EVR26, Note 56,
Proposition 5 (c)]). Under the hypotheses of
`isEVar_constraintNull_iff_measurable_and_mem_finitaryBets`, the supremum of the lower integrals of
a measurable `f : X → ℝ≥0∞` under the members of the null `constraintNull G` is the supremum of its
means under the laws of `finSuppConstraintLaws G`. -/
theorem iSup_lintegral_constraintNull_eq_iSup_sum
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : constraintNull G ⊆ constraintNull (range s))
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) (hf : Measurable f) :
    ⨆ μ ∈ constraintNull G, ∫⁻ x, f x ∂μ =
      ⨆ q ∈ finSuppConstraintLaws G, q.sum fun x a ↦ ENNReal.ofReal a * f x :=
  le_antisymm ((isLeast_iSup_lintegral_constraintNull hC hs hsm hm hLm hL hG hsG hp hps hq' hLq'
      hf).2 (exists_le_mul_ofReal_generatorMixture hC hs hG hp hps hq' hLq' fun q hq ↦
        le_iSup₂ (f := fun q (_ : q ∈ finSuppConstraintLaws G) ↦
          q.sum fun x a ↦ ENNReal.ofReal a * f x) q hq))
    (iSup₂_le fun _ hq ↦ sum_le_iSup_lintegral_of_mem_finSuppConstraintLaws
      (measurable_of_mem_constraints hsm hLm hG) hf hq)

/-! ### Admissible members of the class -/

/-- An e-variable for the null generated by measurable constraints `G` such that every finitary bet
of `G` above it is equal to it is admissible. -/
theorem IsEVar.isAdmissibleEVar_of_forall_mem_finitaryBets_eq (hG : ∀ g ∈ G, Measurable g)
    {E : X → ℝ≥0∞} (hE : IsEVar E (constraintNull G))
    (h : ∀ f ∈ finitaryBets G, E ≤ f → f = E) : IsAdmissibleEVar E (constraintNull G) :=
  isAdmissibleEVar_iff_forall_le.2 ⟨hE, fun F hF hEF ↦
    Filter.EventuallyEq.of_eq (h F (hF.mem_finitaryBets hG) hEF)⟩

omit [T2Space T] in
/-- **The admissible members of the class do not charge the generators that are negative
everywhere** (part of [EVR26, Note 56, Corollary 6], for the generators equal to `-1`). Let the
null `constraintNull G` be nonempty, and let the generators and `L` satisfy the hypotheses of
`isEVar_ofReal_generatorMixture`, with `t ↦ s t x` continuous for every `x`. If
`1 + ℓ + ∫ s t ∂ν` is an admissible e-variable, then `ν Z = 0` for every measurable set `Z` of
parameters `t` with `s t x < 0` for every `x`: without the mass on `Z`, it would be larger. -/
theorem IsAdmissibleEVar.measure_eq_zero_of_forall_neg (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hsG : constraintNull G ⊆ constraintNull (range s)) (hne : (constraintNull G).Nonempty)
    {θ : L × FiniteMeasure T} (hθ : θ ∈ generatorParams L s)
    (hadm : IsAdmissibleEVar (fun x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x))
      (constraintNull G)) {Z : Set T} (hZ : MeasurableSet Z) (hsZ : ∀ t ∈ Z, ∀ x, s t x < 0) :
    (θ.2 : Measure T) Z = 0 := by
  have hint (x : X) : Integrable (fun t ↦ s t x) (θ.2 : Measure T) :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, hs x⟩).integrable _
  -- without the mass on `Z`, the member of the class is larger
  have heq (x : X) : generatorMixture s θ.1 (θ.2.restrict Zᶜ) x =
      generatorMixture s θ.1 θ.2 x - ∫ t in Z, s t x ∂(θ.2 : Measure T) := by
    rw [generatorMixture_apply, generatorMixture_apply, FiniteMeasure.restrict_measure_eq,
      ← integral_add_compl hZ (hint x)]
    ring
  have hnonpos (x : X) : ∫ t in Z, s t x ∂(θ.2 : Measure T) ≤ 0 :=
    setIntegral_nonpos hZ fun t ht ↦ (hsZ t ht x).le
  have hle (x : X) : generatorMixture s θ.1 θ.2 x ≤ generatorMixture s θ.1 (θ.2.restrict Zᶜ) x := by
    linarith [heq x, hnonpos x]
  have hθ' : (θ.1, θ.2.restrict Zᶜ) ∈ generatorParams L s :=
    mem_generatorParams_iff.2 fun x ↦ (mem_generatorParams_iff.1 hθ x).trans (hle x)
  have hq := (isAdmissibleEVar_iff_forall_le.1 hadm).2 _
    (isEVar_ofReal_generatorMixture hsm hm hLm hL hsG hθ') fun x ↦ ENNReal.ofReal_le_ofReal (hle x)
  -- so the two are equal at some point, where the integral over `Z` vanishes
  obtain ⟨μ, hμ⟩ := hne
  have := isProbabilityMeasure_of_mem_constraintNull hμ
  obtain ⟨x, hx⟩ := (eventuallyEq_quasiSure_iff.1 hq μ hμ).exists
  rw [ENNReal.ofReal_eq_ofReal_iff (mem_generatorParams_iff.1 hθ' x)
    (mem_generatorParams_iff.1 hθ x), heq, sub_eq_self] at hx
  by_contra h0
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun t ↦ -s t x)
    ((ae_restrict_iff' hZ).2 (ae_of_all _ fun t ht ↦ neg_nonneg.2 (hsZ t ht x).le))
    (hint x).neg.integrableOn).2 ?_ |>.ne' (by rw [integral_neg, hx, neg_zero])
  rwa [inter_eq_right.2 fun t ht ↦ by simpa using (hsZ t ht x).ne, pos_iff_ne_zero]

/-- **Every e-variable is below an admissible member of the class** (part of [EVR26, Note 56,
Corollary 6], without its topological hypotheses on `X`). Under the hypotheses of
`isEVar_constraintNull_iff_measurable_and_mem_finitaryBets`, every e-variable for the null
`constraintNull G` is at most, at every point, an admissible e-variable `1 + ℓ + ∫ s t ∂ν` for
some parameter `(ℓ, ν)` of `generatorParams L s`. -/
theorem IsEVar.exists_mem_generatorParams_isAdmissibleEVar_le
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : constraintNull G ⊆ constraintNull (range s))
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) {E : X → ℝ≥0∞}
    (hE : IsEVar E (constraintNull G)) :
    ∃ θ ∈ generatorParams L s,
      IsAdmissibleEVar (fun x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)) (constraintNull G) ∧
        ∀ x, E x ≤ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x) := by
  obtain ⟨θ₀, hθ₀, hEθ₀⟩ :=
    ((isEVar_constraintNull_iff_measurable_and_exists_le_ofReal_generatorMixture hC hs hsm hm hLm
      hL hG hsG hp hps hq' hLq').1 hE).2
  obtain ⟨θ, hθ, hθ₀θ, hmax⟩ := exists_le_generatorMixture_forall_mem_finitaryBets_eq hC hs hG hp
    hps hq' hLq' hθ₀
  refine ⟨θ, hθ, ?_, fun x ↦ (hEθ₀ x).trans (ENNReal.ofReal_le_ofReal (hθ₀θ x))⟩
  exact IsEVar.isAdmissibleEVar_of_forall_mem_finitaryBets_eq
    (measurable_of_mem_constraints hsm hLm hG) (isEVar_ofReal_generatorMixture hsm hm hLm hL hsG hθ)
    hmax

/-- **The admissible members of the class form a minimal complete class** (part of
[EVR26, Note 56, Corollary 6], without its topological hypotheses on `X`). Under the hypotheses of
`isEVar_constraintNull_iff_measurable_and_mem_finitaryBets`, the admissible e-variables of the form
`1 + ℓ + ∫ s t ∂ν`, for the parameters `(ℓ, ν)` of `generatorParams L s`, dominate every e-variable
for the null `constraintNull G` quasi-surely, and none of them can be removed with its versions. -/
theorem isMinimalCompleteClass_isAdmissibleEVar_inter_ofReal_generatorMixture
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws G, 0 < q x) (hs : ∀ x, Continuous fun t ↦ s t x)
    (hsm : Measurable (uncurry s)) (hm : ∀ t x, m ≤ s t x) (hLm : ∀ ℓ ∈ L, Measurable ℓ)
    (hL : constraintNull G ⊆ constraintNull (L : Set (X → ℝ)))
    (hG : ∀ g ∈ G, ∃ ℓ ∈ L, ∃ (c : ℝ≥0) (t : T), g = ℓ + c • s t)
    (hsG : constraintNull G ⊆ constraintNull (range s))
    (hp : p ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hps : ∀ t, (p.sum fun x a ↦ a * s t x) ≤ -1)
    (hq' : q' ∈ finSuppConstraintLaws (L : Set (X → ℝ)))
    (hLq' : ∀ ℓ ∈ L, (∀ x ∈ q'.support, ℓ x = 0) → ℓ = 0) :
    (quasiSure (constraintNull G)).IsMinimalCompleteClass {E | IsEVar E (constraintNull G)}
      ({E | IsAdmissibleEVar E (constraintNull G)} ∩
        (fun θ x ↦ ENNReal.ofReal (generatorMixture s θ.1 θ.2 x)) '' generatorParams L s) := by
  refine Filter.IsCompleteClass.isMinimalCompleteClass ⟨fun E hE ↦ hE.1.mem, fun E hE ↦ ?_⟩
    fun E hE ↦ hE.1
  obtain ⟨θ, hθ, hadm, hle⟩ := IsEVar.exists_mem_generatorParams_isAdmissibleEVar_le hC hs hsm hm
    hLm hL hG hsG hp hps hq' hLq' hE
  exact ⟨_, ⟨hadm, θ, hθ, rfl⟩, Filter.Eventually.of_forall hle⟩

end Null

end ProbabilityTheory
