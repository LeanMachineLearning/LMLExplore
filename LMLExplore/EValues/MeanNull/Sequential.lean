/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MeanNull.Basic
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The sequential null of a mean in a convex set, and predictable affine wealths

Let `X k : Ω → 𝓧` be observations, `X k` being `ℱ (k + 1)`-measurable for a filtration `ℱ`, let
`Φ : 𝓧 → V` be a statistic and `S ⊆ V`. The null `ProbabilityTheory.sequentialMeanNull Φ S X ℱ` is
the set of the probability measures under which every `Φ (X k)` is integrable, with a conditional
expectation given the past `ℱ k` in `S` almost surely [Cle26b, §2]. The observations need not be
independent or identically distributed.

It is a case of the sequential null `ProbabilityTheory.sequentialNull` of the constant one-step null
`ProbabilityTheory.meanNull Φ S`, whose members give each observation a conditional distribution
given the past in `meanNull Φ S`: for measurable observations in a standard Borel space and a
strongly measurable `Φ` with values in a complete space, `sequentialMeanNull Φ S X ℱ` is the set of
its members under which every `Φ (X k)` is integrable. This integrability is not a property of
the conditional laws, so the sequential null of `meanNull Φ S` is larger in general, and the
validity of the wealth below is stated for it first.

A gambler who chooses at each round `k` a bet `l k` from the past, in the set
`ProbabilityTheory.meanBets Φ S`, multiplies the wealth by the affine e-variable
`ProbabilityTheory.affineEVar Φ S (l k)` at the observation `X k`. The *affine wealth*
`ProbabilityTheory.affineWealth Φ S X l` is the product of these factors while the observations stay
in the effective domain of `meanNull Φ S`, the set of the points charged by some member, and `∞`
once an observation leaves it. When `S` is convex and `Φ` is measurable with values in a
finite-dimensional inner product space, the observations stay in the effective domain almost surely
under every member of the sequential null of `meanNull Φ S`, so the affine wealth is almost surely a
product of e-variables of the one-step null, and, for bets chosen measurably from the past, it is a
test supermartingale for this null. When moreover `𝓧` is a standard Borel space, the same holds for
the smaller null `sequentialMeanNull Φ S X ℱ` [Cle26b, Lemma 3].

## Main definitions

* `ProbabilityTheory.sequentialMeanNull Φ S X ℱ`: the sequential null of a mean of `Φ` in `S`.
* `ProbabilityTheory.affineWealth Φ S X l`: the affine wealth of the bets `l`.

## Main statements

* `ProbabilityTheory.sequentialMeanNull_eq_sequentialNull_inter`: for a strongly measurable `Φ` with
  values in a complete space and measurable observations in a standard Borel space,
  `sequentialMeanNull Φ S X ℱ` is the set of the members of the sequential null of `meanNull Φ S`
  that integrate every `Φ (X k)`; one inclusion,
  `ProbabilityTheory.mem_sequentialMeanNull_of_mem_sequentialNull`, holds on any measurable space.
* `ProbabilityTheory.affineWealth_eventuallyEq_prod`: for a measurable `Φ` with values in a
  finite-dimensional inner product space and a convex `S`, the affine wealth is almost surely the
  product of the affine e-variables, under every member of the sequential null of `meanNull Φ S`.
* `ProbabilityTheory.isTestSupermartingale_affineWealth`,
  `ProbabilityTheory.isTestSupermartingale_affineWealth_sequentialMeanNull`: under the same
  hypotheses, the affine wealth of bets chosen measurably from the past is a test supermartingale
  for the sequential null of `meanNull Φ S`, and, for observations in a standard Borel space, for
  `sequentialMeanNull Φ S X ℱ` [Cle26b, Lemma 3].

## Implementation notes

[Cle26b] works on the space of sequences in a standard Borel space, with the coordinates as
observations and the filtration that they generate; here the observations and the filtration are
arbitrary.

This file is adapted from `Clerico2025Optimality/ForLMLExplore/EValues/MeanNull/Sequential.lean` in
`RemyDegenne/Clerico2025Optimality` at commit `9ae4f7b91d88`.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal Filter

namespace ProbabilityTheory

variable {Ω 𝓧 V : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup V] {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → 𝓧} {Φ : 𝓧 → V} {S T : Set V} {P : Measure Ω}

/-! ### The null of a conditional mean in a set -/

section Null

variable [NormedSpace ℝ V]

/-- The **sequential null of a mean in a set** `S`, for the observations `X k` and the filtration
`ℱ`: the probability measures under which, for every round `k`, `Φ (X k)` is integrable and its
conditional expectation given the past `ℱ k` lies in `S` almost surely [Cle26b, §2]. -/
def sequentialMeanNull (Φ : 𝓧 → V) (S : Set V) (X : ℕ → Ω → 𝓧) (ℱ : Filtration ℕ mΩ) :
    Set (Measure Ω) :=
  {P | IsProbabilityMeasure P ∧ ∀ k, Integrable (fun ω ↦ Φ (X k ω)) P ∧
    ∀ᵐ ω ∂P, (P[fun ω ↦ Φ (X k ω) | ℱ k]) ω ∈ S}

/-- Membership in the sequential null of a mean in a set. -/
theorem mem_sequentialMeanNull_iff :
    P ∈ sequentialMeanNull Φ S X ℱ ↔ IsProbabilityMeasure P ∧ ∀ k,
      Integrable (fun ω ↦ Φ (X k ω)) P ∧ ∀ᵐ ω ∂P, (P[fun ω ↦ Φ (X k ω) | ℱ k]) ω ∈ S :=
  Iff.rfl

/-- The members of the sequential null of a mean are probability measures. -/
theorem isProbabilityMeasure_of_mem_sequentialMeanNull (hP : P ∈ sequentialMeanNull Φ S X ℱ) :
    IsProbabilityMeasure P :=
  hP.1

/-- The members of the sequential null of a mean of `Φ` integrate `Φ (X k)` for every round `k`. -/
theorem integrable_of_mem_sequentialMeanNull (hP : P ∈ sequentialMeanNull Φ S X ℱ) (k : ℕ) :
    Integrable (fun ω ↦ Φ (X k ω)) P :=
  (hP.2 k).1

/-- Under a member of the sequential null of a mean of `Φ` in `S`, the conditional expectation of
`Φ (X k)` given the past lies in `S` almost surely. -/
theorem ae_condExp_mem_of_mem_sequentialMeanNull (hP : P ∈ sequentialMeanNull Φ S X ℱ) (k : ℕ) :
    ∀ᵐ ω ∂P, (P[fun ω ↦ Φ (X k ω) | ℱ k]) ω ∈ S :=
  (hP.2 k).2

/-- A larger set of means gives a larger sequential null. -/
@[gcongr]
theorem sequentialMeanNull_mono (hST : S ⊆ T) :
    sequentialMeanNull Φ S X ℱ ⊆ sequentialMeanNull Φ T X ℱ :=
  fun _ hP ↦ ⟨hP.1, fun k ↦ ⟨(hP.2 k).1, (hP.2 k).2.mono fun _ h ↦ hST h⟩⟩

/-- No law has its conditional means in the empty set. -/
@[simp]
theorem sequentialMeanNull_empty : sequentialMeanNull Φ ∅ X ℱ = ∅ := by
  refine eq_empty_of_forall_notMem fun P hP ↦ ?_
  have := isProbabilityMeasure_of_mem_sequentialMeanNull hP
  exact (ae_condExp_mem_of_mem_sequentialMeanNull hP 0).exists.elim fun _ h ↦ h

variable [CompleteSpace V] [MeasurableSpace 𝓧]

/-- **From the sequential null of the null of a mean.** For a strongly measurable statistic `Φ`, a
member of the sequential null of the constant one-step null `meanNull Φ S` under which every
`Φ (X k)` is integrable belongs to the sequential null of a mean of `Φ` in `S`. -/
theorem mem_sequentialMeanNull_of_mem_sequentialNull (hΦ : StronglyMeasurable Φ)
    (hP : P ∈ sequentialNull (fun _ _ ↦ meanNull Φ S) X ℱ)
    (hint : ∀ k, Integrable (fun ω ↦ Φ (X k ω)) P) : P ∈ sequentialMeanNull Φ S X ℱ := by
  have := isProbabilityMeasure_of_mem_sequentialNull hP
  refine ⟨this, fun k ↦ ⟨hint k, ?_⟩⟩
  obtain ⟨κ, hκ, hκS⟩ := exists_hasCondDistrib_of_mem_sequentialNull hP k
  have := hκ.isSFiniteKernel
  filter_upwards [hκ.condExp_id_ae_eq_integral (ℱ.le k) hΦ (hint k), hκS] with ω hω hωS
  rw [hω]
  exact integral_mem_of_mem_meanNull hωS

/-- **Into the sequential null of the null of a mean.** For a strongly measurable statistic `Φ` on a
standard Borel space and measurable observations, every member of the sequential null of a mean of
`Φ` in `S` belongs to the sequential null of the constant one-step null `meanNull Φ S`. -/
theorem sequentialMeanNull_subset_sequentialNull [StandardBorelSpace 𝓧]
    (hΦ : StronglyMeasurable Φ) (hX : ∀ k, Measurable (X k)) :
    sequentialMeanNull Φ S X ℱ ⊆ sequentialNull (fun _ _ ↦ meanNull Φ S) X ℱ := by
  intro P hP
  have := isProbabilityMeasure_of_mem_sequentialMeanNull hP
  have : Nonempty 𝓧 := (nonempty_of_isProbabilityMeasure P).map (X 0)
  refine mem_sequentialNull_iff.2 ⟨inferInstance, fun k ↦ ?_⟩
  obtain ⟨κ, _, hκ⟩ := exists_isMarkovKernel_hasCondDistrib_id P (ℱ.le k) (hX k).aemeasurable
  have hint := integrable_of_mem_sequentialMeanNull hP k
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hκ.ae_integrable_id (ℱ.le k) hΦ hint,
    hκ.condExp_id_ae_eq_integral (ℱ.le k) hΦ hint,
    ae_condExp_mem_of_mem_sequentialMeanNull hP k] with ω h₁ h₂ h₃
  rw [h₂] at h₃
  exact mem_meanNull_iff.2 ⟨inferInstance, h₁, h₃⟩

/-- **The sequential null of a mean is the sequential null of the null of a mean, with integrable
observations.** For a strongly measurable statistic `Φ` on a standard Borel space and measurable
observations, the sequential null of a mean of `Φ` in `S` is the set of the members of the
sequential null of the constant one-step null `meanNull Φ S` under which every `Φ (X k)` is
integrable. -/
theorem sequentialMeanNull_eq_sequentialNull_inter [StandardBorelSpace 𝓧]
    (hΦ : StronglyMeasurable Φ) (hX : ∀ k, Measurable (X k)) :
    sequentialMeanNull Φ S X ℱ = sequentialNull (fun _ _ ↦ meanNull Φ S) X ℱ ∩
      {P | ∀ k, Integrable (fun ω ↦ Φ (X k ω)) P} :=
  Subset.antisymm (fun _ hP ↦ ⟨sequentialMeanNull_subset_sequentialNull hΦ hX hP,
      integrable_of_mem_sequentialMeanNull hP⟩)
    fun _ hP ↦ mem_sequentialMeanNull_of_mem_sequentialNull hΦ hP.1 hP.2

end Null

/-! ### The wealth of predictable bets -/

section Wealth

variable [InnerProductSpace ℝ V] [MeasurableSpace 𝓧] {l : ℕ → Ω → V} {n : ℕ} {ω : Ω}

open Classical in
/-- The **affine wealth** of the bets `l` against the null of a mean of `Φ` in `S`, on the
observations `X k`: after `n` rounds, the product of the affine e-variables
`affineEVar Φ S (l k ω) (X k ω)` for `k < n` if these observations are in the effective domain of
the null, and `∞` otherwise. An observation off the effective domain thus makes the wealth infinite
even after a factor `0`, the convention `0 * ∞ = ∞` of [Cle26b, §4]. -/
noncomputable def affineWealth (Φ : 𝓧 → V) (S : Set V) (X : ℕ → Ω → 𝓧) (l : ℕ → Ω → V) (n : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  if ∀ k < n, X k ω ∈ effectiveDomain (meanNull Φ S) then
    ∏ k ∈ Finset.range n, affineEVar Φ S (l k ω) (X k ω)
  else ∞

/-- While the observations stay in the effective domain, the affine wealth is the product of the
affine e-variables. -/
theorem affineWealth_of_forall_mem (h : ∀ k < n, X k ω ∈ effectiveDomain (meanNull Φ S)) :
    affineWealth Φ S X l n ω = ∏ k ∈ Finset.range n, affineEVar Φ S (l k ω) (X k ω) :=
  ite_eq_left h

/-- The affine wealth is infinite once an observation is off the effective domain. -/
theorem affineWealth_of_notMem {k : ℕ} (hk : k < n)
    (h : X k ω ∉ effectiveDomain (meanNull Φ S)) : affineWealth Φ S X l n ω = ∞ :=
  ite_eq_right fun h' ↦ h (h' k hk)

/-- The initial affine wealth is `1`. -/
@[simp]
theorem affineWealth_zero : affineWealth Φ S X l 0 = 1 := by
  ext ω
  simp [affineWealth_of_forall_mem]

/-- While the observations stay in the effective domain, one more round multiplies the affine wealth
by the affine e-variable of the bet of this round. -/
theorem affineWealth_succ (h : ∀ k < n + 1, X k ω ∈ effectiveDomain (meanNull Φ S)) :
    affineWealth Φ S X l (n + 1) ω =
      affineWealth Φ S X l n ω * affineEVar Φ S (l n ω) (X n ω) := by
  rw [affineWealth_of_forall_mem h, affineWealth_of_forall_mem fun k hk ↦ h k (by omega),
    Finset.prod_range_succ]

/-- The product of the affine e-variables, with `0 * ∞ = 0`, is at most the affine wealth. -/
theorem prod_affineEVar_le_affineWealth :
    ∏ k ∈ Finset.range n, affineEVar Φ S (l k ω) (X k ω) ≤ affineWealth Φ S X l n ω := by
  by_cases h : ∀ k < n, X k ω ∈ effectiveDomain (meanNull Φ S)
  · exact (affineWealth_of_forall_mem h).ge
  · push Not at h
    obtain ⟨k, hk, hkD⟩ := h
    exact le_top.trans_eq (affineWealth_of_notMem hk hkD).symm

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- For a measurable statistic `Φ` with values in a finite-dimensional inner product space, a convex
set `S`, observations `X k` measurable for `ℱ (k + 1)` and bets `l k` measurable for `ℱ k`, the
affine wealth is adapted. -/
theorem adapted_affineWealth (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hX : ∀ k, Measurable[ℱ (k + 1)] (X k)) (hl : ∀ k, Measurable[ℱ k] (l k)) :
    Adapted ℱ (affineWealth Φ S X l) := by
  intro n
  have hXn (k : ℕ) (hk : k < n) : Measurable[ℱ n] (X k) := (hX k).mono (ℱ.mono hk) le_rfl
  refine Measurable.ite ?_ (Finset.measurable_prod _ fun k hk ↦ ?_) measurable_const
  · simp_rw [Set.ofPred_forall]
    exact .iInter fun k ↦ .iInter fun hk ↦
      hXn k hk (measurableSet_effectiveDomain_meanNull hΦ hS)
  · rw [Finset.mem_range] at hk
    exact (measurable_uncurry_affineEVar hΦ hS).comp
      (((hl k).mono (ℱ.mono hk.le) le_rfl).prodMk (hXn k hk))

/-- **The affine wealth is almost surely a product.** For a measurable statistic `Φ` with values in
a finite-dimensional inner product space and a convex set `S`, the affine wealth is almost surely
the product of the affine e-variables under every member of the sequential null of the null of a
mean in `S`, for all bets, measurable or not. -/
theorem affineWealth_eventuallyEq_prod (hΦ : Measurable Φ) (hS : Convex ℝ S) (n : ℕ) :
    affineWealth Φ S X l n =ᶠ[quasiSure (sequentialNull (fun _ _ ↦ meanNull Φ S) X ℱ)]
      fun ω ↦ ∏ k ∈ Finset.range n, affineEVar Φ S (l k ω) (X k ω) := by
  refine eventuallyEq_quasiSure_iff.2 fun P hP ↦ ?_
  have h (k : ℕ) : ∀ᵐ ω ∂P, X k ω ∈ effectiveDomain (meanNull Φ S) :=
    ae_mem_of_mem_sequentialNull hP (measurableSet_effectiveDomain_meanNull hΦ hS)
      (.of_forall fun _ _ ↦ ae_mem_effectiveDomain_of_mem_meanNull hΦ)
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact affineWealth_of_forall_mem fun k _ ↦ hω k

/-- **Predictable affine wealths are test supermartingales** [Cle26b, Lemma 3], for the sequential
null of the null of a mean. Let `Φ` be a measurable statistic with values in a finite-dimensional
inner product space, `S` a convex set, `X k` observations measurable for `ℱ (k + 1)`, and `l k` bets
of `meanBets Φ S` measurable for `ℱ k`. Then the affine wealth of `l` is a test supermartingale for
the laws under which every observation has a conditional distribution given the past in
`meanNull Φ S`. -/
theorem isTestSupermartingale_affineWealth (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hX : ∀ k, Measurable[ℱ (k + 1)] (X k)) (hl : ∀ k, Measurable[ℱ k] (l k))
    (hlS : ∀ k ω, l k ω ∈ meanBets Φ S) :
    IsTestSupermartingale (affineWealth Φ S X l) ℱ
      (sequentialNull (fun _ _ ↦ meanNull Φ S) X ℱ) :=
  (isTestSupermartingale_prod_sequentialNull (r := fun k ω ↦ affineEVar Φ S (l k ω)) hX
    (fun k ↦ (measurable_uncurry_affineEVar hΦ hS).comp
      (((hl k).comp measurable_fst).prodMk measurable_snd))
    fun k ω ↦ isEVar_affineEVar hΦ hS (hlS k ω)).congr (adapted_affineWealth hΦ hS hX hl)
      fun n ↦ (affineWealth_eventuallyEq_prod hΦ hS n).symm

/-- **Predictable affine wealths are test supermartingales** [Cle26b, Lemma 3], for the sequential
null of a mean. Let `Φ` be a measurable statistic on a standard Borel space, with values in a
finite-dimensional inner product space, `S` a convex set, `X k` observations measurable for
`ℱ (k + 1)`, and `l k` bets of `meanBets Φ S` measurable for `ℱ k`. Then the affine wealth of `l` is
a test supermartingale for the laws under which every `Φ (X k)` is integrable with a conditional
expectation given the past in `S`. -/
theorem isTestSupermartingale_affineWealth_sequentialMeanNull [StandardBorelSpace 𝓧]
    (hΦ : Measurable Φ) (hS : Convex ℝ S) (hX : ∀ k, Measurable[ℱ (k + 1)] (X k))
    (hl : ∀ k, Measurable[ℱ k] (l k)) (hlS : ∀ k ω, l k ω ∈ meanBets Φ S) :
    IsTestSupermartingale (affineWealth Φ S X l) ℱ (sequentialMeanNull Φ S X ℱ) :=
  (isTestSupermartingale_affineWealth hΦ hS hX hl hlS).anti_set
    (sequentialMeanNull_subset_sequentialNull hΦ.stronglyMeasurable fun k ↦
      (hX k).mono (ℱ.le _) le_rfl)

end Wealth

end ProbabilityTheory
