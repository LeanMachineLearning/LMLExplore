/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import LMLExplore.Analysis.Convex.ENNReal
import LMLExplore.Analysis.SpecialFunctions.Choose
import LMLExplore.Data.Fintype.CardEmbedding
import LMLExplore.EValues.EffectiveSet.ConvexHull
import LMLExplore.MeasureTheory.Constructions.Pi

/-!
# The effective null of a sample for a convex null

Let `S₁` be a convex set of measures of mass at most one on a measurable space `𝓧`. The effective
null `effectiveSet S₁` is the set of the measures under which every e-variable for `S₁` has
expectation at most one. If `R` is in it, then the `n`-fold product of `R` is in the effective null
of the `n`-sample null `sampleNull S₁ n`: under independent observations of law `R`, every
e-variable of `n` independent observations of a common law in `S₁` has expectation at most one
[EVR26, Note 72, Theorem 2]. The measurable space is arbitrary, and the null has no dominating
measure and no other property than convexity.

Convexity cannot be dropped: for the null `{δ₀, δ₁}` of the two point masses on `{0, 1}`, the law
`(δ₀ + δ₁) / 2` is in the effective null, and its square gives the mass `1 / 2` to the event that
the two observations differ, a null event for `δ₀ ^ 2` and `δ₁ ^ 2`. The product of two different
members of `S₁` need not be in the effective null of `sampleNull S₁ 2` either, even for a convex
`S₁`: for the null of all the probability measures on `{0, 1}`, twice the indicator of the same
event is an e-variable, with expectation `2` under `δ₀ ⊗ δ₁`.

The proof has two steps.

* **Replacing the factors by members of the null.** Let `R i` be finitely many members of the
  effective null of any nonempty null `S₁` of measures of mass at most one, and `φ` a function of
  finitely many observations with values in `[0, 1]`. Up to a small error, the integrals of `φ`
  under the products of distinct measures `R i` are at most those under the corresponding products
  of distinct measures `P i` of the convex hull of `S₁`. The measures are replaced one index after
  the other: the integral under a product is the integral, under one factor, of a function of one
  observation (`MeasureTheory.Measure.lintegral_lintegral_pi_update_dirac`), and one measure of the
  convex hull is good for the finitely many functions that arise
  (`ProbabilityTheory.exists_mem_convexHull_forall_lintegral_le_add_of_mem_effectiveSet`).
* **Choosing the observations among many positions.** Take `k` copies of `R`, replaced by
  `P 0, …, P (k - 1)` in `S₁`. The average of the `P i` is in `S₁` by convexity, and its `n`-fold
  product is the average of the products of the `P (σ j)` over all the maps `σ : Fin n → Fin k`.
  When `k` tends to infinity, the proportion of the maps that are injective tends to one, and the
  first step applies to them.

## Main statements

* `ProbabilityTheory.exists_forall_lintegral_pi_comp_le_add_of_mem_effectiveSet`: up to `ε`, the
  integrals of a function with values in `[0, 1]` under the products of distinct measures among
  finitely many members of the effective null are at most those under the same products of members
  of the convex hull of the null.
* `ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_convex`: **the products of a member of the
  effective null of a convex null are in the effective null of the sample null**.

## Implementation notes

The proofs are adapted from `EValuesResearch/ForLMLExplore/EValues/EffectiveSet/Convex.lean` and
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Convex.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`, with possibly different members of the effective null in the first step, any
finite index types, and the first step for any null in place of a convex one. The main statement is
the `effectiveSet` counterpart, for convex nulls, of
`ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure` on countable spaces.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for `KL_inf` with infinitely many constraints*,
  Theorem 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {R : Measure 𝓧} {n : ℕ}

/-! ### Replacing the factors of a product by measures of the convex hull -/

/-- Replacing one member `R a` of a finite family of members of the effective null by a measure `P`
of the convex hull: up to `ε`, the integrals of `φ` under all the products of distinct measures of
the family do not decrease. -/
private lemma exists_forall_lintegral_pi_comp_le_lintegral_pi_update_comp_add {ι κ : Type*}
    [Finite ι] [DecidableEq ι] [Fintype κ] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hne : S₁.Nonempty)
    {R : ι → Measure 𝓧} (hR : ∀ i, R i ∈ effectiveSet S₁) (a : ι) {φ : (κ → 𝓧) → ℝ≥0∞}
    (hφ : Measurable φ) (hφ1 : φ ≤ 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P ∈ convexHull ℝ≥0∞ S₁, ∀ σ : κ ↪ ι, ∫⁻ x, φ x ∂Measure.pi (R ∘ σ) ≤
      ∫⁻ x, φ x ∂Measure.pi (Function.update R a P ∘ σ) + ε := by
  classical
  have hR_fin (i : ι) : IsFiniteMeasure (R i) := isFiniteMeasure_of_mem_effectiveSet hS₁ (hR i)
  have hRσ (σ : κ ↪ ι) (l : κ) : IsFiniteMeasure ((R ∘ σ) l) := hR_fin (σ l)
  -- `ψ (σ, l) z` is the integral of `φ` when the factor `l` is the point mass at `z`
  let ψ : (κ ↪ ι) × κ → 𝓧 → ℝ≥0∞ := fun p z ↦
    ∫⁻ x, φ x ∂Measure.pi (Function.update (R ∘ p.1) p.2 (.dirac z))
  have hψ (p : (κ ↪ ι) × κ) : Measurable (ψ p) :=
    (Measure.measurable_lintegral hφ).comp (Measure.measurable_pi_update_dirac _ _)
  have hψ1 (p : (κ ↪ ι) × κ) : ψ p ≤ 1 := fun z ↦ by
    refine (lintegral_mono hφ1).trans ?_
    simp only [Pi.one_apply, lintegral_one, Measure.pi_univ]
    exact Finset.prod_le_one fun l _ ↦ (Function.forall_update_iff (R ∘ p.1)
      fun _ m ↦ m univ ≤ 1).2 ⟨by simp, fun l _ ↦
        measure_univ_le_one_of_mem_effectiveSet hS₁ (hR _)⟩ l
  -- one member `P` of the convex hull is good for these finitely many functions
  obtain ⟨P, hP, hψP⟩ := exists_mem_convexHull_forall_lintegral_le_add_of_mem_effectiveSet
    hS₁ hne (hR a) hψ hψ1 hε
  have : IsFiniteMeasure P :=
    isFiniteMeasure_of_mem_effectiveSet hS₁ (convexHull_subset_effectiveSet hP)
  refine ⟨P, hP, fun σ ↦ ?_⟩
  by_cases ha : a ∈ range σ
  · obtain ⟨l, rfl⟩ := ha
    have h := hψP (σ, l)
    simp only [ψ, Measure.lintegral_lintegral_pi_update_dirac _ _ _ hφ] at h
    rwa [← Function.comp_apply (f := R), Function.update_eq_self,
      ← Function.update_comp_eq_of_injective R σ.injective] at h
  · rw [Function.update_comp_eq_of_notMem_range R P ha]
    exact le_self_add

/-- **Products of members of the effective null are almost below products of members of the convex
hull.** Let `S₁` be a nonempty null of measures of mass at most one, `R i` finitely many members of
its effective null, `φ` a measurable function of finitely many observations with values in `[0, 1]`
and `ε ≠ 0`. There are measures `P i` in the convex hull of `S₁` such that, for every choice `σ` of
distinct indices, the integral of `φ` under the product of the `R (σ k)` is at most its integral
under the product of the `P (σ k)`, plus `ε`. -/
theorem exists_forall_lintegral_pi_comp_le_add_of_mem_effectiveSet {ι κ : Type*} [Finite ι]
    [Fintype κ] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hne : S₁.Nonempty)
    {R : ι → Measure 𝓧} (hR : ∀ i, R i ∈ effectiveSet S₁) {φ : (κ → 𝓧) → ℝ≥0∞}
    (hφ : Measurable φ) (hφ1 : φ ≤ 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P : ι → Measure 𝓧, (∀ i, P i ∈ convexHull ℝ≥0∞ S₁) ∧ ∀ σ : κ ↪ ι,
      ∫⁻ x, φ x ∂Measure.pi (R ∘ σ) ≤ ∫⁻ x, φ x ∂Measure.pi (P ∘ σ) + ε := by
  classical
  have := Fintype.ofFinite ι
  -- replace the measures of index in a finite set `s`, one index after the other
  suffices h : ∀ (s : Finset ι), ∀ ε ≠ 0, ∃ P : ι → Measure 𝓧,
      (∀ i ∈ s, P i ∈ convexHull ℝ≥0∞ S₁) ∧ (∀ i, P i ∈ effectiveSet S₁) ∧ ∀ σ : κ ↪ ι,
        ∫⁻ x, φ x ∂Measure.pi (R ∘ σ) ≤ ∫⁻ x, φ x ∂Measure.pi (P ∘ σ) + ε by
    obtain ⟨P, hPS, -, hP⟩ := h Finset.univ ε hε
    exact ⟨P, fun i ↦ hPS i (Finset.mem_univ i), hP⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun ε _ ↦ ⟨R, by simp, hR, fun σ ↦ le_self_add⟩
  | insert a s _ ih =>
    intro ε hε
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨P, hPS, hPE, hP⟩ := ih (ε / 2) hε2
    obtain ⟨P', hP', hPP'⟩ := exists_forall_lintegral_pi_comp_le_lintegral_pi_update_comp_add hS₁
      hne hPE a hφ hφ1 hε2
    refine ⟨Function.update P a P', fun i hi ↦ ?_, (Function.forall_update_iff P
      fun _ m ↦ m ∈ effectiveSet S₁).2 ⟨convexHull_subset_effectiveSet hP', fun i _ ↦ hPE i⟩,
      fun σ ↦ ?_⟩
    · rcases eq_or_ne i a with rfl | hia
      · simpa using hP'
      · simpa [hia] using hPS i (Finset.mem_of_mem_insert_of_ne hi hia)
    calc ∫⁻ x, φ x ∂Measure.pi (R ∘ σ)
    _ ≤ ∫⁻ x, φ x ∂Measure.pi (Function.update P a P' ∘ σ) + ε / 2 + ε / 2 :=
      (hP σ).trans (by gcongr; exact hPP' σ)
    _ = ∫⁻ x, φ x ∂Measure.pi (Function.update P a P' ∘ σ) + ε := by
      rw [add_assoc, ENNReal.add_halves]

/-! ### The products of a member of the effective null of a convex null -/

/-- **The products of the effective null of a convex null** [EVR26, Note 72, Theorem 2]. On any
measurable space, for a convex null `S₁` of measures of mass at most one and a member `R` of its
effective null, the `n`-fold product of `R` is in the effective null of the `n`-sample null. The
case `n = 0` needs a nonempty null: the empty product is a point mass, and the effective null of the
empty null is `{0}`. -/
theorem pi_mem_effectiveSet_sampleNull_of_convex (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hconv : Convex ℝ≥0∞ S₁) (hR : R ∈ effectiveSet S₁) (hn : n ≠ 0 ∨ S₁.Nonempty) :
    (Measure.pi fun _ : Fin n ↦ R) ∈ effectiveSet (sampleNull S₁ n) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · -- the only member of the effective null of the empty null is `0`
    have hn : n ≠ 0 := by simpa using hn
    obtain rfl : R = 0 := le_antisymm (le_of_mem_effectiveSet hR (by simp)) (Measure.zero_le R)
    have h0 : (Measure.pi fun _ : Fin n ↦ (0 : Measure 𝓧)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [hn]
    simp [h0, mem_effectiveSet_iff]
  -- otherwise some test of level `α` has a larger expectation than `α`
  by_contra h
  obtain ⟨α, -, -, φ, hφ, hα⟩ := (exists_powered_test_iff _).2 h
  refine hα.not_ge (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ tsub_le_iff_right.1 ?_)
  refine ENNReal.le_of_forall_descFactorial_mul_inv_pow_mul_le n fun k hk ↦ ?_
  -- members `P 0, …, P (k - 1)` of the null such that the integral of `φ` under every product of
  -- `n` distinct ones is almost at least that under the product of copies of `R`
  obtain ⟨P, hP, hRP⟩ := exists_forall_lintegral_pi_comp_le_add_of_mem_effectiveSet (ι := Fin k)
    (κ := Fin n) hS₁ hne (fun _ ↦ hR) hφ.measurable hφ.le_one
    (ε := ε) (by simpa using hε.ne')
  rw [hconv.convexHull_eq] at hP
  have hPf (i : Fin k) : IsFiniteMeasure (P i) := ⟨(hS₁ _ (hP i)).trans_lt ENNReal.one_lt_top⟩
  have hk0 : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  -- their average is in the null, and its product is the average of the products
  have hmean : ∑ i, (k : ℝ≥0)⁻¹ • P i ∈ S₁ :=
    hconv.sum_nnreal_smul_mem (by simp [hk0]) fun i _ ↦ hP i
  have hle := hφ.lintegral_le _ (pi_mem_sampleNull (n := n) hmean)
  rw [Measure.lintegral_pi_sum_smul] at hle
  refine le_trans ?_ hle
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
    ENNReal.coe_inv hk0, ENNReal.coe_natCast]
  rw [mul_comm (k.descFactorial n : ℝ≥0∞), mul_assoc]
  gcongr
  simpa using Fintype.descFactorial_card_nsmul_le_sum
    (f := fun σ : Fin n → Fin k ↦ ∫⁻ x, φ x ∂Measure.pi (fun i ↦ P (σ i))) (fun _ ↦ zero_le)
    fun σ ↦ tsub_le_iff_right.2 (hRP σ)

end ProbabilityTheory
