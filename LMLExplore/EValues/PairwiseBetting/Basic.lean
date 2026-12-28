/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Involution
public import LMLExplore.EValues.ConstraintNull.Sequential
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Extreme
import LMLExplore.EValues.TwoSample.Betting

/-!
# Testing exchangeability by betting on the order of pairs

A sequence `x` is observed by pairs: at round `k` the observations `x (2 k)` and `x (2 k + 1)` are
revealed. If the sequence is exchangeable, then given the first `2 k` observations the two orders of
the pair of round `k` are equally likely: every exchangeable probability law belongs to the null of
invariance under the swap `(a, b) ↦ (b, a)` for the pairs, in the filtration
`ProbabilityTheory.pairFiltration` of the pairs
(`ProbabilityTheory.exchangeableProbabilityMeasures_subset_sequentialConstraintNull`).

Pairwise betting [SR24] bets on this order. Before round `k`, the statistician chooses from the past
a function `q k x ≥ 0` of a pair, such as the density of the next pair predicted by an alternative.
Given the unordered pair, the likelihood ratio of this prediction to the null is
`q (a, b) / ((q (a, b) + q (b, a)) / 2)`, the ratio of `q k x` to its symmetrization under the swap
(`ProbabilityTheory.symmetrizationRatio`), equal to `1` when `a = b`. The wealth
`ProbabilityTheory.pairwiseWealth q`, the product of these ratios, is a test martingale for the
exchangeable laws, whatever the predictions
(`ProbabilityTheory.isTestMartingale_pairwiseWealth`). The observations take values in any
measurable space.

The filtration matters: in the filtration of all the observations of a binary sequence, a
nonnegative process that is a supermartingale under every exchangeable law is nonincreasing
[RRLK22, Theorem 17]. The wealth of pairwise betting may be stopped after an even number of
observations only.

## Main definitions

* `ProbabilityTheory.pairFiltration α`: the filtration of the pairs, which has seen the first `2 k`
  observations at time `k`.
* `ProbabilityTheory.observationPair k`: the pair of observations of round `k`.
* `ProbabilityTheory.pairwiseWealth q`: the wealth of the pairwise bets with the predictions `q`.

## Main statements

* `ProbabilityTheory.exchangeableProbabilityMeasures_subset_sequentialConstraintNull`: under an
  exchangeable law, the pairs are conditionally invariant under the swap.
* `ProbabilityTheory.isTestMartingale_pairwiseWealth`: the wealth of pairwise betting is a test
  martingale for the exchangeable laws.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability:
  fork-convexity, supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022),
  arXiv:2102.00630.
* [SR24] A. Saha and A. Ramdas, *Testing exchangeability by pairwise betting*, AISTATS 2024,
  arXiv:2310.14293v2, Section 2.
-/

public section

open MeasureTheory TauCeti.Probability
open Finset (range)
open scoped ENNReal

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {k n : ℕ} {x : ℕ → α}

/-! ### The pairs of observations -/

variable (α) in
/-- The **filtration of the pairs** of a sequence of observations: at time `k`, the first `k` pairs,
that is the first `2 * k` observations, have been seen. -/
def pairFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → α)) :=
  Filtration.piLT.indexComap (f := fun k ↦ 2 * k) mul_right_mono

@[simp]
lemma pairFiltration_apply (k : ℕ) :
    pairFiltration α k = Filtration.piLT (X := fun _ ↦ α) (2 * k) :=
  Filtration.indexComap_apply ..

/-- The **pair of observations** `(x (2 * k), x (2 * k + 1))` of round `k`. -/
def observationPair (k : ℕ) (x : ℕ → α) : α × α := (x (2 * k), x (2 * k + 1))

omit [MeasurableSpace α] in
@[simp]
lemma observationPair_apply (k : ℕ) (x : ℕ → α) :
    observationPair k x = (x (2 * k), x (2 * k + 1)) := (rfl)

/-- The pair of round `k` is known at time `k + 1` of the filtration of the pairs. -/
lemma measurable_observationPair (k : ℕ) :
    Measurable[pairFiltration α (k + 1)] (observationPair (α := α) k) := by
  rw [pairFiltration_apply]
  exact (Filtration.measurable_piLT_apply (by lia)).prodMk
    (Filtration.measurable_piLT_apply (by lia))

/-- **The order of a pair is uniform given the past.** Every exchangeable probability law is in the
null of invariance under the swap of the pairs of observations: given the previous pairs, the law of
a pair is invariant under the swap `(a, b) ↦ (b, a)`. -/
theorem exchangeableProbabilityMeasures_subset_sequentialConstraintNull :
    exchangeableProbabilityMeasures α ⊆
      sequentialConstraintNull (invarianceConstraints Prod.swap) observationPair
        (pairFiltration α) := by
  intro P hP
  obtain ⟨hexch, hprob⟩ := mem_exchangeableProbabilityMeasures_iff.1 hP
  refine mem_sequentialConstraintNull_iff.2 ⟨hprob, fun f hf k ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_abs_le_of_mem_invarianceConstraints hf
  have hZ : Measurable (observationPair (α := α) k) :=
    (measurable_observationPair k).mono ((pairFiltration α).le _) le_rfl
  have hfZ : Measurable fun x ↦ f (observationPair k x) :=
    (measurable_of_mem_invarianceConstraints measurable_swap hf).comp hZ
  refine ⟨.of_bound hfZ.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC _), fun s hs ↦ ?_⟩
  have hs' : MeasurableSet s := (pairFiltration α).le k s hs
  rw [pairFiltration_apply] at hs
  -- the swap `τ` of the two observations preserves the law and `s`, and changes the sign of `f`
  set τ := permReindex (α := α) (Equiv.swap (2 * k) (2 * k + 1))
  have hτ : MeasurePreserving τ P P := hexch.measurePreserving_permReindex _
  have hτs (x : ℕ → α) : τ x ∈ s ↔ x ∈ s := hs.dependsOn_of_piLT fun j hj ↦ by
    simp [τ, Equiv.swap_apply_of_ne_of_ne (by lia : j ≠ 2 * k) (by lia : j ≠ 2 * k + 1)]
  have hτf (x : ℕ → α) : f (observationPair k (τ x)) = -f (observationPair k x) := by
    obtain ⟨g, -, -, rfl⟩ := mem_invarianceConstraints_iff.1 hf
    simp [τ]
  have h := integral_map (μ := P) hτ.measurable.aemeasurable
    (hfZ.indicator hs').aestronglyMeasurable
  have hneg (x : ℕ → α) : s.indicator (fun x ↦ f (observationPair k x)) (τ x) =
      -s.indicator (fun x ↦ f (observationPair k x)) x := by
    by_cases hx : x ∈ s <;> simp [hτs, hx, hτf, -observationPair_apply]
  simp_rw [hτ.map_eq, hneg, integral_neg, integral_indicator hs'] at h
  linarith

/-! ### The wealth of pairwise betting -/

/-- The **wealth of pairwise betting** [SR24, (7)] after `n` pairs of observations: the product over
the rounds `k < n` of the ratios of the predictions `q k x` to their symmetrizations under the swap,
at the observed pairs. -/
noncomputable def pairwiseWealth (q : ℕ → (ℕ → α) → α × α → ℝ) (n : ℕ) (x : ℕ → α) : ℝ≥0∞ :=
  ∏ k ∈ range n, ENNReal.ofReal (symmetrizationRatio Prod.swap (q k x) (observationPair k x))

section Basic

variable {q : ℕ → (ℕ → α) → α × α → ℝ}

omit [MeasurableSpace α]

lemma pairwiseWealth_def (q : ℕ → (ℕ → α) → α × α → ℝ) (n : ℕ) (x : ℕ → α) :
    pairwiseWealth q n x = ∏ k ∈ range n,
      ENNReal.ofReal (symmetrizationRatio Prod.swap (q k x) (observationPair k x)) := (rfl)

@[simp]
lemma pairwiseWealth_zero (q : ℕ → (ℕ → α) → α × α → ℝ) (x : ℕ → α) :
    pairwiseWealth q 0 x = 1 := by
  simp [pairwiseWealth_def]

lemma pairwiseWealth_succ (q : ℕ → (ℕ → α) → α × α → ℝ) (n : ℕ) (x : ℕ → α) :
    pairwiseWealth q (n + 1) x = pairwiseWealth q n x *
      ENNReal.ofReal (symmetrizationRatio Prod.swap (q n x) (observationPair n x)) :=
  Finset.prod_range_succ ..

/-- No bet is placed on a pair of equal observations. -/
lemma pairwiseWealth_succ_of_eq (h : x (2 * n) = x (2 * n + 1)) :
    pairwiseWealth q (n + 1) x = pairwiseWealth q n x := by
  rw [pairwiseWealth_succ, symmetrizationRatio_eq_one (by simp [h]), ENNReal.ofReal_one, mul_one]

lemma pairwiseWealth_ne_top : pairwiseWealth q n x ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- The logarithm of the wealth is the sum of the logarithms of the ratios, when they are
positive. -/
lemma log_pairwiseWealth
    (h : ∀ k < n, 0 < symmetrizationRatio Prod.swap (q k x) (observationPair k x)) :
    ENNReal.log (pairwiseWealth q n x) = (∑ k ∈ range n,
      Real.log (symmetrizationRatio Prod.swap (q k x) (observationPair k x)) : ℝ) := by
  have h' : ∀ k ∈ range n, 0 < symmetrizationRatio Prod.swap (q k x) (observationPair k x) :=
    fun k hk ↦ h k (Finset.mem_range.1 hk)
  rw [pairwiseWealth_def, ← ENNReal.ofReal_prod_of_nonneg fun k hk ↦ (h' k hk).le,
    ENNReal.log_ofReal_of_pos (Finset.prod_pos h'), Real.log_prod fun k hk ↦ (h' k hk).ne']

end Basic

/-- **Pairwise betting is a test martingale for exchangeability** [SR24, Section 2]. For
nonnegative predictions `q k x` of the pair of round `k`, chosen from the previous pairs, jointly
measurable in the past and the pair, the wealth of pairwise betting is a test martingale for the
exchangeable probability laws, in the filtration of the pairs. -/
theorem isTestMartingale_pairwiseWealth {q : ℕ → (ℕ → α) → α × α → ℝ}
    (hq : ∀ k, Measurable[(pairFiltration α k).prod inferInstance] (Function.uncurry (q k)))
    (hq0 : ∀ k x z, 0 ≤ q k x z) :
    IsTestMartingale (pairwiseWealth q) (pairFiltration α) (exchangeableProbabilityMeasures α) := by
  have hr (k : ℕ) : Measurable[(pairFiltration α k).prod inferInstance]
      (Function.uncurry fun x z ↦ ENNReal.ofReal (symmetrizationRatio Prod.swap (q k x) z)) := by
    have hswap := (hq k).comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd))
    simp only [Function.uncurry_def, symmetrizationRatio_def]
    exact (measurable_const.add (((hq k).sub hswap).div ((hq k).add hswap))).ennreal_ofReal
  exact (isTestMartingale_prod_invarianceConstraints_of_add_eq measurable_swap
    measurable_observationPair hr fun k x ↦
      ofReal_symmetrizationRatio_add_comp Prod.swap_swap (hq0 k x)).anti_set
    exchangeableProbabilityMeasures_subset_sequentialConstraintNull

end ProbabilityTheory
