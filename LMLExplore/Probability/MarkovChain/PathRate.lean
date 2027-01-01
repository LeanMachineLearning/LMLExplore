/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.SigmaConvex
public import LMLExplore.Probability.MarkovChain.LikelihoodRatio
public import LMLExplore.Probability.Process.MaxWordProb
public import Mathlib.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.Basic
import LMLExplore.Data.EReal.Inv
import LMLExplore.Data.Fintype.Lattice
import LMLExplore.InformationTheory.KullbackLeibler.CondKL
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.MarkovChain.RecurrentClass
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Order.CountableSup

/-!
# The rate of a family of Markov laws along a path

Let `Q` be the law of a Markov chain on a finite space, with transition kernel `η`, and consider any
family of Markov laws, with initial measures `μ i` and transition kernels `κ i`, for `i` in any
type. Almost every path `x` of `Q` ends in a closed class of `η`, with invariant law `π`, which
depends on `x` if there are several closed classes. The *rate* of the family along `x` is the
infimum of the conditional relative entropies `∑ y, π {y} * KL(η y ‖ κ i y)`, over the laws of the
family that give a positive probability to the first letter of `x` and to all its transitions. It is
a random variable, which takes finitely many values, `∞` included.

For initial measures `μ i` of mass at most `1`, this file proves that the rate is the almost sure
limit of `(1 / n) log (Q (x 0, …, x (n - 1)) / ⨆ i, P i (x 0, …, x (n - 1)))`, for the laws `P i` of
the family. If `Q` is a probability measure, the probabilities that this likelihood ratio is smaller
than `exp (n * c)` have a finite sum over `n`, for a `c` smaller than the rate by a constant. One
countable mixture of the laws of the family is enough to bound the growth from above by the rate.
The chain `Q` can have any communicating classes and any period, and no compactness or closedness of
the family is assumed. If `η` is irreducible, with invariant probability measure `π`, and if all the
initial measures of the family charge the initial states of `Q`, the rate is almost surely the
constant `⨅ i, ∑ y, π {y} * KL(η y ‖ κ i y)`.

## Main definitions

* `ProbabilityTheory.Kernel.markovPathRate`: the rate `η.markovPathRate μ κ x`.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.ae_markovPathRate_eq`: the rate along almost every path of an
  irreducible chain, on a countable space.

The other statements are for a finite space.

* `ProbabilityTheory.Kernel.finite_range_markovPathRate`,
  `ProbabilityTheory.Kernel.measurable_markovPathRate`: the rate takes finitely many values, and it
  is a measurable function of the path.
* `ProbabilityTheory.Kernel.exists_countable_markovPathRate_eq`: a countable part of the family has
  the same rate along every sequence.
* `ProbabilityTheory.exists_forall_le_log_wordProb_div_maxWordProb`: a lower bound on the likelihood
  ratio of the first `n + 1` letters of one path, for a finite initial measure of `Q`. It is linear
  in a bound on the distances from the numbers of the transitions to `n` times their masses under
  `π ⊗ₘ η`, for a probability measure `π`.
* `ProbabilityTheory.ae_tendsto_log_wordProb_div_maxWordProb_markovChainLaw`: the almost sure growth
  of the likelihood ratio, for `μ i` of mass at most `1` and a finite initial measure of `Q`.
* `ProbabilityTheory.tsum_measure_log_wordProb_div_maxWordProb_lt_ne_top`: for `μ i` of mass at most
  `1` and a probability measure `Q`, the probabilities that the likelihood ratio is less than
  `exp (n * c x)` have a finite sum over `n`, for a random real `c`, bounded from above, that is
  almost surely smaller than the rate by a constant `ε > 0`.
  `ProbabilityTheory.tsum_measure_log_wordProb_div_maxWordProb_lt_mul_min_ne_top` is the case of a
  proportion `c < 1` of the rate truncated at `K > 0`, if the rate is almost surely positive.
* `ProbabilityTheory.exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le`: for finite `μ i`
  and a nonempty family, some countable mixture `P` of the laws of the family is such that the
  likelihood ratio of `Q` to `P` almost surely has an upper exponential growth at most the rate, and
  the probabilities of the first `n + 1` letters under `P` are at least `c ^ (n + 1)`, for some
  `c > 0`, along the paths with a finite rate.

## Implementation notes

The lower bound is uniform in the laws of the family for the following reason. The log-likelihood of
a Markov law is at most a sum of nonpositive terms, one for each transition. So it is at most a
proportion `c` of its limit as soon as the frequencies of the transitions are at least this
proportion of their limits, and this does not involve the law.

The file is adapted from `EValuesResearch/Results/DependentNulls/MarkovRate.lean` and
`EValuesResearch/Results/DependentNulls/MarkovLikelihood.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62, Section 2.
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.Probability InformationTheory ExpGrowth
open Finset (range)
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α ι : Type*} [MeasurableSpace α]

namespace Kernel

variable (η : Kernel α α) [IsMarkovKernel η] (μ : ι → Measure α) (κ : ι → Kernel α α)

/-- **The rate of a family of Markov laws along a path** `x` of a chain with transition kernel `η`:
the infimum of the conditional relative entropies of `η` with respect to `κ i`, for the invariant
law `η.limitLaw x` of the class in which `x` ends, over the laws of the family, with initial
measures `μ i` and transition kernels `κ i`, that give a positive mass to the first letter of `x`
and a positive probability to all its transitions. It is `∞` if there is no such law. -/
noncomputable def markovPathRate (x : ℕ → α) : ℝ≥0∞ :=
  ⨅ (i : ι) (_ : μ i {x 0} ≠ 0 ∧ ∀ t, κ i (x t) {x (t + 1)} ≠ 0), condKL η (κ i) (η.limitLaw x)

/-- Unfolding lemma for `markovPathRate`. -/
lemma markovPathRate_def (x : ℕ → α) : η.markovPathRate μ κ x =
    ⨅ (i : ι) (_ : μ i {x 0} ≠ 0 ∧ ∀ t, κ i (x t) {x (t + 1)} ≠ 0),
      condKL η (κ i) (η.limitLaw x) := (rfl)

/-- The rate along `x` is at least `c` if and only if `condKL η (κ i) (η.limitLaw x)` is at least
`c` for all the laws of the family that charge the first letter and the transitions of `x`. -/
lemma le_markovPathRate_iff {x : ℕ → α} {c : ℝ≥0∞} : c ≤ η.markovPathRate μ κ x ↔
    ∀ i, μ i {x 0} ≠ 0 → (∀ t, κ i (x t) {x (t + 1)} ≠ 0) → c ≤ condKL η (κ i) (η.limitLaw x) := by
  simp only [markovPathRate_def, le_iInf_iff, and_imp]

variable {μ κ} in
/-- The rate along `x` is at most the term of any law that charges the first letter and the
transitions of `x`. -/
lemma markovPathRate_le {x : ℕ → α} {i : ι} (h0 : μ i {x 0} ≠ 0)
    (h : ∀ t, κ i (x t) {x (t + 1)} ≠ 0) :
    η.markovPathRate μ κ x ≤ condKL η (κ i) (η.limitLaw x) :=
  (η.le_markovPathRate_iff μ κ).1 le_rfl i h0 h

/-- The rate of a family is at most the rate of any part of it, whose laws may be repeated. -/
lemma markovPathRate_le_comp {ι' : Type*} (e : ι' → ι) (x : ℕ → α) :
    η.markovPathRate μ κ x ≤ η.markovPathRate (fun j ↦ μ (e j)) (fun j ↦ κ (e j)) x :=
  (η.le_markovPathRate_iff _ _).2 fun _ h0 h ↦ η.markovPathRate_le h0 h

/-- The empty family has an infinite rate. -/
@[simp]
lemma markovPathRate_of_isEmpty [IsEmpty ι] (x : ℕ → α) : η.markovPathRate μ κ x = ∞ := by
  simp [markovPathRate_def]

/-! ### Irreducible kernels -/

section Irreducible

variable {η μ κ} {π : Measure α} [MeasurableSingletonClass α] [IsIrreducible Measure.count η]
  [IsProbabilityMeasure π]

/-- **The rate along the paths of an irreducible chain is a constant.** Let `η` be an irreducible
Markov kernel, on a space that is then countable, with an invariant probability measure `π`. Take a
family of laws, with initial measures `μ i` and s-finite transition kernels `κ i`, such that, for
every `i` with a finite `condKL η (κ i) π` and every state `y` charged by `ν`, some law `j` of the
family charges `y` at the time `0` and has `condKL η (κ j) π ≤ condKL η (κ i) π`. Then the rate
along almost every path of the chain with initial measure `ν` is `⨅ i, condKL η (κ i) π`. -/
theorem Invariant.ae_markovPathRate_eq [∀ i, IsSFiniteKernel (κ i)] (hπ : η.Invariant π)
    (ν : Measure α)
    (hκ : ∀ i, condKL η (κ i) π ≠ ∞ → ∀ y, ν {y} ≠ 0 →
      ∃ j, μ j {y} ≠ 0 ∧ condKL η (κ j) π ≤ condKL η (κ i) π) :
    ∀ᵐ x ∂markovChainLaw ν η, η.markovPathRate μ κ x = ⨅ i, condKL η (κ i) π := by
  have := countable_of_isIrreducible_count (κ := η)
  have h0 : HasLaw (fun x : ℕ → α ↦ x 0) ν (markovChainLaw ν η) :=
    ⟨(measurable_pi_apply 0).aemeasurable, markovChainLaw_map_eval_zero ν η⟩
  filter_upwards [hπ.ae_limitLaw_eq ν, h0.ae_apply_singleton_ne_zero,
    Measure.ae_forall_singleton_ne_zero_markovChainLaw ν η] with x hx hx0 hstep
  refine le_antisymm (le_iInf fun i ↦ ?_) ((η.le_markovPathRate_iff μ κ).2 fun i _ _ ↦ ?_)
  · by_cases hi : condKL η (κ i) π = ∞
    · simp [hi]
    obtain ⟨j, hj0, hj⟩ := hκ i hi (x 0) hx0
    -- at a finite relative entropy, `κ j` charges the transitions that `η` charges
    have hac : π ⊗ₘ η ≪ π ⊗ₘ κ j := by
      by_contra h
      exact ne_top_of_le_ne_top hi hj (klDiv_of_not_ac h)
    refine (η.markovPathRate_le hj0 fun t h ↦ ?_).trans (by rwa [hx])
    have h1 : (π ⊗ₘ κ j) {(x t, x (t + 1))} = 0 := by
      rw [Measure.compProd_apply_singleton, h, mul_zero]
    have h2 := hac h1
    rw [Measure.compProd_apply_singleton, mul_eq_zero] at h2
    exact h2.elim (hπ.apply_singleton_pos _).ne' (hstep t)
  · rw [hx]
    exact iInf_le _ i

end Irreducible

/-- The type of a sequence: its first letter, the set of its transitions and the set of the states
that it visits infinitely often. -/
private def pathType (x : ℕ → α) : α × Set (α × α) × Set α :=
  (x 0, Set.range fun t ↦ (x t, x (t + 1)), {y | {k | x k = y}.Infinite})

/-- The term of the index `i` in the infimum that defines the rate, as a function of the type of
the path. It is infinite if the law `i` does not charge the path. -/
private noncomputable def typeRate (i : ι) (z : α × Set (α × α) × Set α) : ℝ≥0∞ :=
  ⨅ _ : μ i {z.1} ≠ 0 ∧ ∀ p ∈ z.2.1, κ i p.1 {p.2} ≠ 0, condKL η (κ i)
    (Measure.sum fun y ↦ z.2.2.indicator (fun y ↦ (η.meanReturnTime y)⁻¹) y • Measure.dirac y)

/-- The rate of a path is a function of its type. -/
private lemma markovPathRate_eq_comp_pathType :
    η.markovPathRate μ κ = (fun z ↦ ⨅ i, η.typeRate μ κ i z) ∘ pathType := by
  ext x
  simp only [markovPathRate_def, limitLaw_def, typeRate, pathType, Set.forall_mem_range,
    Function.comp_apply]

/-- The type of a sequence is a measurable function of the sequence. -/
private lemma measurable_pathType [MeasurableSingletonClass α] :
    Measurable (pathType : (ℕ → α) → _) := by
  refine (measurable_pi_apply 0).prodMk (.prodMk ?_ ?_) <;>
    refine measurable_set_iff.2 fun p ↦ measurableSet_setOfPred.1 ?_
  · simp only [Set.mem_range, Set.ofPred_exists]
    exact .iUnion fun t ↦ (by fun_prop : Measurable fun x : ℕ → α ↦ (x t, x (t + 1)))
      (measurableSet_singleton p)
  · exact measurableSet_setOf_infinite_setOf_eq (X := fun k (x : ℕ → α) ↦ x k)
      measurable_pi_apply (measurableSet_singleton p)

variable [Finite α]

/-- On a finite space, the rate takes finitely many values, for any family of Markov laws. -/
lemma finite_range_markovPathRate : (Set.range (η.markovPathRate μ κ)).Finite := by
  rw [markovPathRate_eq_comp_pathType]
  exact (Set.finite_range _).subset (Set.range_comp_subset_range _ _)

/-- On a finite space, the rate is a measurable function of the path, for any family of Markov
laws. -/
@[fun_prop]
lemma measurable_markovPathRate [MeasurableSingletonClass α] :
    Measurable (η.markovPathRate μ κ) := by
  rw [markovPathRate_eq_comp_pathType]
  exact Measurable.of_discrete.comp measurable_pathType

/-- On a finite space, the rate of any family of Markov laws is, along every sequence, the rate of
a countable part of the family. -/
lemma exists_countable_markovPathRate_eq : ∃ s : Set ι, s.Countable ∧
    ∀ x, η.markovPathRate (fun i : s ↦ μ i) (fun i : s ↦ κ i) x = η.markovPathRate μ κ x := by
  let _ : TopologicalSpace (α × Set (α × α) × Set α) := ⊥
  have : DiscreteTopology (α × Set (α × α) × Set α) := ⟨rfl⟩
  obtain ⟨s, hs, h⟩ := TauCeti.exists_countable_iSup_eq_of_continuous (Y := ℝ≥0∞ᵒᵈ)
    (f := fun i z ↦ OrderDual.toDual (η.typeRate μ κ i z)) fun i ↦ continuous_of_discreteTopology
  refine ⟨s, hs, fun x ↦ ?_⟩
  have h1 := congrArg OrderDual.ofDual (h (pathType x))
  simp only [ofDual_iSup, OrderDual.ofDual_toDual] at h1
  simp only [markovPathRate_eq_comp_pathType, Function.comp_apply, h1]
  simp only [typeRate, iInf_subtype]

end Kernel

variable [Finite α] [MeasurableSingletonClass α] (ν : Measure α) (η : Kernel α α)
  [IsMarkovKernel η]

/-! ### Upper bounds on the growth of the likelihood ratio -/

/-- If the denominators `u n` are at least a positive multiple of the probabilities of the first
letters under every law of the family that charges the path, the growth of the ratio is at most the
rate. -/
private lemma ae_expGrowthSup_wordProb_div_le [IsFiniteMeasure ν] (μ : ι → Measure α)
    (κ : ι → Kernel α α) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsMarkovKernel (κ i)] :
    ∀ᵐ x ∂markovChainLaw ν η, ∀ u : ℕ → ℝ≥0∞,
      (∀ i, ∃ w : ℝ≥0∞, w ≠ 0 ∧ ∀ n, w * wordProb (markovChainLaw (μ i) (κ i)) n x ≤ u n) →
      expGrowthSup (fun n ↦ wordProb (markovChainLaw ν η) n x / u n) ≤ η.markovPathRate μ κ x := by
  filter_upwards [ae_tendsto_log_wordProb_div_wordProb_markovChainLaw ν η] with x hx u hu
  simp only [Kernel.markovPathRate_def, EReal.coe_ennreal_iInf]
  refine le_iInf₂ fun i hi ↦ ?_
  obtain ⟨w, hw0, hw⟩ := hu i
  exact (expGrowthSup_div_le_of_eventually_mul_le hw0 (.of_forall hw) _).trans
    (tendsto_log_div_iff_expGrowth.1
      (hx (μ i) (κ i) (forall_wordProb_markovChainLaw_ne_zero_iff.2 hi))).2

/-! ### Lower bounds on the likelihood ratio of one path -/

omit [Finite α] in
/-- The likelihood under one law, if the numbers of the transitions are at least `c` times their
limit frequencies. -/
private lemma wordProb_markovChainLaw_add_one_le [Fintype α] {μ π : Measure α}
    [IsProbabilityMeasure π] {κ : Kernel α α} [IsMarkovKernel κ] {x : ℕ → α} {n : ℕ} {c : ℝ}
    (hμ : μ {x 0} ≤ 1) (hsupp : ∀ p : α × α, (π ⊗ₘ η) {p} ≠ 0 → κ p.1 {p.2} ≠ 0)
    (hP : wordProb (markovChainLaw μ κ) (n + 1) x ≠ 0)
    (hc : ∀ p : α × α, c * (π ⊗ₘ η).real {p} ≤ visitCount (fun k ↦ (x k, x (k + 1))) p n) :
    wordProb (markovChainLaw μ κ) (n + 1) x ≤ ENNReal.ofReal (Real.exp
      (-(c * ((condKL η κ π).toReal +
        ∑ p : α × α, (π ⊗ₘ η).real {p} * -Real.log ((η p.1).real {p.2}))))) := by
  have hμ' : μ {x 0} ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hμ
  have hP' : wordProb (markovChainLaw μ κ) (n + 1) x ≠ ∞ := by
    rw [wordProb_markovChainLaw_add_one]
    exact ENNReal.mul_ne_top hμ' (ENNReal.prod_ne_top fun t _ ↦ measure_ne_top _ _)
  -- the bound on the log-likelihood holds term by term, for the sums over the transitions
  rw [ENNReal.le_ofReal_iff_toReal_le hP' (Real.exp_pos _).le,
    ← Real.log_le_iff_le_exp (ENNReal.toReal_pos hP hP')]
  rw [log_toReal_wordProb_markovChainLaw_add_one hP hμ', toReal_condKL_eq_sum hsupp]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine (add_le_of_nonpos_left (Real.log_nonpos measureReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top hμ))).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  nlinarith [mul_le_mul_of_nonpos_right (hc p) (Real.log_nonpos
    (measureReal_nonneg (μ := κ p.1) (s := {p.2})) measureReal_le_one)]

omit [Finite α] [MeasurableSingletonClass α] [IsMarkovKernel η] in
/-- If the frequency of a transition is at a distance at most `δ` from its limit, which is `0` or at
least `q`, the number of these transitions is at least a proportion `1 - δ / q` of its limit. -/
private lemma mul_measureReal_compProd_le_visitCount {π : Measure α} {x : ℕ → α} {n : ℕ} {q δ : ℝ}
    {p : α × α} (hn : 0 < n) (hq : 0 < q) (hqf : (π ⊗ₘ η) {p} ≠ 0 → q ≤ (π ⊗ₘ η).real {p})
    (hf : |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n - (π ⊗ₘ η).real {p}| ≤ δ) :
    (n * (1 - δ / q)) * (π ⊗ₘ η).real {p} ≤ visitCount (fun k ↦ (x k, x (k + 1))) p n := by
  by_cases hp : (π ⊗ₘ η) {p} = 0
  · simp [measureReal_def, hp]
  have h1 : δ ≤ δ / q * (π ⊗ₘ η).real {p} := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    exact mul_le_mul_of_nonneg_left (hqf hp) ((abs_nonneg _).trans hf)
  rw [mul_assoc, ← le_div_iff₀' (by positivity)]
  linarith [(abs_le.1 hf).1]

omit [Finite α] [MeasurableSingletonClass α] [IsMarkovKernel η] in
/-- If the frequency of a transition among the first `n` is at a distance less than `q` from a limit
which is at least `q`, this transition occurs. -/
private lemma exists_lt_transition_eq {π : Measure α} {x : ℕ → α} {n : ℕ} {q : ℝ} {p : α × α}
    (hq : q ≤ (π ⊗ₘ η).real {p})
    (hf : |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n - (π ⊗ₘ η).real {p}| < q) :
    ∃ t < n, (x t, x (t + 1)) = p := by
  refine visitCount_pos_iff.1 (Nat.pos_of_ne_zero fun h ↦ ?_)
  rw [h, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at hf
  exact hf.not_ge hq

omit [Finite α] in
/-- The logarithm of the likelihood ratio against a family, if the frequencies of the transitions
are at a distance at most `δ` from their limits, which are at least `q` when they are positive. -/
private lemma le_log_wordProb_div_maxWordProb [Fintype α] [IsFiniteMeasure ν] {π : Measure α}
    [IsProbabilityMeasure π] {μ : ι → Measure α} {κ : ι → Kernel α α} [∀ i, IsMarkovKernel (κ i)]
    {x : ℕ → α} {n : ℕ} {q δ b : ℝ} (hμ : ∀ i, μ i {x 0} ≤ 1) (hn : 0 < n) (hq : 0 < q)
    (hδ : δ ≤ q) (hQ : wordProb (markovChainLaw ν η) (n + 1) x ≠ 0)
    (hqf : ∀ p : α × α, (π ⊗ₘ η) {p} ≠ 0 → q ≤ (π ⊗ₘ η).real {p})
    (hf : ∀ p : α × α, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n -
      (π ⊗ₘ η).real {p}| ≤ δ)
    (hκ : ∀ i, wordProb (markovChainLaw (μ i) (κ i)) (n + 1) x ≠ 0 →
      (∀ p : α × α, (π ⊗ₘ η) {p} ≠ 0 → κ i p.1 {p.2} ≠ 0) ∧ b ≤ (condKL η (κ i) π).toReal) :
    ((Real.log (ν.real {x 0}) + n * (b - δ * ((b + ∑ p : α × α, -Real.log ((η p.1).real {p.2})) / q
      + ∑ p : α × α, -Real.log ((η p.1).real {p.2}))) : ℝ) : EReal) ≤
      ENNReal.log (wordProb (markovChainLaw ν η) (n + 1) x /
        maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ (p : α × α) : 0 ≤ -Real.log ((η p.1).real {p.2}) :=
    neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  set T := ∑ p : α × α, -Real.log ((η p.1).real {p.2})
  set H := ∑ p : α × α, (π ⊗ₘ η).real {p} * -Real.log ((η p.1).real {p.2})
  set N : α × α → ℝ := fun p ↦ visitCount (fun k ↦ (x k, x (k + 1))) p n
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hf (x 0, x 1))
  have hHT : H ≤ T := Finset.sum_le_sum fun p _ ↦
    mul_le_of_le_one_left (hℓ p) measureReal_le_one
  -- Step 1: the numbers of the transitions are at least a proportion `1 - δ / q` of their limits,
  -- which bounds the likelihoods of the family
  have hc (p : α × α) : (n * (1 - δ / q)) * (π ⊗ₘ η).real {p} ≤ N p :=
    mul_measureReal_compProd_le_visitCount η hn hq (hqf p) (hf p)
  have hc0 : 0 ≤ (n : ℝ) * (1 - δ / q) :=
    mul_nonneg hn0.le (sub_nonneg.2 ((div_le_one hq).2 hδ))
  have hsup : maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x ≤
      ENNReal.ofReal (Real.exp (-((n * (1 - δ / q)) * (b + H)))) := by
    refine maxWordProb_le_iff.2 (Set.forall_mem_range.2 fun i ↦ ?_)
    by_cases hi : wordProb (markovChainLaw (μ i) (κ i)) (n + 1) x = 0
    · simp [hi]
    refine (wordProb_markovChainLaw_add_one_le η (hμ i) (hκ i hi).1 hi hc).trans ?_
    gcongr
    exact (hκ i hi).2
  refine le_trans ?_ (ENNReal.log_le_log (ENNReal.div_le_div_left hsup _))
  -- Step 2: the numbers of the transitions are at most `n * (F p + δ)`, for the limits `F p`, which
  -- bounds the likelihood under `Q`
  rw [ENNReal.log_div, ENNReal.log_ofReal_exp, ENNReal.log_pos_real hQ (wordProb_ne_top _ _ _)]
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff,
    log_toReal_wordProb_markovChainLaw_add_one hQ (measure_ne_top _ _)]
  have h4 : -(n * (H + δ * T)) ≤ ∑ p : α × α, N p * Real.log ((η p.1).real {p.2}) := by
    simp only [H, T, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 : N p ≤ n * ((π ⊗ₘ η).real {p} + δ) := by
      rw [mul_comm, ← div_le_iff₀ hn0]
      linarith [(abs_le.1 (hf p)).2]
    nlinarith [mul_le_mul_of_nonneg_right h1 (hℓ p)]
  have h5 : δ / q * (b + H) ≤ δ * ((b + T) / q) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    gcongr
  nlinarith [mul_le_mul_of_nonneg_left h5 hn0.le]

omit [Finite α] in
/-- If all the transitions of a sequence occur among the first `n`, a Markov law that gives a
positive probability to the first `n + 1` letters charges the whole sequence. -/
private lemma ne_zero_and_forall_ne_zero_of_wordProb_add_one {μ : Measure α} {κ : Kernel α α}
    [IsMarkovKernel κ] {x : ℕ → α} {n : ℕ}
    (hP : wordProb (markovChainLaw μ κ) (n + 1) x ≠ 0)
    (hx : ∀ m ≥ n, ∃ t < n, (x t, x (t + 1)) = (x m, x (m + 1))) :
    μ {x 0} ≠ 0 ∧ ∀ t, κ (x t) {x (t + 1)} ≠ 0 := by
  rw [wordProb_markovChainLaw_add_one] at hP
  have h := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP)
  refine ⟨left_ne_zero_of_mul hP, fun m ↦ ?_⟩
  by_cases hm : m < n
  · exact h m (Finset.mem_range.2 hm)
  · obtain ⟨t, ht, heq⟩ := hx m (not_lt.1 hm)
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 heq
    rw [← h1, ← h2]
    exact h t (Finset.mem_range.2 ht)

omit [Finite α] in
/-- The bound at time `n + 1` on the likelihood ratio, for a path with good frequencies at
time `n`. -/
private lemma mul_le_log_wordProb_div_maxWordProb [Fintype α] [IsFiniteMeasure ν]
    {μ : ι → Measure α} {κ : ι → Kernel α α} [∀ i, IsMarkovKernel (κ i)] {x : ℕ → α}
    [IsProbabilityMeasure (η.limitLaw x)] {n : ℕ} {q δ c ε K : ℝ} (hμ : ∀ i, μ i {x 0} ≤ 1)
    (hn : 0 < n) (hq : 0 < q) (hδ : δ < q)
    (hQ : wordProb (markovChainLaw ν η) (n + 1) x ≠ 0)
    (hqf : ∀ p : α × α, (η.limitLaw x ⊗ₘ η) {p} ≠ 0 → q ≤ (η.limitLaw x ⊗ₘ η).real {p})
    (hf : ∀ p : α × α, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n -
      (η.limitLaw x ⊗ₘ η).real {p}| < δ)
    (hrec : ∀ m ≥ n, (η.limitLaw x ⊗ₘ η) {(x m, x (m + 1))} ≠ 0)
    (hδε : δ * ((K + ε + ∑ p : α × α, -Real.log ((η p.1).real {p.2})) / q +
      ∑ p : α × α, -Real.log ((η p.1).real {p.2})) ≤ ε / 2)
    (hnε : K + ∑ y, |Real.log (ν.real {y})| ≤ n * (ε / 2)) (hcK : c ≤ K)
    (hc : ((c + ε : ℝ) : EReal) ≤ η.markovPathRate μ κ x) :
    ((c * (n + 1 : ℕ) : ℝ) : EReal) ≤
      ENNReal.log (wordProb (markovChainLaw ν η) (n + 1) x /
        maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x) := by
  -- a transition with a positive limit frequency is one of the first `n` transitions
  have hused (p : α × α) (hp : (η.limitLaw x ⊗ₘ η) {p} ≠ 0) : ∃ t < n, (x t, x (t + 1)) = p :=
    exists_lt_transition_eq η (hqf p hp) ((hf p).trans hδ)
  refine le_trans ?_ (le_log_wordProb_div_maxWordProb ν η (b := c + ε) hμ hn hq hδ.le hQ hqf
    (fun p ↦ (hf p).le) fun i hi ↦ ?_)
  · set T := ∑ p : α × α, -Real.log ((η p.1).real {p.2})
    set C := ∑ y, |Real.log (ν.real {y})|
    have hCx : -C ≤ Real.log (ν.real {x 0}) := (neg_le_neg (Finset.single_le_sum
      (f := fun y ↦ |Real.log (ν.real {y})|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (x 0)))).trans (neg_abs_le _)
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hf (x 0, x 1)).le
    have h1 : δ * ((c + ε + T) / q + T) ≤ ε / 2 := le_trans (by gcongr) hδε
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [EReal.coe_le_coe_iff]
    push_cast
    linarith
  · obtain ⟨h0, h1⟩ := ne_zero_and_forall_ne_zero_of_wordProb_add_one hi
      fun m hm ↦ hused _ (hrec m hm)
    have h2 (p : α × α) (hp : (η.limitLaw x ⊗ₘ η) {p} ≠ 0) : κ i p.1 {p.2} ≠ 0 := by
      obtain ⟨t, -, rfl⟩ := hused p hp
      exact h1 t
    refine ⟨h2, EReal.coe_le_coe_iff.1 ?_⟩
    rw [EReal.coe_ennreal_toReal (condKL_ne_top_of_forall_singleton h2)]
    exact hc.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 (η.markovPathRate_le h0 h1))

/-- If the frequencies of the transitions at a large time `n` are close to their limits and the
state at the time `n` is recurrent, the likelihood ratio at the time `n + 1` is at least
`exp (c * (n + 1))`, for all the reals `c ≤ K` smaller than the rate by at least `ε`. The conditions
on `n` and on the frequencies do not depend on the path, nor on the family. -/
private lemma exists_forall_mul_le_log_wordProb_div_maxWordProb [IsFiniteMeasure ν]
    {μ : ι → Measure α} (hμ : ∀ i, μ i Set.univ ≤ 1) (κ : ι → Kernel α α)
    [∀ i, IsMarkovKernel (κ i)] (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀, ∀ᵐ x ∂markovChainLaw ν η, ∀ n ≥ n₀,
      (∀ p : α × α, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n -
        (η.limitLaw x ⊗ₘ η).real {p}| < δ) → η.IsRecurrent (x n) →
      ∀ c ≤ K, ((c + ε : ℝ) : EReal) ≤ η.markovPathRate μ κ x →
        ((c * (n + 1 : ℕ) : ℝ) : EReal) ≤ ENNReal.log (wordProb (markovChainLaw ν η) (n + 1) x /
          maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x) := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨q, hq0, hq⟩ := η.exists_ne_zero_forall_le_limitLaw_compProd_singleton
  set r := (min q 1).toReal
  have hr0 : 0 < r := ENNReal.toReal_pos (by simp [hq0]) (by simp)
  set T := ∑ p : α × α, -Real.log ((η p.1).real {p.2})
  have hlim : Tendsto (fun δ : ℝ ↦ δ * ((K + ε + T) / r + T)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδr, hδT⟩, hδ0⟩ := (((eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hr0)).and (hlim.eventually_le_const (half_pos hε))).and
      self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, ⌈(K + ∑ y, |Real.log (ν.real {y})|) / (ε / 2)⌉₊ + 1, ?_⟩
  filter_upwards [ae_forall_wordProb_ne_zero (markovChainLaw ν η),
    η.ae_isProbabilityMeasure_limitLaw ν,
    η.ae_forall_isRecurrent_limitLaw_compProd_singleton_ne_zero ν]
    with x hQ _ hrec n hn hf hxn c hcK hc
  refine mul_le_log_wordProb_div_maxWordProb ν η (fun i ↦ (measure_mono (Set.subset_univ _)).trans
    (hμ i)) (by omega) hr0 hδr (hQ _) (fun p hp ↦ ?_) hf (hrec n hxn) hδT ?_ hcK hc
  · exact ENNReal.toReal_mono (measure_ne_top _ _) ((min_le_left _ _).trans (hq x p hp))
  · rw [← div_le_iff₀ (half_pos hε)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)

omit [Finite α] in
/-- The logarithm of the likelihood ratio against any family, from the numbers of the
transitions. -/
private lemma neg_mul_le_log_wordProb_div_maxWordProb [Fintype α] [IsFiniteMeasure ν]
    {μ : ι → Measure α} {κ : ι → Kernel α α} [∀ i, IsMarkovKernel (κ i)] {x : ℕ → α} {n : ℕ}
    (hμ : ∀ i, μ i {x 0} ≤ 1) (hQ : wordProb (markovChainLaw ν η) (n + 1) x ≠ 0) :
    ((Real.log (ν.real {x 0}) - n * ∑ p : α × α, -Real.log ((η p.1).real {p.2}) : ℝ) : EReal) ≤
      ENNReal.log (wordProb (markovChainLaw ν η) (n + 1) x /
        maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x) := by
  have hmax : maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x ≤ 1 := by
    refine maxWordProb_le_iff.2 (Set.forall_mem_range.2 fun i ↦ ?_)
    rw [wordProb_markovChainLaw_add_one]
    exact mul_le_one (hμ i) (Finset.prod_le_one fun t _ ↦ prob_le_one)
  refine le_trans ?_ (ENNReal.log_le_log
    ((div_one _).symm.trans_le (ENNReal.div_le_div_left hmax _)))
  rw [ENNReal.log_pos_real hQ (wordProb_ne_top _ _ _), EReal.coe_le_coe_iff,
    log_toReal_wordProb_markovChainLaw_add_one hQ (measure_ne_top _ _), sub_eq_add_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  gcongr with p
  have h1 : (visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) ≤ n :=
    Nat.cast_le.2 (visitCount_le _ _ _)
  have h2 := Real.log_nonpos (measureReal_nonneg (μ := η p.1) (s := {p.2})) measureReal_le_one
  nlinarith

/-- **A lower bound on the likelihood ratio along one path, from the numbers of the transitions.**
Let `η` be a Markov kernel and `π` a probability measure on a finite space. There is a constant
`c ≥ 0` with the following property. Let `Q` be the law of a chain with transition kernel `η` and
any finite initial measure `ν`, and take any family of Markov laws whose transition kernels `κ i`
all have `d ≤ condKL η (κ i) π`, for a finite `d ≥ 0`. Let `x` be a path such that the `μ i {x 0}`
are at most `1` and `Q` charges its first `n + 1` letters, and let `D` bound the distances from the
number of the transitions `p` among the first `n` to `n * (π ⊗ₘ η).real {p}`, for all `p`. Then the
logarithm of the ratio of the probability of the first `n + 1` letters under `Q` to the supremum of
their probabilities under the laws of the family is at least
`log (ν {x 0}) + n * d - c * (1 + d) * D`. -/
theorem exists_forall_le_log_wordProb_div_maxWordProb (π : Measure α) [IsProbabilityMeasure π] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ν : Measure α) [IsFiniteMeasure ν] {ι : Type*} (μ : ι → Measure α)
      (κ : ι → Kernel α α) [∀ i, IsMarkovKernel (κ i)] (d : ℝ≥0), (∀ i, d ≤ condKL η (κ i) π) →
      ∀ (x : ℕ → α) (n : ℕ) (D : ℝ), (∀ i, μ i {x 0} ≤ 1) →
        wordProb (markovChainLaw ν η) (n + 1) x ≠ 0 →
        (∀ p : α × α, |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) -
          n * (π ⊗ₘ η).real {p}| ≤ D) →
        ((Real.log (ν.real {x 0}) + n * d - c * (1 + d) * D : ℝ) : EReal) ≤
          ENNReal.log (wordProb (markovChainLaw ν η) (n + 1) x /
            maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x) := by
  classical
  have := Fintype.ofFinite α
  -- a lower bound `q` of the positive masses of the transitions
  obtain ⟨q', hq0', hq'⟩ := Finite.exists_ne_forall_ne_le (fun p : α × α ↦ (π ⊗ₘ η) {p}) 0
  set q := (min q' 1).toReal
  have hq0 : 0 < q := ENNReal.toReal_pos (by simp [hq0']) (by simp)
  have hqf (p : α × α) (hp : (π ⊗ₘ η) {p} ≠ 0) : q ≤ (π ⊗ₘ η).real {p} :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((min_le_left _ _).trans (hq' p hp))
  set T := ∑ p : α × α, -Real.log ((η p.1).real {p.2})
  have hT : 0 ≤ T := Finset.sum_nonneg fun p _ ↦
    neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  refine ⟨(1 + T) / q + T, by positivity, fun ν _ ι μ κ _ d hd x n D hμ hQ hD ↦ ?_⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD (x 0, x 1))
  have hc : D * ((d + T) / q + T) ≤ ((1 + T) / q + T) * (1 + d) * D := by
    have h1 : (d + T) / q ≤ (1 + T) / q * (1 + d) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith [d.coe_nonneg, mul_nonneg hT d.coe_nonneg]
    nlinarith [mul_le_mul_of_nonneg_left h1 hD0, mul_nonneg (mul_nonneg hT d.coe_nonneg) hD0]
  rcases le_or_gt (n * q) D with hnD | hnD
  · -- large deviations: the likelihoods of the family are at most `1`
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (neg_mul_le_log_wordProb_div_maxWordProb ν η hμ hQ)
    have h1 : n * (d + T) ≤ D * ((d + T) / q) := by
      rw [mul_div_assoc', le_div_iff₀ hq0]
      nlinarith [mul_le_mul_of_nonneg_right hnD (add_nonneg d.coe_nonneg hT)]
    nlinarith [mul_nonneg hD0 hT]
  -- small deviations: every transition with a positive mass occurs before the time `n`
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    simp only [h, Nat.cast_zero, zero_mul] at hnD
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf (p : α × α) : |(visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n -
      (π ⊗ₘ η).real {p}| ≤ D / n := by
    rw [le_div_iff₀ hn0, ← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0, sub_mul,
      div_mul_cancel₀ _ hn0.ne', mul_comm _ (n : ℝ)]
    exact hD p
  have hDq : D / n < q := (div_lt_iff₀' hn0).2 hnD
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_log_wordProb_div_maxWordProb ν η (b := d)
    (δ := D / n) hμ hn hq0 hDq.le hQ hqf hf fun i hi ↦ ?_)
  · have h1 : n * (D / n * ((d + T) / q + T)) = D * ((d + T) / q + T) := by field_simp
    linarith
  · rw [wordProb_markovChainLaw_add_one] at hi
    have h1 (p : α × α) (hp : (π ⊗ₘ η) {p} ≠ 0) : κ i p.1 {p.2} ≠ 0 := by
      obtain ⟨t, ht, rfl⟩ := exists_lt_transition_eq η (hqf p hp) ((hf p).trans_lt hDq)
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hi) t (Finset.mem_range.2 ht)
    exact ⟨h1, ENNReal.toReal_mono (condKL_ne_top_of_forall_singleton h1) (hd i)⟩

/-! ### The growth of the likelihood ratio -/

/-- **The growth of the likelihood ratio against a family of Markov laws.** Let `Q` be the law of a
Markov chain on a finite space, with a finite initial measure `ν` and transition kernel `η`. For any
family of Markov laws, with initial measures `μ i` of mass at most `1` and transition kernels `κ i`,
the logarithm of the ratio of the probability of the first `n` letters under `Q` to the supremum of
their probabilities under the laws of the family, divided by `n`, tends almost surely under `Q` to
the rate `η.markovPathRate μ κ x` along the path `x`, finite or infinite. -/
theorem ae_tendsto_log_wordProb_div_maxWordProb_markovChainLaw [IsFiniteMeasure ν]
    {μ : ι → Measure α} (hμ : ∀ i, μ i Set.univ ≤ 1) (κ : ι → Kernel α α)
    [∀ i, IsMarkovKernel (κ i)] :
    ∀ᵐ x ∂markovChainLaw ν η, Tendsto (fun n : ℕ ↦ ENNReal.log
      (wordProb (markovChainLaw ν η) n x /
        maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n x) / (n : EReal)) atTop
          (𝓝 (η.markovPathRate μ κ x)) := by
  have hfin (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  have hlow : ∀ᵐ x ∂markovChainLaw ν η, ∀ K k : ℕ, ∀ c ≤ (K : ℝ),
      ((c + 1 / (k + 1) : ℝ) : EReal) ≤ η.markovPathRate μ κ x →
        ∀ᶠ n : ℕ in atTop, ((c * (n + 1 : ℕ) : ℝ) : EReal) ≤ ENNReal.log
          (wordProb (markovChainLaw ν η) (n + 1) x /
            maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) (n + 1) x) := by
    refine ae_all_iff.2 fun K ↦ ae_all_iff.2 fun k ↦ ?_
    obtain ⟨δ, hδ, n₀, h⟩ := exists_forall_mul_le_log_wordProb_div_maxWordProb ν η hμ κ K
      (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
    filter_upwards [h, η.ae_tendsto_visitCount_transition_div_limitLaw ν,
      ae_eventually_notMem (η.tsum_measure_not_isRecurrent_ne_top ν)] with x hx hfreq hrec c hcK hc
    filter_upwards [eventually_ge_atTop n₀, eventually_all.2 fun p ↦
      Metric.tendsto_nhds.1 (hfreq p) δ hδ, hrec] with n hn h1 h2
    exact hx n hn h1 (not_not.1 h2) c hcK hc
  filter_upwards [hlow, ae_expGrowthSup_wordProb_div_le ν η μ κ] with x hx hup
  refine tendsto_log_div_iff_expGrowth.2 ⟨?_, hup _ fun i ↦ ⟨1, one_ne_zero, fun n ↦
    (one_mul _).trans_le (wordProb_le_maxWordProb
      (Set.mem_range_self (f := fun i ↦ markovChainLaw (μ i) (κ i)) i) n x)⟩⟩
  -- every real `c` below the rate is below it by at least `1 / (k + 1)` for some `k`
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ ?_
  obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (EReal.coe_lt_coe_iff.1 hcr))
  obtain ⟨K, hK⟩ := exists_nat_ge c
  rw [expGrowthInf_def]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [hx K k c hK ((EReal.coe_le_coe_iff.2 (by linarith)).trans hr.le)] with n hn
  rwa [Function.comp_apply, EReal.coe_le_div_natCast_iff n.succ_pos, mul_comm]

/-- **The likelihood ratio against a family of Markov laws is rarely below its rate.** Let `Q` be
the law of a Markov chain on a finite space, with an initial probability measure `ν` and transition
kernel `η`, and take any family of Markov laws, with initial measures `μ i` of mass at most `1` and
transition kernels `κ i`. Let `c` be a random real, almost surely at most a constant `K` and smaller
than the rate by at least a constant `ε > 0`. The probabilities under `Q` that the logarithm of the
likelihood ratio of the first `n` letters `x 0, …, x (n - 1)` is less than `c x * n` have a finite
sum over `n`: the number of such times `n` has a finite mean. -/
theorem tsum_measure_log_wordProb_div_maxWordProb_lt_ne_top [IsProbabilityMeasure ν]
    {μ : ι → Measure α} (hμ : ∀ i, μ i Set.univ ≤ 1) (κ : ι → Kernel α α)
    [∀ i, IsMarkovKernel (κ i)] {c : (ℕ → α) → ℝ} {K ε : ℝ} (hε : 0 < ε)
    (hcK : ∀ᵐ x ∂markovChainLaw ν η, c x ≤ K)
    (hc : ∀ᵐ x ∂markovChainLaw ν η, ((c x + ε : ℝ) : EReal) ≤ η.markovPathRate μ κ x) :
    ∑' n : ℕ, markovChainLaw ν η {x | ENNReal.log (wordProb (markovChainLaw ν η) n x /
      maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n x) <
        ((c x * n : ℝ) : EReal)} ≠ ∞ := by
  obtain ⟨δ, hδ, n₀, h⟩ := exists_forall_mul_le_log_wordProb_div_maxWordProb ν η hμ κ K hε
  -- the exceptions at a time `n + 1 > n₀` are exceptions at the time `n`, for the frequencies of
  -- the transitions or for the recurrence of the state
  rw [← Summable.sum_add_tsum_nat_add' (k := n₀ + 1) CompleteLattice.summable]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ ↦ measure_ne_top _ _, ?_⟩
  refine ne_top_of_le_ne_top (tsum_measure_union_ne_top
    (η.tsum_measure_exists_le_abs_visitCount_div_sub_ne_top ν hδ)
    (η.tsum_measure_not_isRecurrent_ne_top ν)) (le_trans (tsum_le_tsum fun n ↦ ?_)
      (tsum_comp_le_tsum_of_injective (add_left_injective n₀) _))
  refine measure_mono_ae ?_
  filter_upwards [h, hcK, hc] with x hx hxK hxc
  contrapose
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le, not_not, not_lt]
  exact fun hcon ↦ hx (n + n₀) (by omega) hcon.1 hcon.2 _ hxK hxc

/-- **The likelihood ratio against a family of Markov laws is rarely below a proportion of its
rate.** Let `Q` be the law of a Markov chain on a finite space, with an initial probability measure
`ν` and transition kernel `η`, and take any family of Markov laws, with initial measures `μ i` of
mass at most `1` and transition kernels `κ i`, whose rate `𝐝` is almost surely positive under `Q`.
For all reals `c < 1` and `K > 0`, the probabilities under `Q` that the logarithm of the likelihood
ratio of the first `n` letters is less than `c * n * min 𝐝 K` have a finite sum over `n`. -/
theorem tsum_measure_log_wordProb_div_maxWordProb_lt_mul_min_ne_top [IsProbabilityMeasure ν]
    {μ : ι → Measure α} (hμ : ∀ i, μ i Set.univ ≤ 1) {κ : ι → Kernel α α}
    [∀ i, IsMarkovKernel (κ i)]
    (hrate : ∀ᵐ x ∂markovChainLaw ν η, η.markovPathRate μ κ x ≠ 0) {c K : ℝ} (hc : c < 1)
    (hK : 0 < K) :
    ∑' n : ℕ, markovChainLaw ν η {x | ENNReal.log (wordProb (markovChainLaw ν η) n x /
      maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n x) <
        (c * n : ℝ) * min (η.markovPathRate μ κ x : EReal) K} ≠ ∞ := by
  -- the truncated rate `m x` is a real
  set m : (ℕ → α) → ℝ := fun x ↦ (min (η.markovPathRate μ κ x : EReal) K).toReal
  have hm (x : ℕ → α) : (m x : EReal) = min (η.markovPathRate μ κ x : EReal) K :=
    EReal.coe_toReal_min_coe (EReal.coe_ennreal_ne_bot _) K
  -- the rate takes finitely many values, so its positive values are at least some `r > 0`
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ Set.range (η.markovPathRate μ κ), y ≠ 0 →
      r ≤ (min (y : EReal) K).toReal := by
    refine (eventually_all_finite (η.finite_range_markovPathRate μ κ)).2 fun y _ ↦
      eventually_imp_distrib_left.2 fun hy ↦ nhdsWithin_le_nhds (Iic_mem_nhds ?_)
    rw [← EReal.coe_pos, EReal.coe_toReal_min_coe (EReal.coe_ennreal_ne_bot y)]
    exact lt_min (EReal.coe_ennreal_pos.2 (pos_iff_ne_zero.2 hy)) (EReal.coe_pos.2 hK)
  obtain ⟨r, hr, hr0⟩ := (hr.and self_mem_nhdsWithin).exists
  have hsum := tsum_measure_log_wordProb_div_maxWordProb_lt_ne_top ν η hμ κ (c := fun x ↦ c * m x)
    (K := K) (mul_pos (sub_pos.2 hc) hr0) (.of_forall fun x ↦ ?_) ?_
  · simpa only [mul_right_comm c, EReal.coe_mul (c * _), hm] using hsum
  · have h0 : 0 ≤ m x :=
      EReal.toReal_nonneg (le_min (EReal.coe_ennreal_nonneg _) (EReal.coe_nonneg.2 hK.le))
    exact (mul_le_of_le_one_left h0 hc.le).trans
      (EReal.coe_le_coe_iff.1 ((hm x).trans_le (min_le_right _ _)))
  · filter_upwards [hrate] with x hx
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) ((hm x).trans_le (min_le_left _ _))
    linarith [mul_le_mul_of_nonneg_left (hr _ ⟨x, rfl⟩ hx) (sub_pos.2 hc).le]

/-- **One mixture of the laws of a family bounds the growth by the rate of the family.** Let `Q` be
the law of a Markov chain on a finite space, with a finite initial measure `ν` and transition kernel
`η`, and take any nonempty family of Markov laws, with finite initial measures `μ i` and transition
kernels `κ i`. There is a countable mixture `P` of the laws of the family such that, almost surely
under `Q`, the ratio of the probabilities of the first `n` letters under `Q` and `P` has an upper
exponential growth at most the rate along the path. Moreover, for some `c > 0`, the probability
under `P` of the first `n + 1` letters is at least `c ^ (n + 1)`, for all `n` and along every path
with a finite rate. -/
theorem exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le [IsFiniteMeasure ν] [Nonempty ι]
    (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (κ : ι → Kernel α α)
    [∀ i, IsMarkovKernel (κ i)] :
    ∃ P ∈ sigmaConvexHull (Set.range fun i ↦ markovChainLaw (μ i) (κ i)),
      (∀ᵐ x ∂markovChainLaw ν η,
        expGrowthSup (fun n ↦ wordProb (markovChainLaw ν η) n x / wordProb P n x) ≤
          η.markovPathRate μ κ x) ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ x, η.markovPathRate μ κ x ≠ ∞ → ∀ n,
        c ^ (n + 1) ≤ wordProb P (n + 1) x := by
  -- the mixture has a countable part of the family with the same rate, and a finite part that
  -- charges all the sequences that the family charges
  obtain ⟨s, hs, hsr⟩ := η.exists_countable_markovPathRate_eq μ κ
  obtain ⟨t, ht⟩ := exists_finset_forall_wordProb_markovChainLaw_ne_zero μ κ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨P, hP, hPw⟩ := (((hs.union t.countable_toSet).insert i₀).image fun i ↦
    markovChainLaw (μ i) (κ i)).exists_mem_sigmaConvexHull_smul_le
      ((Set.insert_nonempty _ _).image _)
  have hle (i : ι) (hi : i ∈ s ∨ i ∈ t) : ∃ w : ℝ≥0∞, w ≠ 0 ∧ ∀ n x,
      w * wordProb (markovChainLaw (μ i) (κ i)) n x ≤ wordProb P n x := by
    obtain ⟨w, hw0, -, hw⟩ := hPw _ ⟨i, .inr hi, rfl⟩
    exact ⟨w, hw0, fun n x ↦ by simpa [wordProb_def] using hw {y | ∀ k < n, y k = x k}⟩
  refine ⟨P, isSigmaConvex_sigmaConvexHull.sigmaConvexHull_subset
    ((Set.image_subset_range _ _).trans subset_sigmaConvexHull) hP, ?_, ?_⟩
  · filter_upwards [ae_expGrowthSup_wordProb_div_le ν η (fun i : s ↦ μ i) (fun i : s ↦ κ i)]
      with x hx
    rw [← hsr x]
    refine hx _ fun i ↦ ?_
    obtain ⟨w, hw0, hw⟩ := hle i (.inl i.property)
    exact ⟨w, hw0, fun n ↦ hw n x⟩
  -- each of the finitely many laws `i ∈ t` gives a bound `c i ^ (n + 1)`
  have hc (i : ι) (hi : i ∈ t) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ x,
      (∀ n, wordProb (markovChainLaw (μ i) (κ i)) n x ≠ 0) → ∀ n,
        c ^ (n + 1) ≤ wordProb P (n + 1) x := by
    obtain ⟨w, hw0, hw⟩ := hle i (.inr hi)
    obtain ⟨c, hc0, hc⟩ := exists_ne_zero_forall_pow_le_wordProb_markovChainLaw (μ i) (κ i)
    refine ⟨min w 1 * c, mul_ne_zero (by simp [hw0]) hc0, fun x hx n ↦ ?_⟩
    calc (min w 1 * c) ^ (n + 1)
    _ = min w 1 ^ (n + 1) * c ^ (n + 1) := mul_pow _ _ _
    _ ≤ w * wordProb (markovChainLaw (μ i) (κ i)) (n + 1) x := by
      gcongr
      · exact (pow_le_of_le_one zero_le (min_le_right _ _) n.succ_ne_zero).trans (min_le_left _ _)
      · exact hc n x (hx _)
    _ ≤ _ := hw _ x
  choose! c hc0 hc using hc
  refine ⟨t.inf c, ?_, fun x hx n ↦ ?_⟩
  · exact ((Finset.lt_inf_iff (by simp)).2 fun i hi ↦ pos_iff_ne_zero.2 (hc0 i hi)).ne'
  -- a path with a finite rate is charged by a law of the family, so by a law `i ∈ t`
  obtain ⟨i, hi, hix⟩ := ht x (by
    contrapose! hx
    refine top_le_iff.1 ((η.le_markovPathRate_iff μ κ).2 fun i h0 h1 ↦ ?_)
    obtain ⟨n, hn⟩ := hx i
    exact absurd hn (forall_wordProb_markovChainLaw_ne_zero_iff.2 ⟨h0, h1⟩ n))
  exact (pow_le_pow_left (Finset.inf_le hi) _).trans (hc i hi x hix n)

end ProbabilityTheory
