/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.BipolarRate.LowerBound
public import LMLExplore.Bandits.BipolarRate.UpperBound
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic
import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.PointwiseClosure
import LMLExplore.MeasureTheory.Measure.Singletons

/-!
# Uniform and pointwise consistency differ on a bandit with observations in `ℕ`

A bandit `κ` with countably many arms, in a standard Borel space, and observations in `ℕ`, whose
arm `a` has a law `Q = κ a` that charges every point, for instance the geometric law
`Q {x} = 2 ^ (-(x + 1))`. The alternative bandits `ν ∈ Λ` differ from `κ` at the arm `a` only, and
the laws of `a` under them are the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2` for `j : ℕ`, which
form a weakly closed set (`ProbabilityTheory.isClosed_cond_dirac_mixtures`). For instance, `Λ` may
be the set of the bandits `κ` with the law of `a` replaced by some `P_j`. As in
`Bandits/BipolarRate/LowerBound.lean`, `a` is the worse arm at `κ` and the better arm at every
`ν ∈ Λ`: an algorithm with small regret pulls `a` rarely at `κ` and the other arms rarely at the
alternatives.

The constants of the lower bounds on the pulls of `a` at `κ` are, for algorithms consistent
uniformly over `Λ` and at each `ν ∈ Λ` respectively, the inverses of the bipolar rate
`d = bipolarRate Q {P_j | j}` and of the rate along countable covers `d_σ`. Here `d = log 2`
(`ProbabilityTheory.bipolarRate_cond_dirac_mixtures`), while `d_σ = ∞`
(`ProbabilityTheory.sigmaBipolarRate_cond_dirac_mixtures`), as is the smallest relative entropy
`klInf Q {P_j | j}`, since no `P_j` charges `j`. So the two notions of consistency have different
constants [EVR26, Note 44]:

* with finitely many arms, algorithms consistent uniformly over `Λ` pull `a` at least `c log n`
  times in expectation at `κ` for every `c < 1 / log 2` and every large `n`; with at least two
  arms, some of them pull `a` at most `c log n` times for any given `c > 1 / log 2`;
* with finitely many arms, at least two of them, for every `c > 0`, some algorithm with a bounded
  number of pulls of the other arms at each `ν ∈ Λ` pulls `a` at most `c log n` times in
  expectation at `κ`, and is therefore not consistent uniformly over `Λ`.

The constant `1 / klInf` of Lai and Robbins and of Burnetas and Katehakis is the right one for
consistency at each alternative, as on every countably generated space
(`ProbabilityTheory.sigmaBipolarRate_eq_klInf`), but not for uniform consistency.

## Main statements

* `eventually_mul_log_le_integral_pullCount_cond_dirac_mixtures`: with finitely many arms, an
  algorithm consistent uniformly over `Λ` has `liminf_n E_κ[N_a(n)] / log n ≥ 1 / log 2`.
* `exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_cond_dirac_mixtures`:
  with at least two arms, for every `c > 1 / log 2`, some algorithm has `E_κ[N_a(n)] ≤ c log n`
  for every large `n` and `E_ν[n - N_a(n)]` bounded uniformly over `ν ∈ Λ` and over `n`.
* `exists_integral_pullCount_le_mul_log_and_not_forall_eventually_le_rpow_cond_dirac_mixtures`:
  with finitely many arms, at least two of them, for every `c > 0`, some algorithm has
  `E_κ[N_a(n)] ≤ c log n` for every large `n` and `E_ν[n - N_a(n)]` bounded over `n` at each
  `ν ∈ Λ`, but is not consistent uniformly over `Λ`.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 44,
  `results/44-regret-pointwise-and-uniform-consistency.md`, and Note 47,
  `results/47-regret-constants-one-sided-models.md`, Theorems 1 and 2 and Corollary 3.
* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1, Counterexample 4.17.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Learning
open scoped ENNReal

namespace LMLExplore.Bandits

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α ℕ} [IsMarkovKernel κ]
  {Λ : Set (Kernel α ℕ)} {a : α}

/-- The bandits of `Λ` are Markov kernels: they agree with `κ` away from `a`, and their laws of `a`
are the probability measures `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`. -/
private lemma isMarkovKernel_of_mem (hκa : ∀ x, κ a {x} ≠ 0)
    (hΛa : ∀ ν ∈ Λ, ∀ b ≠ a, ν b = κ b)
    (hΛP : (fun ν ↦ ν a) '' Λ = Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • (κ a)[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1))
    {ν : Kernel α ℕ} (hν : ν ∈ Λ) : IsMarkovKernel ν := by
  refine ⟨fun b ↦ ?_⟩
  by_cases hb : b = a
  · obtain ⟨j, hj⟩ : ν a ∈ Set.range fun j : ℕ ↦
        (2⁻¹ : ℝ≥0∞) • (κ a)[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1) := by
      rw [← hΛP]
      exact Set.mem_image_of_mem _ hν
    rw [hb, ← hj]
    exact isProbabilityMeasure_cond_dirac_mixture (measure_compl_singleton_ne_zero hκa j)
  · rw [hΛa ν hν b hb]
    infer_instance

variable [DecidableEq α] [StandardBorelSpace α]

/-- **The lower bound `1 / log 2` for algorithms consistent uniformly over the alternatives**
[EVR26, Note 44]. Let `κ` be a bandit with finitely many arms and observations in `ℕ`, whose arm
`a` has a law `Q` that charges every point, and let the bandits of `Λ` differ from `κ` at `a` only,
with laws of `a` the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`, `j : ℕ`. If the algorithm pulls
the other arms `o(n ^ p)` times in expectation, uniformly over `ν ∈ Λ`, for every `p > 0`, then
`liminf_n E_κ[N_a(n)] / log n ≥ 1 / log 2`: for every real `c` with `c log 2 < 1`, eventually
`c log n ≤ E_κ[N_a(n)]`. The smallest relative entropy from `Q` to the laws `P_j` is infinite, so
that the bound `1 / klInf` of Lai and Robbins would be `0`. -/
theorem eventually_mul_log_le_integral_pullCount_cond_dirac_mixtures [Finite α]
    {alg : Algorithm Unit α ℕ} (hκa : ∀ x, κ a {x} ≠ 0) (hΛa : ∀ ν ∈ Λ, ∀ b ≠ a, ν b = κ b)
    (hΛP : (fun ν ↦ ν a) '' Λ = Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • (κ a)[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1))
    (halg : ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν],
      ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤
        (n : ℝ) ^ p)
    {c : ℝ} (hc : c * log 2 < 1) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, (pullCount IT.action a n ω : ℝ) ∂trajMeasure alg (Environment.bandit κ) := by
  refine eventually_mul_log_le_integral_pullCount_of_bipolarRate
    (fun ν hν ↦ isMarkovKernel_of_mem hκa hΛa hΛP hν) hΛa halg ?_
  rw [hΛP, bipolarRate_cond_dirac_mixtures hκa, ← EReal.coe_mul]
  exact_mod_cast hc

/-- **The constant `1 / log 2` is attained by algorithms consistent uniformly over the
alternatives** [EVR26, Note 44; Note 47, Corollary 3]. Let `κ` be a bandit with at least two arms,
countably many of them, and observations in `ℕ`, whose arm `a` has a law `Q` that charges every
point, and let `Λ` be a set of Markov kernels whose laws of `a` are the laws
`P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`, `j : ℕ`. For every real `c` with `1 < c log 2`, there is an
algorithm with `E_κ[N_a(n)] ≤ c log n` for every large `n`, and a constant `C` with
`E_ν[n - N_a(n)] ≤ C` for all `ν ∈ Λ` and all `n`. -/
theorem exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_cond_dirac_mixtures
    [Countable α] [Nontrivial α] (hκa : ∀ x, κ a {x} ≠ 0) (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (hΛP : (fun ν ↦ ν a) '' Λ = Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • (κ a)[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1))
    {c : ℝ} (hc : 1 < c * log 2) :
    ∃ alg : Algorithm Unit α ℕ,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      ∃ C, ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν], ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C := by
  refine exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le hΛ a ?_
  rw [hΛP, bipolarRate_cond_dirac_mixtures hκa, ← EReal.coe_mul]
  exact_mod_cast hc

/-- **Consistency at each alternative allows `o(log n)` pulls, which uniform consistency does not**
[EVR26, Note 44]. Let `κ` be a bandit with at least two arms, finitely many of them, and
observations in `ℕ`, whose arm `a` has a law `Q` that charges every point, and let the bandits of
`Λ` differ from `κ` at `a` only, with laws of `a` the laws `P_j = Q(· | ≠ j) / 2 + δ_{j + 1} / 2`,
`j : ℕ`. For every `c > 0`, there is an algorithm with `E_κ[N_a(n)] ≤ c log n` for every large `n`
and, at each `ν ∈ Λ`, a constant `C` with `E_ν[n - N_a(n)] ≤ C` for all `n`; and this algorithm is
not consistent uniformly over `Λ`: for some `p > 0`, there are arbitrarily large `n` with
`n ^ p < E_ν[n - N_a(n)]` for some `ν ∈ Λ`. -/
theorem exists_integral_pullCount_le_mul_log_and_not_forall_eventually_le_rpow_cond_dirac_mixtures
    [Finite α] [Nontrivial α] (hκa : ∀ x, κ a {x} ≠ 0) (hΛa : ∀ ν ∈ Λ, ∀ b ≠ a, ν b = κ b)
    (hΛP : (fun ν ↦ ν a) '' Λ = Set.range fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • (κ a)[|{j}ᶜ] + (2⁻¹ : ℝ≥0∞) • Measure.dirac (j + 1))
    {c : ℝ} (hc : 0 < c) :
    ∃ alg : Algorithm Unit α ℕ,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      (∀ ν ∈ Λ, ∀ [IsMarkovKernel ν], ∃ C, ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C) ∧
      ¬ ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν],
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤
          (n : ℝ) ^ p := by
  have hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν := fun ν hν ↦ isMarkovKernel_of_mem hκa hΛa hΛP hν
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  -- Step 1: an algorithm with `E_κ[N_a(n)] ≤ c' log n` for `c' = min c (1 / (4 log 2))`, from the
  -- infinite rate along countable covers
  set c' := min c (1 / (4 * log 2)) with hc'
  have hc'0 : 0 < c' := lt_min hc (by positivity)
  obtain ⟨alg, hκ, hΛC⟩ :=
    exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_sigmaBipolarRate hΛ a
      (c := c') (by
        rw [hΛP, sigmaBipolarRate_cond_dirac_mixtures hκa, EReal.coe_mul_top_of_pos hc'0]
        exact EReal.coe_lt_top 1)
  refine ⟨alg, hκ.mono fun n hn ↦ hn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (log_natCast_nonneg n)), hΛC, fun hunif ↦ ?_⟩
  -- Step 2: uniform consistency would give `E_κ[N_a(n)] ≥ log n / (2 log 2)` for every large `n`,
  -- more than `c' log n ≤ log n / (4 log 2)` once `log n > 0`
  have hlow := eventually_mul_log_le_integral_pullCount_cond_dirac_mixtures hκa hΛa hΛP hunif
    (c := 1 / (2 * log 2)) (by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith)
  obtain ⟨n, hlown, hκn, hn⟩ := (hlow.and (hκ.and (eventually_ge_atTop 2))).exists
  have hlogn : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have h4 : c' * log n ≤ 1 / (4 * log 2) * log n :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hlogn.le
  have h24 : 1 / (4 * log 2) * log n < 1 / (2 * log 2) * log n :=
    mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hlogn
  linarith

end LMLExplore.Bandits
