/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.BipolarRate.LowerBound
public import LMLExplore.Bandits.BipolarRate.UpperBound
import LMLExplore.Data.EReal.Operations

/-!
# Consistency at each alternative is weaker than uniform consistency when `d < d_σ`

A bandit `κ` with finitely many arms, at least two of them, in a standard Borel space, and a set
`Λ` of alternative bandits that differ from `κ` at the arm `a` only. Let `d` be the bipolar rate
of the law `κ a` against the laws `ν a`, `ν ∈ Λ`, and `d_σ ≥ d` its rate along countable covers.
For a real `c` with `c d < 1 < c d_σ`, the algorithm that attains the rate along countable covers
for a constant below `c`
(`exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_sigmaBipolarRate`)
pulls `a` at most `c log n` times in expectation at `κ` and pulls the other arms a bounded number
of times at each `ν ∈ Λ`, but the lower bound
`LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_bipolarRate` shows that it is not
consistent uniformly over `Λ`. This is the general form of the separation of [EVR26, Note 44].

## Main statements

* `exists_integral_pullCount_le_mul_log_and_not_forall_eventually_le_rpow`: for every real `c`
  with `c d < 1 < c d_σ`, some algorithm has `E_κ[N_a(n)] ≤ c log n` for every large `n` and
  `E_ν[n - N_a(n)]` bounded over `n` at each `ν ∈ Λ`, but is not consistent uniformly over `Λ`.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 44,
  `results/44-regret-pointwise-and-uniform-consistency.md`, and Note 47,
  `results/47-regret-constants-one-sided-models.md`, Theorem 1 and Corollary 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Learning

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] [MeasurableSpace 𝓧] [DecidableEq α]
  [StandardBorelSpace α] {κ : Kernel α 𝓧} [IsMarkovKernel κ] {Λ : Set (Kernel α 𝓧)} {a : α}

/-- **Consistency at each alternative is weaker than uniform consistency when `d < d_σ`**.
Let `κ` be a bandit with at least two arms, finitely many of them, and let the bandits of `Λ` be
Markov kernels that differ from `κ` at the arm `a` only. For every real `c` with `c d < 1 < c d_σ`,
where `d` and `d_σ` are the bipolar rate and the rate along countable covers of `κ a` against the
laws `ν a`, `ν ∈ Λ`, there is an algorithm with `E_κ[N_a(n)] ≤ c log n` for every large `n` and,
at each `ν ∈ Λ`, a constant `C` with `E_ν[n - N_a(n)] ≤ C` for all `n`; and this algorithm is not
consistent uniformly over `Λ`: for some `p > 0`, there are arbitrarily large `n` with
`n ^ p < E_ν[n - N_a(n)]` for some `ν ∈ Λ`. -/
theorem exists_integral_pullCount_le_mul_log_and_not_forall_eventually_le_rpow [Finite α]
    [Nontrivial α] (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛa : ∀ ν ∈ Λ, ∀ b ≠ a, ν b = κ b) {c : ℝ}
    (hcσ : 1 < (c : EReal) * sigmaBipolarRate (κ a) ((fun ν ↦ ν a) '' Λ))
    (hcd : (c : EReal) * bipolarRate (κ a) ((fun ν ↦ ν a) '' Λ) < 1) :
    ∃ alg : Algorithm Unit α 𝓧,
      (∀ᶠ n : ℕ in atTop, ∫ ω, (pullCount IT.action a n ω : ℝ)
        ∂trajMeasure alg (Environment.bandit κ) ≤ c * log n) ∧
      (∀ ν ∈ Λ, ∀ [IsMarkovKernel ν], ∃ C, ∀ n : ℕ,
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤ C) ∧
      ¬ ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, ∀ ν ∈ Λ, ∀ [IsMarkovKernel ν],
        ∫ ω, ((n : ℝ) - pullCount IT.action a n ω) ∂trajMeasure alg (Environment.bandit ν) ≤
          (n : ℝ) ^ p := by
  -- Step 1: a constant `c₀ = L⁻¹ < c` with `1 < c₀ d_σ`, for reals `L < L₂ < d_σ` with `1 < c L`
  obtain ⟨L, hL0, hcL, hLd⟩ := EReal.exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul
    (sigmaBipolarRate_nonneg _ (Set.forall_mem_image.2 fun ν hν ↦ haveI := hΛ ν hν; prob_le_one))
    hcσ
  obtain ⟨L₂, hLL₂, hL₂d⟩ := EReal.lt_iff_exists_real_btwn.1 hLd
  rw [EReal.coe_lt_coe_iff] at hLL₂
  have hc₀c : L⁻¹ < c := (inv_lt_iff_one_lt_mul₀ hL0).2 hcL
  have hc₀σ : 1 < (L⁻¹ : EReal) * sigmaBipolarRate (κ a) ((fun ν ↦ ν a) '' Λ) := by
    have h1 : (1 : EReal) < ((L⁻¹ * L₂ : ℝ) : EReal) := by
      rw [← div_eq_inv_mul]
      exact_mod_cast (one_lt_div hL0).2 hLL₂
    exact h1.trans_le (by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hL₂d.le (EReal.coe_nonneg.2 (inv_pos.2 hL0).le))
  -- Step 2: the algorithm for the rate along countable covers with the constant `c₀`
  obtain ⟨alg, hκ, hΛC⟩ :=
    exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_sigmaBipolarRate hΛ a
      hc₀σ
  refine ⟨alg, hκ.mono fun n hn ↦ hn.trans (mul_le_mul_of_nonneg_right hc₀c.le
    (log_natCast_nonneg n)), hΛC, fun hunif ↦ ?_⟩
  -- Step 3: uniform consistency would give `c log n ≤ E_κ[N_a(n)] ≤ c₀ log n` for every large `n`
  have hlow := eventually_mul_log_le_integral_pullCount_of_bipolarRate hΛ hΛa hunif hcd
  obtain ⟨n, hlown, hκn, hn⟩ := (hlow.and (hκ.and (eventually_ge_atTop 2))).exists
  have hlogn : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  linarith [mul_lt_mul_of_pos_right hc₀c hlogn]

end LMLExplore.Bandits
