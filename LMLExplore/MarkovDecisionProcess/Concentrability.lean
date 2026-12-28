/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Occupancy
public import Mathlib.Probability.UniformOn
import LMLExplore.Probability.Moments.Variance

/-!
# The concentrability coefficient of a Markov decision process

Offline reinforcement learning learns from data drawn from a fixed law `ν` on the state-action
pairs of an MDP `M`. An error that is small on average under `ν` controls the values of the
policies only where `ν` covers the pairs that they visit. The **concentrability coefficient**
`M.concentrability μ ν` measures this coverage: it is the smallest `c : ℝ≥0∞` such that, for every
Markov policy `π` and every round `n`, the law of the state-action pair `(S n, A n)` of `π` from
the initial law `μ` is at most `c • ν`. It is infinite when `ν` misses pairs that some policy
visits.

When it is finite, the bound `c • ν` holds for the runs of every algorithm, at every round and
hence for the discounted occupancy measures. An error `g` then has mean
`∫ |g| ≤ √(c * ∫ g ^ 2 dν)` along every Markov policy, which is how errors in `L²(ν)`, such as those
of a regression, propagate to values.

## Main definitions

* `Learning.MDP.concentrability M μ ν`: the concentrability coefficient of the law `ν` for the
  policies of `M` started from `μ`.

## Main statements

* `Learning.MDP.stateMarginal_compProd_le_concentrability_smul`: the infimum is attained: if the
  coefficient is finite, the law of the state-action pair of every round of every Markov policy
  is at most `M.concentrability μ ν • ν`; `Learning.MDP.concentrability_le_iff`: the coefficient
  is the least such constant.
* `Learning.MDP.map_obs_action_le_concentrability_smul`,
  `Learning.MDP.occupancy_le_concentrability_smul`: on standard Borel action spaces, the same bound
  for the runs of every algorithm, and for its discounted occupancy measures.
* `Learning.MDP.integral_abs_le_sqrt_concentrability_mul`: `∫ |g| ≤ √(C_conc * ∫ g ^ 2 dν)`
  against the law of the state-action pair of every round of every Markov policy.
* `Learning.MDP.concentrability_uniformOn_univ_le`: on finite spaces, the uniform law has
  coefficient at most `|𝓢| * |𝓐|`.

## Implementation notes

The coefficient bounds the laws of single rounds, as the admissible distributions of
[CJ19, Definition 1, Assumption 1], and not only the discounted occupancy measures
`(1 - γ) ∑ γ ^ n law (S n, A n)` as in [AJKS, Assumption 4.1]. The bound on the occupancy measures
is a consequence (`Learning.MDP.occupancy_le_concentrability_smul`). Conversely, a bound `c • ν` on
the occupancy measures bounds the law of round `n` only by `c / ((1 - γ) γ ^ n) • ν`.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Assumption 4.1.
* [CJ19] J. Chen and N. Jiang, *Information-theoretic considerations in batch reinforcement
  learning*, ICML 2019, arXiv:1905.00360v1, Definition 1, Assumption 1.
-/

public section

open MeasureTheory ProbabilityTheory Learning Set
open scoped NNReal ENNReal

namespace Learning.MDP

variable {𝓢 𝓐 𝓡 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓡 : MeasurableSpace 𝓡} {M : MDP 𝓢 𝓐 𝓡} {μ : Measure 𝓢} {ν : Measure (𝓢 × 𝓐)} {c : ℝ≥0∞}

/-! ### Definition -/

variable (M μ ν) in
/-- The **concentrability coefficient** of the law `ν` on state-action pairs, for the policies of
the MDP `M` from the initial law `μ` [CJ19, Assumption 1]: the smallest `c : ℝ≥0∞` such that the law
of the state-action pair of every round of every Markov policy is at most `c • ν`. -/
noncomputable def concentrability : ℝ≥0∞ :=
  sInf {c | ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) →
    ∀ n, stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n ≤ c • ν}

variable (M μ ν) in
lemma concentrability_def :
    M.concentrability μ ν = sInf {c | ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) →
      ∀ n, stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n ≤ c • ν} :=
  (rfl)

/-- If the law of the state-action pair of every round of every Markov policy is at most `c • ν`,
then the concentrability coefficient is at most `c`. -/
lemma concentrability_le (h : ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) →
    ∀ n, stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n ≤ c • ν) : M.concentrability μ ν ≤ c :=
  sInf_le h

/-! ### The coefficient is attained -/

section Attained

variable [IsFiniteMeasure ν]

/-- **The concentrability coefficient is attained**: when it is finite, for a finite measure `ν`,
the law of the state-action pair of every round of every Markov policy is at most
`M.concentrability μ ν • ν`. -/
theorem stateMarginal_compProd_le_concentrability_smul (hc : M.concentrability μ ν ≠ ∞)
    (π : ℕ → Kernel 𝓢 𝓐) [hπ : ∀ n, IsMarkovKernel (π n)] (n : ℕ) :
    stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n ≤ M.concentrability μ ν • ν := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  -- the constants `c` with `law (S n, A n) s ≤ c * ν s` form a closed set
  have h_closed : IsClosed {c : ℝ≥0∞ | (stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n) s ≤ c * ν s} :=
    isClosed_le continuous_const (ENNReal.continuous_mul_const (measure_ne_top ν s))
  rw [smul_apply, smul_eq_mul]
  have h_ne : {c : ℝ≥0∞ | ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) →
      ∀ n, stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n ≤ c • ν}.Nonempty := by
    by_contra h
    exact hc (by rw [concentrability_def, not_nonempty_iff_eq_empty.1 h, sInf_empty])
  exact closure_minimal (fun c hc ↦ by simpa using hc π hπ n s) h_closed
    (csInf_mem_closure h_ne (OrderBot.bddBelow _))

/-- For a finite measure `ν` and `c ≠ ∞`, the concentrability coefficient is at most `c` if and only
if the law of the state-action pair of every round of every Markov policy is at most `c • ν`. -/
theorem concentrability_le_iff (hc : c ≠ ∞) :
    M.concentrability μ ν ≤ c ↔ ∀ π : ℕ → Kernel 𝓢 𝓐, (∀ n, IsMarkovKernel (π n)) →
      ∀ n, stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n ≤ c • ν :=
  ⟨fun h π _ n ↦ (stateMarginal_compProd_le_concentrability_smul
    (ne_top_of_le_ne_top hc h) π n).trans (by gcongr), concentrability_le⟩

/-- **Change of measure along Markov policies**: if the concentrability coefficient is finite, for a
finite measure `ν`, a real function `g` that is square-integrable under `ν` satisfies
`∫ |g| ≤ √(C_conc * ∫ g ^ 2 dν)` against the law of the state-action pair of every round of every
Markov policy from the probability measure `μ`. -/
theorem integral_abs_le_sqrt_concentrability_mul [IsProbabilityMeasure μ]
    (hc : M.concentrability μ ν ≠ ∞) (π : ℕ → Kernel 𝓢 𝓐) [∀ n, IsMarkovKernel (π n)] (n : ℕ)
    {g : 𝓢 × 𝓐 → ℝ} (hg : MemLp g 2 ν) :
    ∫ p, |g p| ∂(stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n) ≤
      √((M.concentrability μ ν).toReal * ∫ p, g p ^ 2 ∂ν) := by
  have h := stateMarginal_compProd_le_concentrability_smul hc π n
  rw [← ENNReal.coe_toNNReal hc] at h
  exact integral_abs_le_sqrt_mul_integral_sq_of_le_smul h hg

end Attained

/-! ### Runs and occupancy measures -/

section Runs

variable [IsFiniteMeasure ν] [Nonempty 𝓢] [StandardBorelSpace 𝓐] [Nonempty 𝓐]
  [IsProbabilityMeasure μ] {alg : Algorithm 𝓢 𝓐 𝓡} {γ : ℝ≥0}

/-- On a nonempty standard Borel action space, if the concentrability coefficient is finite, for a
finite measure `ν`, the law of the state-action pair of every round of every run of every algorithm
from the probability measure `μ` is at most `M.concentrability μ ν • ν`. -/
theorem map_obs_action_le_concentrability_smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → 𝓢} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓡}
    (hc : M.concentrability μ ν ≠ ∞) (h : IsAlgEnvSeq S A Y alg (M.env μ) P) (n : ℕ) :
    P.map (fun ω ↦ (S n ω, A n ω)) ≤ M.concentrability μ ν • ν := by
  rw [← compProd_map_condDistrib (h.measurable_obs n).aemeasurable
    (h.measurable_action n).aemeasurable,
    ← stateMarginal_condDistrib h]
  exact stateMarginal_compProd_le_concentrability_smul hc (fun n ↦ condDistrib (A n) (S n) P) n

/-- On a nonempty standard Borel action space, if the concentrability coefficient is finite, for a
finite measure `ν`, the discounted occupancy measure of every algorithm from the probability
measure `μ` is at most `M.concentrability μ ν • ν`, for `γ < 1`. -/
theorem occupancy_le_concentrability_smul (hc : M.concentrability μ ν ≠ ∞) (hγ : γ < 1) :
    M.occupancy γ alg μ ≤ M.concentrability μ ν • ν := by
  have h := IT.isAlgEnvSeq_trajMeasure alg (M.env μ)
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have h0 : (1 - γ : ℝ≥0∞) ≠ 0 := (tsub_pos_of_lt (by exact_mod_cast hγ)).ne'
  calc M.occupancy γ alg μ s
      ≤ (1 - γ : ℝ≥0∞) * ∑' n, (γ : ℝ≥0∞) ^ n * (M.concentrability μ ν • ν) s := by
        rw [occupancy_apply h hs]
        gcongr with n
        rw [← Measure.map_apply (h.measurable_obs_action n) hs]
        exact map_obs_action_le_concentrability_smul hc h n s
    _ = (M.concentrability μ ν • ν) s := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← mul_assoc,
          ENNReal.mul_inv_cancel h0 (ENNReal.sub_ne_top ENNReal.one_ne_top), one_mul]

end Runs

/-! ### Uniform coverage -/

section Coverage

variable [IsProbabilityMeasure μ]

/-- **Coverage**: if `1 ≤ c * ν {p}` for every state-action pair `p`, the concentrability
coefficient from a probability measure is at most `c`. -/
theorem concentrability_le_of_forall_one_le_mul (h : ∀ p, 1 ≤ c * ν {p}) :
    M.concentrability μ ν ≤ c := by
  refine concentrability_le fun π _ n ↦ Measure.le_iff.2 fun s _ ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  calc (stateMarginal (fun _ ↦ M.P) π μ n ⊗ₘ π n) s ≤ 1 := prob_le_one
    _ ≤ c * ν {p} := h p
    _ ≤ (c • ν) s := by
        rw [smul_apply, smul_eq_mul]
        gcongr
        exact singleton_subset_iff.2 hp

/-- **Full coverage**: on finite state and action spaces, the concentrability coefficient of the
uniform law on the state-action pairs is at most `|𝓢| * |𝓐|`. -/
theorem concentrability_uniformOn_univ_le [Fintype 𝓢] [Fintype 𝓐] [MeasurableSingletonClass 𝓢]
    [MeasurableSingletonClass 𝓐] :
    M.concentrability μ (uniformOn univ) ≤ Fintype.card 𝓢 * Fintype.card 𝓐 := by
  refine concentrability_le_of_forall_one_le_mul fun p ↦ ?_
  have : Nonempty (𝓢 × 𝓐) := ⟨p⟩
  have h0 : (Fintype.card (𝓢 × 𝓐) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← Nat.cast_mul, ← Fintype.card_prod, uniformOn_univ, Measure.count_singleton, one_div,
    ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)]

end Coverage

end Learning.MDP
