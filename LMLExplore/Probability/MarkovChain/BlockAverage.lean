/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Kernel.Dobrushin
public import LMLExplore.Probability.Process.Filtration
public import TauCeti.Probability.MarkovChain.Filtered.Basic
import LMLExplore.Probability.MarkovChain.Poisson
import LMLExplore.Probability.StochasticApproximation.RobbinsMonro
import TauCeti.Probability.MarkovChain.Filtered.Path
import TauCeti.Probability.MarkovChain.Invariant

/-!
# The law of large numbers for the blocks of a Markov chain

Let `X` be a homogeneous Markov chain with transition kernel `κ`, on any measurable space, for a
filtration `ℱ`. Read along the times `r, r + m, r + 2 m, …`, it is a Markov chain with kernel
`κ ^ m`. The block `(X (r + m k), …, X (r + m k + m))` of `m + 1` successive states starts at the
last state of the previous block, and its law given the past up to time `r + m k` is the law of the
first `m + 1` states of the chain started at `X (r + m k)`. Hence, for a bounded measurable function
`F` of a block, the averages over the blocks of the differences between `F` and its conditional mean
tend to `0` almost surely, by the strong law of large numbers for martingale differences. If
moreover `κ` is uniformly ergodic with invariant law `π`, the averages of `F` over the blocks tend
to its expectation for the first `m + 1` states of the chain started from `π`. For `m = 1` these are
the averages of a function of two successive states, which give the frequencies of the transitions.

## Main statements

* `TauCeti.Probability.IsMarkovChain.subsample`: the chain read along `r, r + m, r + 2 m, …`.
* `TauCeti.Probability.IsMarkovChain.ae_tendsto_average_sub_integral`: a function of the blocks and
  its conditional means have the same averages in the limit.
* `TauCeti.Probability.IsMarkovChain.ae_tendsto_average`: the law of large numbers for the states of
  a uniformly ergodic chain.
* `TauCeti.Probability.IsMarkovChain.ae_tendsto_average_block`: the law of large numbers for its
  blocks.
* `TauCeti.Probability.integral_prefix_markovChainLaw`: on a finite space, the expectation of a
  function of the first states, as a sum.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology LMLExplore
open Finset (range)
open scoped ENNReal lp

namespace TauCeti.Probability.IsMarkovChain

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]

/-- **A Markov chain read along an arithmetic progression** `r, r + m, r + 2 m, …` is a Markov
chain with transition kernel `κ ^ m`, for the filtration read along the same times. -/
theorem subsample (h : IsMarkovChain ℱ X κ μ) (r m : ℕ) :
    IsMarkovChain (ℱ.indexComap (f := fun k ↦ r + m * k) (mul_right_mono.const_add r))
      (fun k ↦ X (r + m * k)) (κ ^ m) μ := by
  refine ⟨fun k ↦ ?_, fun n f hf hb ↦ ?_⟩
  · exact (h.adapted (r + m * k)).mono
      (Filtration.indexComap_apply ℱ (mul_right_mono.const_add r) k).ge le_rfl
  · simpa [mul_add, add_assoc] using h.condExp_add (r + m * n) m hf hb

/-- **Blocks and their conditional means have the same averages.** For a bounded measurable
function `F` of `m + 1` successive states of a Markov chain, the averages over `k < n` of the
differences between `F (X (r + m k), …, X (r + m k + m))` and its conditional mean given the past up
to time `r + m k`, the integral of `F` for the chain started at `X (r + m k)`, tend to `0` almost
surely. -/
theorem ae_tendsto_average_sub_integral (h : IsMarkovChain ℱ X κ μ) (r m : ℕ)
    {F : (Fin (m + 1) → α) → ℝ} (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ w, ‖F w‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n,
      (F (fun i ↦ X (r + m * k + i) ω) -
        ∫ w, F (fun i ↦ w i) ∂κ.markovChainKernel (X (r + m * k) ω))) atTop (𝓝 0) := by
  have := h.isFiniteMeasure
  obtain ⟨C, hC⟩ := hFb
  set G : (ℕ → α) → ℝ := fun w ↦ F fun i ↦ w i
  have hG : Measurable G := by fun_prop
  set H : α → ℝ := fun x ↦ ∫ w, G w ∂κ.markovChainKernel x
  have hH : StronglyMeasurable H := hG.stronglyMeasurable.integral_kernel
  have hHC (x : α) : ‖H x‖ ≤ C :=
    (norm_integral_le_of_norm_le_const (C := C)
      (ae_of_all _ fun w : ℕ → α ↦ hC _)).trans_eq (by simp)
  -- the difference of the block of index `k`, known at the end of the block
  set D : ℕ → Ω → ℝ := fun k ω ↦ G (processShift X (r + m * k) ω) - H (X (r + m * k) ω)
  have hblock (k : ℕ) (ω : Ω) :
      G (processShift X (r + m * k) ω) = F fun i ↦ X (r + m * k + i) ω := by simp [G]
  set 𝒢 := ℱ.indexComap (f := fun k ↦ r + m * k) (mul_right_mono.const_add r)
  have h𝒢 (k : ℕ) : 𝒢 k = ℱ (r + m * k) := Filtration.indexComap_apply ..
  have hHm (k : ℕ) : StronglyMeasurable[𝒢 k] fun ω ↦ H (X (r + m * k) ω) := by
    rw [h𝒢]
    exact hH.comp_measurable (h.adapted (r + m * k))
  have hGm (k : ℕ) : Measurable[𝒢 (k + 1)] fun ω ↦ G (processShift X (r + m * k) ω) := by
    simp_rw [hblock]
    rw [h𝒢]
    refine hF.comp (@Measurable.of_eval _ _ _ (ℱ (r + m * (k + 1))) _ _ fun i ↦ ?_)
    exact (h.adapted (r + m * k + i)).mono (ℱ.mono (by have := i.isLt; lia)) le_rfl
  have hDm (k : ℕ) : Measurable[𝒢 (k + 1)] (D k) :=
    (hGm k).sub ((hHm k).measurable.mono (𝒢.mono k.le_succ) le_rfl)
  have hDC (k : ℕ) (ω : Ω) : ‖D k ω‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (hC _) (hHC _))
  have hlim := strong_law_ae_of_condExp_eq (P := μ) (ℱ := 𝒢) (z := (0 : ℝ))
    (A := ‖C + C‖₊ ^ 2) (Y := fun n ↦ D (n - 1)) hDm (fun k ↦ ?_) fun k ↦ ?_
  · simpa only [smul_eq_mul, add_tsub_cancel_right, D, hblock] using hlim
  · -- by the Markov property at time `r + m k`, the difference has conditional mean zero
    have hint1 : Integrable (fun ω ↦ G (processShift X (r + m * k) ω)) μ :=
      .of_bound ((hGm k).mono (𝒢.le _) le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _)
    have hint2 : Integrable (fun ω ↦ H (X (r + m * k) ω)) μ :=
      .of_bound ((hHm k).mono (𝒢.le _)).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hHC _)
    filter_upwards [condExp_sub hint1 hint2 (𝒢 k),
      h.condExp_processShift (r + m * k) hG ⟨C, fun w ↦ hC _⟩] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.sub_apply, condExp_of_stronglyMeasurable (𝒢.le k) (hHm k) hint2, h𝒢, h2, sub_self]
  · refine (condLExp_mono (ae_of_all _ fun ω ↦ ?_)).trans
      (condLExp_const (𝒢.le k) _ _).le.eventuallyLE
    rw [sub_zero, add_tsub_cancel_right, ENNReal.coe_pow]
    gcongr
    exact eNorm_le_iff_norm_le.2 ((hDC k ω).trans (le_abs_self _))

variable {π : Measure α} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]

/-- **The law of large numbers for a uniformly ergodic Markov chain**, from any initial law: the
averages of a bounded measurable function of the states tend almost surely to its integral for the
invariant law. -/
theorem ae_tendsto_average (h : IsMarkovChain ℱ X κ μ) (hκ : κ.IsUniformlyErgodic)
    (hπ : κ.Invariant π) {f : α → ℝ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) atTop
      (𝓝 (∫ x, f x ∂π)) := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨m, hm⟩ := hκ.exists_dobrushinCoeff_pow_le
  set F := boundedMeasurable.mk f hf ⟨C, Set.forall_mem_range.2 hC⟩
  have hF : ((F : ℓ^∞(α, ℝ)) : α → ℝ) = f := boundedMeasurable.coeFn_mk ..
  have hX (n : ℕ) : Measurable (X n) := h.adapted.measurable
  have hlaw : μ.map (fun ω n ↦ X n ω) = markovChainLaw (μ.map (X 0)) κ := by
    simpa [processShift_eq_shift_iterate, Function.comp_def] using
      h.map_processShift_restrict 0 MeasurableSet.univ
  have hlim := Measure.ae_tendsto_average_markovChainLaw (ν := μ.map (X 0))
    (Kernel.poissonSolution_sub_integralCLM hπ (hm.trans_lt (by norm_num)) F)
  rw [← hlaw, hF] at hlim
  exact ae_of_ae_map (by fun_prop) hlim

/-- **The law of large numbers for the blocks of a uniformly ergodic Markov chain**, from any
initial law: for `m ≠ 0`, the averages over `k < n` of a bounded measurable function of the block
`(X (r + m k), …, X (r + m k + m))` tend almost surely to its expectation for the first `m + 1`
states of the chain started from the invariant law. -/
theorem ae_tendsto_average_block (h : IsMarkovChain ℱ X κ μ) (hκ : κ.IsUniformlyErgodic)
    (hπ : κ.Invariant π) (r : ℕ) {m : ℕ} (hm : m ≠ 0) {F : (Fin (m + 1) → α) → ℝ}
    (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ w, ‖F w‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, F (fun i ↦ X (r + m * k + i) ω))
      atTop (𝓝 (∫ w, F (fun i ↦ w i) ∂markovChainLaw π κ)) := by
  obtain ⟨C, hC⟩ := hFb
  have hG : Measurable fun w : ℕ → α ↦ F fun i ↦ w i := by fun_prop
  -- the conditional means are a function of the states of the chain read along `r + m k`
  have hmean := (h.subsample r m).ae_tendsto_average (hκ.pow hm) (hπ.pow m)
    (f := fun x ↦ ∫ w, F (fun i ↦ w i) ∂κ.markovChainKernel x)
    hG.stronglyMeasurable.integral_kernel.measurable
    ⟨C, fun x ↦ (norm_integral_le_of_norm_le_const (C := C)
      (ae_of_all _ fun w : ℕ → α ↦ hC _)).trans_eq (by simp)⟩
  rw [Measure.markovChainLaw_eq_comp, Measure.integral_bind (Kernel.aemeasurable _)
    (.of_bound hG.aestronglyMeasurable C (ae_of_all _ fun w ↦ hC _))]
  filter_upwards [h.ae_tendsto_average_sub_integral r m hF ⟨C, hC⟩, hmean] with ω h1 h2
  simpa [Finset.sum_sub_distrib, mul_sub] using h1.add h2

end TauCeti.Probability.IsMarkovChain

/-- **Expectations of functions of the first states of a Markov chain on a finite space**: the
expectation of a function of the first `n + 1` states is its sum over the words `v` of length
`n + 1`, weighted by `ν {v 0} * ∏ i < n, κ (v i) {v (i + 1)}`. -/
theorem TauCeti.Probability.integral_prefix_markovChainLaw {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] (n : ℕ) (F : (Fin (n + 1) → α) → ℝ) :
    ∫ w, F (fun i ↦ w i) ∂markovChainLaw ν κ =
      ∑ v, (ν.real {v 0} * ∏ i : Fin n, (κ (v i.castSucc)).real {v i.succ}) * F v := by
  classical
  have hm : Measurable fun (w : ℕ → α) (i : Fin (n + 1)) ↦ w i :=
    .of_eval fun i ↦ measurable_pi_apply _
  rw [← integral_map (φ := fun (w : ℕ → α) (i : Fin (n + 1)) ↦ w i) hm.aemeasurable
    (measurable_of_finite F).aestronglyMeasurable, integral_fintype .of_finite]
  simp_rw [measureReal_def, markovChainLaw_map_prefix_apply_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_prod, smul_eq_mul]
