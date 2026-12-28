/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import LMLExplore.Data.Nat.Choose.Bounds
public import LMLExplore.InformationTheory.MethodOfTypes
public import LMLExplore.Probability.Martingale.LikelihoodRatio.FiniteAlphabet
public import LMLExplore.Probability.Martingale.Ville.Basic
public import LMLExplore.Probability.Process.Filtration
public import LMLExplore.SequentialLearning.FiniteActions
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Time-uniform concentration of empirical distributions by the Laplace mixture

Let `ξ 0, ξ 1, …` be independent with law `ν` on a finite type `α` with `m` elements, let
`N_n(a) = #{k < n | ξ k = a}` be the counts (LML's `pullCount`) and `p̂_n` the empirical
distribution of `ξ 0, …, ξ (n - 1)` (Tau Ceti's `empiricalFiniteMeasure`). For every `δ > 0`,
`P(∃ n ≥ 1, log (1/δ) + (m - 1) log (e (1 + n / (m - 1))) ≤ n KL(p̂_n ‖ ν)) ≤ δ`
[JKMDLV20, Proposition 1].

The proof uses *Laplace's rule of succession*, the sequential predictor
`q_t(a) = (N_t(a) + 1) / (t + m)` (`LMLExplore.laplacePredictor`). Its likelihood ratio
`L_n = ∏_{t < n} q_t(ξ t) / ν{ξ t}` against `ν` is a nonnegative supermartingale with `L_0 = 1`
(`LMLExplore.supermartingale_predictorLikelihoodRatio`), so that Ville's inequality bounds by `δ`
the probability that it ever reaches `1 / δ`. The likelihood of the rule of succession is
`∏_{t < n} q_t(ξ t) = ∏ₐ N_n(a)! / (m (m + 1) ⋯ (m + n - 1))`
(`LMLExplore.prod_range_laplacePredictor`), the mixture of the likelihoods `∏_{t < n} p(ξ t)` over
the uniform law of the probability vector `p`. It is within the factor
`binom(n + m - 1, n) ≤ (e (1 + n / (m - 1)))^{m - 1}` of the likelihood of the independent draws
from any probability vector (`LMLExplore.prod_le_choose_mul_prod_laplacePredictor`), hence of the
maximum likelihood `∏ₐ (N_n(a) / n)^{N_n(a)} = exp (n KL(p̂_n ‖ ν)) ∏_{t < n} ν{ξ t}`
(`LMLExplore.prod_measureReal_pow_typeCount_eq_mul_exp`, with the type counts identified with
`N_n` by `LMLExplore.typeCount_eq_pullCount`), which gives
`LMLExplore.exp_mul_toReal_klDiv_le_mul_predictorLikelihoodRatio_laplacePredictor`.

## Main statements

* `LMLExplore.prod_le_choose_mul_prod_laplacePredictor`: the likelihood of the first `n`
  observations under the independent draws from a sub-probability vector is at most
  `binom(m + n - 1, n)` times their likelihood under the rule of succession.
* `LMLExplore.exp_mul_toReal_klDiv_le_mul_predictorLikelihoodRatio_laplacePredictor`:
  `exp (n KL(p̂_n ‖ ν)) ≤ (e (1 + n / (m - 1)))^{m - 1} L_n`.
* `LMLExplore.measure_exists_le_mul_klDiv_empiricalFiniteMeasure_le`: the time-uniform bound,
  for observations adapted to a filtration, each independent of the past.
* `ProbabilityTheory.iIndepFun.measure_exists_le_mul_klDiv_empiricalFiniteMeasure_le`: the
  time-uniform bound for independent observations.

## Implementation notes

[JKMDLV20, Proposition 1] states the event with a strict inequality; the event here, with `≤`,
contains it. For `m = 1` the second term of the threshold vanishes.

The time-uniform bound is adapted from `InformationTheory/KLTimeUniform.lean` of the formalization
RemyDegenne/Essakine2026Tight (commit 38bbd16f, directory `ForLMLExplore/`), which bounds the same
mixture with Stirling's formula and obtains the threshold
`log (1/δ) + (m - 1) log (n + 1) + 1 + log n / 2`.

## References

* [JKMDLV20] A. Jonsson, E. Kaufmann, P. Ménard, O. D. Domingues, E. Leurent and M. Valko,
  *Planning in Markov decision processes with gap-dependent sample complexity*, NeurIPS 2020,
  Proposition 1.
* [EV26] Y. Essakine and C. Vernade, *Tight sample complexity bounds for entropic best policy
  identification*, 2026, Lemma 5.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Learning TauCeti.Probability InformationTheory
open scoped ENNReal Nat

namespace LMLExplore

variable {α Ω : Type*} [Fintype α] [DecidableEq α] {mΩ : MeasurableSpace Ω} {ξ : ℕ → Ω → α}

/-! ### Laplace's rule of succession -/

/-- **Laplace's rule of succession**: after the observations `ξ 0, …, ξ (t - 1)`, predict `a` with
probability `(N_t(a) + 1) / (t + m)`, where `N_t(a)` is the number of occurrences of `a` and `m`
the cardinality of `α`. -/
noncomputable def laplacePredictor (ξ : ℕ → Ω → α) (t : ℕ) (ω : Ω) (a : α) : ℝ :=
  (pullCount ξ a t ω + 1) / (t + Fintype.card α)

lemma laplacePredictor_def (t : ℕ) (ω : Ω) (a : α) :
    laplacePredictor ξ t ω a = (pullCount ξ a t ω + 1) / (t + Fintype.card α) :=
  (rfl)

lemma laplacePredictor_nonneg (t : ℕ) (ω : Ω) (a : α) : 0 ≤ laplacePredictor ξ t ω a := by
  rw [laplacePredictor_def]
  positivity

/-- The rule of succession predicts a probability vector. -/
lemma sum_laplacePredictor (t : ℕ) (ω : Ω) : ∑ a, laplacePredictor ξ t ω a = 1 := by
  have : Nonempty α := ⟨ξ 0 ω⟩
  have hm : (0 : ℝ) < t + Fintype.card α := by positivity
  simp_rw [laplacePredictor_def, ← sum_div, sum_add_distrib, sum_natCast_pullCount, sum_const,
    card_univ, nsmul_eq_mul, mul_one, div_self hm.ne']

/-- If `ξ s` is `ℱ (s + 1)`-measurable for every `s`, the rule of succession at time `t` is
`ℱ t`-measurable. -/
lemma measurable_laplacePredictor [MeasurableSpace α] [MeasurableSingletonClass α]
    {ℱ : Filtration ℕ mΩ} (hξ : ∀ t, Measurable[ℱ (t + 1)] (ξ t)) (t : ℕ) (a : α) :
    Measurable[ℱ t] (fun ω ↦ laplacePredictor ξ t ω a) := by
  simp_rw [laplacePredictor_def]
  exact ((measurable_from_top.comp (measurable_pullCount_of_forall_lt (m := ℱ t)
    (fun s hs ↦ (hξ s).mono (ℱ.mono hs) le_rfl) a)).add_const 1).div_const _

/-- **The likelihood of the rule of succession**: `∏_{t < n} q_t(ξ t) = ∏ₐ N_n(a)! / m^{(n)}`,
where `m^{(n)} = m (m + 1) ⋯ (m + n - 1)` is the ascending factorial. -/
lemma prod_range_laplacePredictor (n : ℕ) (ω : Ω) :
    ∏ t ∈ range n, laplacePredictor ξ t ω (ξ t ω) =
      (∏ a, ((pullCount ξ a n ω)! : ℝ)) / (Fintype.card α).ascFactorial n := by
  simp_rw [laplacePredictor_def, prod_div_distrib, Nat.ascFactorial_eq_prod_range]
  congr 1
  · exact_mod_cast prod_range_pullCount_action_add_one n ω
  · push_cast
    exact prod_congr rfl fun t _ ↦ add_comm _ _

/-- **The loss of Laplace's rule of succession.** Let `u ≥ 0` have sum at most `1` on the alphabet
`α` of `m` letters. The likelihood of the first `n` observations under the independent draws from
`u` is at most `binom(m + n - 1, n)` times their likelihood under the rule of succession. -/
theorem prod_le_choose_mul_prod_laplacePredictor {u : α → ℝ} (hu : ∀ a, 0 ≤ u a)
    (hsum : ∑ a, u a ≤ 1) (n : ℕ) (ω : Ω) :
    ∏ t ∈ range n, u (ξ t ω) ≤ ((Fintype.card α + n - 1).choose n : ℝ) *
      ∏ t ∈ range n, laplacePredictor ξ t ω (ξ t ω) := by
  have h := Nat.prod_pow_le_choose_mul_prod_factorial_div_ascFactorial univ
    (fun a ↦ pullCount ξ a n ω) (fun a _ ↦ hu a) hsum
  rwa [prod_pow_pullCount, sum_pullCount, card_univ, ← prod_range_laplacePredictor] at h

omit [Fintype α] in
/-- The type of the observations `ξ 0, …, ξ (n - 1)` is their vector of counts: the type count
of `a` is `N_n(a)`. -/
lemma typeCount_eq_pullCount (n : ℕ) (ω : Ω) (a : α) :
    typeCount (fun k : Fin n ↦ ξ k ω) a = pullCount ξ a n ω := by
  rw [typeCount_def, card_filter, pullCount_eq_sum]
  exact Fin.sum_univ_eq_sum_range (fun s ↦ if ξ s ω = a then 1 else 0) n

/-! ### The likelihood ratio of the rule of succession -/

section Ratio

variable [MeasurableSpace α] [MeasurableSingletonClass α] {ν : Measure α}

/-- **The rule of succession is within `(e (1 + n / (m - 1)))^{m - 1}` of the maximum
likelihood**: if `n ≥ 1` and `ν` charges `ξ 0, …, ξ (n - 1)`, the empirical distribution `p̂_n` of
these observations satisfies `exp (n KL(p̂_n ‖ ν)) ≤ (e (1 + n / (m - 1)))^{m - 1} L_n`, where
`L_n` is the likelihood ratio of the rule of succession against `ν` and `m` the cardinality of
`α`. -/
theorem exp_mul_toReal_klDiv_le_mul_predictorLikelihoodRatio_laplacePredictor
    [IsProbabilityMeasure ν] {n : ℕ} (hn : n ≠ 0) {ω : Ω} (hξ : ∀ k < n, ν {ξ k ω} ≠ 0) :
    exp (n * (klDiv (empiricalFiniteMeasure fun k : Fin n ↦ ξ k ω : Measure α) ν).toReal) ≤
      (exp 1 * (1 + n / (Fintype.card α - 1 : ℕ))) ^ (Fintype.card α - 1) *
        predictorLikelihoodRatio ν (laplacePredictor ξ) ξ n ω := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have : Nonempty α := ⟨ξ 0 ω⟩
  set m := Fintype.card α with hm_def
  have hm : 1 ≤ m := Fintype.card_pos
  set N : α → ℕ := fun a ↦ pullCount ξ a n ω with hN
  have hN_sum : ∑ a, N a = n := sum_pullCount
  -- `P = ∏_{t < n} ν{ξ t} > 0`
  set P := ∏ t ∈ range n, ν.real {ξ t ω}
  have hP : 0 < P := prod_pos fun t ht ↦ ENNReal.toReal_pos (hξ t (mem_range.1 ht))
    (measure_ne_top _ _)
  -- the maximum likelihood: `exp (n KL(p̂_n ‖ ν)) P = ∏ₐ (N a / n) ^ N a`
  have h_max : exp (n * (klDiv (empiricalFiniteMeasure fun k : Fin n ↦ ξ k ω : Measure α)
      ν).toReal) = (∏ a, ((N a : ℝ) / n) ^ N a) / P := by
    set x : Fin n → α := fun k ↦ ξ k ω
    have hx : ∀ k, ν {x k} ≠ 0 := fun k ↦ hξ k k.isLt
    have hN_type : typeCount x = N := funext fun a ↦ typeCount_eq_pullCount n ω a
    -- `P = ∏ₐ ν{a} ^ N a = (∏ₐ (N a / n) ^ N a) exp (-n KL(p̂_n ‖ ν))`
    have hP_eq : P = (∏ a, ((N a : ℝ) / n) ^ N a) *
        exp (-(n * (klDiv (empiricalFiniteMeasure x : Measure α) ν).toReal)) := by
      have h := prod_measureReal_pow_typeCount_eq_mul_exp hx
      rw [← prod_comp_eq_prod_pow_typeCount (fun a ↦ ν.real {a}) x,
        Fin.prod_univ_eq_prod_range (fun k ↦ ν.real {ξ k ω})] at h
      simp_rw [measureReal_empiricalFiniteMeasure_singleton, hN_type] at h
      rw [toReal_klDiv_eq_sum_mul_log_div (empiricalFiniteMeasure_absolutelyContinuous hx),
        probReal_univ, probReal_univ, add_sub_cancel_right]
      simp_rw [measureReal_empiricalFiniteMeasure_singleton, hN_type]
      exact h
    rw [eq_div_iff hP.ne', hP_eq, exp_neg]
    field_simp
  -- the maximum likelihood is that of the empirical frequencies, within the factor
  -- `binom(m + n - 1, n) ≤ (e (1 + n / (m - 1)))^{m - 1}` of that of the rule of succession
  have h_loss := prod_le_choose_mul_prod_laplacePredictor (ξ := ξ) (u := fun a ↦ (N a : ℝ) / n)
    (fun a ↦ by positivity) (by rw [← sum_div, ← Nat.cast_sum, hN_sum]; exact div_self_le_one _) n ω
  rw [← prod_pow_pullCount ω fun a ↦ (N a : ℝ) / n] at h_loss
  have h_choose : ((m + n - 1).choose n : ℝ) ≤ (exp 1 * (1 + n / (m - 1 : ℕ))) ^ (m - 1) := by
    rw [show m + n - 1 = n + (m - 1) by omega, Nat.choose_symm_add]
    exact Nat.choose_add_le_exp_one_mul_one_add_div_pow n (m - 1)
  rw [h_max, predictorLikelihoodRatio_def, prod_div_distrib, ← mul_div_assoc]
  gcongr
  refine h_loss.trans (mul_le_mul_of_nonneg_right h_choose ?_)
  exact prod_nonneg fun t _ ↦ laplacePredictor_nonneg t ω _

/-- On the deviation event, the likelihood ratio of the rule of succession is at least `1 / δ`. -/
private lemma one_div_le_predictorLikelihoodRatio [IsProbabilityMeasure ν] {n : ℕ} (hn : n ≠ 0)
    {ω : Ω} (hξ : ∀ k < n, ν {ξ k ω} ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (h : ENNReal.ofReal (log (1 / δ) + ((Fintype.card α : ℝ) - 1) *
        log (exp 1 * (1 + n / ((Fintype.card α : ℝ) - 1)))) ≤
      n * klDiv (empiricalFiniteMeasure fun k : Fin n ↦ ξ k ω : Measure α) ν) :
    1 / δ ≤ predictorLikelihoodRatio ν (laplacePredictor ξ) ξ n ω := by
  have : Nonempty α := ⟨ξ 0 ω⟩
  set p : Measure α := (empiricalFiniteMeasure fun k : Fin n ↦ ξ k ω : Measure α)
  have hm : ((Fintype.card α - 1 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  set C := (exp 1 * (1 + n / (Fintype.card α - 1 : ℕ))) ^ (Fintype.card α - 1) with hC
  have hC_pos : 0 < C := by positivity
  -- the divergence is finite, since `p̂_n` is absolutely continuous with respect to `ν`
  have hKL : klDiv p ν ≠ ∞ :=
    klDiv_ne_top (empiricalFiniteMeasure_absolutelyContinuous fun i ↦ hξ i i.isLt)
      Integrable.of_finite
  have h_le : log (1 / δ) + log C ≤ n * (klDiv p ν).toReal := by
    rw [← ENNReal.ofReal_toReal hKL, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp),
      ENNReal.ofReal_le_ofReal_iff'] at h
    rw [hC, log_pow, hm]
    rcases h with h | h
    · exact h
    · exact h.trans (by positivity)
  have h_exp := (exp_le_exp.2 h_le).trans
    (exp_mul_toReal_klDiv_le_mul_predictorLikelihoodRatio_laplacePredictor hn hξ)
  rw [exp_add, exp_log (by positivity), exp_log hC_pos, mul_comm] at h_exp
  exact le_of_mul_le_mul_left h_exp hC_pos

end Ratio

/-! ### Time-uniform concentration -/

variable [MeasurableSpace α] [MeasurableSingletonClass α] {ν : Measure α} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

omit [DecidableEq α] in
/-- **Time-uniform concentration of the empirical distribution**, for observations adapted to a
filtration [JKMDLV20, Proposition 1]: if `ξ t` is `ℱ (t + 1)`-measurable, independent of `ℱ t`
and of law `ν` on a finite type with `m` elements, then for every `δ > 0`, the probability that
`log (1/δ) + (m - 1) log (e (1 + n / (m - 1))) ≤ n KL(p̂_n ‖ ν)` for some `n ≥ 1` is at most `δ`,
where `p̂_n` is the empirical distribution of `ξ 0, …, ξ (n - 1)`. -/
theorem measure_exists_le_mul_klDiv_empiricalFiniteMeasure_le {ℱ : Filtration ℕ mΩ}
    (hξ : ∀ t, Measurable[ℱ (t + 1)] (ξ t))
    (hind : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (ℱ t) μ)
    (hlaw : ∀ t, HasLaw (ξ t) ν μ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ n : ℕ, 0 < n ∧ ENNReal.ofReal (log (1 / δ) + ((Fintype.card α : ℝ) - 1) *
        log (exp 1 * (1 + n / ((Fintype.card α : ℝ) - 1)))) ≤
      n * klDiv (empiricalFiniteMeasure fun k : Fin n ↦ ξ k ω : Measure α) ν} ≤
      ENNReal.ofReal δ := by
  classical
  have := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  have h_ville := (supermartingale_predictorLikelihoodRatio hξ hind hlaw
    (measurable_laplacePredictor hξ) laplacePredictor_nonneg
    fun t ω ↦ (sum_laplacePredictor t ω).le).measure_exists_le_le
    (fun n ↦ ae_of_all _ (predictorLikelihoodRatio_nonneg laplacePredictor_nonneg n))
    (one_div_pos.2 hδ)
  simp only [predictorLikelihoodRatio_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    one_div_one_div] at h_ville
  refine (measure_mono_ae ?_).trans h_ville
  -- almost surely, `ν` charges every observation
  have h_ae : ∀ᵐ ω ∂μ, ∀ k, ν {ξ k ω} ≠ 0 := by
    rw [ae_all_iff]
    intro k
    have hν : ∀ᵐ a ∂ν, ν {a} ≠ 0 := by
      rw [ae_iff, ← Set.biUnion_of_singleton {a | ¬ν {a} ≠ 0},
        measure_biUnion_null_iff (Set.to_countable _)]
      exact fun a ha ↦ not_not.1 ha
    exact ae_of_ae_map (hlaw k).aemeasurable (by rw [(hlaw k).map_eq]; exact hν)
  filter_upwards [h_ae] with ω hω ⟨n, hn, h⟩
  exact ⟨n, one_div_le_predictorLikelihoodRatio hn.ne' (fun k _ ↦ hω k) hδ h⟩

omit [DecidableEq α] in
/-- **Time-uniform concentration of the empirical distribution** of independent observations
[JKMDLV20, Proposition 1]: if `ξ 0, ξ 1, …` are independent with law `ν` on a finite type with `m`
elements, then for every `δ > 0`, the probability that
`log (1/δ) + (m - 1) log (e (1 + n / (m - 1))) ≤ n KL(p̂_n ‖ ν)` for some `n ≥ 1` is at most `δ`,
where `p̂_n` is the empirical distribution of `ξ 0, …, ξ (n - 1)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.measure_exists_le_mul_klDiv_empiricalFiniteMeasure_le
    (h_indep : iIndepFun ξ μ) (hlaw : ∀ t, HasLaw (ξ t) ν μ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ n : ℕ, 0 < n ∧ ENNReal.ofReal (log (1 / δ) + ((Fintype.card α : ℝ) - 1) *
        log (exp 1 * (1 + n / ((Fintype.card α : ℝ) - 1)))) ≤
      n * klDiv (empiricalFiniteMeasure fun k : Fin n ↦ ξ k ω : Measure α) ν} ≤
      ENNReal.ofReal δ := by
  have := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  -- transfer to the coordinates of `ν^{⊗ℕ}`
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ ↦ ν
  have h_meas : AEMeasurable (fun ω k ↦ ξ k ω) μ :=
    aemeasurable_pi_iff.2 fun k ↦ (hlaw k).aemeasurable
  set E : Set (ℕ → α) := {x | ∃ n : ℕ, 0 < n ∧ ENNReal.ofReal (log (1 / δ) +
    ((Fintype.card α : ℝ) - 1) * log (exp 1 * (1 + n / ((Fintype.card α : ℝ) - 1)))) ≤
      n * klDiv (empiricalFiniteMeasure fun k : Fin n ↦ x k : Measure α) ν}
  have h_map := Measure.le_map_apply h_meas E
  rw [(h_indep.hasLaw_infinitePi hlaw h_meas).map_eq] at h_map
  refine h_map.trans ?_
  -- the filtration generated by the coordinates of index `k < n`
  exact LMLExplore.measure_exists_le_mul_klDiv_empiricalFiniteMeasure_le
    (ξ := fun k (x : ℕ → α) ↦ x k) (ℱ := Filtration.naturalLT _ measurable_pi_apply)
    (fun n ↦ Filtration.measurable_naturalLT measurable_pi_apply n.lt_succ_self)
    (Filtration.indep_naturalLT_infinitePi _)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ ↦ ν) n).hasLaw) hδ

end LMLExplore
