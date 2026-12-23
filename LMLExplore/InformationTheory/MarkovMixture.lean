/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KrichevskyTrofimov
public import LMLExplore.SequentialLearning.FiniteActions
public import LMLExplore.InformationTheory.MutualInformation
import LMLExplore.InformationTheory.LaplaceMixture
import LMLExplore.InformationTheory.MethodOfTypes
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The Krichevsky–Trofimov mixture of Markov chains

Let `α` be a finite alphabet of `m` letters and `ξ 0, ξ 1, …` a sequence of random letters. The
Krichevsky–Trofimov predictor for Markov chains (`LMLExplore.markovPredictor`) predicts the letter
that follows `b` from the letters that followed the previous visits to `b`, with the
Krichevsky–Trofimov rule: `a` has probability `(N(b, a) + 1 / 2) / (N(b) + m / 2)`, where `N(b, a)`
is the number of transitions from `b` to `a` and `N(b)` that of the transitions from `b`. The first
letter is predicted with the uniform law. The likelihood of the first `n + 1` letters is
`m⁻¹ ∏_b KT(N_n(b, ·))`, a product of Krichevsky–Trofimov mixtures
(`LMLExplore.krichevskyTrofimovMixture`), one for each letter `b`.

The likelihood ratio `LMLExplore.markovLikelihoodRatio` compares this likelihood with the maximum
likelihood of the same letters under independent draws from one law, `∏_a (N_n(a) / n) ^ N_n(a)`.
For two letters it is the process `R_n` of [RRLK22, Theorem 6]. If the frequencies of the
transitions converge to the masses of a finite measure `ρ` on `α × α`, its logarithm divided by `n`
converges to the mutual information of `ρ` (Statlib's `ProbabilityTheory.mutualInfo`), which is
positive exactly when `ρ` is not the product of its marginals.

## Main definitions

* `LMLExplore.transition`: the pairs `(ξ t, ξ (t + 1))` of consecutive letters.
* `LMLExplore.iidMaxLikelihood`: the maximum likelihood among the independent draws from one law.
* `LMLExplore.markovPredictor`: the Krichevsky–Trofimov predictor for Markov chains.
* `LMLExplore.markovLikelihoodRatio`: the likelihood of the predictor divided by
  `iidMaxLikelihood`.

## Main statements

* `LMLExplore.prod_le_iidMaxLikelihood`: the likelihood of the independent draws from a
  sub-probability vector is at most `iidMaxLikelihood`.
* `LMLExplore.prod_range_succ_markovPredictor`: the likelihood of the predictor as a product of
  Krichevsky–Trofimov mixtures.
* `LMLExplore.tendsto_log_iidMaxLikelihood_div`: the exponential growth rate of the maximum
  likelihood along a path whose letter frequencies converge.
* `LMLExplore.tendsto_log_markovLikelihoodRatio_div`: the exponential growth rate of the likelihood
  ratio along a path whose transition frequencies converge [RRLK22, Theorem 7].

## Implementation notes

[RRLK22] treats two letters, and writes the growth rate, the difference of the entropies of the
Bernoulli and of the Markov sources, in terms of the limits of the frequencies of the four
transitions. The counts are LML's `Learning.pullCount`, of the process `ξ` and of its
transitions.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
* [KT81] R. E. Krichevsky and V. K. Trofimov, *The performance of universal encoding*, IEEE Trans.
  Inform. Theory 27 (1981).
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Learning Filter Topology

namespace LMLExplore

variable {α Ω : Type*} {ξ : ℕ → Ω → α}

/-! ### Transitions -/

/-- The **transitions** `(ξ t, ξ (t + 1))` of a process `ξ`. -/
def transition (ξ : ℕ → Ω → α) (t : ℕ) (ω : Ω) : α × α := (ξ t ω, ξ (t + 1) ω)

lemma transition_apply (t : ℕ) (ω : Ω) : transition ξ t ω = (ξ t ω, ξ (t + 1) ω) := (rfl)

variable [DecidableEq α]

/-- Among the first `n` transitions, those from `b` are the visits to `b` before time `n`. -/
lemma sum_pullCount_transition_left [Fintype α] (b : α) (n : ℕ) (ω : Ω) :
    ∑ a, pullCount (transition ξ) (b, a) n ω = pullCount ξ b n ω := by
  simp_rw [pullCount_eq_sum, transition_apply, Prod.mk.injEq, ite_and]
  rw [sum_comm]
  simp

/-- Among the first `n` transitions, those to `a` are the visits to `a` at the times `1, …, n`. -/
lemma sum_pullCount_transition_right_add [Fintype α] (a : α) (n : ℕ) (ω : Ω) :
    ∑ b, pullCount (transition ξ) (b, a) n ω + (if ξ 0 ω = a then 1 else 0) =
      pullCount ξ a (n + 1) ω := by
  simp_rw [pullCount_eq_sum, transition_apply, Prod.mk.injEq, ite_and]
  rw [sum_comm, sum_range_succ' _ n]
  simp

/-! ### The maximum likelihood of the independent draws -/

variable [Fintype α]

/-- The **maximum likelihood of the first `n` observations among the laws of independent draws**:
`∏ a, (N_n(a) / n) ^ N_n(a)`, where `N_n(a)` is the number of occurrences of the letter `a`. -/
noncomputable def iidMaxLikelihood (ξ : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ a, ((pullCount ξ a n ω : ℝ) / n) ^ pullCount ξ a n ω

lemma iidMaxLikelihood_def (n : ℕ) (ω : Ω) :
    iidMaxLikelihood ξ n ω = ∏ a, ((pullCount ξ a n ω : ℝ) / n) ^ pullCount ξ a n ω := (rfl)

@[simp]
lemma iidMaxLikelihood_zero (ω : Ω) : iidMaxLikelihood ξ 0 ω = 1 := by
  simp [iidMaxLikelihood_def]

lemma iidMaxLikelihood_pos (n : ℕ) (ω : Ω) : 0 < iidMaxLikelihood ξ n ω := by
  simpa only [iidMaxLikelihood_def, sum_pullCount] using
    prod_natCast_div_sum_pow_pos fun a ↦ pullCount ξ a n ω

/-- The likelihood of the first `n` observations under the independent draws from a sub-probability
vector is at most the maximum likelihood. -/
lemma prod_le_iidMaxLikelihood {u : α → ℝ} (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1) (n : ℕ)
    (ω : Ω) : ∏ t ∈ range n, u (ξ t ω) ≤ iidMaxLikelihood ξ n ω := by
  have h := prod_apply_le_prod_typeCount_div_pow hu hsum fun k : Fin n ↦ ξ k ω
  simp_rw [typeCount_eq_pullCount] at h
  rwa [Fin.prod_univ_eq_prod_range (fun k ↦ u (ξ k ω))] at h

/-! ### The Krichevsky–Trofimov mixture of the Markov laws -/

/-- The **Krichevsky–Trofimov predictor for Markov chains**: the first letter is predicted with the
uniform law, and the letter that follows `ξ t = b` is predicted to be `a` with probability
`(N_t(b, a) + 1 / 2) / (N_t(b) + m / 2)`, where `N_t(b, a)` is the number of transitions from `b` to
`a` seen so far, `N_t(b)` the number of transitions from `b` and `m` the number of letters. -/
noncomputable def markovPredictor (ξ : ℕ → Ω → α) : ℕ → Ω → α → ℝ
  | 0, _, _ => (Fintype.card α : ℝ)⁻¹
  | t + 1, ω, a => (pullCount (transition ξ) (ξ t ω, a) t ω + 1 / 2) /
      (pullCount ξ (ξ t ω) t ω + Fintype.card α / 2)

@[simp]
lemma markovPredictor_zero (ω : Ω) (a : α) :
    markovPredictor ξ 0 ω a = (Fintype.card α : ℝ)⁻¹ := (rfl)

lemma markovPredictor_succ (t : ℕ) (ω : Ω) (a : α) :
    markovPredictor ξ (t + 1) ω a = (pullCount (transition ξ) (ξ t ω, a) t ω + 1 / 2) /
      (pullCount ξ (ξ t ω) t ω + Fintype.card α / 2) := (rfl)

lemma markovPredictor_pos (t : ℕ) (ω : Ω) (a : α) : 0 < markovPredictor ξ t ω a := by
  have : Nonempty α := ⟨a⟩
  cases t with
  | zero => rw [markovPredictor_zero]; positivity
  | succ t => rw [markovPredictor_succ]; positivity

/-- The predictions of the Krichevsky–Trofimov predictor for Markov chains are probability
vectors. -/
lemma sum_markovPredictor (t : ℕ) (ω : Ω) : ∑ a, markovPredictor ξ t ω a = 1 := by
  have : Nonempty α := ⟨ξ 0 ω⟩
  cases t with
  | zero => simp
  | succ t =>
    simp_rw [markovPredictor_succ, ← sum_div, sum_add_distrib, ← Nat.cast_sum,
      sum_pullCount_transition_left]
    rw [div_eq_one_iff_eq (by positivity)]
    simp [div_eq_mul_inv]

/-- **The likelihood of the predictor**: `∏_{t ≤ n} q_t(ξ t) = m⁻¹ ∏_b KT(N_n(b, ·))`. The first
letter has probability `m⁻¹`, and the letters that follow the visits to `b` have the
Krichevsky–Trofimov probability of their counts: the likelihood is that of a Markov chain whose
transition probabilities from the letters `b` are independent with the Dirichlet law of parameters
`1 / 2`. -/
theorem prod_range_succ_markovPredictor (n : ℕ) (ω : Ω) :
    ∏ t ∈ range (n + 1), markovPredictor ξ t ω (ξ t ω) = (Fintype.card α : ℝ)⁻¹ *
      ∏ b, krichevskyTrofimovMixture fun a ↦ pullCount (transition ξ) (b, a) n ω := by
  have : Nonempty α := ⟨ξ 0 ω⟩
  simp_rw [krichevskyTrofimovMixture_eq_prod, sum_pullCount_transition_left, prod_div_distrib]
  simp_rw [prod_range_succ', markovPredictor_succ, markovPredictor_zero, prod_div_distrib]
  rw [mul_comm]
  congr 2
  · rw [← Fintype.prod_prod_type'
      (f := fun b a ↦ ∏ j ∈ range (pullCount (transition ξ) (b, a) n ω), ((j : ℝ) + 1 / 2))]
    exact prod_comp_pullCount (A := transition ξ) (fun j ↦ (j : ℝ) + 1 / 2) n ω
  · exact prod_comp_pullCount (A := ξ) (fun j ↦ (j : ℝ) + Fintype.card α / 2) n ω

/-! ### The likelihood ratio -/

/-- The **likelihood ratio of the Markov laws against the independent draws**: the
Krichevsky–Trofimov likelihood of a Markov chain divided by the maximum likelihood of the
independent draws, after `n` observations. -/
noncomputable def markovLikelihoodRatio (ξ : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (∏ t ∈ range n, markovPredictor ξ t ω (ξ t ω)) / iidMaxLikelihood ξ n ω

lemma markovLikelihoodRatio_def (n : ℕ) (ω : Ω) : markovLikelihoodRatio ξ n ω =
    (∏ t ∈ range n, markovPredictor ξ t ω (ξ t ω)) / iidMaxLikelihood ξ n ω := (rfl)

lemma markovLikelihoodRatio_pos (n : ℕ) (ω : Ω) : 0 < markovLikelihoodRatio ξ n ω :=
  div_pos (prod_pos fun _ _ ↦ markovPredictor_pos _ _ _) (iidMaxLikelihood_pos _ _)

@[simp]
lemma markovLikelihoodRatio_zero (ω : Ω) : markovLikelihoodRatio ξ 0 ω = 1 := by
  simp [markovLikelihoodRatio_def]

/-! ### Measurability -/

section Measurability

variable {m : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ}

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] in
/-- The transition from `ξ n` to `ξ (n + 1)` is measurable as soon as these two letters are. -/
@[fun_prop]
lemma measurable_transition (h : Measurable (ξ n)) (h' : Measurable (ξ (n + 1))) :
    Measurable (transition ξ n) :=
  h.prodMk h'

/-- The prediction at time `n` is measurable as soon as the previous observations are. -/
lemma measurable_markovPredictor (hξ : ∀ t < n, Measurable (ξ t)) (a : α) :
    Measurable fun ω ↦ markovPredictor ξ n ω a := by
  cases n with
  | zero => simp
  | succ n =>
    have htrans (b : α) : Measurable fun ω ↦ (pullCount (transition ξ) (b, a) n ω : ℝ) :=
      measurable_from_top.comp (measurable_pullCount_of_forall_lt
        (fun t ht ↦ measurable_transition (hξ t (by lia)) (hξ (t + 1) (by lia))) _)
    have hcount (b : α) : Measurable fun ω ↦ (pullCount ξ b n ω : ℝ) :=
      measurable_from_top.comp (measurable_pullCount_of_forall_lt (fun t ht ↦ hξ t (by lia)) b)
    have hF : Measurable fun p : α × Ω ↦ ((pullCount (transition ξ) (p.1, a) n p.2 : ℝ) + 1 / 2) /
        (pullCount ξ p.1 n p.2 + Fintype.card α / 2) :=
      measurable_from_prod_countable_right fun b ↦
        ((htrans b).add_const _).div ((hcount b).add_const _)
    have hpair : Measurable fun ω ↦ (ξ n ω, ω) := (hξ n (by lia)).prodMk measurable_id
    have hcomp := hF.comp hpair
    simpa only [markovPredictor_succ, Function.comp_def] using hcomp

/-- The maximum likelihood of the first `n` observations is measurable as soon as these
observations are. -/
lemma measurable_iidMaxLikelihood (hξ : ∀ t < n, Measurable (ξ t)) :
    Measurable (iidMaxLikelihood ξ n) := by
  have hcount (a : α) := measurable_pullCount_of_forall_lt hξ a
  exact Finset.measurable_prod _ fun a _ ↦
    (measurable_from_top (f := fun k : ℕ ↦ ((k : ℝ) / n) ^ k)).comp (hcount a)

end Measurability

/-! ### The growth rate -/

section Rate

/-- If the frequencies `N_n(a) / n` of the letters converge to `x a`, then the logarithm of the
maximum likelihood of the first `n` letters divided by `n` converges to `-∑ a, negMulLog (x a)`,
minus the entropy of `x`. -/
theorem tendsto_log_iidMaxLikelihood_div {x : α → ℝ} {ω : Ω}
    (hx : ∀ a, Tendsto (fun n : ℕ ↦ (pullCount ξ a n ω : ℝ) / n) atTop (𝓝 (x a))) :
    Tendsto (fun n : ℕ ↦ log (iidMaxLikelihood ξ n ω) / n) atTop
      (𝓝 (-∑ a, negMulLog (x a))) := by
  have hsum : ∑ a, x a = 1 := sum_eq_one_of_tendsto_pullCount_div hx
  simpa only [iidMaxLikelihood_def, sum_pullCount, hsum, negMulLog_one, zero_sub] using
    tendsto_log_prod_natCast_div_sum_pow_div hx

/-- If the frequencies of the transitions converge to `x`, the frequency of each letter `a`
converges to the sum of the limits `x (b, a)` over the letters `b`. -/
theorem tendsto_pullCount_div_of_tendsto_transition {x : α × α → ℝ} {ω : Ω}
    (hx : ∀ p, Tendsto (fun n : ℕ ↦ (pullCount (transition ξ) p n ω : ℝ) / n) atTop (𝓝 (x p)))
    (a : α) :
    Tendsto (fun n : ℕ ↦ (pullCount ξ a n ω : ℝ) / n) atTop (𝓝 (∑ b, x (b, a))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := ((tendsto_finsetSum univ fun b _ ↦ hx (b, a)).mul
    (tendsto_natCast_div_add_atTop (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (if ξ 0 ω = a then (1 : ℝ) else 0))
  rw [mul_one, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← sum_pullCount_transition_right_add]
  push_cast
  rw [← sum_div]
  field_simp

/-- **The growth rate of the likelihood ratio** (pathwise) [RRLK22, Theorem 7]: along a path whose
transition frequencies `N_n(p) / n` converge to the masses of a finite measure `ρ` on `α × α`,
`log L_n / n` converges to the mutual information of `ρ`, that of two consecutive letters. -/
theorem tendsto_log_markovLikelihoodRatio_div [MeasurableSpace α] [MeasurableSingletonClass α]
    {ρ : Measure (α × α)} [IsFiniteMeasure ρ] {ω : Ω}
    (hρ : ∀ p, Tendsto (fun n : ℕ ↦ (pullCount (transition ξ) p n ω : ℝ) / n) atTop
      (𝓝 (ρ.real {p}))) :
    Tendsto (fun n : ℕ ↦ log (markovLikelihoodRatio ξ n ω) / n) atTop
      (𝓝 (mutualInfo ρ).toReal) := by
  have : Nonempty α := ⟨ξ 0 ω⟩
  have : IsProbabilityMeasure ρ := by
    refine ⟨(ENNReal.toReal_eq_one_iff _).1 ?_⟩
    rw [← measureReal_def, ← coe_univ, ← sum_measureReal_singleton]
    exact sum_eq_one_of_tendsto_pullCount_div hρ
  have hratio := tendsto_natCast_div_add_atTop (1 : ℝ)
  -- the numerator: one Krichevsky–Trofimov mixture for each letter `b`
  have hnum : Tendsto (fun n : ℕ ↦ (∑ b, log (krichevskyTrofimovMixture fun a ↦
      pullCount (transition ξ) (b, a) n ω) / n) * (n / (n + 1))) atTop
      (𝓝 (∑ b, (negMulLog (ρ.fst.real {b}) - ∑ a, negMulLog (ρ.real {(b, a)})))) := by
    simpa [Measure.fst, Measure.map_fst_real_singleton] using
      (tendsto_finsetSum univ fun b _ ↦
        tendsto_log_krichevskyTrofimovMixture_div fun a ↦ hρ (b, a)).mul hratio
  have hden : Tendsto (fun n : ℕ ↦ log (iidMaxLikelihood ξ (n + 1) ω) / (n + 1)) atTop
      (𝓝 (-∑ a, negMulLog (ρ.snd.real {a}))) := by
    simpa [Measure.snd, Measure.map_snd_real_singleton] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_log_iidMaxLikelihood_div (tendsto_pullCount_div_of_tendsto_transition hρ))
  rw [← tendsto_add_atTop_iff_nat 1, toReal_mutualInfo_eq_sum_negMulLog]
  have hlim := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
    (log (Fintype.card α : ℝ)⁻¹)).add hnum).sub hden
  refine (hlim.congr' ?_).trans_eq ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    rw [markovLikelihoodRatio_def, prod_range_succ_markovPredictor,
      log_div (mul_pos (by positivity) (prod_pos fun _ _ ↦ krichevskyTrofimovMixture_pos _)).ne'
        (iidMaxLikelihood_pos _ _).ne', log_mul (by positivity)
        (prod_pos fun _ _ ↦ krichevskyTrofimovMixture_pos _).ne',
      log_prod fun _ _ ↦ (krichevskyTrofimovMixture_pos _).ne', ← sum_div]
    push_cast
    field_simp
  · rw [sum_sub_distrib, Fintype.sum_prod_type]
    ring_nf

end Rate

end LMLExplore
