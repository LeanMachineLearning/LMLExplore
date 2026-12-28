/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LMLExplore.Analysis.Convex.Simplex
public import LMLExplore.SequentialLearning.Algorithm

import LMLExplore.Algebra.Order.BigOperators.Group.Finset
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli
import LMLExplore.Probability.Martingale.Hoeffding
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Deviations of the actions of a run from the policies

Along a run of an algorithm against any environment, the action `A k` of round `k` has, given the
past (the history of the first `k` rounds and the observation of round `k`), the law
`alg.policy k (past)`. A bounded function `g k (past, A k)` of the past and of the action therefore
has conditional mean `∫ x, g k (past, x) ∂(alg.policy k (past))`, and its deviations from these
conditional means are martingale differences, whose sum the Azuma–Hoeffding inequality bounds.

For the indicator of an arm `c`, the sum of the functions is the number of pulls `N_c(n)` of `c`
before round `n`, and the sum of the conditional means is the cumulative probability
`Ψ_c(n) = ∑ k < n, P(A k = c | past)` of playing `c`: the pull counts concentrate around the
cumulative probabilities of playing the arms, at the scale `√n`, whatever the algorithm. This is how
the analyses of randomized sampling rules, such as the Top Two rules of best arm identification,
pass from the probabilities of playing the arms, which the rule controls, to the pull counts.

**Convergence of the proportions of pulls.** Let `w` be a probability vector on finitely many arms.
If, once an arm `c` is *over-sampled*, `N_c(t) ≥ (w c + ε) t`, the algorithm plays it with
probability at most `w c + ε`, then the proportions of pulls `N(T) / T` converge to `w`
[JDBdHK22, Lemma 12]. Only the over-sampled arms are constrained: an upper bound on every
proportion gives the lower bounds, since both `N(T) / T` and `w` sum to `1`. The convergence is
stated on *good events* `G T` with `∑ T, P((G T)ᶜ) < ∞`, on which the hypothesis holds at the rounds
`t ∈ [ε T, T)`. This is the form that bounds the expected stopping times of identification
algorithms. If the hypothesis holds from a random round `S` with `𝔼[S] < ∞` on, it holds on the
events `G T = {S ≤ ε T}`, whose complements have a finite total probability.

**Sufficient exploration.** If, as long as some arm is under-sampled, the algorithm plays with a
probability bounded from below an arm with few pulls, then no arm remains under-sampled: the arms
with at most `δ T` pulls are played about `K δ T` times at most, for `K` arms. This is the
pigeonhole argument of [JDBdHK22, Lemma 7], stated on good events for any algorithm.

## Main statements

* `Learning.IsAlgEnvSeq.measureReal_le_abs_sum_integral_policy_sub_le`: for `g k` with values in
  `[a k, b k]`, the Azuma–Hoeffding bound
  `P(ε ≤ |∑ k < n, (∫ x, g k (past, x) ∂(alg.policy k (past)) - g k (past, A k))|)
    ≤ 2 exp (-2 ε ^ 2 / ∑ k < n, (b k - a k) ^ 2)`.
* `Learning.IsAlgEnvSeq.measureReal_le_abs_pullCount_sub_sum_policy_le`: for an arm `c`,
  `P(ε ≤ |N_c(n) - ∑ k < n, P(A k = c | past)|) ≤ 2 exp (-2 ε ^ 2 / n)`.
* `Learning.IsAlgEnvSeq.tsum_measure_compl_forall_abs_pullCount_sub_sum_policy_le_ne_top`: the
  events that `|N_c(t) - ∑ k < t, P(A k = c | past)| ≤ ε t` for every arm `c` and every round
  `t ∈ [ε T, T]` have complements of finite total probability over `T`.
* `Learning.IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_pullCount_div_mem`: if, on good events, the
  over-sampled arms are played with probability at most their target, the proportions of pulls
  converge to the targets on good events.
* `Learning.IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_le_pullCount`: if, on good events, an arm
  with at most `δ T` pulls is played with probability at least `q` as long as some arm has less than
  `m T` pulls, then every arm has at least `m T` pulls after `ε T` rounds on good events, for
  `K δ < q ε`.

## References

* [JDBdHK22] M. Jourdan, R. Degenne, D. Baudry, R. de Heide and E. Kaufmann, *Top two algorithms
  revisited*, NeurIPS 2022. Lemmas 7 and 12 in the numbering of arXiv:2206.05979v2.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped ENNReal Topology

namespace Learning

variable {𝓞 𝓐 𝓨 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {alg : Algorithm 𝓞 𝓐 𝓨}
  {env : Environment 𝓞 𝓐 𝓨} {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → 𝓞}
  {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- **Azuma–Hoeffding inequality for the actions of a run.** Along a run of an algorithm against
any environment, let `g k` be measurable functions of the past (the history of the first `k` rounds
and the observation of round `k`) and of an action, with values in `[a k, b k]`. Then for `ε ≥ 0`,
the sum of the deviations of `g k (past, A k)` from their conditional means
`∫ x, g k (past, x) ∂(alg.policy k (past))` satisfies
`P(ε ≤ |∑ k < n, (∫ x, g k (past, x) ∂(alg.policy k (past)) - g k (past, A k))|)
  ≤ 2 exp (-2 ε ^ 2 / ∑ k < n, (b k - a k) ^ 2)`. -/
theorem IsAlgEnvSeq.measureReal_le_abs_sum_integral_policy_sub_le [StandardBorelSpace 𝓐]
    [Nonempty 𝓐] (h : IsAlgEnvSeq O A Y alg env P)
    {g : (k : ℕ) → (Hist 𝓞 𝓐 𝓨 k × 𝓞) × 𝓐 → ℝ} (hg : ∀ k, Measurable (g k)) {a b : ℕ → ℝ}
    (hgab : ∀ k z, g k z ∈ Set.Icc (a k) (b k)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ k ∈ range n,
        (∫ x, g k ((history O A Y k ω, O k ω), x) ∂(alg.policy k (history O A Y k ω, O k ω)) -
          g k ((history O A Y k ω, O k ω), A k ω))|} ≤
      2 * exp (-2 * ε ^ 2 / ∑ k ∈ range n, (b k - a k) ^ 2) := by
  -- the past and the action of round `k` are known when the action of round `k` is chosen, hence
  -- at the start of round `k + 1`
  have hpast (k : ℕ) : Measurable[h.filtrationAction k]
      fun ω ↦ ((history O A Y k ω, O k ω), A k ω) := by
    rw [h.filtrationAction_eq_comap]
    exact measurable_iff_comap_le.2 le_rfl
  have hX (k : ℕ) : Measurable[h.filtrationObs (k + 1)]
      fun ω ↦ g k ((history O A Y k ω, O k ω), A k ω) :=
    ((hg k).comp (hpast k)).mono
      ((h.filtrationAction_le_filtration k).trans (h.filtration_le_filtrationObs_succ k)) le_rfl
  have hce (k : ℕ) : P[fun ω ↦ g k ((history O A Y k ω, O k ω), A k ω) | h.filtrationObs k]
      =ᵐ[P] fun ω ↦ ∫ x, g k ((history O A Y k ω, O k ω), x)
        ∂(alg.policy k (history O A Y k ω, O k ω)) :=
    h.condExp_comp_action k (hg k).stronglyMeasurable
      (.of_mem_Icc (a k) (b k) ((hX k).mono (h.filtrationObs.le _) le_rfl).aemeasurable
        (.of_forall fun ω ↦ hgab k _))
  exact LMLExplore.measureReal_le_abs_sum_sub_le_of_condExp_ae_eq hX n
    (fun k _ ↦ .of_forall fun ω ↦ hgab k _) (fun k _ ↦ hce k) hε

/-- **Concentration of the pull counts around the cumulative probabilities of playing an arm.**
Along a run of an algorithm against any environment, for an arm `c`, the number of pulls `N_c(n)`
of `c` before round `n` and the cumulative probability `∑ k < n, P(A k = c | past)` of playing `c`,
where `P(A k = c | past)` is the mass of `{c}` under the policy of round `k` at the past of round
`k`, satisfy `P(ε ≤ |N_c(n) - ∑ k < n, P(A k = c | past)|) ≤ 2 exp (-2 ε ^ 2 / n)` for `ε ≥ 0`. -/
theorem IsAlgEnvSeq.measureReal_le_abs_pullCount_sub_sum_policy_le [DecidableEq 𝓐]
    [MeasurableSingletonClass 𝓐] [StandardBorelSpace 𝓐] [Nonempty 𝓐]
    (h : IsAlgEnvSeq O A Y alg env P) (c : 𝓐) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(pullCount A c n ω : ℝ) -
        ∑ k ∈ range n, (alg.policy k (history O A Y k ω, O k ω)).real {c}|} ≤
      2 * exp (-2 * ε ^ 2 / n) := by
  -- the indicator of `c`, as a function of the past and the action
  set g : (k : ℕ) → (Hist 𝓞 𝓐 𝓨 k × 𝓞) × 𝓐 → ℝ := fun _ z ↦ ({c} : Set 𝓐).indicator 1 z.2
  have hg (k : ℕ) : Measurable (g k) :=
    (measurable_one.indicator (measurableSet_singleton c)).comp measurable_snd
  have hgab (k : ℕ) (z : (Hist 𝓞 𝓐 𝓨 k × 𝓞) × 𝓐) : g k z ∈ Set.Icc 0 1 := by
    by_cases hz : z.2 = c <;> simp [g, hz]
  have h_eq (ω : Ω) : ∑ k ∈ range n,
      (∫ x, g k ((history O A Y k ω, O k ω), x) ∂(alg.policy k (history O A Y k ω, O k ω)) -
        g k ((history O A Y k ω, O k ω), A k ω)) =
      -((pullCount A c n ω : ℝ) -
        ∑ k ∈ range n, (alg.policy k (history O A Y k ω, O k ω)).real {c}) := by
    rw [neg_sub, sum_sub_distrib, pullCount_eq_sum]
    push_cast
    congr 1
    · exact sum_congr rfl fun k _ ↦ integral_indicator_one (measurableSet_singleton c)
    · exact sum_congr rfl fun k _ ↦ by by_cases hk : A k ω = c <;> simp [g, hk]
  have h_bound := h.measureReal_le_abs_sum_integral_policy_sub_le hg hgab n hε
  simpa only [h_eq, abs_neg, sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one] using h_bound

/-! ### Convergence of the proportions of pulls -/

section Proportions

variable [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐]

/-- **Good events for the concentration of the pull counts.** Along a run of an algorithm with
finitely many arms against any environment, for `ε > 0`, the events that the number of pulls
`N_c(t)` of every arm `c` is within `ε t` of the cumulative probability
`∑ k < t, P(A k = c | past)` of playing `c`, at every round `t ∈ [ε T, T]`, have complements whose
probabilities have a finite sum over `T`. -/
theorem IsAlgEnvSeq.tsum_measure_compl_forall_abs_pullCount_sub_sum_policy_le_ne_top [Finite 𝓐]
    (h : IsAlgEnvSeq O A Y alg env P) {ε : ℝ} (hε : 0 < ε) :
    ∑' T : ℕ, P {ω | ∀ t ≤ T, ε * T ≤ t → ∀ c, |(pullCount A c t ω : ℝ) -
      ∑ k ∈ range t, (alg.policy k (history O A Y k ω, O k ω)).real {c}| ≤ ε * t}ᶜ ≠ ∞ := by
  have := Fintype.ofFinite 𝓐
  have : Nonempty 𝓐 := P.nonempty_of_neZero.map (A 0)
  set D : ℕ → 𝓐 → Set Ω := fun t c ↦ {ω | ε * t ≤ |(pullCount A c t ω : ℝ) -
    ∑ k ∈ range t, (alg.policy k (history O A Y k ω, O k ω)).real {c}|}
  set r : ℕ → ℝ := fun T ↦ (T + 1) * (Fintype.card 𝓐 * (2 * exp (-(2 * ε ^ 3) * T)))
  -- for each of the at most `T + 1` rounds `t ∈ [ε T, T]` and each arm, the deviation has
  -- probability at most `2 exp (-2 ε² t) ≤ 2 exp (-2 ε³ T)`
  have hD {T t : ℕ} (ht : ε * T ≤ t) (c : 𝓐) : P.real (D t c) ≤ 2 * exp (-(2 * ε ^ 3) * T) := by
    refine (h.measureReal_le_abs_pullCount_sub_sum_policy_le c t (by positivity)).trans ?_
    gcongr
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · have hT : (T : ℝ) ≤ 0 := by rw [h0] at ht; exact nonpos_of_mul_nonpos_right ht hε
      simp [h0, hT.antisymm (Nat.cast_nonneg T)]
    · rw [show -2 * (ε * t) ^ 2 / t = -(2 * ε ^ 2) * t by field_simp]
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg ε)]
  have h_le (T : ℕ) : P {ω | ∀ t ≤ T, ε * T ≤ t → ∀ c, |(pullCount A c t ω : ℝ) -
      ∑ k ∈ range t, (alg.policy k (history O A Y k ω, O k ω)).real {c}| ≤ ε * t}ᶜ ≤
      ENNReal.ofReal (r T) := by
    set S := (range (T + 1)).filter fun t : ℕ ↦ ε * T ≤ t
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _
    _ ≤ P.real (⋃ t ∈ S, ⋃ c ∈ univ, D t c) := measureReal_mono (fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨t, htT, ht, c, hc⟩ := hω
        simp only [Set.mem_iUnion]
        exact ⟨t, mem_filter.2 ⟨mem_range_succ_iff.2 htT, ht⟩, c, mem_univ c, hc.le⟩)
        (measure_ne_top _ _)
    _ ≤ ∑ _t ∈ S, ∑ _c : 𝓐, 2 * exp (-(2 * ε ^ 3) * T) :=
        (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun t ht ↦
          (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun c _ ↦ hD (mem_filter.1 ht).2 c))
    _ ≤ r T := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        simp only [r]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
  have h_sum : Summable r := by
    have h1 := summable_pow_mul_exp_neg_nat_mul 1 (by positivity : 0 < 2 * ε ^ 3)
    have h0 := summable_pow_mul_exp_neg_nat_mul 0 (by positivity : 0 < 2 * ε ^ 3)
    refine ((h1.add h0).mul_left (2 * Fintype.card 𝓐 : ℝ)).congr fun T ↦ ?_
    simp only [r]
    ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h_le)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun T ↦ by positivity) h_sum]
  exact ENNReal.ofReal_ne_top

/-- One arm of `IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_pullCount_div_mem`: if the arm is
played with probability `ψ t ≤ v` at the rounds `t ∈ [t₀, T)` at which its number of pulls `N t` is
at least `v t`, and the cumulative probabilities are at most `N t + ε t` at these rounds, then the
cumulative probability at round `T` is at most `t₀ + 1 + (v + ε) T`. -/
private lemma sum_range_le_of_le_of_mul_le {ψ N : ℕ → ℝ} {v ε : ℝ} {t₀ T : ℕ} (hψ : ∀ t, ψ t ≤ 1)
    (hv : 0 ≤ v) (hε : 0 ≤ ε) (hT : t₀ ≤ T)
    (hN : ∀ t, t₀ ≤ t → t < T → ∑ k ∈ range t, ψ k ≤ N t + ε * t)
    (h_over : ∀ t, t₀ ≤ t → t < T → v * t ≤ N t → ψ t ≤ v) :
    ∑ k ∈ range T, ψ k ≤ t₀ + 1 + (v + ε) * T := by
  induction T, hT using Nat.le_induction with
  | base =>
    have h : ∑ k ∈ range t₀, ψ k ≤ t₀ := by
      simpa using sum_le_card_nsmul (range t₀) ψ 1 fun k _ ↦ hψ k
    nlinarith [mul_nonneg (add_nonneg hv hε) (Nat.cast_nonneg (α := ℝ) t₀)]
  | succ n hn ih =>
    have ih := ih (fun t h1 h2 ↦ hN t h1 (h2.trans n.lt_succ_self))
      (fun t h1 h2 ↦ h_over t h1 (h2.trans n.lt_succ_self))
    rw [sum_range_succ]
    push_cast
    rcases le_total (v * n) (N n) with h | h
    · linarith [h_over n hn n.lt_succ_self h]
    · linarith [hN n hn n.lt_succ_self, hψ n, Nat.cast_nonneg (α := ℝ) t₀]

/-- **Convergence of the proportions of pulls** when the algorithm does not play the over-sampled
arms more than their targets, the argument of [JDBdHK22, Lemma 12] for any algorithm with finitely
many arms and any environment. Let `w` be a probability vector on the arms. Suppose that for every
`ε > 0` there are events `G T` with `∑ T, P((G T)ᶜ) < ∞` on which, for all large `T`, at every round
`t ∈ [ε T, T)`, each arm `c` with at least `(w c + ε) t` pulls is played with probability at most
`w c + ε`. Then for every neighbourhood `V` of `w` there are events `E T` with
`∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, the proportions of pulls `N(T) / T` are in `V`. -/
theorem IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_pullCount_div_mem [Fintype 𝓐]
    (h : IsAlgEnvSeq O A Y alg env P) {w : 𝓐 → ℝ} (hw : w ∈ LMLExplore.simplex 𝓐)
    (h_over : ∀ ε > (0 : ℝ), ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T,
      ∀ t < T, ε * T ≤ t → ∀ c, (w c + ε) * t ≤ pullCount A c t ω →
        (alg.policy t (history O A Y t ω, O t ω)).real {c} ≤ w c + ε)
    {V : Set (𝓐 → ℝ)} (hV : V ∈ 𝓝 w) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, (fun c ↦ (pullCount A c T ω : ℝ) / T) ∈ V := by
  have : Nonempty 𝓐 := LMLExplore.nonempty_of_mem_simplex hw
  obtain ⟨hw0, hw1⟩ := LMLExplore.mem_simplex_iff.1 hw
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1 hV
  have hK : (0 : ℝ) < Fintype.card 𝓐 := Nat.cast_pos.2 Fintype.card_pos
  set ε := min 1 (η / (6 * Fintype.card 𝓐))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεη : ε * (6 * Fintype.card 𝓐) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨G, hG_sum, hG⟩ := h_over ε hε
  refine ⟨_, tsum_measure_compl_inter_ne_top hG_sum
    (h.tsum_measure_compl_forall_abs_pullCount_sub_sum_policy_le_ne_top hε), ?_⟩
  filter_upwards [hG, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε),
    eventually_gt_atTop 0] with T hGT hTε hT0 ω ⟨hωG, hωD⟩
  have hT0' : (0 : ℝ) < T := Nat.cast_pos.2 hT0
  rw [div_le_iff₀' hε] at hTε
  have hεT : ε * T ≤ T := mul_le_of_le_one_left hT0'.le (min_le_left _ _)
  -- the proportion of pulls of each arm exceeds its target by at most `5 ε`
  have h_up (c : 𝓐) : (pullCount A c T ω : ℝ) / T - w c ≤ 5 * ε := by
    have hΨ := sum_range_le_of_le_of_mul_le (t₀ := ⌈ε * T⌉₊) (T := T) (N := (pullCount A c · ω))
      (fun t ↦ measureReal_le_one) (add_nonneg (hw0 c) hε.le) hε.le (Nat.ceil_le.2 hεT)
      (fun t ht htT ↦ by linarith [(abs_le.1 (hωD t htT.le (Nat.ceil_le.1 ht) c)).1])
      (fun t ht htT ↦ hGT ω hωG t htT (Nat.ceil_le.1 ht) c)
    have hT := (abs_le.1 (hωD T le_rfl hεT c)).2
    have ht₀ := Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * T)
    rw [sub_le_iff_le_add, div_le_iff₀ hT0']
    linarith
  refine hηV (Metric.mem_ball.2 ((dist_pi_lt_iff hη).2 fun c ↦ ?_))
  -- the proportions and the targets both sum to `1`
  have h_sum : ∑ c, ((pullCount A c T ω : ℝ) / T - w c) = 0 := by
    rw [sum_sub_distrib, ← sum_div, ← Nat.cast_sum, sum_pullCount, div_self hT0'.ne', hw1, sub_self]
  have h_abs := abs_le_card_sub_one_nsmul_of_sum_eq_zero h_sum (fun c _ ↦ h_up c) (mem_univ c)
  rw [Real.dist_eq]
  calc |(pullCount A c T ω : ℝ) / T - w c|
  _ ≤ (Fintype.card 𝓐 : ℝ) * (5 * ε) := h_abs.trans (by
      rw [nsmul_eq_mul]
      gcongr
      exact card_univ (α := 𝓐) ▸ Nat.sub_le _ _)
  _ < η := by nlinarith [mul_pos hε hK]

/-! ### Sufficient exploration -/

/-- One arm of `IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_le_pullCount`: if the cumulative
probabilities of playing an arm are at most its numbers of pulls `N t` plus `e`, then the
probabilities of playing it at the rounds at which it has at most `v` pulls sum to at most
`v + 1 + e`. -/
private lemma sum_range_filter_le {ψ N : ℕ → ℝ} {v e : ℝ} {n : ℕ} (hψ : ∀ t, ψ t ∈ Set.Icc 0 1)
    (hv : 0 ≤ v) (he : 0 ≤ e) (hN : ∀ t < n, ∑ k ∈ range t, ψ k ≤ N t + e) :
    ∑ t ∈ range n with N t ≤ v, ψ t ≤ v + 1 + e := by
  induction n with
  | zero => simp only [range_zero, filter_empty, sum_empty]; positivity
  | succ n ih =>
    rcases le_or_gt (N n) v with h | h
    · -- the arm has at most `v` pulls at round `n`: bound the cumulative probability
      calc ∑ t ∈ range (n + 1) with N t ≤ v, ψ t
      _ ≤ ∑ t ∈ range (n + 1), ψ t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦ (hψ t).1
      _ ≤ v + 1 + e := by
        rw [sum_range_succ]
        linarith [hN n n.lt_succ_self, (hψ n).2]
    · rw [range_add_one, filter_insert, ite_eq_right h.not_ge]
      exact ih fun t ht ↦ hN t (ht.trans n.lt_succ_self)

/-- **Sufficient exploration** when the algorithm plays a rarely pulled arm as long as there is an
under-sampled one, the pigeonhole argument of [JDBdHK22, Lemma 7] for any algorithm with finitely
many arms and any environment. Let `K` be the number of arms and `K δ < q ε`. Suppose that on events
`G T` with `∑ T, P((G T)ᶜ) < ∞`, for all large `T`, at every round `t < T` at which some arm has
less than `m T` pulls, some arm with at most `δ T` pulls is played with probability at least `q`.
Then there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, every arm has at
least `m T` pulls at every round `t ∈ [ε T, T]`. -/
theorem IsAlgEnvSeq.exists_tsum_measure_compl_ne_top_le_pullCount [Fintype 𝓐]
    (h : IsAlgEnvSeq O A Y alg env P) {q δ ε : ℝ} {m : ℕ → ℝ} (hq : 0 < q) (hδ : 0 ≤ δ)
    (hδε : Fintype.card 𝓐 * δ < q * ε) {G : ℕ → Set Ω} (hG_sum : ∑' T, P (G T)ᶜ ≠ ∞)
    (hG : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t < T, (∃ c, pullCount A c t ω < m T) →
      ∃ c, pullCount A c t ω ≤ δ * T ∧
        q ≤ (alg.policy t (history O A Y t ω, O t ω)).real {c}) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t ≤ T, ε * T ≤ t →
      ∀ c, m T ≤ pullCount A c t ω := by
  have : Nonempty 𝓐 := P.nonempty_of_neZero.map (A 0)
  have hK : (0 : ℝ) < Fintype.card 𝓐 := Nat.cast_pos.2 Fintype.card_pos
  -- the cumulative probabilities of playing the arms are within `ε' T` of the pull counts, and
  -- `K (δ + 2 ε') = q ε`
  set ε' := (q * ε - Fintype.card 𝓐 * δ) / (2 * Fintype.card 𝓐)
  have hε' : 0 < ε' := div_pos (sub_pos.2 hδε) (by positivity)
  have hKε' : Fintype.card 𝓐 * (δ + 2 * ε') = q * ε := by simp only [ε']; field_simp; ring
  refine ⟨_, tsum_measure_compl_inter_ne_top hG_sum
    (h.tsum_measure_compl_forall_abs_pullCount_sub_sum_policy_le_ne_top hε'), ?_⟩
  filter_upwards [hG, (tendsto_natCast_atTop_atTop.const_mul_atTop hε').eventually_gt_atTop 1]
    with T hGT hT ω ⟨hωG, hωD⟩ n hnT hn c
  by_contra! hc
  set ψ : 𝓐 → ℕ → ℝ := fun b t ↦ (alg.policy t (history O A Y t ω, O t ω)).real {b}
  have hψ (b : 𝓐) (t : ℕ) : ψ b t ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hΨ (b : 𝓐) (t : ℕ) (ht : t < n) : ∑ k ∈ range t, ψ b k ≤ pullCount A b t ω + ε' * T := by
    rcases le_total (ε' * T) t with h_le | h_le
    · have h_dev := (abs_le.1 (hωD t (ht.le.trans hnT) h_le b)).1
      have : ε' * t ≤ ε' * T := by gcongr; exact ht.le.trans hnT
      linarith
    · have h_sum : ∑ k ∈ range t, ψ b k ≤ t := by
        simpa using sum_le_card_nsmul (range t) (ψ b) 1 fun k _ ↦ (hψ b k).2
      linarith [Nat.cast_nonneg (α := ℝ) (pullCount A b t ω)]
  -- before round `n`, the arm `c` has less than `m T` pulls, and some arm with at most `δ T` pulls
  -- is played with probability at least `q`
  have h_round (t : ℕ) (ht : t ∈ range n) : q ≤ ∑ b with pullCount A b t ω ≤ δ * T, ψ b t := by
    have ht' := mem_range.1 ht
    obtain ⟨b, hb, hqb⟩ := hGT ω hωG t (ht'.trans_le hnT)
      ⟨c, lt_of_le_of_lt (by exact_mod_cast pullCount_mono c ht'.le ω) hc⟩
    exact hqb.trans (single_le_sum (f := (ψ · t)) (fun b _ ↦ (hψ b t).1)
      (mem_filter.2 ⟨mem_univ b, hb⟩))
  have h_le : q * n ≤ Fintype.card 𝓐 * (δ * T + 1 + ε' * T) := by
    calc q * n
    _ = ∑ _t ∈ range n, q := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ range n, ∑ b with pullCount A b t ω ≤ δ * T, ψ b t := sum_le_sum h_round
    _ = ∑ b, ∑ t ∈ range n with pullCount A b t ω ≤ δ * T, ψ b t := by
      simp only [sum_filter]
      exact sum_comm
    _ ≤ ∑ _b : 𝓐, (δ * T + 1 + ε' * T) := sum_le_sum fun b _ ↦
      sum_range_filter_le (hψ b) (by positivity) (by positivity) (hΨ b)
    _ = Fintype.card 𝓐 * (δ * T + 1 + ε' * T) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h_lt : Fintype.card 𝓐 * (δ * T + 1 + ε' * T) < Fintype.card 𝓐 * (δ + 2 * ε') * T := by
    nlinarith
  rw [hKε'] at h_lt
  nlinarith [mul_le_mul_of_nonneg_left hn hq.le]

end Proportions

end Learning
