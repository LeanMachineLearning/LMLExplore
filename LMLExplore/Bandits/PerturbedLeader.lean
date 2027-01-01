/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SequentialLearning.Algorithm
public import LMLExplore.Probability.HasCondDistrib
public import LMLExplore.SequentialLearning.SumRewards
public import TauCeti.MeasureTheory.Measure.ProductKernel
import LeanMachineLearning.Online.Bandit.Concentration
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add

/-!
# Follow-the-perturbed-leader policies

A follow-the-perturbed-leader policy on a finite set of arms `α` computes, at every round `n`, a
probability law `F n (h, o) a` on a linearly ordered type `β` for every arm `a`, from the history
`h` of the first `n` rounds and the current observation `o`. It then samples independent
perturbations `θ a ∼ F n (h, o) a` and plays `argmax θ`, ties being broken by LML's `argmax`
[LS, Algorithm 24]. Thompson sampling with a prior that is independent over the arms is such a
policy, with `F n (h, o) a` the posterior law of the mean of arm `a`.

## Main definitions

* `LMLExplore.Bandits.perturbedLeaderKernel F hF hP`: the kernel `x ↦ (⊗ a, F x a).map argmax`,
  the law of the arm of maximal perturbation for independent perturbations of laws `F x a`.
* `LMLExplore.Bandits.perturbedLeaderAlgorithm F hF hP`: the algorithm whose policy at round `n`
  is `perturbedLeaderKernel (F n)`.

## Main statements

* `perturbedLeaderKernel_apply_singleton`: the probability of playing `a` is the probability that
  `a` is the `argmax` of independent perturbations.
* `measure_pi_argmax_eq_le_add`: for independent perturbations `θ b ∼ μ b`, every arm `b` and
  level `c`, `P(argmax θ = a) ≤ P(θ a ≥ c) + P(θ b < c)`, since the `argmax` has the largest
  perturbation.
* `mul_measure_pi_forall_le_le_mul`: the key inequality of the analysis of [LS, Theorem 36.2], a
  stronger form of [LS, (36.5)]: for independent perturbations `θ b ∼ μ b`, an arm `j`, a level `c`
  and `G = P(θ j > c)`, `G * P(∀ a, θ a ≤ c) ≤ (1 - G) * P(argmax θ = j)`.
* `measure_pi_forall_le_le_inv_sub_one_mul`: with `G_b = P(θ b > c)` and `G_j ≠ 0`,
  `P(∀ a, θ a ≤ c) ≤ (G_j⁻¹ - 1) P(argmax θ = j)`.
* `measure_pi_forall_le_le_rpow_mul_rpow_mul`: for arms `j` and `k` with `G_j ≠ 0` or `G_k ≠ 0`,
  `P(∀ a, θ a ≤ c)` is at most
  `(G_j⁻¹ - 1) ^ (1 / 2) (G_k⁻¹ - 1) ^ (1 / 2) (P(argmax θ = j) + P(argmax θ = k))`.
* `measure_argmax_eq_and_le_le`, `sum_measure_argmax_eq_and_le_le`: for every measure on the
  perturbations, `P(argmax θ = i, θ i ≤ c) ≤ P(∀ a, θ a ≤ c)`, and the sum of the left-hand sides
  over a finite set of arms `i` is still at most `P(∀ a, θ a ≤ c)`.
* `measure_pi_argmax_eq_le_add_ite_add`: for every threshold `δ`,
  `P(argmax θ = i) ≤ P(argmax θ = i, θ i ≤ c) + 𝟙{δ < G_i} P(argmax θ = i) + δ`.
* `measure_pi_argmax_eq_and_le_le_add_mul`: for levels `z` and `c` and arms `b ≠ i`,
  `P(argmax θ = i, θ i ≤ c)` is at most `P(argmax θ = i, θ i ≤ z)` plus
  `(G_b⁻¹ - 1) ^ (1 / 2) P(θ i > z) ^ (1 / 2) (P(argmax θ = b) + P(argmax θ = i))`.
* `measure_pi_argmax_eq_le_add_mul_add`: for levels `z` and `c` and every arm `a`,
  `P(argmax θ = b) ≤ P(θ b > c) + P(θ b > z) (P(argmax θ = b) + P(∀ a, θ a ≤ c)) + P(θ a ≤ z)`.

In the namespace `LMLExplore.Bandits.PerturbedLeader`, for a run of `perturbedLeaderAlgorithm`:
* `measure_preimage_inter_action_eq`: the run lemma in integral form, for a measurable set `s` of
  pasts and an arm `a`, `P(past ∈ s, A n = a) = ∫_{past ∈ s} (⊗ b, F n (past) b) {argmax = a} dP`;
* `measure_action_eq`: `P(A n = a) = E[(⊗ b, F n (past) b) {argmax = a}]`;
* `measure_preimage_inter_action_eq_zero`: if at every past in a measurable set `s` there are an
  arm `b` and a level `c` with `θ a < c ≤ θ b` almost surely, then `a` is almost surely not played
  while the past is in `s`;
* `lintegral_mul_measure_pi_argmax_eq`: the run lemma weighted by a function `W` of the past,
  `E[W(past) (⊗ b, F n (past) b) {argmax = a}] = E[𝟙{A n = a} W(past)]`;
* `measure_action_eq_le_lintegral_add`: with `G_i = P(θ i > c)` for the perturbation laws of round
  `t`, `P(A t = i) ≤ E[P(argmax θ = i, θ i ≤ c)] + P(A t = i, G_i > δ) + δ`;
* `lintegral_pullCount_le_sum_lintegral_add`: its sum over the rounds, with `δ = 1 / n`, a bound on
  `E[T_i(n)]`;
* `lintegral_pullCount_le_of_ae_ne_zero`: [LS, Theorem 36.2] along the run, against any
  environment: with `G_b(t) = P(θ b > c)` for the perturbation laws of round `t`, if `G_j(t) ≠ 0`
  almost surely, then `E[T_i(n)] ≤ 1 + E[∑_{t < n, A t = j} (G_j(t)⁻¹ - 1)] +
  ∑_{t < n} P(A t = i, G_i(t) > 1 / n)`.

The following statements are about a run against a stochastic bandit, for perturbation laws
`Φ a s x` that depend on the history only through the number of pulls `s` of the arm `a` and the sum
`x` of its rewards. Conjugate posterior updates, as in Thompson sampling with Gaussian or Beta
priors, have this form. Write `G_{a s} = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi c)` in the reward-stack
model `streamMeasure ν`.
* `sum_lintegral_mul_measure_pi_argmax_eq_add_le`: for arms `j ≠ k` and weights `g` and `g'`, the
  expectation of `∑_{t < n} g_j(t) g'_k(t) (P(argmax θ = j) + P(argmax θ = k))`, where `g_j(t)` and
  `g'_k(t)` are the weights at the numbers of pulls and sums of rewards of `j` and `k` before round
  `t`, is at most twice the product of the sums over `s < n` of their expectations in the
  reward-stack model;
* `sum_lintegral_measure_pi_forall_le_le`: for every arm `j`, the expected number of rounds `t < n`
  at which no perturbation exceeds `c` is at most `∑_{s < n} E[min (G_{j s}⁻¹ - 1) n]`;
* `sum_lintegral_measure_pi_forall_le_le_mul`: for arms `j ≠ k`, it is at most
  `2 (∑_{s < n} E[(G_{j s}⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[(G_{k s}⁻¹ - 1) ^ (1 / 2)])`;
* `sum_lintegral_measure_pi_argmax_eq_and_le_le_add_mul`: for arms `b ≠ i` and a level `z`, the
  expected number of rounds `t < n` at which `i` is played with a perturbation at most `c` is at
  most the same number for the level `z`, plus
  `2 (∑_{s < n} E[(G_{b s}⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[P(θ i > z) ^ (1 / 2)])`, where `θ i` has
  the perturbation law of `i` after `s` pulls;
* `lintegral_pullCount_le_sum_lintegral_add_sum`: for an arm `i`, `E[T_i(n)]` is at most
  `1 + ∑_{t < n} E[P(argmax θ = i, θ i ≤ c)] + ∑_{s < n} P(G_{i s} > 1 / n)`;
* `lintegral_pullCount_le`: [LS, Theorem 36.2] against a stochastic bandit,
  `E[T_i(n)] ≤ 1 + ∑_{s < n} E[min (G_{j s}⁻¹ - 1) n] + ∑_{s < n} P(G_{i s} > 1 / n)`. The
  truncation of the odds `G_{j s}⁻¹ - 1` at the horizon `n` is not in [LS];
* `lintegral_pullCount_le_mul`: for arms `i` and `j ≠ k`, `E[T_i(n)]` is at most
  `1 + 2 (∑_{s < n} E[(G_{j s}⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[(G_{k s}⁻¹ - 1) ^ (1 / 2)]) +
  ∑_{s < n} P(G_{i s} > 1 / n)`. This is not in [LS]; it is useful when the odds have an infinite
  expectation but their square roots do not;
* `lintegral_streamMeasure_le_sum_measure_pullCount_eq_add`: a bound in the other direction: the
  expected number of rounds `t < n` before which an arm `b` was pulled `k` times is at least the
  expectation of `G_{b k}⁻¹`, truncated at a level, up to error terms.

The conditional law of the action of round `n` given the past is
`(perturbedLeaderAlgorithm F …).policy n = perturbedLeaderKernel (F n) _ _`, by LML's
`IsAlgEnvSeq.hasCondDistrib_action` and `perturbedLeaderAlgorithm_policy`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 36.2.
-/

public section

open MeasureTheory ProbabilityTheory Learning Bandits
open scoped ENNReal

namespace LMLExplore.Bandits

variable {α β X : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [LinearOrder β]
  [MeasurableSpace β] [MeasurableEq β] [MeasurableSup₂ β] [MeasurableSpace X]
  {F : X → α → Measure β} {hF : ∀ a, Measurable fun x ↦ F x a}
  {hP : ∀ x a, IsProbabilityMeasure (F x a)}

/-- The perturbed-leader kernel: for every `x`, the law of `argmax θ` for independent perturbations
`θ a ∼ F x a`, that is, `x ↦ (Measure.pi (F x)).map argmax`. -/
noncomputable def perturbedLeaderKernel (F : X → α → Measure β)
    (hF : ∀ a, Measurable fun x ↦ F x a) (hP : ∀ x a, IsProbabilityMeasure (F x a)) :
    Kernel X α where
  toFun x := (Measure.pi (F x)).map argmax
  measurable' := by
    have h := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun a x ↦ (⟨F x a, hP x a⟩ : ProbabilityMeasure β)) fun a ↦ (hF a).subtype_mk
    -- `h` is stated for `(ProbabilityMeasure.pi _).toMeasure`, which is `Measure.pi (F x)` by
    -- `ProbabilityMeasure.toMeasure_pi` (proved by `rfl`)
    exact (Measure.measurable_map _ measurable_argmax).comp h

lemma perturbedLeaderKernel_apply (x : X) :
    perturbedLeaderKernel F hF hP x = (Measure.pi (F x)).map argmax := (rfl)

instance : IsMarkovKernel (perturbedLeaderKernel F hF hP) := by
  refine ⟨fun x ↦ ?_⟩
  have := hP x
  rw [perturbedLeaderKernel_apply]
  infer_instance

/-- The perturbed-leader kernel plays the arm `a` with the probability that `a` is the `argmax` of
independent perturbations of laws `F x b`. -/
lemma perturbedLeaderKernel_apply_singleton [MeasurableSingletonClass α] (x : X) (a : α) :
    perturbedLeaderKernel F hF hP x {a} = Measure.pi (F x) {θ | argmax θ = a} := by
  rw [perturbedLeaderKernel_apply, Measure.map_apply measurable_argmax (measurableSet_singleton a)]
  rfl

/-- If the laws `F x a` of independent perturbations depend measurably on `x`, then so does the
probability that `a` is their `argmax`. -/
lemma measurable_measure_pi_argmax_eq [MeasurableSingletonClass α]
    (hF : ∀ a, Measurable fun x ↦ F x a) (hP : ∀ x a, IsProbabilityMeasure (F x a)) (a : α) :
    Measurable fun x ↦ Measure.pi (F x) {θ | argmax θ = a} := by
  simpa only [perturbedLeaderKernel_apply_singleton] using
    (perturbedLeaderKernel F hF hP).measurable_coe (measurableSet_singleton a)

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- The `argmax` of independent perturbations `θ b ∼ μ b` has the largest perturbation: for every
arm `b` and every level `c`, `P(argmax θ = a) ≤ P(c ≤ θ a) + P(θ b < c)`. -/
lemma measure_pi_argmax_eq_le_add (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)]
    (a b : α) (c : β) :
    Measure.pi μ {θ | argmax θ = a} ≤ μ a (Set.Ici c) + μ b (Set.Iio c) := by
  rw [← Measure.pi_eval_preimage μ a, ← Measure.pi_eval_preimage μ b]
  have hsub : {θ : α → β | argmax θ = a} ⊆
      Function.eval a ⁻¹' Set.Ici c ∪ Function.eval b ⁻¹' Set.Iio c := by
    intro θ (hθ : argmax θ = a)
    have hba : θ b ≤ θ a := hθ ▸ isMaxOn_argmax θ (Set.mem_univ b)
    by_cases hc : c ≤ θ a
    · exact Or.inl hc
    · exact Or.inr (hba.trans_lt (not_le.mp hc))
  exact (measure_mono hsub).trans (measure_union_le _ _)

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- For independent perturbations `θ b ∼ μ b`, an arm `j` and a level `c`,
`P(θ j > c) ∏_{a ≠ j} P(θ a ≤ c) ≤ P(argmax θ = j)`. -/
lemma mul_prod_erase_le_measure_pi_argmax_eq [DecidableEq α] (μ : α → Measure β)
    [∀ a, IsProbabilityMeasure (μ a)] (j : α) (c : β) :
    μ j (Set.Ioi c) * ∏ a ∈ Finset.univ.erase j, μ a (Set.Iic c) ≤
      Measure.pi μ {θ | argmax θ = j} := by
  rw [← Measure.pi_setOf_lt_and_forall_ne_le μ j c fun _ ↦ c]
  refine measure_mono fun θ ⟨hj, hθ⟩ ↦ ?_
  by_contra hne
  exact ((hθ _ hne).trans_lt hj).not_ge (isMaxOn_argmax θ (Set.mem_univ j))

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- The key inequality of the analysis of follow-the-perturbed-leader, a stronger form of
[LS, (36.5)]: for an arm `j`, a level `c` and independent perturbations `θ b ∼ μ b`, with
`G = P(θ j > c)` the probability that the perturbation of `j` exceeds `c`,
`G * P(∀ a, θ a ≤ c) ≤ (1 - G) * P(argmax θ = j)`. In [LS], the event `∀ a, θ a ≤ c` is replaced by
the smaller event that `θ i ≤ c` is the largest perturbation, for an arm `i ≠ j`. -/
lemma mul_measure_pi_forall_le_le_mul (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)]
    (j : α) (c : β) :
    μ j (Set.Ioi c) * Measure.pi μ {θ | ∀ a, θ a ≤ c} ≤
      μ j (Set.Iic c) * Measure.pi μ {θ | argmax θ = j} := by
  classical
  rw [Measure.pi_setOf_forall_le μ fun _ ↦ c, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    mul_left_comm]
  gcongr
  exact mul_prod_erase_le_measure_pi_argmax_eq μ j c

omit [MeasurableEq β] [MeasurableSup₂ β] in
/-- The odds of the event `θ ≤ c`: with `G = P(θ > c) ≠ 0`, `(G⁻¹ - 1) G = P(θ ≤ c)`. -/
private lemma inv_measure_Ioi_sub_one_mul [TopologicalSpace β] [OrderClosedTopology β]
    [OpensMeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] {c : β}
    (hc : μ (Set.Ioi c) ≠ 0) :
    ((μ (Set.Ioi c))⁻¹ - 1) * μ (Set.Ioi c) = μ (Set.Iic c) := by
  have hG := measure_ne_top μ (Set.Ioi c)
  rw [ENNReal.sub_mul fun _ _ ↦ hG, ENNReal.inv_mul_cancel hc hG, one_mul, ← Set.compl_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi]

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- The key inequality `mul_measure_pi_forall_le_le_mul` in terms of odds: for an arm `j`, a level
`c` and independent perturbations `θ b ∼ μ b`, with `G = P(θ j > c) ≠ 0`,
`P(∀ a, θ a ≤ c) ≤ (G⁻¹ - 1) P(argmax θ = j)`. -/
lemma measure_pi_forall_le_le_inv_sub_one_mul [TopologicalSpace β] [OrderClosedTopology β]
    [OpensMeasurableSpace β] (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] {j : α} (c : β)
    (hj : μ j (Set.Ioi c) ≠ 0) :
    Measure.pi μ {θ | ∀ a, θ a ≤ c} ≤
      ((μ j (Set.Ioi c))⁻¹ - 1) * Measure.pi μ {θ | argmax θ = j} := by
  classical
  rw [Measure.pi_setOf_forall_le μ fun _ ↦ c, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← inv_measure_Ioi_sub_one_mul (μ j) hj, mul_assoc]
  gcongr
  exact mul_prod_erase_le_measure_pi_argmax_eq μ j c

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- **Comparison with two arms.** For arms `j` and `k`, a level `c` and independent perturbations
`θ b ∼ μ b`, with `G_b = P(θ b > c)` and `G_j`, `G_k` not both `0`, `P(∀ a, θ a ≤ c)` is at most the
geometric mean of the odds `G_j⁻¹ - 1` and `G_k⁻¹ - 1`, times
`P(argmax θ = j) + P(argmax θ = k)`. -/
lemma measure_pi_forall_le_le_rpow_mul_rpow_mul [TopologicalSpace β] [OrderClosedTopology β]
    [OpensMeasurableSpace β] (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] {j k : α}
    (c : β) (hjk : μ j (Set.Ioi c) ≠ 0 ∨ μ k (Set.Ioi c) ≠ 0) :
    Measure.pi μ {θ | ∀ a, θ a ≤ c} ≤
      ((μ j (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) * ((μ k (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) *
        (Measure.pi μ {θ | argmax θ = j} + Measure.pi μ {θ | argmax θ = k}) := by
  set x := Measure.pi μ {θ | ∀ a, θ a ≤ c}
  set p := Measure.pi μ {θ | argmax θ = j} + Measure.pi μ {θ | argmax θ = k} with hp
  have hle (l : α) (hl : Measure.pi μ {θ | argmax θ = l} ≤ p) (h0 : μ l (Set.Ioi c) ≠ 0) :
      x ≤ ((μ l (Set.Ioi c))⁻¹ - 1) * p :=
    (measure_pi_forall_le_le_inv_sub_one_mul μ c h0).trans (by gcongr)
  have hj : Measure.pi μ {θ | argmax θ = j} ≤ p := le_self_add
  have hk : Measure.pi μ {θ | argmax θ = k} ≤ p := le_add_self
  have hxp (hp0 : p = 0) : x = 0 := by
    rcases hjk with h | h
    · simpa [hp0] using hle j hj h
    · simpa [hp0] using hle k hk h
  -- the comparison with one arm `l`, also valid when `G_l = 0` since its odds are then infinite
  have hle' (l : α) (hl : Measure.pi μ {θ | argmax θ = l} ≤ p) :
      x ≤ ((μ l (Set.Ioi c))⁻¹ - 1) * p := by
    by_cases h0 : μ l (Set.Ioi c) = 0
    · by_cases hp0 : p = 0
      · simp [hxp hp0]
      · simp [h0, ENNReal.top_mul hp0]
    · exact hle l hl h0
  have hr : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hsq (y : ℝ≥0∞) : y ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ) = y := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hr hr]
    norm_num
  calc x = x ^ (2⁻¹ : ℝ) * x ^ (2⁻¹ : ℝ) := (hsq x).symm
    _ ≤ (((μ j (Set.Ioi c))⁻¹ - 1) * p) ^ (2⁻¹ : ℝ) *
          (((μ k (Set.Ioi c))⁻¹ - 1) * p) ^ (2⁻¹ : ℝ) := by
        gcongr
        · exact hle' j hj
        · exact hle' k hk
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.mul_rpow_of_nonneg _ _ hr,
          mul_mul_mul_comm, hsq]

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- If the largest perturbation is that of `i` and is at most `c`, then all of them are: for every
measure on the perturbations, `P(argmax θ = i, θ i ≤ c) ≤ P(∀ a, θ a ≤ c)`. -/
lemma measure_argmax_eq_and_le_le (μ : Measure (α → β)) (i : α) (c : β) :
    μ {θ | argmax θ = i ∧ θ i ≤ c} ≤ μ {θ | ∀ a, θ a ≤ c} := by
  refine measure_mono ?_
  rintro θ ⟨rfl, hc⟩ a
  exact (isMaxOn_argmax θ (Set.mem_univ a)).trans hc

/-- The sum over the arms `i` of `s` of the probabilities `P(argmax θ = i, θ i ≤ c)` is at most
`P(∀ a, θ a ≤ c)`, for every measure on the perturbations. -/
lemma sum_measure_argmax_eq_and_le_le [MeasurableSingletonClass α] [TopologicalSpace β]
    [OrderClosedTopology β] [OpensMeasurableSpace β] (μ : Measure (α → β)) (s : Finset α) (c : β) :
    ∑ i ∈ s, μ {θ | argmax θ = i ∧ θ i ≤ c} ≤ μ {θ | ∀ a, θ a ≤ c} := by
  rw [← measure_biUnion_finset]
  · refine measure_mono (Set.iUnion₂_subset ?_)
    rintro _ - θ ⟨rfl, hc⟩ a
    exact (isMaxOn_argmax θ (Set.mem_univ a)).trans hc
  · exact fun i _ j _ hij ↦ Set.disjoint_left.2 fun θ hi hj ↦ hij (hi.1.symm.trans hj.1)
  · exact fun i _ ↦ (measurable_argmax (measurableSet_singleton i)).inter
      (measurable_pi_apply i measurableSet_Iic)

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- For an arm `i`, a level `c`, a threshold `δ` and independent perturbations `θ b ∼ μ b`, with
`G_i = P(θ i > c)`,
`P(argmax θ = i) ≤ P(argmax θ = i, θ i ≤ c) + 𝟙{δ < G_i} P(argmax θ = i) + δ`. -/
lemma measure_pi_argmax_eq_le_add_ite_add (μ : α → Measure β)
    [∀ a, IsProbabilityMeasure (μ a)] (i : α) (c : β) (δ : ℝ≥0∞) :
    Measure.pi μ {θ | argmax θ = i} ≤ Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} +
      (if δ < μ i (Set.Ioi c) then Measure.pi μ {θ | argmax θ = i} else 0) + δ := by
  have hsplit : Measure.pi μ {θ | argmax θ = i} ≤ Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} +
      Measure.pi μ {θ | argmax θ = i ∧ c < θ i} :=
    (measure_mono fun θ hθ ↦ (le_or_gt (θ i) c).imp (⟨hθ, ·⟩) (⟨hθ, ·⟩)).trans
      (measure_union_le _ _)
  rw [add_assoc]
  refine hsplit.trans (add_le_add_right ?_ _)
  -- the event `θ i > c`, which has probability `G_i`
  split_ifs with hδ
  · exact le_add_right (measure_mono fun θ hθ ↦ hθ.1)
  · calc Measure.pi μ {θ | argmax θ = i ∧ c < θ i}
        ≤ Measure.pi μ (Function.eval i ⁻¹' Set.Ioi c) := measure_mono fun θ hθ ↦ hθ.2
      _ = μ i (Set.Ioi c) := Measure.pi_eval_preimage μ i _
      _ ≤ 0 + δ := by rw [zero_add]; exact not_lt.mp hδ

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- For arms `b ≠ i`, a level `c` and independent perturbations `θ a ∼ μ a`,
`P(θ b > c) ∏_{a ≠ i, b} P(θ a ≤ c) ≤ P(argmax θ = b) + P(argmax θ = i)`. -/
lemma mul_prod_erase_erase_le_measure_pi_argmax_eq_add [DecidableEq α] (μ : α → Measure β)
    [∀ a, IsProbabilityMeasure (μ a)] {b i : α} (hbi : b ≠ i) (c : β) :
    μ b (Set.Ioi c) * ∏ a ∈ (Finset.univ.erase i).erase b, μ a (Set.Iic c) ≤
      Measure.pi μ {θ | argmax θ = b} + Measure.pi μ {θ | argmax θ = i} := by
  have hpi : μ b (Set.Ioi c) * ∏ a ∈ (Finset.univ.erase i).erase b, μ a (Set.Iic c) =
      Measure.pi μ (Set.univ.pi fun a ↦
        if a = i then Set.univ else if a = b then Set.Ioi c else Set.Iic c) := by
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hbi, Finset.mem_univ b⟩)]
    simp only [↓reduceIte, measure_univ, one_mul, hbi]
    congr 1
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_erase] at ha
    simp [ha]
  rw [hpi]
  refine (measure_mono fun θ hθ ↦ ?_).trans (measure_union_le _ _)
  -- an `argmax` other than `b` and `i` would have a perturbation at most `c < θ b`
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hne
  have hb : c < θ b := by simpa [hbi] using hθ b (Set.mem_univ b)
  have hm : θ (argmax θ) ≤ c := by simpa [hne] using hθ (argmax θ) (Set.mem_univ _)
  exact (hm.trans_lt hb).not_ge (isMaxOn_argmax θ (Set.mem_univ b))

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- **Playing an arm whose perturbation lies between two levels.** For arms `b ≠ i`, levels `z` and
`c` and independent perturbations `θ a ∼ μ a`, with `G_i(z) = P(θ i > z)` and `G_b(c) = P(θ b > c)`,
`P(argmax θ = i, θ i ≤ c)` is at most `P(argmax θ = i, θ i ≤ z)` plus
`(G_b(c)⁻¹ - 1) ^ (1 / 2) G_i(z) ^ (1 / 2) (P(argmax θ = b) + P(argmax θ = i))`. -/
lemma measure_pi_argmax_eq_and_le_le_add_mul [TopologicalSpace β] [OrderClosedTopology β]
    [OpensMeasurableSpace β] (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] {b i : α}
    (hbi : b ≠ i) (z c : β) :
    Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} ≤ Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ z} +
      ((μ b (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) * μ i (Set.Ioi z) ^ (2⁻¹ : ℝ) *
        (Measure.pi μ {θ | argmax θ = b} + Measure.pi μ {θ | argmax θ = i}) := by
  classical
  set x := Measure.pi μ {θ | argmax θ = i ∧ z < θ i ∧ θ i ≤ c}
  set p := Measure.pi μ {θ | argmax θ = b} + Measure.pi μ {θ | argmax θ = i}
  have hsplit : Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} ≤
      Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ z} + x :=
    (measure_mono fun θ hθ ↦ (le_or_gt (θ i) z).imp (⟨hθ.1, ·⟩) (⟨hθ.1, ·, hθ.2⟩)).trans
      (measure_union_le _ _)
  refine hsplit.trans (add_le_add_right ?_ _)
  have hxp : x ≤ p := by
    refine (measure_mono ?_).trans (le_add_self (a := Measure.pi μ {θ | argmax θ = i}))
    exact fun θ hθ ↦ hθ.1
  have hxG : x ≤ μ i (Set.Ioi z) := by
    rw [← Measure.pi_eval_preimage μ i]
    exact measure_mono fun θ hθ ↦ hθ.2.1
  -- the bound with the product of `G_i(z)` and the odds of `b`
  have hle : x ≤ ((μ b (Set.Ioi c))⁻¹ - 1) * μ i (Set.Ioi z) * p := by
    rcases eq_or_ne (μ b (Set.Ioi c)) 0 with h0 | h0
    · rcases eq_or_ne p 0 with hp0 | hp0
      · exact (hxp.trans_eq hp0).trans zero_le
      rcases eq_or_ne (μ i (Set.Ioi z)) 0 with hG | hG
      · exact (hxG.trans_eq hG).trans zero_le
      · simp [h0, ENNReal.top_mul hG, ENNReal.top_mul hp0]
    calc x ≤ Measure.pi μ {θ | z < θ i ∧ ∀ a ≠ i, θ a ≤ c} := by
          refine measure_mono ?_
          rintro θ ⟨rfl, hz, hc⟩
          exact ⟨hz, fun a _ ↦ (isMaxOn_argmax θ (Set.mem_univ a)).trans hc⟩
      _ = μ i (Set.Ioi z) * (((μ b (Set.Ioi c))⁻¹ - 1) *
            (μ b (Set.Ioi c) * ∏ a ∈ (Finset.univ.erase i).erase b, μ a (Set.Iic c))) := by
          rw [Measure.pi_setOf_lt_and_forall_ne_le μ i z fun _ ↦ c,
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hbi, Finset.mem_univ b⟩),
            ← mul_assoc (_ - 1), inv_measure_Ioi_sub_one_mul (μ b) h0]
      _ ≤ μ i (Set.Ioi z) * (((μ b (Set.Ioi c))⁻¹ - 1) * p) := by
          gcongr
          exact mul_prod_erase_erase_le_measure_pi_argmax_eq_add μ hbi c
      _ = _ := by ring
  -- `min 1 u ≤ u ^ (1 / 2)`
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rcases le_total (((μ b (Set.Ioi c))⁻¹ - 1) * μ i (Set.Ioi z)) 1 with hu | hu
  · refine hle.trans (mul_le_mul_left ?_ _)
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge hu (show (2⁻¹ : ℝ) ≤ 1 by norm_num)
  · exact hxp.trans (le_mul_of_one_le_left' (ENNReal.one_le_rpow hu (by norm_num)))

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- An upper bound on the probability of playing an arm `b`, in terms of the probabilities
`G_b(c) = P(θ b > c)` and `G_b(z) = P(θ b > z)` that its perturbation exceeds two levels `c` and
`z`: for independent perturbations `θ a ∼ μ a` and every arm `a`,
`P(argmax θ = b) ≤ G_b(c) + G_b(z) (P(argmax θ = b) + P(∀ a, θ a ≤ c)) + P(θ a ≤ z)`.
The bound is useful for a small `z`, when `G_b(z)` is at most a constant times `G_b(c)`. -/
lemma measure_pi_argmax_eq_le_add_mul_add (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)]
    (a b : α) (z c : β) :
    Measure.pi μ {θ | argmax θ = b} ≤ μ b (Set.Ioi c) + μ b (Set.Ioi z) *
      (Measure.pi μ {θ | argmax θ = b} + Measure.pi μ {θ | ∀ a, θ a ≤ c}) + μ a (Set.Iic z) := by
  classical
  have hsub : {θ : α → β | argmax θ = b} ⊆ Function.eval b ⁻¹' Set.Ioi c ∪
      {θ | z < θ b ∧ ∀ d ≠ b, θ d ≤ c} ∪ Function.eval a ⁻¹' Set.Iic z := by
    intro θ (hθ : argmax θ = b)
    have hmax (d : α) : θ d ≤ θ b := hθ ▸ isMaxOn_argmax θ (Set.mem_univ d)
    rcases lt_or_ge c (θ b) with hc | hc
    · exact Or.inl (Or.inl hc)
    rcases lt_or_ge z (θ b) with hz | hz
    · exact Or.inl (Or.inr ⟨hz, fun d _ ↦ (hmax d).trans hc⟩)
    · exact Or.inr ((hmax a).trans hz)
  -- the others are at most `c` with probability at most `P(argmax θ = b) + P(∀ a, θ a ≤ c)`
  have hprod : ∏ a ∈ Finset.univ.erase b, μ a (Set.Iic c) ≤
      Measure.pi μ {θ | argmax θ = b} + Measure.pi μ {θ | ∀ a, θ a ≤ c} := by
    have h1 : 1 ≤ μ b (Set.Ioi c) + μ b (Set.Iic c) := by
      simpa using measure_univ_le_add_compl (μ := μ b) (Set.Ioi c)
    calc _ ≤ (μ b (Set.Ioi c) + μ b (Set.Iic c)) * ∏ a ∈ Finset.univ.erase b, μ a (Set.Iic c) :=
          le_mul_of_one_le_left' h1
      _ ≤ _ := by
          rw [add_mul, Measure.pi_setOf_forall_le μ fun _ ↦ c,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
          gcongr
          exact mul_prod_erase_le_measure_pi_argmax_eq μ b c
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact (Measure.pi_eval_preimage μ b _).le
  · rw [Measure.pi_setOf_lt_and_forall_ne_le μ b z fun _ ↦ c]
    gcongr
  · exact (Measure.pi_eval_preimage μ a _).le

variable {𝓞 𝓨 : Type*} [MeasurableSpace 𝓞] [MeasurableSpace 𝓨]
  {F : (n : ℕ) → Hist 𝓞 α 𝓨 n × 𝓞 → α → Measure β} {hF : ∀ n a, Measurable fun x ↦ F n x a}
  {hP : ∀ n x a, IsProbabilityMeasure (F n x a)}

/-- The follow-the-perturbed-leader algorithm [LS, Algorithm 24]: at round `n`, with history `h`
and observation `o`, it samples independent perturbations `θ a ∼ F n (h, o) a` and plays
`argmax θ`, an arm of maximal perturbation with ties broken by LML's `argmax`. -/
noncomputable def perturbedLeaderAlgorithm (F : (n : ℕ) → Hist 𝓞 α 𝓨 n × 𝓞 → α → Measure β)
    (hF : ∀ n a, Measurable fun x ↦ F n x a) (hP : ∀ n x a, IsProbabilityMeasure (F n x a)) :
    Algorithm 𝓞 α 𝓨 where
  policy n := perturbedLeaderKernel (F n) (hF n) (hP n)

@[simp]
lemma perturbedLeaderAlgorithm_policy (n : ℕ) :
    (perturbedLeaderAlgorithm F hF hP).policy n = perturbedLeaderKernel (F n) (hF n) (hP n) :=
  (rfl)

namespace PerturbedLeader

variable [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
  {env : Environment 𝓞 α 𝓨}

omit [IsFiniteMeasure P] in
/-- Along a run, the probability that `a` is the `argmax` of independent perturbations of the laws
of round `t` is a measurable function of the outcome. -/
private lemma measurable_measure_pi_argmax_eq_history
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (t : ℕ) (a : α) :
    Measurable fun ω ↦ Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = a} :=
  (measurable_measure_pi_argmax_eq (hF t) (hP t) a).comp
    ((h.measurable_history t).prodMk (h.measurable_obs t))

/-- The run lemma of a follow-the-perturbed-leader algorithm: for a measurable set `s` of pasts
(history and observation) of round `n` and an arm `a`, the probability that the past is in `s` and
`a` is played at round `n` is the integral over `s` of the probability that `a` is the `argmax` of
independent perturbations of laws `F n (past) b`. -/
lemma measure_preimage_inter_action_eq
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (n : ℕ)
    {s : Set (Hist 𝓞 α 𝓨 n × 𝓞)} (hs : MeasurableSet s) (a : α) :
    P ((fun ω ↦ (history O A Y n ω, O n ω)) ⁻¹' s ∩ A n ⁻¹' {a}) =
      ∫⁻ ω in (fun ω ↦ (history O A Y n ω, O n ω)) ⁻¹' s,
        Measure.pi (F n (history O A Y n ω, O n ω)) {θ | argmax θ = a} ∂P := by
  rw [(h.hasCondDistrib_action n).measure_preimage_inter_eq_setLIntegral hs
    (measurableSet_singleton a)]
  simp_rw [perturbedLeaderAlgorithm_policy, perturbedLeaderKernel_apply_singleton]

/-- Along a run of a follow-the-perturbed-leader algorithm, the probability of playing `a` at
round `n` is the expected probability that `a` is the `argmax` of independent perturbations of laws
`F n (past) b`. -/
lemma measure_action_eq (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (n : ℕ)
    (a : α) :
    P (A n ⁻¹' {a}) =
      ∫⁻ ω, Measure.pi (F n (history O A Y n ω, O n ω)) {θ | argmax θ = a} ∂P := by
  simpa using measure_preimage_inter_action_eq h n MeasurableSet.univ a

/-- Along a run of a follow-the-perturbed-leader algorithm, if for every past in a measurable set
`s` of pasts of round `n` there is an arm `b` and a level `c` such that the perturbation of `a` is
almost surely below `c` and that of `b` almost surely at least `c`, then `a` is almost surely not
played at round `n` while the past is in `s`. -/
lemma measure_preimage_inter_action_eq_zero
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (n : ℕ)
    {s : Set (Hist 𝓞 α 𝓨 n × 𝓞)} (hs : MeasurableSet s) (a : α)
    (hab : ∀ x ∈ s, ∃ b c, F n x a (Set.Ici c) = 0 ∧ F n x b (Set.Iio c) = 0) :
    P ((fun ω ↦ (history O A Y n ω, O n ω)) ⁻¹' s ∩ A n ⁻¹' {a}) = 0 := by
  have hX : Measurable fun ω ↦ (history O A Y n ω, O n ω) :=
    (h.measurable_history n).prodMk (h.measurable_obs n)
  rw [measure_preimage_inter_action_eq h n hs a,
    setLIntegral_congr_fun (hX hs) (g := fun _ ↦ 0) fun ω hω ↦ ?_]
  · simp
  obtain ⟨b, c, hac, hbc⟩ := hab _ hω
  have := hP n (history O A Y n ω, O n ω)
  have hle := measure_pi_argmax_eq_le_add (F n (history O A Y n ω, O n ω)) a b c
  rwa [hac, hbc, add_zero, nonpos_iff_eq_zero] at hle

/-- The run lemma of a follow-the-perturbed-leader algorithm, weighted by a measurable function `W`
of the past (history and observation) of round `n`: for an arm `a`,
`E[W(past) P(argmax θ = a)] = E[𝟙{A n = a} W(past)]`, for independent perturbations `θ b` of laws
`F n (past) b`. -/
lemma lintegral_mul_measure_pi_argmax_eq
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (n : ℕ)
    {W : Hist 𝓞 α 𝓨 n × 𝓞 → ℝ≥0∞} (hW : Measurable W) (a : α) :
    ∫⁻ ω, W (history O A Y n ω, O n ω) *
        Measure.pi (F n (history O A Y n ω, O n ω)) {θ | argmax θ = a} ∂P =
      ∫⁻ ω in A n ⁻¹' {a}, W (history O A Y n ω, O n ω) ∂P := by
  rw [← (h.hasCondDistrib_action n).lintegral_mul_apply_eq_setLIntegral_preimage hW
    (measurableSet_singleton a)]
  simp_rw [perturbedLeaderAlgorithm_policy, perturbedLeaderKernel_apply_singleton]

omit [IsFiniteMeasure P] in
/-- **The first per-round bound of the proof of [LS, Theorem 36.2]**, along a run of a
follow-the-perturbed-leader algorithm against any environment. For an arm `i`, a level `c`, a
threshold `δ` and a round `t`, let `G_i = P(θ i > c)` for the perturbation laws of round `t`. Then
`P(A t = i) ≤ E[P(argmax θ = i, θ i ≤ c)] + P(A t = i, G_i > δ) + δ`. -/
lemma measure_action_eq_le_lintegral_add [IsProbabilityMeasure P] [TopologicalSpace β]
    [OrderClosedTopology β] [OpensMeasurableSpace β]
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (i : α) (c : β) (δ : ℝ≥0∞)
    (t : ℕ) :
    P (A t ⁻¹' {i}) ≤
      ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = i ∧ θ i ≤ c} ∂P +
        P {ω | A t ω = i ∧ δ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} + δ := by
  set X : Ω → Hist 𝓞 α 𝓨 t × 𝓞 := fun ω ↦ (history O A Y t ω, O t ω)
  have hX : Measurable X := (h.measurable_history t).prodMk (h.measurable_obs t)
  set u : Set (Hist 𝓞 α 𝓨 t × 𝓞) := {x | δ < F t x i (Set.Ioi c)}
  have hu : MeasurableSet u :=
    measurableSet_lt measurable_const ((Measure.measurable_coe measurableSet_Ioi).comp (hF t i))
  -- the run lemma on the set of pasts at which `δ < G_i`
  have h₂ : ∫⁻ ω, (X ⁻¹' u).indicator (fun ω ↦ Measure.pi (F t (X ω)) {θ | argmax θ = i}) ω ∂P =
      P {ω | A t ω = i ∧ δ < F t (X ω) i (Set.Ioi c)} := by
    rw [lintegral_indicator (hX hu), ← measure_preimage_inter_action_eq h t hu i]
    congr 1 with ω
    simp [u, X, and_comm]
  calc P (A t ⁻¹' {i}) = ∫⁻ ω, Measure.pi (F t (X ω)) {θ | argmax θ = i} ∂P :=
        measure_action_eq h t i
    _ ≤ ∫⁻ ω, (Measure.pi (F t (X ω)) {θ | argmax θ = i ∧ θ i ≤ c} +
          (X ⁻¹' u).indicator (fun ω ↦ Measure.pi (F t (X ω)) {θ | argmax θ = i}) ω + δ) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have := hP t (X ω)
        refine (measure_pi_argmax_eq_le_add_ite_add (F t (X ω)) i c δ).trans_eq ?_
        simp [u, Set.indicator_apply]
    _ = _ := by
        have := hP t
        have hQ := (measurable_measure_pi_argmax_eq_history h t i).indicator (hX hu)
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hQ, h₂]
        simp [X]

omit [IsFiniteMeasure P] in
/-- **[LS, Theorem 36.2] before the comparison with an optimal arm.** For a run of a
follow-the-perturbed-leader algorithm against any environment, an arm `i`, a level `c` and a horizon
`n`, let `θ` be independent perturbations of the laws of round `t` and `G_i(t) = P(θ i > c)`. Then
`E[T_i(n)] ≤ 1 + ∑_{t < n} E[P(argmax θ = i, θ i ≤ c)] + ∑_{t < n} P(A t = i, G_i(t) > 1 / n)`. -/
lemma lintegral_pullCount_le_sum_lintegral_add [DecidableEq α] [IsProbabilityMeasure P]
    [TopologicalSpace β] [OrderClosedTopology β] [OpensMeasurableSpace β]
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (i : α) (c : β) (n : ℕ) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + ∑ t ∈ Finset.range n,
          ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = i ∧ θ i ≤ c} ∂P +
        ∑ t ∈ Finset.range n,
          P {ω | A t ω = i ∧ (n : ℝ≥0∞)⁻¹ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} := by
  -- sum the per-round bounds over the rounds: the terms `1 / n` add up to at most `1`
  calc ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P = ∑ t ∈ Finset.range n, P (A t ⁻¹' {i}) :=
        lintegral_pullCount_eq_sum h.measurable_action i n
    _ ≤ _ := Finset.sum_le_sum fun t _ ↦ measure_action_eq_le_lintegral_add h i c (n : ℝ≥0∞)⁻¹ t
    _ = n * (n : ℝ≥0∞)⁻¹ + ∑ t ∈ Finset.range n,
          ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = i ∧ θ i ≤ c} ∂P +
        ∑ t ∈ Finset.range n,
          P {ω | A t ω = i ∧ (n : ℝ≥0∞)⁻¹ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    _ ≤ _ := by
      gcongr
      exact ENNReal.mul_inv_le_one _

omit [IsFiniteMeasure P] in
/-- **[LS, Theorem 36.2], in terms of the perturbation laws along the run.** For a run of a
follow-the-perturbed-leader algorithm against any environment, arms `i` and `j`, a level `c` and a
horizon `n`, write `G_b(t) = P(θ b > c)` for the perturbation laws of round `t`. If `G_j(t) ≠ 0`
almost surely at every round `t < n`, then
`E[T_i(n)] ≤ 1 + E[∑_{t < n, A t = j} (G_j(t)⁻¹ - 1)] + ∑_{t < n} P(A t = i, G_i(t) > 1 / n)`. -/
theorem lintegral_pullCount_le_of_ae_ne_zero [DecidableEq α] [IsProbabilityMeasure P]
    [TopologicalSpace β] [OrderClosedTopology β] [OpensMeasurableSpace β]
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (i : α) {j : α} (c : β)
    (n : ℕ) (hj : ∀ t < n, ∀ᵐ ω ∂P, F t (history O A Y t ω, O t ω) j (Set.Ioi c) ≠ 0) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + ∑ t ∈ Finset.range n,
          ∫⁻ ω in A t ⁻¹' {j}, (F t (history O A Y t ω, O t ω) j (Set.Ioi c))⁻¹ - 1 ∂P +
        ∑ t ∈ Finset.range n,
          P {ω | A t ω = i ∧ (n : ℝ≥0∞)⁻¹ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} := by
  refine (lintegral_pullCount_le_sum_lintegral_add h i c n).trans ?_
  refine add_le_add_left (add_le_add_right (Finset.sum_le_sum fun t ht ↦ ?_) _) _
  rw [← lintegral_mul_measure_pi_argmax_eq h t (W := fun x ↦ (F t x j (Set.Ioi c))⁻¹ - 1)
    (((Measure.measurable_coe measurableSet_Ioi).comp (hF t j)).inv.sub_const 1)]
  refine lintegral_mono_ae ?_
  filter_upwards [hj t (Finset.mem_range.1 ht)] with ω hω
  have := hP t (history O A Y t ω, O t ω)
  exact (measure_argmax_eq_and_le_le _ i c).trans (measure_pi_forall_le_le_inv_sub_one_mul _ c hω)

omit [MeasurableEq β] [MeasurableSup₂ β] in
/-- The probability that a perturbation of law `Φ s y` exceeds a level is a measurable function of
`(s, y)`. -/
private lemma measurable_apply_Ioi [TopologicalSpace β] [OrderClosedTopology β]
    [OpensMeasurableSpace β] {Φ : ℕ → ℝ → Measure β} (hΦ : ∀ s, Measurable (Φ s)) (c : β) :
    Measurable fun q : ℕ × ℝ ↦ Φ q.1 q.2 (Set.Ioi c) :=
  measurable_from_prod_countable_right fun s ↦
    (Measure.measurable_coe measurableSet_Ioi).comp (hΦ s)

omit [Fintype α] [Nonempty α] [LinearOrder β] [MeasurableEq β] [MeasurableSup₂ β]
  [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- If the perturbation law of `a` is a function `Φ a` of the number of pulls and of the sum of the
rewards of `a` in the history, then along a run it is `Φ a` at `pullCount` and `sumRewards`. -/
private lemma apply_history_eq [DecidableEq α] {O : ℕ → Ω → Unit} {Y : ℕ → Ω → ℝ}
    {F : (n : ℕ) → Hist Unit α ℝ n × Unit → α → Measure β}
    {Φ : α → ℕ → ℝ → Measure β}
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a)) (t : ℕ) (ω : Ω)
    (a : α) : F t (history O A Y t ω, O t ω) a =
      Φ a (pullCount A a t ω) (sumRewards A Y a t ω) := by
  rw [hFΦ, pullCount_eq_pullCount' (O := O) (R' := Y), sumRewards_eq_sumRewards' (O := O)]

section Bandit

variable [DecidableEq α] [IsProbabilityMeasure P] [TopologicalSpace β] [OrderClosedTopology β]
  [OpensMeasurableSpace β] {ν : Kernel α ℝ} [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {Y : ℕ → Ω → ℝ}
  {F : (n : ℕ) → Hist Unit α ℝ n × Unit → α → Measure β} {hF : ∀ n a, Measurable fun x ↦ F n x a}
  {hP : ∀ n x a, IsProbabilityMeasure (F n x a)}

omit [IsFiniteMeasure P] [IsMarkovKernel ν] [TopologicalSpace β] [OrderClosedTopology β]
  [OpensMeasurableSpace β] in
/-- The weighted run lemma `lintegral_mul_measure_pi_argmax_eq`, for a weight that is a measurable
function `G` of the numbers of pulls of the arms and of the sums of their rewards. -/
lemma lintegral_comp_pullCount_sumRewards_mul_measure_pi_argmax_eq {env : Environment Unit α ℝ}
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (t : ℕ)
    {G : (α → ℕ × ℝ) → ℝ≥0∞} (hG : Measurable G) (a : α) :
    ∫⁻ ω, G (fun b ↦ (pullCount A b t ω, sumRewards A Y b t ω)) *
        Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = a} ∂P =
      ∫⁻ ω in A t ⁻¹' {a}, G (fun b ↦ (pullCount A b t ω, sumRewards A Y b t ω)) ∂P := by
  have hm : Measurable fun x : Hist Unit α ℝ t × Unit ↦
      fun b ↦ (pullCount' t x.1 b, sumRewards' t x.1 b) :=
    .of_eval fun b ↦ ((measurable_pullCount' t b).comp measurable_fst).prodMk
      ((measurable_sumRewards' t b).comp measurable_fst)
  have hrun := lintegral_mul_measure_pi_argmax_eq h t (hG.comp hm) a
  simpa only [Function.comp_apply, ← pullCount_eq_pullCount', ← sumRewards_eq_sumRewards']
    using hrun

omit [IsFiniteMeasure P] [TopologicalSpace β] [OrderClosedTopology β] [OpensMeasurableSpace β] in
/-- **Weighted rounds at which one of two arms is played.** In a run of a
follow-the-perturbed-leader algorithm against the stochastic bandit `Environment.bandit ν`, for
arms `j ≠ k`, a horizon `n` and measurable weights `g` and `g'`, functions of the number of pulls
of an arm and of the sum of its rewards, the sum over the rounds `t < n` of the expectations of
`g (T_j(t), S_j(t)) g' (T_k(t), S_k(t)) (P(argmax θ = j) + P(argmax θ = k))`, for independent
perturbations `θ` of the laws of round `t`, is at most
`2 (∑_{s < n} E[g (s, S_{j s})]) (∑_{s < n} E[g' (s, S_{k s})])`, where
`S_{a s} = X₀ a + ⋯ + X_{s-1} a` in the reward-stack model `streamMeasure ν`. -/
lemma sum_lintegral_mul_measure_pi_argmax_eq_add_le
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    {j k : α} (hjk : j ≠ k) (n : ℕ) {g g' : ℕ → ℝ → ℝ≥0∞}
    (hg : Measurable fun q : ℕ × ℝ ↦ g q.1 q.2) (hg' : Measurable fun q : ℕ × ℝ ↦ g' q.1 q.2) :
    ∑ t ∈ Finset.range n, ∫⁻ ω,
        g (pullCount A j t ω) (sumRewards A Y j t ω) *
          g' (pullCount A k t ω) (sumRewards A Y k t ω) *
            (Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = j} +
              Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = k}) ∂P ≤
      2 * ((∑ s ∈ Finset.range n, ∫⁻ x, g s (∑ m ∈ Finset.range s, x m j) ∂(streamMeasure ν)) *
        ∑ s ∈ Finset.range n, ∫⁻ x, g' s (∑ m ∈ Finset.range s, x m k) ∂(streamMeasure ν)) := by
  -- the product of the weights, a function of the numbers of pulls and sums of rewards
  set G : (α → ℕ × ℝ) → ℝ≥0∞ := fun q ↦ g (q j).1 (q j).2 * g' (q k).1 (q k).2
  have hG : Measurable G :=
    (hg.comp (measurable_pi_apply j)).mul (hg'.comp (measurable_pi_apply k))
  have hround (t : ℕ) : ∫⁻ ω, g (pullCount A j t ω) (sumRewards A Y j t ω) *
        g' (pullCount A k t ω) (sumRewards A Y k t ω) *
          (Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = j} +
            Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = k}) ∂P =
      ∫⁻ ω in A t ⁻¹' {j}, g (pullCount A j t ω) (sumRewards A Y j t ω) *
          g' (pullCount A k t ω) (sumRewards A Y k t ω) ∂P +
        ∫⁻ ω in A t ⁻¹' {k}, g' (pullCount A k t ω) (sumRewards A Y k t ω) *
          g (pullCount A j t ω) (sumRewards A Y j t ω) ∂P := by
    set q : Ω → α → ℕ × ℝ := fun ω b ↦ (pullCount A b t ω, sumRewards A Y b t ω)
    have hrun (a : α) := lintegral_comp_pullCount_sumRewards_mul_measure_pi_argmax_eq h t hG a
    have hm : Measurable q := .of_eval fun b ↦
      (measurable_pullCount h.measurable_action b t).prodMk
        (measurable_sumRewards h.measurable_action h.measurable_feedback b t)
    have hGκ : Measurable fun ω ↦
        G (q ω) * Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = j} :=
      (hG.comp hm).mul (measurable_measure_pi_argmax_eq_history h t j)
    simp_rw [mul_add]
    rw [lintegral_add_left hGκ, hrun, hrun]
    simp only [G, mul_comm (g' _ _)]
  simp_rw [hround, Finset.sum_add_distrib]
  -- the rewards of `j` and `k` are independent in the reward-stack model
  refine (add_le_add (sum_setLIntegral_action_eq_mul_pullCount_sumRewards_le h hjk n hg hg')
    (sum_setLIntegral_action_eq_mul_pullCount_sumRewards_le h hjk.symm n hg' hg)).trans_eq ?_
  ring

omit [IsFiniteMeasure P] in
/-- **The rounds at which no perturbation exceeds a level, compared with one arm.** Consider a run
of a follow-the-perturbed-leader algorithm against the stochastic bandit `Environment.bandit ν`,
whose perturbation law of each arm `a` depends on the history only through the number of pulls `s`
of `a` and the sum `x` of its rewards, as `Φ a s x`. For an arm `j`, a level `c` and a horizon `n`,
write `G_{j s} = Φ j s (X₀ j + ⋯ + X_{s-1} j) (Ioi c)` in the reward-stack model `streamMeasure ν`,
where `X_k j` is the `(k + 1)`-th reward of arm `j`. The expected number of rounds `t < n` at which
no perturbation exceeds `c` is at most `∑_{s < n} E[min (G_{j s}⁻¹ - 1) n]`. -/
theorem sum_lintegral_measure_pi_forall_le_le
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    (j : α) (c : β) (n : ℕ) :
    ∑ t ∈ Finset.range n,
        ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | ∀ a, θ a ≤ c} ∂P ≤
      ∑ s ∈ Finset.range n, ∫⁻ x,
        min ((Φ j s (∑ k ∈ Finset.range s, x k j) (Set.Ioi c))⁻¹ - 1) n ∂(streamMeasure ν) := by
  -- along the run, the perturbation law of `a` is `Φ a` at the pull count and sum of rewards of `a`
  have hF_run := apply_history_eq (O := O) (A := A) (Y := Y) hFΦ
  -- the odds of `j` after `s` pulls with sum of rewards `y`, and the same odds where at most `n`
  set w : ℕ → ℝ → ℝ≥0∞ := fun s y ↦ (Φ j s y (Set.Ioi c))⁻¹ - 1
  have hw : Measurable fun q : ℕ × ℝ ↦ w q.1 q.2 :=
    (measurable_apply_Ioi (hΦ j) c).inv.sub_const 1
  set W : ℕ → ℝ → ℝ≥0∞ := fun s ↦ {y | w s y ≤ n}.indicator (w s)
  have hW : Measurable fun q : ℕ × ℝ ↦ W q.1 q.2 :=
    hw.indicator (measurableSet_le hw measurable_const)
  -- Step 1: the comparison with `j` on the pasts at which the odds of `j` are at most `n`
  have hround (t : ℕ) :
      ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | ∀ a, θ a ≤ c} ∂P ≤
        ∫⁻ ω in A t ⁻¹' {j}, W (pullCount A j t ω) (sumRewards A Y j t ω) ∂P +
          P {ω | (n : ℝ≥0∞) < w (pullCount A j t ω) (sumRewards A Y j t ω)} := by
    have hE : MeasurableSet {ω | (n : ℝ≥0∞) < w (pullCount A j t ω) (sumRewards A Y j t ω)} :=
      measurableSet_lt measurable_const (hw.comp
        ((measurable_pullCount h.measurable_action j t).prodMk
          (measurable_sumRewards h.measurable_action h.measurable_feedback j t)))
    have hrun := lintegral_comp_pullCount_sumRewards_mul_measure_pi_argmax_eq h t
      (G := fun q ↦ W (q j).1 (q j).2) (hW.comp (measurable_pi_apply j)) j
    rw [← hrun, ← lintegral_indicator_one hE, ← lintegral_add_right _
      (measurable_one.indicator hE)]
    refine lintegral_mono fun ω ↦ ?_
    have := hP t (history O A Y t ω, O t ω)
    by_cases hω : w (pullCount A j t ω) (sumRewards A Y j t ω) ≤ n
    · have h0 : F t (history O A Y t ω, O t ω) j (Set.Ioi c) ≠ 0 := by
        intro h0
        rw [hF_run] at h0
        simp [w, h0] at hω
      refine (measure_pi_forall_le_le_inv_sub_one_mul _ c h0).trans (le_add_right ?_)
      have hW' : W (pullCount A j t ω) (sumRewards A Y j t ω) =
          w (pullCount A j t ω) (sumRewards A Y j t ω) :=
        Set.indicator_of_mem (s := {y | w (pullCount A j t ω) y ≤ n}) hω _
      simp only [hW', w, hF_run, le_refl]
    · refine prob_le_one.trans (le_add_left ?_)
      simp [not_le.1 hω]
  -- Step 2: the odds exceed `n` at a round `t < n` with at most the sum over `s < n` of the
  -- probabilities that they do after `s` pulls
  have hlarge (t : ℕ) (ht : t < n) :
      P {ω | (n : ℝ≥0∞) < w (pullCount A j t ω) (sumRewards A Y j t ω)} ≤
        ∑ s ∈ Finset.range n,
          streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)} :=
    (Bandits.prob_pullCount_prod_sumRewards_mem_le h j t
      (measurableSet_lt measurable_const hw)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 ht))
  -- Step 3: the truncated odds are the odds at most `n`, plus `n` where they exceed it
  have hmin (s : ℕ) : ∫⁻ x, W s (∑ k ∈ Finset.range s, x k j) ∂(streamMeasure ν) +
      n * streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)} =
        ∫⁻ x, min (w s (∑ k ∈ Finset.range s, x k j)) n ∂(streamMeasure ν) := by
    have hm : Measurable fun x : ℕ → α → ℝ ↦ (s, ∑ k ∈ Finset.range s, x k j) := by fun_prop
    have hws : Measurable fun x : ℕ → α → ℝ ↦ w s (∑ k ∈ Finset.range s, x k j) := hw.comp hm
    rw [lintegral_min_const_eq_add hws,
      ← lintegral_indicator (measurableSet_le hws measurable_const)]
    simp only [W, Set.indicator_apply, Set.mem_ofPred_eq]
  calc _ ≤ ∑ t ∈ Finset.range n,
          (∫⁻ ω in A t ⁻¹' {j}, W (pullCount A j t ω) (sumRewards A Y j t ω) ∂P +
            ∑ s ∈ Finset.range n,
              streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)}) :=
        Finset.sum_le_sum fun t ht ↦ (hround t).trans
          (add_le_add_right (hlarge t (Finset.mem_range.1 ht)) _)
    _ ≤ ∑ s ∈ Finset.range n, (∫⁻ x, W s (∑ k ∈ Finset.range s, x k j) ∂(streamMeasure ν) +
          n * streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)}) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
        exact add_le_add_left
          (sum_setLIntegral_action_eq_pullCount_sumRewards_le h j n hW) _
    _ = _ := by simp_rw [hmin, w]

omit [IsFiniteMeasure P] in
/-- **The rounds at which no perturbation exceeds a level, compared with two arms.** In the setting
of `sum_lintegral_measure_pi_forall_le_le`, for arms `j ≠ k`, a level `c` and a horizon `n`, with
`G_{a s} = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi c)`, the expected number of rounds `t < n` at which no
perturbation exceeds `c` is at most
`2 (∑_{s < n} E[(G_{j s}⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[(G_{k s}⁻¹ - 1) ^ (1 / 2)])`. -/
theorem sum_lintegral_measure_pi_forall_le_le_mul
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    {j k : α} (hjk : j ≠ k) (c : β) (n : ℕ) :
    ∑ t ∈ Finset.range n,
        ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | ∀ a, θ a ≤ c} ∂P ≤
      2 * ((∑ s ∈ Finset.range n, ∫⁻ x,
            ((Φ j s (∑ m ∈ Finset.range s, x m j) (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
              ∂(streamMeasure ν)) *
          ∑ s ∈ Finset.range n, ∫⁻ x,
            ((Φ k s (∑ m ∈ Finset.range s, x m k) (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
              ∂(streamMeasure ν)) := by
  -- along the run, the perturbation law of `a` is `Φ a` at the pull count and sum of rewards of `a`
  have hF_run := apply_history_eq (O := O) (A := A) (Y := Y) hFΦ
  -- the square root of the odds of `a` after `s` pulls with sum of rewards `y`
  set w : α → ℕ → ℝ → ℝ≥0∞ := fun a s y ↦ ((Φ a s y (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
  have hw (a : α) : Measurable fun q : ℕ × ℝ ↦ w a q.1 q.2 :=
    ((measurable_apply_Ioi (hΦ a) c).inv.sub_const 1).pow_const _
  set S : α → ℝ≥0∞ := fun a ↦
    ∑ s ∈ Finset.range n, ∫⁻ x, w a s (∑ m ∈ Finset.range s, x m a) ∂(streamMeasure ν)
  -- Step 1: if `S a` is finite, then almost surely `G_a ≠ 0` at every round `t < n`
  have hzero (a : α) (ha : S a ≠ ∞) :
      ∀ᵐ ω ∂P, ∀ t < n, Φ a (pullCount A a t ω) (sumRewards A Y a t ω) (Set.Ioi c) ≠ 0 := by
    have hstream : ∀ᵐ x ∂streamMeasure ν, ∀ s < n,
        Φ a s (∑ m ∈ Finset.range s, x m a) (Set.Ioi c) ≠ 0 := by
      refine ae_all_iff.2 fun s ↦ ?_
      by_cases hs : s < n
      · have hm : Measurable fun x : ℕ → α → ℝ ↦ w a s (∑ m ∈ Finset.range s, x m a) :=
          (hw a).comp (g := fun q : ℕ × ℝ ↦ w a q.1 q.2)
            (f := fun x : ℕ → α → ℝ ↦ (s, ∑ m ∈ Finset.range s, x m a)) (by fun_prop)
        filter_upwards [ae_lt_top hm (ENNReal.sum_ne_top.1 ha s (Finset.mem_range.2 hs))]
          with x hx _ h0
        simp [w, h0] at hx
      · exact .of_forall fun _ hs' ↦ absurd hs' hs
    have h_le := measure_exists_lt_pullCount_sumRewards_le h a n fun s y ↦ Φ a s y (Set.Ioi c) = 0
    have h_null : P {ω | ∃ t < n,
        Φ a (pullCount A a t ω) (sumRewards A Y a t ω) (Set.Ioi c) = 0} = 0 :=
      nonpos_iff_eq_zero.1 (h_le.trans_eq (by simpa [ae_iff] using hstream))
    simpa [ae_iff] using h_null
  suffices hS : ∑ t ∈ Finset.range n, ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω))
      {θ | ∀ a, θ a ≤ c} ∂P ≤ 2 * (S j * S k) from hS
  rcases eq_or_ne (S j * S k) ∞ with htop | htop
  · simp [htop]
  have hfin : S j ≠ ∞ ∨ S k ≠ ∞ := by
    by_contra! hcon
    simp [hcon] at htop
  -- Step 2: the comparison with `j` and `k` at every round, summed over the rounds
  refine (Finset.sum_le_sum fun t ht ↦ lintegral_mono_ae ?_).trans
    (sum_lintegral_mul_measure_pi_argmax_eq_add_le h hjk n (hw j) (hw k))
  have h0 : ∀ᵐ ω ∂P, Φ j (pullCount A j t ω) (sumRewards A Y j t ω) (Set.Ioi c) ≠ 0 ∨
      Φ k (pullCount A k t ω) (sumRewards A Y k t ω) (Set.Ioi c) ≠ 0 := by
    rcases hfin with hS | hS
    · filter_upwards [hzero j hS] with ω hω using Or.inl (hω t (Finset.mem_range.1 ht))
    · filter_upwards [hzero k hS] with ω hω using Or.inr (hω t (Finset.mem_range.1 ht))
  filter_upwards [h0] with ω hω
  have := hP t (history O A Y t ω, O t ω)
  rw [← hF_run, ← hF_run] at hω
  simpa only [hF_run] using measure_pi_forall_le_le_rpow_mul_rpow_mul _ c hω

omit [IsFiniteMeasure P] in
/-- **The rounds at which an arm is played with a perturbation between two levels.** In the setting
of `sum_lintegral_measure_pi_forall_le_le`, for arms `b ≠ i`, levels `z` and `c` and a horizon `n`,
the expected number of rounds `t < n` at which `i` is played with a perturbation at most `c` is at
most the expected number of those at which it is played with a perturbation at most `z`, plus
`2 (∑_{s < n} E[(G_{b s}(c)⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[G_{i s}(z) ^ (1 / 2)])`, where
`G_{a s}(y) = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi y)`. -/
theorem sum_lintegral_measure_pi_argmax_eq_and_le_le_add_mul
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    {b i : α} (hbi : b ≠ i) (z c : β) (n : ℕ) :
    ∑ t ∈ Finset.range n,
        ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = i ∧ θ i ≤ c} ∂P ≤
      ∑ t ∈ Finset.range n,
          ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = i ∧ θ i ≤ z} ∂P +
        2 * ((∑ s ∈ Finset.range n, ∫⁻ x,
            ((Φ b s (∑ m ∈ Finset.range s, x m b) (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
              ∂(streamMeasure ν)) *
          ∑ s ∈ Finset.range n, ∫⁻ x,
            Φ i s (∑ m ∈ Finset.range s, x m i) (Set.Ioi z) ^ (2⁻¹ : ℝ) ∂(streamMeasure ν)) := by
  have hF_run := apply_history_eq (O := O) (A := A) (Y := Y) hFΦ
  -- the two weights, as functions of the number of pulls and of the sum of the rewards
  set g : ℕ → ℝ → ℝ≥0∞ := fun s y ↦ ((Φ b s y (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
  set g' : ℕ → ℝ → ℝ≥0∞ := fun s y ↦ Φ i s y (Set.Ioi z) ^ (2⁻¹ : ℝ)
  have hg : Measurable fun q : ℕ × ℝ ↦ g q.1 q.2 :=
    ((measurable_apply_Ioi (hΦ b) c).inv.sub_const 1).pow_const _
  have hg' : Measurable fun q : ℕ × ℝ ↦ g' q.1 q.2 :=
    (measurable_apply_Ioi (hΦ i) z).pow_const _
  have hsum := sum_lintegral_mul_measure_pi_argmax_eq_add_le h hbi n hg hg'
  grw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hm (a : α) : Measurable fun ω ↦ (pullCount A a t ω, sumRewards A Y a t ω) :=
    (measurable_pullCount h.measurable_action a t).prodMk
      (measurable_sumRewards h.measurable_action h.measurable_feedback a t)
  have hκ := measurable_measure_pi_argmax_eq_history h t
  have hgg' : Measurable fun ω ↦ g (pullCount A b t ω) (sumRewards A Y b t ω) *
      g' (pullCount A i t ω) (sumRewards A Y i t ω) :=
    (hg.comp (hm b)).mul (hg'.comp (hm i))
  refine le_of_le_of_eq (lintegral_mono fun ω ↦ ?_)
    (lintegral_add_right _ (hgg'.mul ((hκ b).add (hκ i))))
  have := hP t (history O A Y t ω, O t ω)
  refine (measure_pi_argmax_eq_and_le_le_add_mul _ hbi z c).trans_eq ?_
  simp only [g, g', hF_run]

omit [IsFiniteMeasure P] in
/-- [LS, Theorem 36.2] against a stochastic bandit, before the comparison with other arms: in the
setting of `sum_lintegral_measure_pi_forall_le_le`, for an arm `i`, `E[T_i(n)]` is at most
`1 + ∑_{t < n} E[P(argmax θ = i, θ i ≤ c)] + ∑_{s < n} P(G_{i s} > 1 / n)`. -/
lemma lintegral_pullCount_le_sum_lintegral_add_sum
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    (i : α) (c : β) (n : ℕ) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + ∑ t ∈ Finset.range n,
          ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = i ∧ θ i ≤ c} ∂P +
        ∑ s ∈ Finset.range n,
          streamMeasure ν {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ k ∈ Finset.range s, x k i) (Set.Ioi c)} := by
  refine (lintegral_pullCount_le_sum_lintegral_add h i c n).trans (add_le_add_right ?_ _)
  simp only [apply_history_eq (O := O) (A := A) (Y := Y) hFΦ]
  exact sum_measure_action_eq_and_pullCount_sumRewards_le h i n
    (p := fun s y ↦ (n : ℝ≥0∞)⁻¹ < Φ i s y (Set.Ioi c))
    (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_apply_Ioi (hΦ i) c)))

omit [IsFiniteMeasure P] in
/-- **[LS, Theorem 36.2], with odds truncated at the horizon.** Consider a run of a
follow-the-perturbed-leader algorithm against the stochastic bandit `Environment.bandit ν`, whose
perturbation law of each arm `a` depends on the history only through the number of pulls `s` of `a`
and the sum `x` of its rewards, as `Φ a s x`. For arms `i` and `j`, a level `c` and a horizon `n`,
write `G_{a s} = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi c)` in the reward-stack model `streamMeasure ν`,
where `X_k a` is the `(k + 1)`-th reward of arm `a`. Then
`E[T_i(n)] ≤ 1 + ∑_{s < n} E[min (G_{j s}⁻¹ - 1) n] + ∑_{s < n} P(G_{i s} > 1 / n)`.

[LS] takes `j` optimal and `c = μ_j - ε`, and does not truncate the odds `G_{j s}⁻¹ - 1`; the
inequality holds for all arms `i` and `j` and all levels `c`. The truncation expresses that the arm
`j` has a given number of pulls during at most `n` rounds. It matters when `G_{j s}⁻¹` is not
integrable. -/
theorem lintegral_pullCount_le
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    (i j : α) (c : β) (n : ℕ) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + ∑ s ∈ Finset.range n,
          ∫⁻ x, min ((Φ j s (∑ k ∈ Finset.range s, x k j) (Set.Ioi c))⁻¹ - 1) n
            ∂(streamMeasure ν) +
        ∑ s ∈ Finset.range n,
          streamMeasure ν {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ k ∈ Finset.range s, x k i) (Set.Ioi c)} := by
  refine (lintegral_pullCount_le_sum_lintegral_add_sum h Φ hΦ hFΦ i c n).trans ?_
  refine add_le_add_left (add_le_add_right ((Finset.sum_le_sum fun t _ ↦ lintegral_mono fun ω ↦
    measure_argmax_eq_and_le_le _ i c).trans ?_) _) _
  exact sum_lintegral_measure_pi_forall_le_le h Φ hΦ hFΦ j c n

omit [IsFiniteMeasure P] in
/-- **[LS, Theorem 36.2] for the comparison with two arms.** Consider a run of a
follow-the-perturbed-leader algorithm against the stochastic bandit `Environment.bandit ν`, whose
perturbation law of each arm `a` depends on the history only through the number of pulls `s` of `a`
and the sum `x` of its rewards, as `Φ a s x`. For arms `i` and `j ≠ k`, a level `c` and a
horizon `n`, write `G_{a s} = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi c)` in the reward-stack model
`streamMeasure ν`, where `X_k a` is the `(k + 1)`-th reward of arm `a`. Then `E[T_i(n)]` is at most
`1 + 2 (∑_{s < n} E[(G_{j s}⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[(G_{k s}⁻¹ - 1) ^ (1 / 2)])
+ ∑_{s < n} P(G_{i s} > 1 / n)`.

This bound is useful when `G_{j s}⁻¹` and `G_{k s}⁻¹` are not integrable while their square roots
are. -/
theorem lintegral_pullCount_le_mul
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    (i : α) {j k : α} (hjk : j ≠ k) (c : β) (n : ℕ) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + 2 * ((∑ s ∈ Finset.range n, ∫⁻ x,
            ((Φ j s (∑ m ∈ Finset.range s, x m j) (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
              ∂(streamMeasure ν)) *
          ∑ s ∈ Finset.range n, ∫⁻ x,
            ((Φ k s (∑ m ∈ Finset.range s, x m k) (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
              ∂(streamMeasure ν)) +
        ∑ s ∈ Finset.range n,
          streamMeasure ν {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ m ∈ Finset.range s, x m i) (Set.Ioi c)} := by
  refine (lintegral_pullCount_le_sum_lintegral_add_sum h Φ hΦ hFΦ i c n).trans ?_
  refine add_le_add_left (add_le_add_right ((Finset.sum_le_sum fun t _ ↦ lintegral_mono fun ω ↦
    measure_argmax_eq_and_le_le _ i c).trans ?_) _) _
  exact sum_lintegral_measure_pi_forall_le_le_mul h Φ hΦ hFΦ hjk c n

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- If an arm `b` was pulled `k` times before round `t`, then some other arm `a` was pulled at least
`(t - k) / |α|` times. -/
private lemma exists_ne_lt_mul_pullCount [Nontrivial α] (A : ℕ → Ω → α) (b : α) (t : ℕ) (ω : Ω) :
    ∃ a ≠ b, t < pullCount A b t ω + Fintype.card α * pullCount A a t ω + 1 := by
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.erase b).exists_max_image (fun a ↦ pullCount A a t ω)
    ((exists_ne b).imp fun a ha ↦ Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
  refine ⟨a, Finset.ne_of_mem_erase ha, Nat.lt_succ_of_le ?_⟩
  calc t = pullCount A b t ω + ∑ d ∈ Finset.univ.erase b, pullCount A d t ω := by
        rw [Finset.add_sum_erase _ (fun d ↦ pullCount A d t ω) (Finset.mem_univ b), sum_pullCount]
    _ ≤ pullCount A b t ω + (Finset.univ.erase b).card * pullCount A a t ω := by
        rw [← smul_eq_mul]
        exact Nat.add_le_add_left (Finset.sum_le_card_nsmul _ _ _ hmax) _
    _ ≤ _ := by
        gcongr
        exact Finset.card_le_univ _

omit [IsFiniteMeasure P] in
/-- **The number of rounds that an arm spends at a given number of pulls.** In the setting of
`sum_lintegral_measure_pi_forall_le_le`, with at least two arms, let `b` be an arm, `k` a number of
pulls, `z` and `c` levels, and `n` a horizon. Let `S_{a s} = X₀ a + ⋯ + X_{s-1} a` in the
reward-stack model `streamMeasure ν`. Let the weight `0 ≤ w ≤ W` be a measurable function of the sum
of the rewards such that `w y P(θ b > c) ≤ 1` and `w y P(θ b > z) ≤ K` for the perturbation law
`Φ b k y` of `b`. Then `E[w (S_{b k})]` is at most the expected number of rounds `t < n` before
which `b` was pulled `k` times, plus
* `K` times `1 + ∑_{t < n} E[P(∀ a, θ a ≤ c)]`,
* `E[w (S_{b k})]` times
  `∑_{a ≠ b} ∑_{s < n} (k + |α| s + 1) E[Φ a s S_{a s} (Iic z)]`,
* `W` times the probability that `b` was pulled at most `k` times before round `n`.

For the weight `w y = P(θ b > c)⁻¹`, truncated at `W`, this bounds the expected number of rounds
that `b` spends at `k` pulls from below by the expectation of the inverse of the probability that
its perturbation exceeds `c`, up to three error terms. -/
theorem lintegral_streamMeasure_le_sum_measure_pullCount_eq_add [Nontrivial α]
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    (b : α) (k n : ℕ) (z c : β) {w : ℝ → ℝ≥0∞} (hw : Measurable w) {K W : ℝ≥0∞}
    (hwc : ∀ y, w y * Φ b k y (Set.Ioi c) ≤ 1) (hwz : ∀ y, w y * Φ b k y (Set.Ioi z) ≤ K)
    (hwW : ∀ y, w y ≤ W) :
    ∫⁻ x, w (∑ i ∈ Finset.range k, x i b) ∂(streamMeasure ν) ≤
      ∑ t ∈ Finset.range n, P {ω | pullCount A b t ω = k} +
        K * (1 + ∑ t ∈ Finset.range n,
          ∫⁻ ω, Measure.pi (F t (history O A Y t ω, O t ω)) {θ | ∀ a, θ a ≤ c} ∂P) +
        (∫⁻ x, w (∑ i ∈ Finset.range k, x i b) ∂(streamMeasure ν)) *
          ∑ a ∈ Finset.univ.erase b, ∑ s ∈ Finset.range n, (k + Fintype.card α * s + 1 : ℕ) *
            ∫⁻ x, Φ a s (∑ i ∈ Finset.range s, x i a) (Set.Iic z) ∂(streamMeasure ν) +
        W * P {ω | pullCount A b n ω ≤ k} := by
  have hF_run := apply_history_eq (O := O) (A := A) (Y := Y) hFΦ
  have hN (a : α) (t : ℕ) := measurable_pullCount h.measurable_action a t
  have hS (a : α) (t : ℕ) := measurable_sumRewards h.measurable_action h.measurable_feedback a t
  -- the weights of the rounds before which `b` was pulled `k` times, and their run lemmas
  set I : ℕ → Ω → ℝ≥0∞ := fun t ω ↦ if pullCount A b t ω = k then 1 else 0
  have hE (t : ℕ) : MeasurableSet {ω | pullCount A b t ω = k} := hN b t (measurableSet_singleton k)
  have hI (t : ℕ) : Measurable (I t) := .ite (hE t) measurable_const measurable_const
  set p : ℕ → Ω → ℝ≥0∞ := fun t ω ↦
    Measure.pi (F t (history O A Y t ω, O t ω)) {θ | argmax θ = b}
  set Q : ℕ → Ω → ℝ≥0∞ := fun t ω ↦
    Measure.pi (F t (history O A Y t ω, O t ω)) {θ | ∀ a, θ a ≤ c}
  have hpast (t : ℕ) : Measurable fun ω ↦ (history O A Y t ω, O t ω) :=
    (h.measurable_history t).prodMk (h.measurable_obs t)
  have hp (t : ℕ) : Measurable (p t) :=
    (measurable_measure_pi_argmax_eq (hF t) (hP t) b).comp (hpast t)
  have hQ (t : ℕ) : Measurable (Q t) := by
    have := hP t
    exact (Measure.measurable_pi_setOf_forall_le (hF t) fun _ ↦ c).comp (hpast t)
  have hk : MeasurableSet {q : α → ℕ × ℝ | (q b).1 = k} :=
    ((measurable_fst.comp (measurable_pi_apply b)) (measurableSet_singleton k))
  have hrunw (t : ℕ) := lintegral_comp_pullCount_sumRewards_mul_measure_pi_argmax_eq h t
    (G := fun q ↦ if (q b).1 = k then w (q b).2 else 0)
    (.ite hk (hw.comp (measurable_snd.comp (measurable_pi_apply b))) measurable_const) b
  have hrunI (t : ℕ) := lintegral_comp_pullCount_sumRewards_mul_measure_pi_argmax_eq h t
    (G := fun q ↦ if (q b).1 = k then 1 else 0) (.ite hk measurable_const measurable_const) b
  -- the error term of the arm `a`, at the rounds at which `a` was pulled often enough
  set H : α → ℕ → Ω → ℝ≥0∞ := fun a t ω ↦
    if pullCount A b t ω = k ∧ t < k + Fintype.card α * pullCount A a t ω + 1 then
      w (sumRewards A Y b t ω) * Φ a (pullCount A a t ω) (sumRewards A Y a t ω) (Set.Iic z) else 0
  -- Step 1: the per-round inequality
  have hround (t : ℕ) (ω : Ω) :
      (if pullCount A b t ω = k then w (sumRewards A Y b t ω) else 0) * p t ω ≤
        I t ω + K * (I t ω * p t ω + Q t ω) + ∑ a ∈ Finset.univ.erase b, H a t ω := by
    by_cases hbk : pullCount A b t ω = k
    swap
    · simp [hbk]
    obtain ⟨a, hab, hat⟩ := exists_ne_lt_mul_pullCount A b t ω
    have := hP t (history O A Y t ω, O t ω)
    set y := sumRewards A Y b t ω
    have hle := measure_pi_argmax_eq_le_add_mul_add (F t (history O A Y t ω, O t ω)) a b z c
    rw [hF_run t ω b, hF_run t ω a, hbk] at hle
    have hHa : w y * Φ a (pullCount A a t ω) (sumRewards A Y a t ω) (Set.Iic z) = H a t ω :=
      (ite_eq_left ⟨hbk, hbk ▸ hat⟩).symm
    simp only [I, hbk, ite_true, one_mul]
    calc w y * p t ω ≤ w y * (Φ b k y (Set.Ioi c) + Φ b k y (Set.Ioi z) * (p t ω + Q t ω) +
          Φ a (pullCount A a t ω) (sumRewards A Y a t ω) (Set.Iic z)) := by gcongr
      _ = w y * Φ b k y (Set.Ioi c) + w y * Φ b k y (Set.Ioi z) * (p t ω + Q t ω) + H a t ω := by
          rw [mul_add, mul_add, hHa, mul_assoc]
      _ ≤ _ := by
          gcongr
          · exact hwc y
          · exact hwz y
          · exact Finset.single_le_sum (f := fun a ↦ H a t ω) (fun _ _ ↦ zero_le)
              (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)
  -- Step 2: `b` is pulled after `k` pulls at most once
  have hone : ∑ t ∈ Finset.range n, ∫⁻ ω, I t ω * p t ω ∂P ≤ 1 := by
    refine (Finset.sum_congr rfl fun t _ ↦ hrunI t).trans_le
      ((sum_setLIntegral_action_eq_pullCount_sumRewards_le h b n
        (g := fun s _ ↦ if s = k then 1 else 0)
        (.ite (measurable_fst (measurableSet_singleton k)) measurable_const
          measurable_const)).trans ?_)
    simp only [lintegral_const, measure_univ, mul_one, Finset.sum_ite_eq']
    split_ifs <;> simp
  -- Step 3: the error terms, by the independence of the rewards of `a` and `b`
  have hΦz (a : α) : Measurable fun q : ℕ × ℝ ↦ Φ a q.1 q.2 (Set.Iic z) :=
    measurable_from_prod_countable_right fun s ↦
      (Measure.measurable_coe measurableSet_Iic).comp (hΦ a s)
  have hH (a : α) (t : ℕ) : Measurable (H a t) :=
    .ite ((hE t).inter (hN a t (.of_discrete (s := {s | t < k + Fintype.card α * s + 1}))))
      ((hw.comp (hS b t)).mul ((hΦz a).comp ((hN a t).prodMk (hS a t)))) measurable_const
  have herr (a : α) (ha : a ∈ Finset.univ.erase b) :=
    sum_lintegral_ite_pullCount_eq_mul_le h (Finset.ne_of_mem_erase ha) k n
      (fun s ↦ k + Fintype.card α * s + 1) hw (g' := fun s y ↦ Φ a s y (Set.Iic z)) (hΦz a)
  -- Step 4: sum over the rounds
  refine (lintegral_streamMeasure_le_sum_setLIntegral_action_eq_add h b k n hw hwW).trans
    (add_le_add_left ?_ _)
  calc _ = ∑ t ∈ Finset.range n, ∫⁻ ω,
          (if pullCount A b t ω = k then w (sumRewards A Y b t ω) else 0) * p t ω ∂P :=
        Finset.sum_congr rfl fun t _ ↦ (hrunw t).symm
    _ ≤ ∑ t ∈ Finset.range n, ∫⁻ ω, (I t ω + K * (I t ω * p t ω + Q t ω) +
          ∑ a ∈ Finset.univ.erase b, H a t ω) ∂P :=
        Finset.sum_le_sum fun t _ ↦ lintegral_mono (hround t)
    _ = ∑ t ∈ Finset.range n, (P {ω | pullCount A b t ω = k} +
          K * (∫⁻ ω, I t ω * p t ω ∂P + ∫⁻ ω, Q t ω ∂P) +
          ∑ a ∈ Finset.univ.erase b, ∫⁻ ω, H a t ω ∂P) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hIp : Measurable fun ω ↦ I t ω * p t ω := (hI t).mul (hp t)
        have hIpQ : Measurable fun ω ↦ I t ω * p t ω + Q t ω := hIp.add (hQ t)
        have hsum : Measurable fun ω ↦ I t ω + K * (I t ω * p t ω + Q t ω) :=
          (hI t).add (hIpQ.const_mul K)
        have hIt : ∫⁻ ω, I t ω ∂P = P {ω | pullCount A b t ω = k} := by
          rw [← lintegral_indicator_one (hE t)]
          simp only [I, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        have hK : ∫⁻ ω, K * (I t ω * p t ω + Q t ω) ∂P =
            K * (∫⁻ ω, I t ω * p t ω ∂P + ∫⁻ ω, Q t ω ∂P) := by
          rw [lintegral_const_mul K hIpQ, lintegral_add_left hIp]
        rw [lintegral_add_left hsum, lintegral_finsetSum _ fun a _ ↦ hH a t,
          lintegral_add_left (hI t), hIt, hK]
    _ = ∑ t ∈ Finset.range n, P {ω | pullCount A b t ω = k} +
          K * (∑ t ∈ Finset.range n, ∫⁻ ω, I t ω * p t ω ∂P +
            ∑ t ∈ Finset.range n, ∫⁻ ω, Q t ω ∂P) +
          ∑ a ∈ Finset.univ.erase b, ∑ t ∈ Finset.range n, ∫⁻ ω, H a t ω ∂P := by
        rw [Finset.sum_comm (s := Finset.univ.erase b)]
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ ≤ _ := by
        rw [Finset.mul_sum]
        gcongr with a ha
        exact herr a ha

end Bandit

end PerturbedLeader

end LMLExplore.Bandits
