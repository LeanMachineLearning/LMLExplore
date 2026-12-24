/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Episodic.EpisodeEnv
public import LMLExplore.ReinforcementLearning.Episodic.Regret
public import LMLExplore.ReinforcementLearning.HardTree
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace

import LMLExplore.ReinforcementLearning.Episodic.HardMDP
import LMLExplore.SequentialLearning.HiddenKey

/-!
# The minimax lower bound for episodic reinforcement learning

Let `S ≥ 6` and `A ≥ 2` be the numbers of states and of actions, let `H` be at least three times
the height of the `A`-ary tree with `S - 3` nodes, and let `K ≥ H S A`. Then every algorithm has,
on some episodic MDP with horizon `H`, deterministic rewards in `[0, 1]` and a fixed initial state,
an expected regret after `K` episodes at least `√(H³ S A K) / 96`. This holds for the algorithms
that observe the state sequences of the episodes (`M.statesEnv H μ`), and for those that also
observe the rewards (`M.episodeEnv H μ`).

The hard instances are the MDPs `hardMDP` of
`LMLExplore/ReinforcementLearning/Episodic/HardMDP.lean`, in which an episode amounts to one
decision among `m` of them, with `m` of the order of `H S A`. In the base MDP every decision leads
to the good state with probability `1 / 2`. In the MDP of the decision `i`, the decision `i` does so
with probability `1 / 2 + ε`, and is worth about `H ε` more than the others.

## Main statements

* `LMLExplore.ReinforcementLearning.exists_sqrt_le_expectedRegret_statesEnv`: the lower bound for
  the algorithms that observe the states.
* `LMLExplore.ReinforcementLearning.exists_sqrt_le_expectedRegret_episodeEnv`: the lower bound for
  the algorithms that observe the states and the rewards.

## Implementation notes

[DMKV21, Theorem 9] has the constant `1 / (48 √6)`, which is smaller than `1 / 96`. It assumes that
the tree is full, that is `S = 3 + (A ^ d - 1) / (A - 1)`, and `H ≥ 3 d`. This is the case
`S - 3 = ∑_{i < d} A ^ i` of the statements of this file, since the full tree with `d` levels has
height `d` (`HardTree.height_sum_pow`).

The proof follows the source, with `W = ⌊H / 3⌋` waiting steps and rewards from the step
`T = W + height` on. `Learning.IsAlgEnvSeq.exists_integral_pullCount_comp_le` shows that, for
`ε = √(m / K) / 4`, an algorithm makes some decision `i` in at most half of the episodes, in
expectation in the MDP of `i`.

## References

* [DMKV21] O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning
  in finite MDPs: minimax lower bounds revisited*, ALT 2021, arXiv:2010.03531, Theorem 9.
-/

open MeasureTheory ProbabilityTheory InformationTheory Finset unitInterval Learning
open Learning.MDP.Episodic Learning.MDP.Episodic.EpisodicMDP
open scoped ENNReal

namespace LMLExplore.ReinforcementLearning

open HardTree HardState

/-- With `m ≥ 8` decisions, `K ≥ 3 m` episodes and `ε = √(m / K) / 4`, the bound
`1 / m + √(K c / (2 m))` on the proportion of the episodes that make some hidden decision, for the
relative entropy `c = ε² / ((1 / 2 + ε) (1 / 2 - ε))`, is at most `1 / 2`. -/
lemma one_div_add_sqrt_le_half {m K ε : ℝ} (hm : 8 ≤ m) (hK : 3 * m ≤ K) (hε : ε = √(m / K) / 4) :
    1 / m + √(K * (ε ^ 2 / ((1 / 2 + ε) * (1 / 2 - ε))) / (2 * m)) ≤ 1 / 2 := by
  have hK0 : 0 < K := by linarith
  have hεsq : ε ^ 2 = m / K / 16 := by
    rw [hε, div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hx : m / K ≤ 1 / 3 := by rw [div_le_iff₀ hK0]; linarith
  have hden : 11 / 48 ≤ (1 / 2 + ε) * (1 / 2 - ε) := by nlinarith
  have hsqrt : √(K * (ε ^ 2 / ((1 / 2 + ε) * (1 / 2 - ε))) / (2 * m)) ≤ 3 / 8 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    calc K * (ε ^ 2 / ((1 / 2 + ε) * (1 / 2 - ε))) / (2 * m)
        ≤ K * (ε ^ 2 / (11 / 48)) / (2 * m) := by gcongr
      _ = 3 / 22 := by rw [hεsq]; field_simp; norm_num
      _ ≤ (3 / 8) ^ 2 := by norm_num
  have hm' : 1 / m ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hm
  linarith

section Regret

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  [Finite 𝓢] [MeasurableSingletonClass 𝓢] [Countable 𝓐] [MeasurableSingletonClass 𝓐]
  [Nonempty 𝓐] {n A W T H : ℕ} [NeZero n] {e : HardState n ≃ 𝓢} {f : 𝓐 ≃ Fin A}

/-- Assume that there are at least two actions, that `W + height A n ≤ T ≤ H`, and that the value of
each policy `π` in the hard MDPs is that of one decision `k π`. In the hard MDP where the decision
`i` has the probability `q` of reaching the good state and the others `p₀`, the pseudo-regret is at
least `(H - T) (q - p₀)` times the number of episodes that do not make the decision `i`. -/
lemma mul_sub_pullCount_le_pseudoRegret [DecidableEq 𝓐] (hT : W + height A n ≤ T) (hTH : T ≤ H)
    (hA : 2 ≤ A) {k : Policy 𝓢 𝓐 H → HardKey A n W 𝓐}
    (hk : ∀ (π : Policy 𝓢 𝓐 H) (p : ℕ × Fin n × 𝓐 → I),
      (hardMDP e f W T p).value H (π.toKernel fun _ ↦ measurable_of_countable _) 0 (e wait) =
        (H - T) * p (k π).decision) (i : HardKey A n W 𝓐) (p₀ q : I) {Ω : Type*}
    (X : ℕ → Ω → Policy 𝓢 𝓐 H) (K : ℕ) (ω : Ω) :
    (H - T : ℝ) * (q - p₀) * (K - pullCount (fun t ω ↦ k (X t ω)) i K ω) ≤
      (hardMDP e f W T (Function.update (fun _ ↦ p₀) i.decision q)).pseudoRegret H
        (Measure.dirac (e wait)) (X · ω) K := by
  have hcount : (K - pullCount (fun t ω ↦ k (X t ω)) i K ω : ℝ) =
      ∑ t ∈ range K, (1 - if k (X t ω) = i then 1 else 0) := by
    simp [pullCount_eq_sum]
  rw [pseudoRegret_def, hcount, mul_sum]
  refine sum_le_sum fun t _ ↦ ?_
  rw [integral_dirac, integral_dirac]
  split_ifs with hi
  · linarith [value_le_optValue (H := H)
      (π := (X t ω).toKernel fun _ ↦ measurable_of_countable _) (rewardsIn_hardMDP e f W T
        (Function.update (fun _ ↦ p₀) i.decision q)) 0 (e wait)]
  · linarith [mul_sub_le_optValue_sub_value_hardMDP_update (p := fun _ ↦ p₀) hT hTH hA hi q
      (hk (X t ω) _)]

/-- Under the assumptions of `mul_sub_pullCount_le_pseudoRegret` and for measurable random policies,
in the hard MDP where the decision `i` has the probability `q` of reaching the good state and the
others `p₀`, the expected regret is at least `(H - T) (q - p₀)` times the expected number of
episodes that do not make the decision `i`. -/
lemma mul_sub_integral_pullCount_le_expectedRegret [DecidableEq 𝓐]
    (hT : W + height A n ≤ T) (hTH : T ≤ H) (hA : 2 ≤ A) {k : Policy 𝓢 𝓐 H → HardKey A n W 𝓐}
    (hk : ∀ (π : Policy 𝓢 𝓐 H) (p : ℕ × Fin n × 𝓐 → I),
      (hardMDP e f W T p).value H (π.toKernel fun _ ↦ measurable_of_countable _) 0 (e wait) =
        (H - T) * p (k π).decision) (i : HardKey A n W 𝓐) (p₀ q : I) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Policy 𝓢 𝓐 H} (hX : ∀ t, Measurable (X t)) (K : ℕ) :
    (H - T : ℝ) * (q - p₀) * (K - ∫ ω, (pullCount (fun t ω ↦ k (X t ω)) i K ω : ℝ) ∂P) ≤
      (hardMDP e f W T (Function.update (fun _ ↦ p₀) i.decision q)).expectedRegret H
        (Measure.dirac (e wait)) P X K := by
  have hN : Integrable (fun ω ↦ (pullCount (fun t ω ↦ k (X t ω)) i K ω : ℝ)) P :=
    integrable_pullCount (fun t ↦ (measurable_of_countable k).comp (hX t)) i K
  calc (H - T : ℝ) * (q - p₀) * (K - ∫ ω, (pullCount (fun t ω ↦ k (X t ω)) i K ω : ℝ) ∂P)
      = ∫ ω, ((H - T) * (q - p₀) * (K - pullCount (fun t ω ↦ k (X t ω)) i K ω) : ℝ) ∂P := by
        rw [integral_const_mul, integral_sub (integrable_const _) hN]
        simp
    _ ≤ _ := by
        rw [expectedRegret_def]
        exact integral_mono (((integrable_const _).sub hN).const_mul _)
          (integrable_pseudoRegret (rewardsIn_hardMDP e f W T _) hX) fun ω ↦
            mul_sub_pullCount_le_pseudoRegret hT hTH hA hk i p₀ q X K ω

/-- **The hard instances force a large regret.** Let `κ p` be the law of the observations of an
episode in the hard MDP of `p`, whose relative entropies between the hard MDPs are those of the
state sequences. With at least two actions, `0 < W`, `W + height A n ≤ T < H`, `m ≥ 8` decisions and
`K ≥ 3 m` episodes, every algorithm has, in one of the hard MDPs, an expected regret at least
`(H - T) √(m K) / 8`. -/
theorem exists_le_expectedRegret_hardMDP [Nonempty 𝓢] [Fintype 𝓐] {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [MeasurableSpace.CountablyGenerated 𝓨]
    (κ : (ℕ × Fin n × 𝓐 → I) → Kernel (Policy 𝓢 𝓐 H) 𝓨) [∀ p, IsMarkovKernel (κ p)]
    (hκ : ∀ p p' π, klDiv (κ p π) (κ p' π) =
      klDiv ((hardMDP e f W T p).statesKernel H (Measure.dirac (e wait)) π)
        ((hardMDP e f W T p').statesKernel H (Measure.dirac (e wait)) π))
    (hT : W + height A n ≤ T) (hTH : T < H) (hW : 0 < W) (hA : 2 ≤ A)
    (alg : Algorithm Unit (Policy 𝓢 𝓐 H) 𝓨) {K : ℕ} (hm : 8 ≤ Fintype.card (HardKey A n W 𝓐))
    (hK : 3 * Fintype.card (HardKey A n W 𝓐) ≤ K) :
    ∃ p : ℕ × Fin n × 𝓐 → I, (H - T : ℝ) * √(Fintype.card (HardKey A n W 𝓐) * K) / 8 ≤
      (hardMDP e f W T p).expectedRegret H (Measure.dirac (e wait))
        (trajMeasure alg (Environment.bandit (κ p))) IT.action K := by
  classical
  have : Nonempty (HardKey A n W 𝓐) := Fintype.card_pos_iff.1 (by omega)
  set m := Fintype.card (HardKey A n W 𝓐)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set ε : ℝ := √(m / K) / 4 with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 4 := by
    have : √(m / K : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by
      rw [div_le_one hK0]
      exact_mod_cast (by omega : m ≤ K))
    linarith
  let p₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : I := ⟨1 / 2 + ε, by linarith, by linarith⟩
  have hc0 : 0 ≤ ε ^ 2 / ((1 / 2 + ε) * (1 / 2 - ε)) :=
    div_nonneg (sq_nonneg ε) (mul_nonneg (by linarith) (by linarith))
  have hkl : klBer (1 / 2) (1 / 2 + ε) ≤
      ENNReal.ofReal (ε ^ 2 / ((1 / 2 + ε) * (1 / 2 - ε))) := by
    refine (klBer_le_ofReal_sq_sub_div (by norm_num) ⟨by linarith, by linarith⟩).trans_eq ?_
    congr 2 <;> ring
  -- the decision `k π` of each policy `π`, and the MDP `p i` of each decision `i`
  choose k hk using exists_decision_hardMDP (e := e) (f := f) (H := H) hT hTH hW hA
  let p (i : HardKey A n W 𝓐) : ℕ × Fin n × 𝓐 → I := Function.update (fun _ ↦ p₀) i.decision q
  have hκp (i : HardKey A n W 𝓐) (π : Policy 𝓢 𝓐 H) :
      klDiv (κ (fun _ ↦ p₀) π) (κ (p i) π) = if i = k π then klBer (1 / 2) (1 / 2 + ε) else 0 := by
    rw [hκ, (hk π _).2]
  -- some decision `i` is made in at most half of the episodes in its own MDP
  obtain ⟨i, hi⟩ := (IT.isAlgEnvSeq_trajMeasure alg
    (Environment.bandit (κ fun _ ↦ p₀))).exists_integral_pullCount_comp_le
    (fun i ↦ IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (κ (p i))))
    (measurable_of_countable k)
    (fun i π hi ↦ klDiv_eq_zero_iff.1 (by rw [hκp, ite_eq_right (Ne.symm hi)]))
    hc0 (fun i π hi ↦ by rw [hκp, ite_eq_left hi.symm]; exact hkl) K
  have hhalf := hi.trans (mul_le_mul_of_nonneg_left
    (one_div_add_sqrt_le_half (by exact_mod_cast hm) (by exact_mod_cast hK) hε) hK0.le)
  have hR : (0 : ℝ) ≤ H - T := sub_nonneg.2 (by exact_mod_cast hTH.le)
  have hq : (q - p₀ : ℝ) = ε := add_sub_cancel_left _ _
  have hreg := mul_sub_integral_pullCount_le_expectedRegret hT hTH.le hA
    (fun π p ↦ (hk π p).1) i p₀ q
    (P := trajMeasure alg (Environment.bandit (κ (p i)))) (fun t ↦ IT.measurable_action t) K
  rw [hq] at hreg
  have hεK : √(m * K : ℝ) = 4 * ε * K := by
    rw [show (m * K : ℝ) = m / K * K ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hK0.le, hε]
    ring
  refine ⟨p i, le_trans ?_ hreg⟩
  calc (H - T : ℝ) * √(m * K) / 8 = (H - T) * ε * (K - K * (1 / 2)) := by rw [hεK]; ring
    _ ≤ _ := by gcongr

end Regret

/-- **The lower bound for a general feedback.** Let `κ s M` be the law of the observations of an
episode started from `s` in the MDP `M`. If the relative entropies between two of these laws, for
MDPs with the same deterministic rewards, are those between the laws of the state sequences, then
for `S ≥ 6` states, `A ≥ 2` actions, `H` at least three times the height of the `A`-ary tree with
`S - 3` nodes and `K ≥ H S A`, every algorithm has expected regret at least `√(H³ S A K) / 96` on
some MDP with deterministic rewards in `[0, 1]`. -/
theorem exists_sqrt_le_expectedRegret {𝓢 𝓐 𝓨 : Type*} {m𝓢 : MeasurableSpace 𝓢}
    {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨} [MeasurableSpace.CountablyGenerated 𝓨]
    [Fintype 𝓢] [MeasurableSingletonClass 𝓢] [Nonempty 𝓢]
    [Fintype 𝓐] [MeasurableSingletonClass 𝓐] [Nonempty 𝓐] {H : ℕ}
    (κ : 𝓢 → EpisodicMDP 𝓢 𝓐 → Kernel (Policy 𝓢 𝓐 H) 𝓨) [∀ s M, IsMarkovKernel (κ s M)]
    (hκ : ∀ (s : 𝓢) (M M' : EpisodicMDP 𝓢 𝓐) (r : ℕ → 𝓢 → 𝓐 → ℝ), M.HasRewardFn r →
      M'.HasRewardFn r → ∀ π, klDiv (κ s M π) (κ s M' π) =
        klDiv (M.statesKernel H (Measure.dirac s) π) (M'.statesKernel H (Measure.dirac s) π))
    (hS : 6 ≤ Fintype.card 𝓢) (hA : 2 ≤ Fintype.card 𝓐)
    (hH : 3 * height (Fintype.card 𝓐) (Fintype.card 𝓢 - 3) ≤ H) {K : ℕ}
    (hK : H * Fintype.card 𝓢 * Fintype.card 𝓐 ≤ K) (alg : Algorithm Unit (Policy 𝓢 𝓐 H) 𝓨) :
    ∃ (M : EpisodicMDP 𝓢 𝓐) (r : ℕ → 𝓢 → 𝓐 → ℝ) (s : 𝓢), M.HasRewardFn r ∧
      (∀ h s a, r h s a ∈ Set.Icc 0 1) ∧
      √(H ^ 3 * Fintype.card 𝓢 * Fintype.card 𝓐 * K) / 96 ≤
        M.expectedRegret H (Measure.dirac s)
          (trajMeasure alg (Environment.bandit (κ s M))) IT.action K := by
  -- `W = ⌊H / 3⌋` waiting steps, and the rewards start at the step `T = W + height A n`
  obtain ⟨n, hn, ⟨e⟩, hW, hTH, hHT, hm8, hm16, hm3⟩ := exists_hardState_equiv hS hA hH
  have : NeZero n := ⟨hn⟩
  set A := Fintype.card 𝓐
  set W := H / 3
  set m := Fintype.card (HardKey A n W 𝓐)
  obtain ⟨p, hp⟩ := exists_le_expectedRegret_hardMDP (e := e) (f := Fintype.equivFin 𝓐)
    (fun p ↦ κ (e wait) (hardMDP e (Fintype.equivFin 𝓐) W (W + height A n) p))
    (fun p p' ↦ hκ _ _ _ _ (hasRewardFn_hardMDP _ _ _ _ p) (hasRewardFn_hardMDP _ _ _ _ p'))
    le_rfl hTH hW hA alg hm8 (hm3.trans hK)
  refine ⟨_, _, e wait, hasRewardFn_hardMDP _ _ _ _ p, hardReward_mem_Icc e _, le_trans ?_ hp⟩
  have hm16' : (H * Fintype.card 𝓢 * A / 16 : ℝ) ≤ m := by
    rw [div_le_iff₀' (by norm_num)]
    exact_mod_cast hm16
  calc √(H ^ 3 * Fintype.card 𝓢 * A * K) / 96
      = H / 3 * √(H * Fintype.card 𝓢 * A / 16 * K) / 8 := by
        rw [show (H ^ 3 * Fintype.card 𝓢 * A * K : ℝ) =
          (4 * H) ^ 2 * (H * Fintype.card 𝓢 * A / 16 * K) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
    _ ≤ (H - (W + height A n : ℕ)) * √(m * K) / 8 := by
        have : (0 : ℝ) ≤ H - (W + height A n : ℕ) := le_trans (by positivity) hHT
        gcongr

public section

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  [Fintype 𝓢] [MeasurableSingletonClass 𝓢] [Nonempty 𝓢] [Fintype 𝓐] [MeasurableSingletonClass 𝓐]
  [Nonempty 𝓐] {H K : ℕ}

/-- **Minimax lower bound for episodic MDPs** [DMKV21, Theorem 9], for algorithms that observe the
states. Let `S ≥ 6` and `A ≥ 2` be the numbers of states and of actions, let `H` be at least three
times the height of the `A`-ary tree with `S - 3` nodes and let `K ≥ H S A`. Every algorithm that
observes the state sequences of the episodes has, on some episodic MDP with deterministic rewards in
`[0, 1]` and a fixed initial state, an expected regret after `K` episodes at least
`√(H³ S A K) / 96`. -/
theorem exists_sqrt_le_expectedRegret_statesEnv (hS : 6 ≤ Fintype.card 𝓢)
    (hA : 2 ≤ Fintype.card 𝓐) (hH : 3 * height (Fintype.card 𝓐) (Fintype.card 𝓢 - 3) ≤ H)
    (hK : H * Fintype.card 𝓢 * Fintype.card 𝓐 ≤ K)
    (alg : Algorithm Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)) :
    ∃ (M : EpisodicMDP 𝓢 𝓐) (r : ℕ → 𝓢 → 𝓐 → ℝ) (s : 𝓢), M.HasRewardFn r ∧
      (∀ h s a, r h s a ∈ Set.Icc 0 1) ∧
      √(H ^ 3 * Fintype.card 𝓢 * Fintype.card 𝓐 * K) / 96 ≤
        M.expectedRegret H (Measure.dirac s)
          (trajMeasure alg (M.statesEnv H (Measure.dirac s))) IT.action K := by
  simp only [statesEnv_def]
  exact exists_sqrt_le_expectedRegret (fun s M ↦ M.statesKernel H (Measure.dirac s))
    (fun _ _ _ _ _ _ _ ↦ rfl) hS hA hH hK alg

/-- **Minimax lower bound for episodic MDPs** [DMKV21, Theorem 9], for algorithms that observe the
states and the rewards. Let `S ≥ 6` and `A ≥ 2` be the numbers of states and of actions, let `H` be
at least three times the height of the `A`-ary tree with `S - 3` nodes and let `K ≥ H S A`. Every
algorithm that observes the state and reward sequences of the episodes has, on some episodic MDP
with deterministic rewards in `[0, 1]` and a fixed initial state, an expected regret after `K`
episodes at least `√(H³ S A K) / 96`. -/
theorem exists_sqrt_le_expectedRegret_episodeEnv (hS : 6 ≤ Fintype.card 𝓢)
    (hA : 2 ≤ Fintype.card 𝓐) (hH : 3 * height (Fintype.card 𝓐) (Fintype.card 𝓢 - 3) ≤ H)
    (hK : H * Fintype.card 𝓢 * Fintype.card 𝓐 ≤ K)
    (alg : Algorithm Unit (Policy 𝓢 𝓐 H) ((Fin (H + 1) → 𝓢) × (Fin H → ℝ))) :
    ∃ (M : EpisodicMDP 𝓢 𝓐) (r : ℕ → 𝓢 → 𝓐 → ℝ) (s : 𝓢), M.HasRewardFn r ∧
      (∀ h s a, r h s a ∈ Set.Icc 0 1) ∧
      √(H ^ 3 * Fintype.card 𝓢 * Fintype.card 𝓐 * K) / 96 ≤
        M.expectedRegret H (Measure.dirac s)
          (trajMeasure alg (M.episodeEnv H (Measure.dirac s))) IT.action K := by
  simp only [episodeEnv_def]
  exact exists_sqrt_le_expectedRegret (fun s M ↦ M.episodeKernel H (Measure.dirac s))
    (fun _ _ _ _ hM hM' π ↦ klDiv_episodeKernel_eq_of_hasRewardFn H _ hM hM' π) hS hA hH hK alg

end

end LMLExplore.ReinforcementLearning
