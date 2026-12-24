/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.ReinforcementLearning.Episodic.BestPolicyIdentification.Basic
public import LMLExplore.ReinforcementLearning.HardTree

import LMLExplore.Identification.DisjointAnswers
import LMLExplore.ReinforcementLearning.Episodic.HardMDP

/-!
# The minimax lower bound for best policy identification

Let `S ≥ 6` and `A ≥ 2` be the numbers of states and of actions, and let the horizon `H` be at least
three times the height of the `A`-ary tree with `S - 3` nodes. There are an episodic MDP `M` with
deterministic rewards `r` in `[0, 1]` and an initial state `s` such that, for `0 < ε ≤ H / 24` and
`δ ≤ 1 / 16`, every best policy identification algorithm that is `(ε, δ)`-PAC for the reward
function `r` and the initial state `s` plays in expectation at least
`H³ S A log (1 / δ) / (3456 ε²)` episodes in `M` before it stops.

The MDP `M` is the hard MDP `hardMDP` of `LMLExplore/ReinforcementLearning/Episodic/HardMDP.lean` in
which all the decisions lead to the good state with probability `1 / 2`. It depends neither on the
algorithm, nor on `ε` and `δ`. The algorithm must also be correct on the MDPs in which one decision
`i`, among `m` of them, leads to the good state with probability `1 / 2 + x`, and there only the
policies that make the decision `i` are `ε`-optimal. An episode gives information about one decision
only, the one which its policy makes, so that telling these `m` MDPs apart takes of the order of
`m log (1 / δ) / x²` episodes, with `m` of the order of `H S A` and `x` of the order of `ε / H`.

## Main statements

* `LMLExplore.ReinforcementLearning.exists_forall_le_expectedStoppingTime_of_isEpsPAC`: the lower
  bound.

## Implementation notes

[DMKV21, Theorem 7] assumes that the tree is full, that is `S = 3 + (A ^ d - 1) / (A - 1)`, and
`H ≥ 3 d`. This is the case `S - 3 = ∑_{i < d} A ^ i` of the statement of this file, since the full
tree with `d` levels has height `d` (`HardTree.height_sum_pow`). It also assumes `H ≥ 4`, which
follows from the other hypotheses.

The rewards are known to the learner: the algorithm is only required to be correct on the MDPs with
the reward function `r`, which all the hard MDPs share.

## References

* [DMKV21] O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning
  in finite MDPs: minimax lower bounds revisited*, ALT 2021, arXiv:2010.03531, Theorem 7.
-/

open MeasureTheory ProbabilityTheory InformationTheory Finset unitInterval Learning
open Learning.MDP.Episodic Learning.MDP.Episodic.EpisodicMDP
open LMLExplore.Identification
open scoped ENNReal

namespace LMLExplore.ReinforcementLearning

open HardTree HardState

section HardMDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  [Finite 𝓢] [Nonempty 𝓢] [MeasurableSingletonClass 𝓢] [Fintype 𝓐] [MeasurableSingletonClass 𝓐]
  [Nonempty 𝓐] {n A W T H : ℕ} [NeZero n] {e : HardState n ≃ 𝓢} {f : 𝓐 ≃ Fin A}

/-- **Best policy identification in the hard MDPs.** Assume that there are at least two actions and
that `0 < W` and `W + height A n ≤ T < H`. Let `m ≥ 1` be the number of decisions and let
`0 ≤ x < 1 / 2` with `ε < (H - T) x`. If a best policy identification algorithm is `(ε, δ)`-PAC for
the rewards of the hard MDPs and the waiting state, and stops almost surely in the hard MDP whose
decisions all have probability `p₀ = 1 / 2`, then its expected number `E[τ]` of episodes in this MDP
satisfies `(m - 1) log (1 / δ) ≤ E[τ] x² / ((1 / 2 + x) (1 / 2 - x)) + m log 2`. -/
theorem ofReal_mul_log_one_div_le_expectedStoppingTime_hardMDP [Nonempty (HardKey A n W 𝓐)]
    (hT : W + height A n ≤ T) (hTH : T < H) (hW : 0 < W) (hA : 2 ≤ A) {B : BPIAlg 𝓢 𝓐 H}
    {p₀ : I} (hp₀ : (p₀ : ℝ) = 1 / 2) {ε δ x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2)
    (hε : ε < (H - T) * x) (hB : B.IsEpsPAC (hardReward e T) (Measure.dirac (e wait)) ε δ)
    (hstop : StopsAS B ((hardMDP e f W T fun _ ↦ p₀).statesEnv H (Measure.dirac (e wait)))) :
    ENNReal.ofReal ((Fintype.card (HardKey A n W 𝓐) - 1) * Real.log (1 / δ)) ≤
      expectedStoppingTime B ((hardMDP e f W T fun _ ↦ p₀).statesEnv H (Measure.dirac (e wait))) *
          ENNReal.ofReal (x ^ 2 / ((1 / 2 + x) * (1 / 2 - x))) +
        ENNReal.ofReal (Fintype.card (HardKey A n W 𝓐) * Real.log 2) := by
  classical
  let q : I := ⟨1 / 2 + x, by linarith, by linarith⟩
  have hq : (q : ℝ) = 1 / 2 + x := rfl
  -- the decision `k π` of each policy `π`, and the MDP `p i` of each decision `i`
  choose k hk using exists_decision_hardMDP (e := e) (f := f) (H := H) hT hTH hW hA
  let p (i : HardKey A n W 𝓐) : ℕ × Fin n × 𝓐 → I := Function.update (fun _ ↦ p₀) i.decision q
  simp only [statesEnv_def] at hstop ⊢
  refine ofReal_mul_log_one_div_le_expectedStoppingTime_mul_add
    (κ' := fun i ↦ (hardMDP e f W T (p i)).statesKernel H (Measure.dirac (e wait)))
    hstop (s := fun i ↦ k ⁻¹' {i}) (fun i ↦ (Set.to_countable _).measurableSet)
    (fun i j hij ↦ (Set.disjoint_singleton.2 hij).preimage k) (fun i ↦ ?_) fun π ↦ ?_
  · -- in the MDP of `i`, the policies that do not make the decision `i` are not `ε`-optimal
    have herr := BPIAlg.isEpsPAC_iff.1 hB _ (hasRewardFn_hardMDP e f W T (p i))
    rw [statesEnv_def] at herr
    refine le_trans (measureReal_mono fun π hπ ↦ ?_) herr
    have hgap := mul_sub_le_optValue_sub_value_hardMDP_update (p := fun _ ↦ p₀) hT hTH.le hA hπ q
      (hk π _).1
    rw [hq, hp₀, add_sub_cancel_left] at hgap
    simp only [Set.mem_ofPred_eq, isEpsOptimal_dirac_iff, not_le]
    linarith
  · -- an episode of the policy `π` is only informative about the decision `k π`
    simp only [p, (hk π _).2, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hq, hp₀]
    refine (klBer_le_ofReal_sq_sub_div (by norm_num) ⟨by linarith, by linarith⟩).trans_eq ?_
    congr 1
    ring

end HardMDP

/-- **The arithmetic of the lower bound.** Let `m ≥ 8`, `0 < δ ≤ 1 / 16`, `0 ≤ x ≤ 1 / 4` and
`x H ≤ 9 ε / 2`. If `E` is finite and
`(m - 1) log (1 / δ) ≤ E x² / ((1 / 2 + x) (1 / 2 - x)) + m log 2` in `ℝ≥0∞`, then
`16 m H² log (1 / δ) / (3456 ε²) ≤ E` in `ℝ`. -/
private lemma mul_log_one_div_le_of_le {m H ε δ x : ℝ} {E : ℝ≥0∞} (hm : 8 ≤ m) (hH : 0 ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4)
    (hxH : x * H ≤ 9 / 2 * ε)
    (hE : E ≠ ∞) (h : ENNReal.ofReal ((m - 1) * Real.log (1 / δ)) ≤
      E * ENNReal.ofReal (x ^ 2 / ((1 / 2 + x) * (1 / 2 - x))) +
        ENNReal.ofReal (m * Real.log 2)) :
    H ^ 2 / (3456 * ε ^ 2) * (16 * m) * Real.log (1 / δ) ≤ E.toReal := by
  -- the hypothesis in real numbers
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ E = ENNReal.ofReal t :=
    ⟨E.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hE).symm⟩
  have hinfo : 0 ≤ x ^ 2 / ((1 / 2 + x) * (1 / 2 - x)) :=
    div_nonneg (sq_nonneg x) (mul_nonneg (by linarith) (by linarith))
  have hlog2 : 0 ≤ m * Real.log 2 := by positivity
  rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add (by positivity) hlog2,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [ENNReal.toReal_ofReal ht]
  -- the terms `log (1 / δ)` and `m log 2` are at most three eighths of `m log (1 / δ)`
  have hL : 4 * Real.log 2 ≤ Real.log (1 / δ) := by
    rw [← Real.log_rpow two_pos]
    refine Real.log_le_log (by positivity) ?_
    rw [le_one_div (by positivity) hδ0]
    exact hδ.trans (by norm_num)
  have hL0 : 0 ≤ Real.log (1 / δ) := le_trans (by positivity) hL
  have hmL : 5 / 8 * m * Real.log (1 / δ) ≤ t * (x ^ 2 / ((1 / 2 + x) * (1 / 2 - x))) := by
    nlinarith [mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ m),
      mul_nonneg (sub_nonneg.2 hm) hL0]
  -- the information of an episode is of the order of `(ε / H)²`
  have hc : x ^ 2 / ((1 / 2 + x) * (1 / 2 - x)) ≤ x ^ 2 / (3 / 16) := by
    gcongr
    nlinarith
  calc H ^ 2 / (3456 * ε ^ 2) * (16 * m) * Real.log (1 / δ)
      = H ^ 2 / (135 * ε ^ 2) * (5 / 8 * m * Real.log (1 / δ)) := by ring
    _ ≤ H ^ 2 / (135 * ε ^ 2) * (t * (x ^ 2 / (3 / 16))) :=
        mul_le_mul_of_nonneg_left (hmL.trans (by gcongr)) (by positivity)
    _ = 16 / 3 * (x * H) ^ 2 / (135 * ε ^ 2) * t := by ring
    _ ≤ 16 / 3 * (9 / 2 * ε) ^ 2 / (135 * ε ^ 2) * t := by gcongr
    _ = 4 / 5 * t := by field_simp; ring
    _ ≤ t := by linarith

public section

/-- **Minimax lower bound for best policy identification** [DMKV21, Theorem 7]. Let `S ≥ 6` and
`A ≥ 2` be the numbers of states and of actions and let `H` be at least three times the height of
the `A`-ary tree with `S - 3` nodes. There are an episodic MDP `M` with deterministic rewards `r` in
`[0, 1]` and an initial state `s` such that, for `0 < ε ≤ H / 24` and `δ ≤ 1 / 16`, every best
policy identification algorithm that is `(ε, δ)`-PAC for the reward function `r` and the initial
state `s` has an expected number of episodes in `M` at least
`H³ S A log (1 / δ) / (3456 ε²)`. -/
theorem exists_forall_le_expectedStoppingTime_of_isEpsPAC {𝓢 𝓐 : Type*}
    {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [Fintype 𝓢] [MeasurableSingletonClass 𝓢]
    [Nonempty 𝓢] [Fintype 𝓐] [MeasurableSingletonClass 𝓐] [Nonempty 𝓐] {H : ℕ}
    (hS : 6 ≤ Fintype.card 𝓢) (hA : 2 ≤ Fintype.card 𝓐)
    (hH : 3 * height (Fintype.card 𝓐) (Fintype.card 𝓢 - 3) ≤ H) :
    ∃ (M : EpisodicMDP 𝓢 𝓐) (r : ℕ → 𝓢 → 𝓐 → ℝ) (s : 𝓢), M.HasRewardFn r ∧
      (∀ h s a, r h s a ∈ Set.Icc 0 1) ∧
      ∀ (B : BPIAlg 𝓢 𝓐 H) (ε δ : ℝ), 0 < ε → ε ≤ H / 24 → δ ≤ 1 / 16 →
        B.IsEpsPAC r (Measure.dirac s) ε δ →
        ENNReal.ofReal (H ^ 3 * Fintype.card 𝓢 * Fintype.card 𝓐 / (3456 * ε ^ 2) *
          Real.log (1 / δ)) ≤ expectedStoppingTime B (M.statesEnv H (Measure.dirac s)) := by
  -- `W = ⌊H / 3⌋` waiting steps, and the rewards start at the step `T = W + height A n`
  obtain ⟨n, hn, ⟨e⟩, hW, hTH, hHT, hm8, hm16, -⟩ := exists_hardState_equiv hS hA hH
  have : NeZero n := ⟨hn⟩
  have : Nonempty (HardKey (Fintype.card 𝓐) n (H / 3) 𝓐) := Fintype.card_pos_iff.1 (by omega)
  set A := Fintype.card 𝓐
  set T := H / 3 + height A n
  set m := Fintype.card (HardKey A n (H / 3) 𝓐)
  let p₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨hardMDP e (Fintype.equivFin 𝓐) (H / 3) T fun _ ↦ p₀, _, e wait,
    hasRewardFn_hardMDP _ _ _ _ _, hardReward_mem_Icc e _, fun B ε δ hε0 hε hδ hB ↦ ?_⟩
  set E := expectedStoppingTime B _
  rcases eq_or_ne E ∞ with hE | hE
  · simp [hE]
  -- the statement is trivial for `δ = 0`, and no algorithm is correct with `δ < 0`
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans
    (BPIAlg.isEpsPAC_iff.1 hB _ (hasRewardFn_hardMDP e (Fintype.equivFin 𝓐) (H / 3) T
      fun _ ↦ p₀))
  rcases hδ0.eq_or_lt with rfl | hδ0
  · simp
  -- the gap `(H - T) x` of the hard MDPs is `3 ε / 2`
  have hH0 : (0 : ℝ) < H := by linarith
  have hR : (0 : ℝ) < H - T := by linarith
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = 3 / 2 * ε / (H - T) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx_def]; positivity
  have hxH : x * H ≤ 9 / 2 * ε := by
    rw [hx_def, div_mul_eq_mul_div, div_le_iff₀ hR]
    nlinarith
  have hx : x ≤ 1 / 4 := by nlinarith
  -- the lower bound of the hard MDPs
  have hmain := ofReal_mul_log_one_div_le_expectedStoppingTime_hardMDP le_rfl hTH hW hA rfl hx0
    (by linarith) (by rw [hx_def, mul_div_cancel₀ _ hR.ne']; linarith) hB
    (.of_expectedStoppingTime_ne_top hE)
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).2 (by linarith))
  have hm16' : (H * Fintype.card 𝓢 * A : ℝ) ≤ 16 * m := by exact_mod_cast hm16
  refine ENNReal.ofReal_le_of_le_toReal ?_
  calc H ^ 3 * Fintype.card 𝓢 * A / (3456 * ε ^ 2) * Real.log (1 / δ)
      = H ^ 2 / (3456 * ε ^ 2) * (H * Fintype.card 𝓢 * A) * Real.log (1 / δ) := by ring
    _ ≤ H ^ 2 / (3456 * ε ^ 2) * (16 * m) * Real.log (1 / δ) := by gcongr
    _ ≤ E.toReal := mul_log_one_div_le_of_le (by exact_mod_cast hm8) hH0.le hε0 hδ0 hδ hx0 hx
        hxH hE hmain

end

end LMLExplore.ReinforcementLearning
