/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.Growth
public import LMLExplore.Identification.SampleComplexity
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.MeasureTheory.OuterMeasure.Basic
import LMLExplore.Order.Interval.Finset.Nat

/-!
# The stopping time of the algorithm that learns the design, for any choice of the expert

Let `expertBetting S c g dec hdec hg a₀ j u δ` (`LMLExplore.Identification.expertBetting`) be the
algorithm that bets, at level `δ`, with the experts `(j e, S e, g e)` that the decision rule `dec`
selects, for functions with `|g e| ≤ c e` and weights `u e` of the experts. This file bounds its
stopping time `τ_δ` at a model `θ` from properties of the decision rule, one on the values of the
selected experts and one on their answers:

* **the values** (`DesignLearning.SelectsGoodExpert`): in every large round `t`, if the rounds from
  `t / d` to `t` are good for the tolerance `η`, the selected expert has a value at least `w` at
  `θ`, and a weight that is not too small;
* **the answers**: for the bounds in expectation, the probability that the experts selected in the
  rounds `t` and `t + 1` have different answers tends to `0`; for the almost sure bound, almost
  surely, the selected experts have the same answer from some round on.

The property of the values alone gives a finite expected stopping time: whatever the answers of the
selected experts, on a window of good rounds the log-wealth of the answer of one of them grows at
least at the rate `w / 5`, up to a multiple of `η`. If moreover the answer does not change in the
last rounds, the log-wealth of this single answer grows at least at the rate `w`, up to a multiple
of `η`.

The bounds at the order `log (1/δ)` take their constant directly. Let `R ∈ [0, ∞]` be a rate such
that, for every `w < R`, the property of the values holds for arbitrarily small tolerances `η`.
Then, for every `b > 1 / R` and every small enough `δ`, `E_θ[τ_δ] ≤ b log (1/δ)` if the probability
of a change of answer tends to `0`, and almost surely `τ_δ ≤ b log (1/δ)` if the answer almost
surely changes finitely many times.

The selected experts are not assumed to have a correct answer, nor `θ` to have a single one: the
correctness of the algorithm is a different property
(`LMLExplore.Identification.IdentTask.isDeltaCorrectOnStop_expertBetting`). Throughout, there are
finitely many arms, and the functions `g e` are measurable. The answers form any measurable space.

The selection of the largest estimate, with weights of the answers, has the property of the values
(`DesignLearning.eventually_selectsGoodExpert_sel`). The resulting bounds for the algorithm that
learns the design are in `LMLExplore/Identification/DesignLearning/Guarantees.lean`.

## Main definitions

* `LMLExplore.Identification.DesignLearning.SelectsGoodExpert`: if the rounds from `t / d` to `t`
  are good, the expert selected in round `t` has a value at least `w` and a weight that is not too
  small.

## Main statements

In the namespace `LMLExplore.Identification.IdentTask`:

* `exists_eventually_stoppingTime_expertBetting_le`: at a large time `n` whose window of rounds is
  good, the algorithm has stopped if `log (1/δ) ≤ (w - 11 η) / 5 * n`, and, if the answer has not
  changed in the last rounds, if `log (1/δ) ≤ (w - 6 η) n`.
* `expectedStoppingTime_expertBetting_ne_top`: the expected stopping time is finite at every level
  `δ > 0`, from the property of the values at one tolerance `η` with `0 < 11 η < w`.
* `eventually_expectedStoppingTime_expertBetting_le`: `E_θ[τ_δ] ≤ b log (1/δ)` for `b > 1 / R` and
  small `δ`, for decision rules that may depend on `δ`.
* `eventually_expectedStoppingTime_expertBetting_le_of_tendsto`: the same bound for one decision
  rule at all levels.
* `ae_eventually_stoppingTime_expertBetting_le`: almost surely, `τ_δ ≤ b log (1/δ)` for `b > 1 / R`
  and small `δ`, for one decision rule whose selected experts almost surely have the same answer
  from some round on.

## Implementation notes

The bound on the expected stopping time is adapted from
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/Expectation.lean` in the paper project
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the constant depends on the tolerance `η`
and the weights are `u e = 2⁻¹ ^ (e + 1)`. The almost sure bound is adapted from
`EValuesResearch/Results/DesignLearning.lean` in the same project at commit `cb8238f`, where the
decision rule is the selection of the largest estimate.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 5.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Finset
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨}
  {S : ℕ → α → ℕ} {c : ℕ → ℕ} {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ}
  {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {u : ℕ → ℝ≥0∞} {η w : ℝ} {d t : ℕ}

namespace DesignLearning

/-- **The decision rule selects a good expert in round `t`.** For all feedbacks, if the rounds from
`t / d` to `t` are good for the tolerance `η` at the model `θ`, the expert selected in round `t` has
a value at least `w` at `θ`, and its weight, given by `u`, is not `0` and at least
`exp (-η * roundStart t)`, so that the logarithm of its inverse is small compared with the time. -/
structure SelectsGoodExpert (S : ℕ → α → ℕ) (c : ℕ → ℕ)
    (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ) (dec : ℕ → (ℕ → 𝓨) → ℕ)
    (task : IdentTask α Θ ℐ 𝓨) (θ : Θ) (u : ℕ → ℝ≥0∞) (η w : ℝ) (d t : ℕ) : Prop where
  /-- In a window of good rounds, the selected expert has a value at least `w`. -/
  le_expertValue (y : ℕ → 𝓨) (hy : ∀ s ∈ Icc (t / d) t, IsGoodRound S c g dec task θ η s y) :
    w ≤ task.expertValue (S (dec t y)) (g (dec t y)) θ
  /-- In a window of good rounds, the weight of the selected expert is not `0`. -/
  weight_ne_zero (y : ℕ → 𝓨) (hy : ∀ s ∈ Icc (t / d) t, IsGoodRound S c g dec task θ η s y) :
    u (dec t y) ≠ 0
  /-- In a window of good rounds, the logarithm of the inverse of the weight of the selected expert
  is at most `η` times the starting time of the round. -/
  log_one_div_weight_le (y : ℕ → 𝓨)
    (hy : ∀ s ∈ Icc (t / d) t, IsGoodRound S c g dec task θ η s y) :
    Real.log (1 / (u (dec t y)).toReal) ≤ η * roundStart t

/-- A decision rule that selects an expert of value at least `w'` selects one of value at least
`w ≤ w'`. -/
lemma SelectsGoodExpert.mono {dec : ℕ → (ℕ → 𝓨) → ℕ} {w' : ℝ}
    (h : SelectsGoodExpert S c g dec task θ u η w' d t) (hw : w ≤ w') :
    SelectsGoodExpert S c g dec task θ u η w d t where
  le_expertValue y hy := hw.trans (h.le_expertValue y hy)
  weight_ne_zero := h.weight_ne_zero
  log_one_div_weight_le := h.log_one_div_weight_le

/-- **The selection of the largest estimate selects good experts**, for weights of the answers. Let
the expert `e₀` have a value above `2 η`, with `η > 0`, let the experts of the answers other than
`i` have nonpositive values, and let the weight `v i` of `i` be nonzero. In every large enough
round, if the round is good for the tolerance `η`, the admitted expert with the largest estimate has
a value at least that of `e₀` minus `2 η`, and the weight `v i`, which is not too small. -/
lemma eventually_selectsGoodExpert_sel {j : ℕ → ℐ} {i : ℐ} {v : ℐ → ℝ≥0∞} {e₀ : ℕ} (hη : 0 < η)
    (he₀ : 2 * η < task.expertValue (S e₀) (g e₀) θ)
    (hwrong : ∀ e, j e ≠ i → task.expertValue (S e) (g e) θ ≤ 0) (hv0 : v i ≠ 0) :
    ∀ᶠ t in atTop, SelectsGoodExpert S c g (sel S c g) task θ (fun e ↦ v (j e)) η
      (task.expertValue (S e₀) (g e₀) θ - 2 * η) 1 t := by
  have hlen : Tendsto (fun t ↦ η * (roundStart t : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp strictMono_roundStart.tendsto_atTop).const_mul_atTop hη
  filter_upwards [eventually_sel_of_isGoodRound (S := S) (c := c) (g := g) he₀ hwrong,
    hlen.eventually_ge_atTop (Real.log (1 / (v i).toReal))] with t ht hvt
  have hgood (y : ℕ → 𝓨) (hy : ∀ s ∈ Icc (t / 1) t, IsGoodRound S c g (sel S c g) task θ η s y) :=
    ht y (hy t (by simp))
  exact ⟨fun y hy ↦ (hgood y hy).2, fun y hy ↦ by rwa [(hgood y hy).1],
    fun y hy ↦ by rwa [(hgood y hy).1]⟩

end DesignLearning

open DesignLearning

/-- For `b > 1 / R`, there are a rate `κ` with `κ b > 1`, and a value `w < R` and a tolerance
`η > 0` among those allowed by a frequent property `p`, with `κ ≤ w - 6 η` and `11 η < w`. -/
private lemma exists_rate_of_inv_lt {R : ℝ≥0∞} {p : ℝ≥0 → ℝ → Prop}
    (hsel : ∀ w : ℝ≥0, w < R → ∃ᶠ η in 𝓝[>] (0 : ℝ), p w η) {b : ℝ≥0} (hb : R⁻¹ < b) :
    ∃ (κ w : ℝ≥0) (η : ℝ), 1 < κ * b ∧ 0 < η ∧ 11 * η < w ∧ κ ≤ w - 6 * η ∧ p w η := by
  obtain ⟨κ, hκR, hκb⟩ := ENNReal.exists_nnreal_lt_one_lt_mul_of_inv_lt hb
  obtain ⟨w, hκw, hwR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hκR
  have hκw' : (κ : ℝ) < w := by exact_mod_cast hκw
  obtain ⟨η, hp, hη, hηw⟩ := ((hsel w hwR).and_eventually
    (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (w - κ) / 11))).exists
  exact ⟨κ, w, η, hκb, hη, by linarith [κ.coe_nonneg], by linarith, hp⟩

/-- If the selected experts keep the same answer from a round to the next with high probability, in
the rounds `t` with `2 ^ t` of order `log (1/δ)`, then they keep the same answer in the last `K`
rounds before each of these rounds. -/
private lemma eventually_measure_exists_ne_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : ℝ → Measure Ω} {f : ℝ → ℕ → Ω → ℐ}
    (hkeep : ∀ C : ℝ, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ δ in 𝓝[>] 0, ∀ t : ℕ,
      Real.log (1 / δ) ≤ C * 2 ^ t → 2 ^ t ≤ C * Real.log (1 / δ) →
        P δ {ω | f δ (t + 1) ω ≠ f δ t ω} ≤ ε)
    {C : ℝ} (hC : 0 ≤ C) {ε : ℝ≥0} (hε : 0 < ε) (K : ℕ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ t : ℕ, Real.log (1 / δ) ≤ C * 2 ^ t → 2 ^ t ≤ C * Real.log (1 / δ) →
      P δ {ω | ∃ s ∈ Icc (t - K) t, f δ s ω ≠ f δ t ω} ≤ ε := by
  filter_upwards [hkeep (C * 2 ^ K) (ε / (K + 1)) (by positivity),
    Real.tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop 0] with δ hδ hL t ht1 ht2
  have hstep (s : ℕ) (hs : s ∈ Ico (t - K) t) :
      P δ {ω | f δ (s + 1) ω ≠ f δ s ω} ≤ (ε / (K + 1) : ℝ≥0) := by
    rw [mem_Ico] at hs
    refine hδ s (ht1.trans ?_) ?_
    · rw [mul_assoc, ← pow_add]
      gcongr
      exacts [one_le_two, by omega]
    · calc (2 : ℝ) ^ s ≤ 2 ^ t := by gcongr; exacts [one_le_two, hs.2.le]
      _ ≤ C * Real.log (1 / δ) := ht2
      _ ≤ C * 2 ^ K * Real.log (1 / δ) := by
        gcongr
        exact le_mul_of_one_le_right hC (one_le_pow₀ one_le_two)
  refine (measure_exists_ne_le_sum (P δ) (f δ) (t - K) t).trans
    ((sum_le_card_nsmul _ _ _ hstep).trans ?_)
  rw [nsmul_eq_mul, Nat.card_Ico]
  have hcard : ((t - (t - K) : ℕ) : ℝ≥0) ≤ K + 1 := by exact_mod_cast (by omega : _ ≤ K + 1)
  calc ((t - (t - K) : ℕ) : ℝ≥0∞) * (ε / (K + 1) : ℝ≥0)
  _ ≤ ((K + 1) * (ε / (K + 1)) : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    gcongr
    exact_mod_cast hcard
  _ = ε := by rw [mul_div_cancel₀ _ (by positivity)]

namespace IdentTask

variable [Nonempty 𝓨] [MeasurableSpace ℐ]

/-! ### At one time -/

/-- **The algorithm has stopped by the time `n` if the window of `n` is good.** With `|g e| ≤ c e`
for every expert, let `0 < 11 η < w`. Then there is a number `K` of rounds such that, for every
large enough `n`, for every decision rule that selects an expert of value at least `w` in the rounds
`t ≥ t₁` (`SelectsGoodExpert`) and every `δ > 0`, if the rounds from `r / (2 d)` to `r` are good for
the tolerance `η`, for the round `r` of `n`, the algorithm has stopped after `n` observations

* if `log (1 / δ) ≤ (w - 11 η) / 5 * n`,
* or if `log (1 / δ) ≤ (w - 6 η) n` and the answers of the experts selected in the last `K` rounds
  before round `r` are that of round `r`. -/
theorem exists_eventually_stoppingTime_expertBetting_le {Ω : Type*} (O : ℕ → Ω → Unit)
    (X : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨) (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e)
    (a₀ : α) (j : ℕ → ℐ) (hη : 0 < η) (hηw : 11 * η < w) (t₁ : ℕ) :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ (dec : ℕ → (ℕ → 𝓨) → ℕ) (hdec : IsDecisionRule S c dec) (δ : ℝ),
      0 < δ → (∀ t ≥ t₁, SelectsGoodExpert S c g dec task θ u η w d t) → ∀ ω,
      (∀ s ∈ Icc (roundOf n / (2 * d)) (roundOf n),
        IsGoodRound S c g dec task θ η s fun k ↦ Y k ω) →
      (Real.log (1 / δ) ≤ (w - 11 * η) / 5 * n →
        (expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω ≤ n) ∧
      (Real.log (1 / δ) ≤ (w - 6 * η) * n →
        (∀ s ∈ Icc (roundOf n - K) (roundOf n),
          j (dec s fun k ↦ Y k ω) = j (dec (roundOf n) fun k ↦ Y k ω)) →
        (expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω ≤ n) := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (w / η) one_lt_two
  rw [div_lt_iff₀' hη] at hK
  refine ⟨K, ?_⟩
  filter_upwards [
    eventually_le_logWealth_dec_pred_of_isGoodRound (g := g) (w := w) task θ j hc hη (by linarith),
    eventually_le_logWealth_of_isGoodRound (g := g) task θ j hc hη (by linarith) hK.le,
    tendsto_roundOf_atTop.eventually_ge_atTop (2 * t₁ + 2)]
    with n hpred hconst hn dec hdec δ hδ hsel ω hgood
  set y : ℕ → 𝓨 := fun k ↦ Y k ω
  -- the window of a round of the second half is in the window of `n`
  have hwin {s : ℕ} (hs : s ∈ Icc (roundOf n / 2) (roundOf n)) :
      ∀ s' ∈ Icc (s / d) s, IsGoodRound S c g dec task θ η s' y :=
    fun s' hs' ↦ hgood s' (Icc_div_subset_Icc_div_mul hs d hs')
  have hsel {s : ℕ} (hs : s ∈ Icc (roundOf n / 2) (roundOf n)) :
      SelectsGoodExpert S c g dec task θ u η w d s :=
    hsel s (by have := (mem_Icc.1 hs).1; omega)
  have hval (s : ℕ) (hs : s ∈ Icc (roundOf n / 2) (roundOf n)) :
      IsGoodRound S c g dec task θ η s y ∧
        w ≤ task.expertValue (S (dec s y)) (g (dec s y)) θ :=
    ⟨hwin hs s (right_mem_Icc.2 (Nat.div_le_self s d)), (hsel hs).le_expertValue y (hwin hs)⟩
  -- the algorithm has stopped if the log-wealth of a selected answer exceeds `log (1 / δ) + η n`
  have hstop {s : ℕ} (hs : s ∈ Icc (roundOf n / 2) (roundOf n))
      (h : Real.log (1 / δ) + η * n ≤ logWealth S c g dec j (j (dec s y)) n y) :
      (expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω ≤ n := by
    refine stoppingTime_expertBetting_le_of_le_logWealth hdec hg a₀ hδ
      ((hsel hs).weight_ne_zero y (hwin hs)) (le_trans (add_le_add_right ?_ _) h)
    refine ((hsel hs).log_one_div_weight_le y (hwin hs)).trans ?_
    gcongr
    exact (strictMono_roundStart.monotone (mem_Icc.1 hs).2).trans (roundStart_roundOf_le n)
  refine ⟨fun hn' ↦ hstop (s := roundOf n - 1) (mem_Icc.2 ⟨by omega, by omega⟩) ?_,
    fun hn' hj ↦ hstop (right_mem_Icc.2 (Nat.div_le_self _ 2)) ?_⟩
  · linarith [hpred dec y hdec hval]
  · linarith [hconst dec _ y hdec hval hj]

/-! ### The expected stopping time -/

variable [MeasurableSingletonClass α] (hg : ∀ e, Measurable (g e)) (a₀ : α) (j : ℕ → ℐ)

/-- **The expected stopping time is finite.** With `|g e| ≤ c e` for every expert, let
`0 < 11 η < w` and `d ≠ 0`. If the decision rule selects an expert of value at least `w`
(`SelectsGoodExpert`) in every large enough round, then the expected stopping time of the algorithm
at `θ` is finite at every level `δ > 0`, whatever the answers of the selected experts. -/
theorem expectedStoppingTime_expertBetting_ne_top {dec : ℕ → (ℕ → 𝓨) → ℕ}
    (hdec : IsDecisionRule S c dec) (hc : ∀ e y, |g e y| ≤ c e) (hη : 0 < η) (hηw : 11 * η < w)
    (hd : d ≠ 0) (hsel : ∀ᶠ t in atTop, SelectsGoodExpert S c g dec task θ u η w d t) {δ : ℝ}
    (hδ : 0 < δ) :
    expectedStoppingTime (expertBetting S c g dec hdec hg a₀ j u δ)
      (Environment.bandit (task.ν θ)) ≠ ∞ := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 hsel
  have hseq := IT.isAlgEnvSeq_trajMeasure (samplingRule S c dec hdec a₀)
    (Environment.bandit (task.ν θ))
  have hrate : 0 < (w - 11 * η) / 5 := by linarith
  obtain ⟨_, hstop⟩ := exists_eventually_stoppingTime_expertBetting_le (task := task) (θ := θ)
    (u := u) (d := d) IT.obs IT.action IT.feedback hg hc a₀ j hη hηw t₁
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hstop.and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hrate).eventually_ge_atTop (Real.log (1 / δ))))
  refine ne_top_of_le_ne_top ?_ (expectedStoppingTime_le_add_tsum_measure_compl (T₀ := n₀)
    (E := fun n ↦ {ω | ∀ s ∈ Icc (roundOf n / (2 * d)) (roundOf n),
      IsGoodRound S c g dec task θ η s fun k ↦ IT.feedback k ω}) (by rwa [alg_expertBetting])
    fun n hn ω hω ↦ ((hn₀ n hn).1 dec hdec δ hδ ht₁ ω hω).1 (hn₀ n hn).2)
  -- the probabilities that a round of the window of `n` is bad are summable
  refine ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n₀, ne_top_of_le_ne_top
    (tsum_sum_badRoundBound_ne_top hη (by positivity : 2 * d ≠ 0)) ((tsum_le_tsum fun n ↦ ?_).trans
      (tsum_comp_le_tsum_of_injective (add_left_injective n₀) _))⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (hseq.measure_exists_not_isGoodRound_le hg hc hη.le _)
  simpa [and_assoc] using hω

/-- **The expected stopping time, for decision rules that depend on the level**
[EVR26, Note 59, Section 5]. Let `dec δ` be a decision rule for every level `δ`, let `|g e| ≤ c e`
for every expert, and let `R ∈ [0, ∞]`. At a model `θ`, assume that

* for every `w < R` there are arbitrarily small tolerances `η > 0` with some `d ≠ 0` such that, for
  all small enough `δ` and all large enough `t`, the rule `dec δ` selects in round `t` an expert of
  value at least `w` (`SelectsGoodExpert`);
* in the rounds `t` with `2 ^ t` of order `log (1/δ)`, the probability that the experts selected in
  the rounds `t` and `t + 1` have different answers tends to `0` as `δ → 0`, uniformly in `t`.

Then for every `b > 1 / R`, `E_θ[τ_δ] ≤ b log (1/δ)` for all small enough `δ > 0`. -/
theorem eventually_expectedStoppingTime_expertBetting_le {dec : ℝ → ℕ → (ℕ → 𝓨) → ℕ}
    (hdec : ∀ δ, IsDecisionRule S c (dec δ)) (hc : ∀ e y, |g e y| ≤ c e) {R : ℝ≥0∞}
    (hsel : ∀ w : ℝ≥0, w < R → ∃ᶠ η in 𝓝[>] (0 : ℝ), ∃ d ≠ 0, ∀ᶠ p : ℝ × ℕ in 𝓝[>] 0 ×ˢ atTop,
      SelectsGoodExpert S c g (dec p.1) task θ u η w d p.2)
    (hkeep : ∀ C : ℝ, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ δ in 𝓝[>] 0, ∀ t : ℕ,
      Real.log (1 / δ) ≤ C * 2 ^ t → 2 ^ t ≤ C * Real.log (1 / δ) →
        trajMeasure (samplingRule S c (dec δ) (hdec δ) a₀) (Environment.bandit (task.ν θ))
          {ω | j (dec δ (t + 1) fun k ↦ IT.feedback k ω) ≠
            j (dec δ t fun k ↦ IT.feedback k ω)} ≤ ε)
    {b : ℝ≥0} (hb : R⁻¹ < b) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (expertBetting S c g (dec δ) (hdec δ) hg a₀ j u δ)
      (Environment.bandit (task.ν θ)) ≤ b * ENNReal.ofReal (Real.log (1 / δ)) := by
  obtain ⟨κ, w, η, hκb, hη, hη11, hκw, d, hd, hsel⟩ := exists_rate_of_inv_lt hsel hb
  obtain ⟨κ', hκ'0, hκ'⟩ : ∃ κ' : ℝ≥0, 0 < κ' ∧ (κ' : ℝ) = (w - 11 * η) / 5 :=
    ⟨((w - 11 * η) / 5).toNNReal, Real.toNNReal_pos.2 (by linarith),
      Real.coe_toNNReal _ (by linarith)⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hsel
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 hq
  obtain ⟨K, hstop⟩ := exists_eventually_stoppingTime_expertBetting_le (task := task) (θ := θ)
    (u := u) (d := d) IT.obs IT.action IT.feedback hg hc a₀ j hη hη11 t₁
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hstop.and
    (eventually_le_mul_two_pow_roundOf (C := 3) (by norm_num))).and (eventually_ge_atTop 1))
  -- the probability that a round of the window of `n` is bad
  have hbad (δ : ℝ) (n : ℕ) := (IT.isAlgEnvSeq_trajMeasure (samplingRule S c (dec δ) (hdec δ) a₀)
    (Environment.bandit (task.ν θ))).measure_exists_not_isGoodRound_le hg hc hη.le
      (Icc (roundOf n / (2 * d)) (roundOf n))
  refine eventually_expectedStoppingTime_le_mul_log hκ'0 hκb (n₀ := n₀)
    (tsum_sum_badRoundBound_ne_top hη (by positivity : 2 * d ≠ 0)) ?_ fun ε hε ↦ ?_
  · -- late times: the algorithm has stopped, whatever the answers
    filter_upwards [self_mem_nhdsWithin, hp] with δ hδ hpδ n hn hlog
    rw [alg_expertBetting]
    refine (measure_mono fun ω hω ↦ ?_).trans (hbad δ n)
    by_contra hgood
    exact hω (((hn₀ n hn).1.1 (dec δ) (hdec δ) δ hδ (fun t ht ↦ hpq hpδ (ht₁ t ht)) ω
      (by simpa [and_assoc] using hgood)).1 (by rwa [hκ'] at hlog))
  · -- times of order `log (1 / δ)`: it has stopped if the answer has not changed
    filter_upwards [self_mem_nhdsWithin, hp, eventually_measure_exists_ne_le
      (f := fun δ t ω ↦ j (dec δ t fun k ↦ IT.feedback k ω)) hkeep
      (by positivity : (0 : ℝ) ≤ max (3 * κ) (2 / κ')) hε K] with δ hδ hpδ hkeepδ n hn hlog' hlog
    rw [alg_expertBetting]
    obtain ⟨⟨hstop, hlen⟩, hn1⟩ := hn₀ n hn
    refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
      (add_le_add (hbad δ n) (hkeepδ (roundOf n) ?_ ?_)))
    · by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      exact hω ((hstop (dec δ) (hdec δ) δ hδ (fun t ht ↦ hpq hpδ (ht₁ t ht)) ω
        (by simpa [and_assoc] using hcon.1)).2 (hlog.trans (by gcongr))
        (by simpa [and_assoc] using hcon.2))
    · -- `log (1 / δ) ≤ κ n ≤ 3 κ 2 ^ t` in the round `t` of `n`
      calc Real.log (1 / δ) ≤ κ * (3 * 2 ^ roundOf n) := hlog.trans (by gcongr)
      _ = 3 * κ * 2 ^ roundOf n := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
    · -- `2 ^ t ≤ n + 1 ≤ 2 n ≤ 2 / κ' * log (1 / δ)`
      have h1 : (2 : ℝ) ^ roundOf n ≤ n + 1 := by exact_mod_cast two_pow_roundOf_le n
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hL : 0 ≤ Real.log (1 / δ) := le_trans (by positivity) hlog'.le
      calc (2 : ℝ) ^ roundOf n ≤ 2 / κ' * (κ' * n) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
            linarith
      _ ≤ 2 / κ' * Real.log (1 / δ) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **The expected stopping time, for one decision rule** [EVR26, Note 59, Section 5]. Let
`|g e| ≤ c e` for every expert, and let `R ∈ [0, ∞]`. At a model `θ`, assume that

* for every `w < R` there are arbitrarily small tolerances `η > 0` with some `d ≠ 0` such that, for
  all large enough `t`, the decision rule selects in round `t` an expert of value at least `w`
  (`SelectsGoodExpert`);
* the probability that the experts selected in the rounds `t` and `t + 1` have different answers
  tends to `0` as `t → ∞`.

Then for every `b > 1 / R`, `E_θ[τ_δ] ≤ b log (1/δ)` for all small enough `δ > 0`. -/
theorem eventually_expectedStoppingTime_expertBetting_le_of_tendsto {dec : ℕ → (ℕ → 𝓨) → ℕ}
    (hdec : IsDecisionRule S c dec) (hc : ∀ e y, |g e y| ≤ c e) {R : ℝ≥0∞}
    (hsel : ∀ w : ℝ≥0, w < R → ∃ᶠ η in 𝓝[>] (0 : ℝ), ∃ d ≠ 0, ∀ᶠ t in atTop,
      SelectsGoodExpert S c g dec task θ u η w d t)
    (hkeep : Tendsto (fun t ↦ trajMeasure (samplingRule S c dec hdec a₀)
      (Environment.bandit (task.ν θ)) {ω | j (dec (t + 1) fun k ↦ IT.feedback k ω) ≠
        j (dec t fun k ↦ IT.feedback k ω)}) atTop (𝓝 0))
    {b : ℝ≥0} (hb : R⁻¹ < b) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (expertBetting S c g dec hdec hg a₀ j u δ)
      (Environment.bandit (task.ν θ)) ≤ b * ENNReal.ofReal (Real.log (1 / δ)) := by
  refine eventually_expectedStoppingTime_expertBetting_le hg a₀ j (dec := fun _ ↦ dec)
    (fun _ ↦ hdec) hc (fun w hw ↦ (hsel w hw).mono fun η ↦ ?_) (fun C ε hε ↦ ?_) hb
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, h.prod_inr _⟩
  · obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
      (hkeep.eventually_le_const (ENNReal.coe_pos.2 hε))
    filter_upwards [Real.tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop (|C| * 2 ^ t₀)]
      with δ hδ t ht _
    -- a round `t` with `log (1 / δ) ≤ C 2 ^ t` is after round `t₀`
    refine ht₀ t (not_lt.1 fun htt₀ ↦ hδ.not_ge (ht.trans ?_))
    gcongr
    exacts [le_abs_self C, one_le_two]

/-! ### Almost sure bounds -/

/-- **Almost surely, `τ_δ ≤ b log (1/δ)` for small `δ`.** Let `|g e| ≤ c e` for every expert, and
let `R ∈ [0, ∞]`. At a model `θ`, assume that

* for every `w < R` there are arbitrarily small tolerances `η > 0` with some `d ≠ 0` such that, for
  all large enough `t`, the decision rule selects in round `t` an expert of value at least `w`
  (`SelectsGoodExpert`);
* along a run of the sampling rule against the laws of the arms at `θ`, almost surely, the experts
  selected in all large enough rounds have the same answer.

Then along this run, almost surely, for every `b > 1 / R`, `τ_δ ≤ b log (1/δ)` for all small enough
`δ > 0`. -/
theorem ae_eventually_stoppingTime_expertBetting_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    {dec : ℕ → (ℕ → 𝓨) → ℕ} {hdec : IsDecisionRule S c dec}
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) {R : ℝ≥0∞}
    (hsel : ∀ w : ℝ≥0, w < R → ∃ᶠ η in 𝓝[>] (0 : ℝ), ∃ d ≠ 0, ∀ᶠ t in atTop,
      SelectsGoodExpert S c g dec task θ u η w d t)
    (hkeep : ∀ᵐ ω ∂P, ∀ᶠ t in atTop,
      j (dec (t + 1) fun k ↦ Y k ω) = j (dec t fun k ↦ Y k ω)) :
    ∀ᵐ ω ∂P, ∀ b : ℝ≥0, R⁻¹ < b → ∀ᶠ δ in 𝓝[>] 0,
      ENat.toENNReal ((expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω) ≤
        b * ENNReal.ofReal (Real.log (1 / δ)) := by
  filter_upwards [h.ae_forall_eventually_isGoodRound hg hc, hkeep] with ω hgood hkeep b hb
  obtain ⟨κ, w, η, hκb, hη, hη11, hκw, d, hd, hsel⟩ := exists_rate_of_inv_lt hsel hb
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 hsel
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.1 ((hgood η hη).and hkeep)
  -- the window of a large time is good, and the answer does not change in it
  obtain ⟨K, hstop⟩ := exists_eventually_stoppingTime_expertBetting_le (task := task) (θ := θ)
    (u := u) (d := d) O X Y hg hc a₀ j hη hη11 t₁
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (hstop.and (tendsto_roundOf_atTop.eventually_ge_atTop (max (2 * d * t₂) (t₂ + K))))
  filter_upwards [self_mem_nhdsWithin, Real.eventually_exists_add_le_mul_and_forall_add_le_mul hκb
    0 n₀ ENNReal.zero_ne_top] with δ hδ ⟨N, hN, hNb, hNκ⟩
  obtain ⟨hstop, hNt⟩ := hn₀ N hN
  rw [max_le_iff] at hNt
  rw [add_zero] at hNb
  refine (ENat.toENNReal_le_natCast.2 ((hstop dec hdec δ hδ ht₁ ω fun s hs ↦ (ht₂ s ?_).1).2 ?_
    fun s hs ↦ ?_)).trans hNb
  · exact ((Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; exact hNt.1)).trans
      (mem_Icc.1 hs).1
  · have := hNκ N le_rfl
    rw [add_zero] at this
    exact this.trans (by gcongr)
  · rw [mem_Icc] at hs
    exact (Nat.rel_of_forall_rel_succ_of_le_of_le (· = ·) (fun m hm ↦ (ht₂ m hm).2.symm)
      (by omega) hs.2)

end IdentTask

end LMLExplore.Identification
