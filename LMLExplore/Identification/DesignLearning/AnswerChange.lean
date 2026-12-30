/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.Growth
public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.Expert.MaxRate
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add

/-!
# The algorithm that learns the design can be twice as slow with several correct answers

The algorithm that learns the design, `designLearning`, bets the observations of round `t`, about
`2 ^ t` of them, on the answer of the expert with the largest estimate, and stops when the product
of one answer reaches its threshold. At a model `θ` with a single correct answer at which its
experts determine the rate `D*`, its expected number of observations is `log (1/δ) / D*` to first
order (`IdentTask.tendsto_expectedStoppingTime_designLearning_div_log`, in the namespace
`LMLExplore.Identification`). If several answers are correct, the experts can determine the largest
rate `D_max(θ)` of an answer (`LMLExplore.Identification.IdentTask.DeterminesMaxRate`) while the
answer of the selected expert changes from time to time. This file proves that the algorithm can
then use about `2 log (1/δ) / D_max(θ)` observations at arbitrarily small levels `δ`
[EVR26, Note 59, Proposition 11].

* **The round of a change.** Let the values of the experts be at most `V`, and let the answer of the
  expert selected in round `M` be different from those of the many rounds before. The product of
  every other answer has a logarithm of about at most `V 2 ^ M` at the start of round `M`, and does
  not move in this round. The product of the new answer has not moved in the rounds before, and has
  a logarithm of about at most `V 2 ^ M` at the end of round `M`. So for `log (1/δ)` slightly above
  `V 2 ^ M`, the algorithm has not stopped at the end of round `M`, after `2 ^ (M + 1)`
  observations.
* **Experts that are admitted late.** `designLearning` admits an expert `e` from the round
  `2 ^ (e + ∑ a, S e a + c e)` on, where `c e` is a bound of `|g e|` that the user chooses. With
  bounds that grow fast enough, almost surely, for every large enough `e`, all the rounds after the
  admission of `e` are good for a tolerance below the differences between the value of `e` and those
  of the experts before `e`. If the values strictly increase, the rule then selects `e` from its
  admission to that of `e + 1`. If moreover consecutive experts have different answers, the answer
  changes at each admission.

## Main statements

* `LMLExplore.Identification.DesignLearning.logWealth_le_of_isGoodRound_of_ne`: the bound on the
  log-wealth of an answer until the end of the round of a change of answer.
* `Learning.IsAlgEnvSeq.ae_eventually_two_pow_le_stoppingTime_expertBetting`,
  `Learning.IsAlgEnvSeq.two_mul_inv_le_limsup_expectedStoppingTime_expertBetting_div_log`: for any
  decision rule whose answers change at rounds `M k → ∞` after more and more rounds without the new
  answer, the algorithm uses at least `2 ^ (M k + 1)` observations at levels `δ` with `log (1/δ)`
  close to `V 2 ^ M k`, and `limsup E_θ[τ_δ] / log (1/δ) ≥ 2 / V`.
* `exists_bound_two_mul_inv_maxRate_le_limsup_expectedStoppingTime_designLearning_div_log`,
  in the namespace `LMLExplore.Identification.IdentTask`: for experts that determine `D_max` with
  increasing values and answers that change at each step, `designLearning` with some bounds `c` has
  `limsup E_θ[τ_δ] / log (1/δ) ≥ 2 / D_max(θ)`.
* `exists_isExpert_two_mul_inv_maxRate_le_limsup_expectedStoppingTime_designLearning_div_log`,
  in the same namespace: such experts exist at every model `θ` at which, for every `t < D_max(θ)`,
  at least two answers have a rate above `t`.

## Implementation notes

The statements and proofs are adapted from
`EValuesResearch/Results/SeveralAnswers/SwitchingExperts.lean` and
`EValuesResearch/Results/SeveralAnswers/UpperBound.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`. There the statements are for `designLearning` only, the bounds that admit the experts
late are for experts of one observation with a common bound, and the experts that determine `D_max`
are explicit, for the task of `LMLExplore/Identification/Examples/TwoCorrectAnswers.lean` with
`p = 1/2` and `q = 1/4`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 5.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Finset
open scoped ENNReal Topology

namespace LMLExplore.Identification

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨}
  {S : ℕ → α → ℕ} {c : ℕ → ℕ} {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ}
  {dec : ℕ → (ℕ → 𝓨) → ℕ} {j : ℕ → ℐ} {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {V : ℝ} {M : ℕ → ℕ}

namespace DesignLearning

/-! ### The log-wealths in the round of a change of answer -/

/-- **The log-wealths before the end of the round of a change of answer**
[EVR26, Note 59, proof of Proposition 11]. With `|g e| ≤ c e` for every expert, let the rounds from
`p` to `t` be good for the opposite functions `-g e` and the tolerance `η ≥ 0`, let those of their
selected experts that have the answer `i` have values at most `V ≥ 0`, and let the answers of the
experts selected in the `K` rounds before round `t`, with `p + K < t`, be different from that of the
expert selected in round `t`. Then the log-wealth of `i` is at most
`(V + η) (1 + 2 ^ (-K)) 2 ^ t + p 2 ^ p` until the end of round `t`. -/
theorem logWealth_le_of_isGoodRound_of_ne (hdec : IsDecisionRule S c dec)
    (hc : ∀ e y, |g e y| ≤ c e) (hV : 0 ≤ V) {η : ℝ} (hη : 0 ≤ η) {p K t n : ℕ} (hpK : p + K < t)
    {y : ℕ → 𝓨} {i : ℐ}
    (hv : ∀ u ∈ Icc p t, j (dec u y) = i → task.expertValue (S (dec u y)) (g (dec u y)) θ ≤ V)
    (hgood : ∀ u ∈ Icc p t, IsGoodRound S c (-g) dec task θ η u y)
    (hne : ∀ u ∈ Ico (t - K) t, j (dec u y) ≠ j (dec t y)) (hn : n ≤ roundStart (t + 1)) :
    logWealth S c g dec j i n y ≤ (V + η) * (1 + (1 / 2) ^ K) * 2 ^ t + p * 2 ^ p := by
  have h0 : 0 ≤ (V + η) * ((1 / 2) ^ K * 2 ^ t) := by positivity
  have hstart {q : ℕ} (hpq : p ≤ q) (hqt : q ≤ t) :
      logWealth S c g dec j i (roundStart q) y ≤ (V + η) * 2 ^ q + p * 2 ^ p :=
    have hsub : Ico p q ⊆ Icc p t := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hqt)
    logWealth_roundStart_le_of_isGoodRound hdec hc hV hη hpq (fun u hu ↦ hv u (hsub hu))
      fun u hu ↦ hgood u (hsub hu)
  have ht : t ∈ Icc p t := mem_Icc.2 ⟨by omega, le_rfl⟩
  rcases le_or_gt n (roundStart t) with hnt | hnt
  · -- before round `t`
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hsub : Icc p s ⊆ Icc p (s + 1) := Icc_subset_Icc_right (Nat.le_succ s)
    have h := logWealth_le_of_isGoodRound (j := j) (i := i) hdec hc hV hη (by omega)
      (fun u hu ↦ hv u (hsub hu)) (fun u hu ↦ hgood u (hsub hu)) hnt
    linarith
  by_cases hi : j (dec t y) = i
  · -- in round `t`, the answer that bets did not bet in the `K` rounds before
    have h1 := logWealth_eq_logWealth_roundStart_of_forall_ne (S := S) (c := c) (g := g) (i := i)
      (strictMono_roundStart.monotone (Nat.sub_le t K)) fun u hu1 hu2 ↦ by
        rw [← hi]
        exact hne u (mem_Ico.2 ⟨hu1, strictMono_roundStart.lt_iff_lt.1 hu2⟩)
    have h2 := hstart (show p ≤ t - K by omega) (Nat.sub_le t K)
    have h3 := logWealth_sub_le_of_isGoodRound (j := j) (i := i) hV hη (hv t ht)
      (hgood t ht) hnt.le hn
    have h4 : (2 : ℝ) ^ (t - K) = (1 / 2) ^ K * 2 ^ t := by
      rw [← pow_sub_mul_pow (2 : ℝ) (show K ≤ t by omega), one_div, inv_pow]
      field_simp
    rw [h1] at h3
    rw [h4] at h2
    linarith
  · -- in round `t`, the other answers do not bet
    have h1 := logWealth_eq_logWealth_roundStart_of_forall_ne (S := S) (c := c) (g := g) (j := j)
      (i := i) (dec := dec) (y := y) hnt.le fun u hu1 hu2 ↦ by
        have := strictMono_roundStart.lt_iff_lt.1 (hu2.trans_le hn)
        rwa [show u = t by omega]
    linarith [hstart (mem_Icc.1 ht).1 le_rfl]

/-- Let the experts have values at most `V`, let all large rounds be good for the opposite functions
and every tolerance, and let the answer of the expert selected in round `M k → ∞` be different from
those of the `K` rounds before, for every `K` and every large enough `k`. Then for every `r > 0`
above `V` and every large enough `k`, all the log-wealths are below `r 2 ^ M k` until the end of
round `M k`. -/
private lemma eventually_forall_logWealth_lt (hdec : IsDecisionRule S c dec)
    (hc : ∀ e y, |g e y| ≤ c e) (hv : ∀ e, task.expertValue (S e) (g e) θ ≤ V) {y : ℕ → 𝓨}
    (hgood : ∀ η > 0, ∀ᶠ t in atTop, IsGoodRound S c (-g) dec task θ η t y)
    (hM : Tendsto M atTop atTop)
    (hne : ∀ K, ∀ᶠ k in atTop, ∀ u ∈ Ico (M k - K) (M k), j (dec u y) ≠ j (dec (M k) y))
    {r : ℝ} (hVr : V < r) (hr : 0 < r) :
    ∀ᶠ k in atTop, ∀ n ≤ roundStart (M k + 1), ∀ i,
      logWealth S c g dec j i n y < r * 2 ^ M k := by
  obtain ⟨η, hη, hηr⟩ : ∃ η > 0, max V 0 + η < r :=
    ⟨(r - max V 0) / 2, by linarith [max_lt hVr hr], by linarith [max_lt hVr hr]⟩
  -- a number `K` of rounds and the start `p` of the good rounds
  have hlim : Tendsto (fun K : ℕ ↦ (max V 0 + η) * (1 + (1 / 2) ^ K)) atTop
      (𝓝 (max V 0 + η)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_add 1).const_mul (max V 0 + η)
  obtain ⟨K, hK⟩ := (hlim.eventually_lt_const hηr).exists
  obtain ⟨p, hp⟩ := eventually_atTop.1 (hgood η hη)
  have hpow : Tendsto (fun k ↦ (r - (max V 0 + η) * (1 + (1 / 2) ^ K)) * 2 ^ M k) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hM).const_mul_atTop (sub_pos.2 hK)
  filter_upwards [hM.eventually_gt_atTop (p + K), hpow.eventually_gt_atTop (p * 2 ^ p), hne K]
    with k hk hpk hnek n hn i
  have h := logWealth_le_of_isGoodRound_of_ne (task := task) (θ := θ) hdec hc (le_max_right V 0)
    hη.le hk (i := i) (fun u _ _ ↦ (hv _).trans (le_max_left V 0))
    (fun u hu ↦ hp u (mem_Icc.1 hu).1) hnek hn
  linarith

end DesignLearning

open DesignLearning

/-- If `f (exp (-r 2 ^ M k))` is asymptotically at least `2 ^ (M k + 1)` for every `r > 0` above `V`
and some `M k → ∞`, the upper limit of `f δ / log (1/δ)` as `δ → 0⁺` is at least `2 / V`. -/
private lemma two_mul_inv_ofReal_le_limsup {f : ℝ → ℝ≥0∞} (hM : Tendsto M atTop atTop)
    (h : ∀ r, V < r → 0 < r →
      1 ≤ liminf (fun k ↦ f (Real.exp (-(r * 2 ^ M k))) / 2 ^ (M k + 1)) atTop) :
    2 * (ENNReal.ofReal V)⁻¹ ≤
      limsup (fun δ ↦ f δ / ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
  have key {r : ℝ} (hVr : V < r) (hr : 0 < r) : 2 * (ENNReal.ofReal r)⁻¹ ≤
      limsup (fun δ ↦ f δ / ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
    have hδ : Tendsto (fun k ↦ Real.exp (-(r * 2 ^ M k))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hM).const_mul_atTop hr),
          .of_forall fun k ↦ Real.exp_pos _⟩
    have heq (k : ℕ) : f (Real.exp (-(r * 2 ^ M k))) /
        ENNReal.ofReal (Real.log (1 / Real.exp (-(r * 2 ^ M k)))) =
          2 * (ENNReal.ofReal r)⁻¹ * (f (Real.exp (-(r * 2 ^ M k))) / 2 ^ (M k + 1)) := by
      have hlog : ENNReal.ofReal (Real.log (1 / Real.exp (-(r * 2 ^ M k)))) =
          ENNReal.ofReal r * 2 ^ M k := by
        simp [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_pow]
      rw [hlog, pow_succ]
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (.inr (by simp)) (.inr (by simp)),
        ENNReal.mul_inv (.inr (by simp)) (.inr (by simp))]
      generalize f (Real.exp (-(r * 2 ^ M k))) = x
      calc x * ((ENNReal.ofReal r)⁻¹ * (2 ^ M k)⁻¹)
      _ = 2 * 2⁻¹ * (x * ((ENNReal.ofReal r)⁻¹ * (2 ^ M k)⁻¹)) := by
        rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ = _ := by ring
    calc 2 * (ENNReal.ofReal r)⁻¹
    _ ≤ 2 * (ENNReal.ofReal r)⁻¹ *
        liminf (fun k ↦ f (Real.exp (-(r * 2 ^ M k))) / 2 ^ (M k + 1)) atTop :=
      le_mul_of_one_le_right' (h r hVr hr)
    _ = liminf (fun k ↦ f (Real.exp (-(r * 2 ^ M k))) /
        ENNReal.ofReal (Real.log (1 / Real.exp (-(r * 2 ^ M k))))) atTop := by
      simp_rw [heq]
      exact (ENNReal.liminf_const_mul_of_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hr).ne'))).symm
    _ ≤ limsup (fun k ↦ f (Real.exp (-(r * 2 ^ M k))) /
        ENNReal.ofReal (Real.log (1 / Real.exp (-(r * 2 ^ M k))))) atTop := liminf_le_limsup
    _ ≤ _ := (limsup_comp (fun δ ↦ f δ / ENNReal.ofReal (Real.log (1 / δ))) _ atTop).trans_le
      (limsup_le_limsup_of_le hδ)
  -- let `r` decrease to the positive part of `V`
  have hlim : Tendsto (fun r ↦ 2 * (ENNReal.ofReal r)⁻¹) (𝓝[>] (max V 0))
      (𝓝 (2 * (ENNReal.ofReal (max V 0))⁻¹)) :=
    (ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto _).inv
      (.inr ENNReal.ofNat_ne_top)).mono_left nhdsWithin_le_nhds
  rw [show ENNReal.ofReal (max V 0) = ENNReal.ofReal V by simp] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact key ((le_max_left V 0).trans_lt hr) ((le_max_right V 0).trans_lt hr)

end LMLExplore.Identification

open LMLExplore.Identification LMLExplore.Identification.DesignLearning

namespace Learning.IsAlgEnvSeq

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {j : ℕ → ℐ} {u : ℕ → ℝ≥0∞} {a₀ : α}
  {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {V : ℝ} {M : ℕ → ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-! ### The stopping time of an algorithm that changes its answer at given rounds -/

section ExpertBetting

variable [MeasurableSpace ℐ] {dec : ℕ → (ℕ → 𝓨) → ℕ} {hdec : IsDecisionRule S c dec}

/-- **The algorithm does not stop before the end of the round of a change of answer.** Along a run
of the sampling rule of a decision rule against the laws of the arms at `θ`, with measurable
functions `g e`, `|g e| ≤ c e` and weights `u e ≤ 1` for every expert, let the experts have values
at most `V` at `θ`, and let `M k → ∞` be such that almost surely, for every `K` and every large
enough `k`, the answer of the expert selected in round `M k` is different from those of the `K`
rounds before. Then almost surely, for every `r > 0` above `V` and every large enough `k`, the
algorithm `expertBetting` at the level `δ` with `log (1/δ) = r 2 ^ M k` uses at least
`2 ^ (M k + 1)` observations. -/
theorem ae_eventually_two_pow_le_stoppingTime_expertBetting
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) (hu : ∀ e, u e ≤ 1)
    (hv : ∀ e, task.expertValue (S e) (g e) θ ≤ V) (hM : Tendsto M atTop atTop)
    (hne : ∀ᵐ ω ∂P, ∀ K, ∀ᶠ k in atTop, ∀ t ∈ Ico (M k - K) (M k),
      j (dec t fun n ↦ Y n ω) ≠ j (dec (M k) fun n ↦ Y n ω)) :
    ∀ᵐ ω ∂P, ∀ r, V < r → 0 < r → ∀ᶠ k in atTop, 2 ^ (M k + 1) ≤ ENat.toENNReal
      ((expertBetting S c g dec hdec hg a₀ j u (Real.exp (-(r * 2 ^ M k)))).stoppingTime
        O X Y ω) := by
  filter_upwards [h.ae_forall_eventually_isGoodRound (g := -g) (fun e ↦ (hg e).neg)
    (by simpa using hc), hne] with ω hgood hne r hVr hr
  filter_upwards [eventually_forall_logWealth_lt hdec hc hv hgood hM hne hVr hr] with k hk
  have hlt := lt_stoppingTime_expertBetting_of_forall_logWealth_lt (O := O) (X := X) (j := j) hdec
    hg a₀ (Real.exp_pos (-(r * 2 ^ M k))) hu (n := roundStart (M k + 1)) fun n hn e ↦ by
      simpa using hk n hn (j e)
  calc (2 : ℝ≥0∞) ^ (M k + 1)
  _ ≤ (roundStart (M k + 1) + 1 : ℕ) := by exact_mod_cast two_pow_le_roundStart_add_one (M k + 1)
  _ ≤ _ := ENat.natCast_le_toENNReal.2 <| by
    rw [Nat.cast_add_one]
    exact Order.add_one_le_of_lt (α := ℕ∞) hlt

/-- **An algorithm that changes its answer is slow at some levels, in expectation**
(generalizing [EVR26, Note 59, Proposition 11]). Under the hypotheses of
`Learning.IsAlgEnvSeq.ae_eventually_two_pow_le_stoppingTime_expertBetting`, the expected stopping
times of the algorithm satisfy `limsup E_θ[τ_δ] / log (1/δ) ≥ 2 / V` as `δ → 0⁺`, in `ℝ≥0∞`, with
`2 / V = ∞` if `V ≤ 0`. -/
theorem two_mul_inv_le_limsup_expectedStoppingTime_expertBetting_div_log
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) (hu : ∀ e, u e ≤ 1)
    (hv : ∀ e, task.expertValue (S e) (g e) θ ≤ V) (hM : Tendsto M atTop atTop)
    (hne : ∀ᵐ ω ∂P, ∀ K, ∀ᶠ k in atTop, ∀ t ∈ Ico (M k - K) (M k),
      j (dec t fun n ↦ Y n ω) ≠ j (dec (M k) fun n ↦ Y n ω)) :
    2 * (ENNReal.ofReal V)⁻¹ ≤ limsup (fun δ ↦ expectedStoppingTime
      (expertBetting S c g dec hdec hg a₀ j u δ) (Environment.bandit (task.ν θ)) /
        ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
  refine two_mul_inv_ofReal_le_limsup hM fun r hVr hr ↦ ?_
  set A : ℕ → IdentAlg Unit α 𝓨 ℐ := fun k ↦
    expertBetting S c g dec hdec hg a₀ j u (Real.exp (-(r * 2 ^ M k)))
  -- Fatou's lemma
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
  _ ≤ ∫⁻ ω, liminf (fun k ↦ ENat.toENNReal ((A k).stoppingTime O X Y ω) / 2 ^ (M k + 1))
      atTop ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [h.ae_eventually_two_pow_le_stoppingTime_expertBetting hg hc hu hv hM hne]
      with ω hω
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hω r hVr hr] with k hk
    rwa [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp)), one_mul]
  _ ≤ liminf (fun k ↦ ∫⁻ ω, ENat.toENNReal ((A k).stoppingTime O X Y ω) / 2 ^ (M k + 1) ∂P)
      atTop :=
    lintegral_liminf_le fun k ↦ ((A k).measurable_toENNReal_stoppingTime h.measurable_obs
      h.measurable_action h.measurable_feedback).div_const _
  _ = _ := by
    refine congrArg (liminf · atTop) (funext fun k ↦ ?_)
    rw [← IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime (by rwa [alg_expertBetting]),
      lintegral_div_const _ (by positivity)]

end ExpertBetting

/-! ### Experts that are admitted late -/

/-- Let the values at `θ` of the experts strictly increase, and let the expert `e` be admitted from
round `2 ^ A e` on, `A e = e + ∑ a, S e a + c e`, where `A` strictly increases. Let `η e ≥ 0` be
such that the value of `e` exceeds those of the experts before `e` by more than `2 η e`, and let the
bounds on the probabilities of a bad round for `η e` after round `2 ^ A e` be summable over `e`.
Then along a run of the rule that selects the largest estimate, almost surely, for every large
enough `e`, this rule selects `e` from the admission of `e` to that of `e + 1`. -/
private lemma ae_eventually_sel_eq (hg : ∀ e, Measurable (g e))
    (h : IsAlgEnvSeq O X Y (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
      (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) (hA : StrictMono fun e ↦ e + ∑ a, S e a + c e)
    {η : ℕ → ℝ} (hη : ∀ e, 0 ≤ η e)
    (hgap : ∀ e, ∀ e' < e, task.expertValue (S e') (g e') θ + 2 * η e <
      task.expertValue (S e) (g e) θ)
    (hT : ∑' e, ∑' t, ENNReal.ofReal (badRoundBound (η e) (t + 2 ^ (e + ∑ a, S e a + c e))) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᶠ e in atTop, ∀ t ∈ Ico (2 ^ (e + ∑ a, S e a + c e))
      (2 ^ (e + 1 + ∑ a, S (e + 1) a + c (e + 1))), sel S c g t (fun n ↦ Y n ω) = e := by
  filter_upwards [h.ae_eventually_forall_ge_isGoodRound hg hc hη hT] with ω hω
  filter_upwards [hω] with e he t ht
  rw [mem_Ico] at ht
  refine (he t ht.1).sel_eq (mem_admittedSet.2 (Nat.le_log_of_pow_le one_lt_two ht.1))
    fun e' he' hne ↦ hgap e e' ?_
  have hlt : e' < e + 1 := hA.lt_iff_lt.1
    ((mem_admittedSet.1 he').trans_lt (Nat.log_lt_of_lt_pow' (by omega) ht.2))
  omega

end Learning.IsAlgEnvSeq

namespace LMLExplore.Identification.IdentTask

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨}
  {S : ℕ → α → ℕ} {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {j : ℕ → ℐ}
  {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}

/-- For bounded experts whose values at `θ` strictly increase, bounds `c` and tolerances `η` that
satisfy the hypotheses of `ae_eventually_sel_eq`. -/
private lemma exists_bound_strictMono (hb : ∀ e, ∃ C, ∀ y, |g e y| ≤ C)
    (hv : StrictMono fun e ↦ task.expertValue (S e) (g e) θ) :
    ∃ (c : ℕ → ℕ) (η : ℕ → ℝ), (∀ e y, |g e y| ≤ c e) ∧
      StrictMono (fun e ↦ e + ∑ a, S e a + c e) ∧ (∀ e, 0 ≤ η e) ∧
      (∀ e, ∀ e' < e, task.expertValue (S e') (g e') θ + 2 * η e <
        task.expertValue (S e) (g e) θ) ∧
      ∑' e, ∑' t, ENNReal.ofReal (badRoundBound (η e) (t + 2 ^ (e + ∑ a, S e a + c e))) ≠ ∞ := by
  choose C hC using hb
  have hgap (e : ℕ) : ∃ η > 0, ∀ e' < e, task.expertValue (S e') (g e') θ + 2 * η <
      task.expertValue (S e) (g e) θ := by
    rcases e with _ | e
    · exact ⟨1, one_pos, by simp⟩
    have hlt := hv (Nat.lt_succ_self e)
    refine ⟨(task.expertValue (S (e + 1)) (g (e + 1)) θ - task.expertValue (S e) (g e) θ) / 3,
      by simpa using hlt, fun e' he' ↦ ?_⟩
    have hle := hv.monotone (Nat.lt_succ_iff.1 he')
    simp only at hlt hle
    linarith
  choose η hη hηv using hgap
  obtain ⟨ε, hε, hεsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  choose T hT using fun e ↦ eventually_atTop.1 (eventually_tsum_badRoundBound_le (hη e) (hε e))
  -- the bound `c e` exceeds `T e`, and the total size and the bound of the expert `e - 1`
  let c : ℕ → ℕ := fun e ↦
    ∑ k ∈ range (e + 1), (⌈C k⌉₊ + T k) + ∑ k ∈ range e, ∑ a, S k a
  have hcC (e : ℕ) : ⌈C e⌉₊ + T e ≤ c e :=
    (single_le_sum (f := fun k ↦ ⌈C k⌉₊ + T k) (fun _ _ ↦ Nat.zero_le _)
      (self_mem_range_succ e)).trans (Nat.le_add_right _ _)
  have hcS (e : ℕ) : c e + ∑ a, S e a ≤ c (e + 1) := by
    simp only [c, sum_range_succ _ (e + 1), sum_range_succ _ e]
    omega
  refine ⟨c, η, fun e y ↦ (hC e y).trans ((Nat.le_ceil _).trans ?_),
    strictMono_nat_of_lt_succ fun e ↦ ?_, fun e ↦ (hη e).le, hηv,
    ne_top_of_le_ne_top (hεsum.trans ENNReal.one_lt_top).ne (tsum_le_tsum fun e ↦ hT e _ ?_)⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans (hcC e)
  · have := hcS e
    omega
  · have := hcC e
    exact le_trans (by omega) Nat.lt_two_pow_self.le

variable [MeasurableSpace ℐ] [MeasurableSingletonClass α] [Nonempty 𝓨]

/-- **Bounds with which the algorithm that learns the design is twice as slow**
(generalizing [EVR26, Note 59, Proposition 11]). Let the measurable and bounded functions `g e` of
the blocks of shapes `S e` determine `D_max` at the model `θ`, with values at `θ` that strictly
increase and answers with `j (e + 1) ≠ j e` for every `e`. Then for some bounds `c` with
`|g e| ≤ c e` for every `e`, the algorithm `designLearning` with any default arm `a₀` and any
weights `w i ≤ 1` satisfies `limsup E_θ[τ_δ] / log (1/δ) ≥ 2 / D_max(θ)` as `δ → 0⁺`, in `ℝ≥0∞`,
with `2 / 0 = ∞` and `2 / ∞ = 0`. -/
theorem exists_bound_two_mul_inv_maxRate_le_limsup_expectedStoppingTime_designLearning_div_log
    (hg : ∀ e, Measurable (g e)) (hb : ∀ e, ∃ C, ∀ y, |g e y| ≤ C)
    (hdet : task.DeterminesMaxRate S g θ)
    (hv : StrictMono fun e ↦ task.expertValue (S e) (g e) θ) (hj : ∀ e, j (e + 1) ≠ j e) :
    ∃ c : ℕ → ℕ, (∀ e y, |g e y| ≤ c e) ∧ ∀ (a₀ : α) (w : ℐ → ℝ≥0∞), (∀ i, w i ≤ 1) →
      2 * (task.maxRate θ).toENNReal⁻¹ ≤ limsup (fun δ ↦ expectedStoppingTime
        (designLearning S c g hg a₀ j w δ) (Environment.bandit (task.ν θ)) /
          ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
  obtain ⟨c, η, hc, hA, hη, hgap, hT⟩ := exists_bound_strictMono hb hv
  refine ⟨c, hc, fun a₀ w hw ↦ ?_⟩
  have hle (e : ℕ) : (task.expertValue (S e) (g e) θ : EReal) ≤ task.maxRate θ :=
    (le_iSup (fun e ↦ (task.expertValue (S e) (g e) θ : EReal)) e).trans_eq hdet.iSup_eq
  rcases eq_or_ne (task.maxRate θ) ⊤ with htop | htop
  · simp [htop]
  simp_rw [EReal.toENNReal_of_ne_top htop, designLearning_def]
  have hrun := IT.isAlgEnvSeq_trajMeasure (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
    (Environment.bandit (task.ν θ))
  -- the answer changes at the admission of each expert
  refine hrun.two_mul_inv_le_limsup_expectedStoppingTime_expertBetting_div_log (j := j)
    (u := fun e ↦ w (j e)) hg hc (fun e ↦ hw _) (fun e ↦ EReal.toReal_le_toReal (hle e)
      (EReal.coe_ne_bot _) htop)
    (M := fun k ↦ 2 ^ (k + 1 + ∑ a, S (k + 1) a + c (k + 1))) ?_ ?_
  · exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (hA.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [hrun.ae_eventually_sel_eq hg hc hA hη hgap hT] with ω hω K
  filter_upwards [hω, (tendsto_add_atTop_nat 1).eventually hω, eventually_ge_atTop K]
    with k hk hk1 hKk t ht
  have hpow (e : ℕ) : 2 * 2 ^ (e + ∑ a, S e a + c e) ≤
      2 ^ (e + 1 + ∑ a, S (e + 1) a + c (e + 1)) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right two_pos (hA (Nat.lt_succ_self e))
  have h1 := hpow k
  have h2 := hpow (k + 1)
  have h3 : k + ∑ a, S k a + c k < 2 ^ (k + ∑ a, S k a + c k) := Nat.lt_two_pow_self
  rw [mem_Ico] at ht
  rw [hk t (mem_Ico.2 ⟨by omega, ht.2⟩), hk1 _ (mem_Ico.2 ⟨le_rfl, by omega⟩)]
  exact (hj k).symm

/-- **The algorithm that learns the design can be twice as slow with several correct answers**
(generalizing [EVR26, Note 59, Proposition 11]). Let at least two answers have a rate above `t` at
the model `θ`, for every `t` below the largest rate `D_max(θ)` of an answer. Then for some sequence
of experts `(j e, S e, g e)` that determines `D_max` at `θ` and some bounds `c` with `|g e| ≤ c e`
for every `e`, the algorithm `designLearning` with any default arm `a₀` and any weights `w i ≤ 1`
satisfies `limsup E_θ[τ_δ] / log (1/δ) ≥ 2 / D_max(θ)` as `δ → 0⁺`, in `ℝ≥0∞`, with `2 / 0 = ∞` and
`2 / ∞ = 0`. -/
theorem exists_isExpert_two_mul_inv_maxRate_le_limsup_expectedStoppingTime_designLearning_div_log
    [Nonempty α] [Nonempty ℐ] (h : ∀ t < task.maxRate θ, {i | t < task.answerRate θ i}.Nontrivial) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ) (c : ℕ → ℕ)
      (hg : ∀ e, task.IsExpert (j e) (S e) (g e)), (∀ e y, |g e y| ≤ c e) ∧
      task.DeterminesMaxRate S g θ ∧ ∀ (a₀ : α) (w : ℐ → ℝ≥0∞), (∀ i, w i ≤ 1) →
        2 * (task.maxRate θ).toENNReal⁻¹ ≤ limsup (fun δ ↦ expectedStoppingTime
          (designLearning S c g (fun e ↦ (hg e).measurable) a₀ j w δ)
            (Environment.bandit (task.ν θ)) / ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
  obtain ⟨j, S, g, hg, hdet, hv, hj⟩ := task.exists_isExpert_determinesMaxRate_strictMono_ne h
  obtain ⟨c, hc, hlim⟩ :=
    exists_bound_two_mul_inv_maxRate_le_limsup_expectedStoppingTime_designLearning_div_log
    (fun e ↦ (hg e).measurable) (fun e ↦ (hg e).bounded) hdet hv hj
  exact ⟨j, S, g, c, hg, hc, hdet, hlim⟩

end LMLExplore.Identification.IdentTask
