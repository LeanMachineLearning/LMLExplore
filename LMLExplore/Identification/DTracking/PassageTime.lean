/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DTracking.Error
public import LMLExplore.Probability.Process.NoiseLag
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Probability.Martingale.Basic
import LMLExplore.Probability.Martingale.Drift.Lag
import LMLExplore.Topology.Algebra.InfiniteSum.NatInt

/-!
# The expected stopping time of D-tracking, up to a constant

Consider a run of D-tracking whose targets are `W (x k)`, for a function `W` that is Lipschitz near
the vector `m` of the true means and for the vector `x k` of the empirical means after `k` rounds.
Let `V` be a function of the means with a lower quadratic expansion at `m`, with the gradient
`(W m a • G a)_a` for continuous linear forms `G a`: in best-arm identification, `V` is the value of
the lower-bound game and `W` gives the optimal proportions. Let `M t a = N_a(t) (x t a - m a)` be
the noise of the empirical means, where `N_a(t)` is the number of pulls of `a` in the first `t`
rounds. Then `t V (x t)`, the evidence after `t` rounds, is at least `t V m + ∑ a, G a (M t a)`, up
to a multiple of `1 + lag + ‖M t‖ ^ 2 / t`, where the lag of the noise (`LMLExplore.noiseLag`)
bounds the tracking error (`LMLExplore.Identification.DTracking.abs_pullCount_sub_mul_le`).

If the algorithm has stopped at each time `t` at which `t V (x t)` is at least a level `y` plus a
multiple of `1 + lag + ‖M t‖ ^ 2 / t + log⁺ (t / y)`, then its expected stopping time is at most
`y / V m + K`, for a constant `K` that does not depend on `y`: this is
`LMLExplore.exists_tsum_measure_le_of_drift`, applied to the drift `V m` and to the submartingale
`∑ a, G a (M t a)`. With `y = log (1 / δ) + κ log (log (1 / δ))`, this is an upper bound of the
expected stopping time at a given instance, with a second-order term of the order of
`log (log (1 / δ))`.

## Main statements

* `LMLExplore.Identification.DTracking.exists_tsum_measure_le`: the bound
  `∑' t, P (T t) ≤ ∑' t, P (S t) + y / V m + K (1 + ∑' n, P {∃ k ≥ n, x k ∉ closedBall m ε})`, where
  `T t` is the event that the algorithm has not stopped after `t` rounds and `S t` is an event at
  which the stopping rule does not behave as described above.

## Implementation notes

The noise is a general process with Bernstein increments given the past
(`LMLExplore.HasBernsteinIncrements`) for some filtration, and the model of the rewards plays no
other role: the statement applies to Gaussian rewards and to exponential families.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/DTrackingScheme.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the probabilities of `S t` and of
`{∃ k ≥ n, x k ∉ closedBall m ε}` are at most `C exp (-c √t)` and `C exp (-c √n)`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*, Section 5, Proposition 4 and Theorem 6.
-/

public section

open Finset Learning MeasureTheory Metric Real
open scoped ENNReal NNReal

namespace LMLExplore.Identification.DTracking

variable {α Ω 𝓨 : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : α → Type*}
  [∀ a, SeminormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)] {m𝓨 : MeasurableSpace 𝓨}
  {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [DecidableEq α] [Nonempty α] [∀ a, NormedSpace ℝ (E a)] [MeasurableSpace α]
  [MeasurableSingletonClass α] in
/-- A sum of continuous linear forms of norms at most `g` of the coordinates is Lipschitz. -/
private lemma norm_sum_apply_sub_sum_apply_le [∀ a, NormedSpace ℝ (E a)]
    {G : (a : α) → E a →L[ℝ] ℝ} {g : ℝ} (hG : ∀ a, ‖G a‖ ≤ g) (y z : (a : α) → E a) :
    ‖∑ a, G a (y a) - ∑ a, G a (z a)‖ ≤ Fintype.card α * g * ‖y - z‖ := by
  rw [← sum_sub_distrib]
  calc ‖∑ a, (G a (y a) - G a (z a))‖
  _ ≤ ∑ _a : α, g * ‖y - z‖ := by
    refine norm_sum_le_of_le _ fun a _ ↦ ?_
    rw [← map_sub]
    exact ((G a).le_opNorm _).trans (mul_le_mul (hG a) (norm_le_pi_norm (y - z) a)
      (norm_nonneg _) ((norm_nonneg _).trans (hG a)))
  _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- If `2 k ≤ r q`, then the initial round `t / q` of a time `t ≥ q` is such that
`k (t / q + 1) ≤ r t`. -/
private lemma mul_div_add_one_le {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) {q t : ℕ}
    (hq : 2 * k ≤ r * q) (ht : 1 ≤ t / q) : k * ((t / q : ℕ) + 1) ≤ r * t := by
  have h1 : (1 : ℝ) ≤ (t / q : ℕ) := Nat.one_le_cast.2 ht
  have h2 : (q : ℝ) * (t / q : ℕ) ≤ t := by exact_mod_cast Nat.mul_div_le t q
  calc k * (((t / q : ℕ) : ℝ) + 1)
  _ ≤ k * ((t / q : ℕ) + (t / q : ℕ)) := by gcongr
  _ = 2 * k * (t / q : ℕ) := by ring
  _ ≤ r * q * (t / q : ℕ) := by gcongr
  _ ≤ r * t := by rw [mul_assoc]; gcongr

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The stopping rule compares `t V (x t)` to a perturbed level; the drift process
`t V m + ∑ a, G a (M t a)` is then below a level with a larger perturbation. -/
private lemma lt_add_mul_one_add_noiseLag {W : ((a : α) → E a) → α → ℝ} {V : ((a : α) → E a) → ℝ}
    {G : (a : α) → E a →L[ℝ] ℝ} {A : ℕ → Ω → α} {M : ℕ → Ω → (a : α) → E a} {m z : (a : α) → E a}
    {Λ : ℝ≥0} {ε c L g C s κ y : ℝ} {t : ℕ} {ω : Ω} (hW : LipschitzOnWith Λ W (closedBall m ε))
    (hc : 0 < c) (hL : 0 ≤ L) (hG : ∀ a, ‖G a‖ ≤ g) (hz : z ∈ closedBall m ε)
    (hM : ∀ a, (pullCount A a t ω : ℝ) • (z a - m a) = M t ω a)
    (hV : V m + ∑ a, W m a * G a (z a - m a) - L * ‖z - m‖ ^ 2 ≤ V z)
    (hN : ∀ a, c * t / 2 ≤ pullCount A a t ω)
    (hR : ∀ a, |(pullCount A a t ω : ℝ) - t * W z a| ≤
      (Fintype.card α - 1) * (1 + noiseLag (2 * Λ / c) (c / 2) M t ω))
    (h : t * V z < y + κ * (1 + noiseLag C s M t ω + ‖M t ω‖ ^ 2 / t + log⁺ (t / y))) :
    V m * t + ∑ a, G a (M t ω a) < y +
      (|κ| + Fintype.card α * g * ε * (Fintype.card α - 1) +
        4 * (L + Λ * (Fintype.card α * g)) / c ^ 2) *
        (1 + noiseLag (max C (2 * Λ / c)) (min s (c / 2)) M t ω + ‖M t ω‖ ^ 2 / t +
          log⁺ (t / y)) := by
  have hε : 0 ≤ ε := dist_nonneg.trans hz
  have hK : (0 : ℝ) ≤ Fintype.card α - 1 := sub_nonneg.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have hsum : ∑ a, ‖G a‖ ≤ Fintype.card α * g := by
    simpa using sum_le_card_nsmul univ _ g fun a _ ↦ hG a
  have hg : 0 ≤ Fintype.card α * g := (sum_nonneg fun a _ ↦ norm_nonneg _).trans hsum
  have hval := mul_add_sum_apply_le hW hc hL hz hM hV hN hR
  have hl : noiseLag (2 * Λ / c) (c / 2) M t ω ≤
      noiseLag (max C (2 * Λ / c)) (min s (c / 2)) M t ω :=
    noiseLag_mono (le_max_right _ _) (min_le_right _ _)
  have hl' : noiseLag C s M t ω ≤ noiseLag (max C (2 * Λ / c)) (min s (c / 2)) M t ω :=
    noiseLag_mono (le_max_left _ _) (min_le_left _ _)
  have hl0 : 0 ≤ noiseLag C s M t ω := noiseLag_nonneg _ _ _ _ _
  have hl1 : 0 ≤ noiseLag (2 * Λ / c) (c / 2) M t ω := noiseLag_nonneg _ _ _ _ _
  have hlog : 0 ≤ log⁺ (t / y) := posLog_nonneg
  set ρ := ‖M t ω‖ ^ 2 / t
  have hρ : 0 ≤ ρ := by positivity
  set l := noiseLag (max C (2 * Λ / c)) (min s (c / 2)) M t ω
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + l + ρ + log⁺ (t / y) := ⟨_, rfl⟩
  have h1 : 1 + noiseLag C s M t ω + ρ + log⁺ (t / y) ≤ R := by linarith
  have h2 : 1 + noiseLag (2 * Λ / c) (c / 2) M t ω ≤ R := by linarith
  have h3 : ρ ≤ R := by linarith
  rw [← hR]
  calc V m * t + ∑ a, G a (M t ω a)
  _ < y + κ * (1 + noiseLag C s M t ω + ρ + log⁺ (t / y)) + (∑ a, ‖G a‖) * ε *
      ((Fintype.card α - 1) * (1 + noiseLag (2 * Λ / c) (c / 2) M t ω)) +
        4 * (L + Λ * ∑ a, ‖G a‖) / c ^ 2 * ρ := by linarith
  _ ≤ y + |κ| * R + Fintype.card α * g * ε * ((Fintype.card α - 1) * R) +
        4 * (L + Λ * (Fintype.card α * g)) / c ^ 2 * R := by
    gcongr
    exact le_abs_self κ
  _ = _ := by ring

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The expected number of times `t` with an initial round `t / q` smaller than `n₁`, or at which an
event `S t` or `F (t / q)` occurs. -/
private lemma tsum_measure_union_le {P : Measure Ω} [IsProbabilityMeasure P] (S F : ℕ → Set Ω)
    {q : ℕ} (hq : q ≠ 0) (n₁ : ℕ) :
    ∑' t, P (S t ∪ F (t / q) ∪ {_ω | t / q < n₁}) ≤
      ∑' t, P (S t) + q * ∑' n, P (F n) + q * n₁ := by
  have h1 (t : ℕ) : P (S t ∪ F (t / q) ∪ {_ω | t / q < n₁}) ≤
      P (S t) + P (F (t / q)) + if t / q < n₁ then 1 else 0 := by
    refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_)
    split_ifs with h <;> simp [h]
  have h2 (f : ℕ → ℝ≥0∞) : ∑' t, f (t / q) = q * ∑' n, f n := by
    rw [(CompleteLattice.summable.hasSum.comp_nat_div hq).tsum_eq, nsmul_eq_mul]
  have h3 : ∑' n, (if n < n₁ then 1 else 0 : ℝ≥0∞) = n₁ := by
    rw [tsum_eq_sum (s := range n₁) fun n hn ↦ ite_eq_right (by simpa using hn),
      sum_congr rfl fun n hn ↦ ite_eq_left (mem_range.1 hn)]
    simp
  refine (tsum_le_tsum h1).trans_eq ?_
  rw [tsum_add, tsum_add, h2 fun n ↦ P (F n), h2 fun n ↦ if n < n₁ then 1 else 0, h3]

section Run

variable {w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ} {hw : ∀ n, Measurable (w n)}
  {env : Environment Unit α 𝓨} {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit}
  {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {x M : ℕ → Ω → (a : α) → E a} {m : (a : α) → E a}
  {W : ((a : α) → E a) → α → ℝ} {c ε : ℝ} {Λ : ℝ≥0}

/-- Along a run of D-tracking, for an integer `q` of the order of `K / c²` and an integer `n₁` large
enough, the counts are linear and the tracking error is at most the lag of the noise, up to a
factor, at every time `t` such that the initial round `t / q` is at least `n₁` and such that the
empirical means are in the ball from this round on. -/
private lemma ae_mul_div_two_le_and_abs_sub_mul_le (h : IsAlgEnvSeq O A Y (dTracking w hw) env P)
    (hW : LipschitzOnWith Λ W (closedBall m ε)) (hW1 : ∀ y ∈ closedBall m ε, ∑ a, W y a = 1)
    (hc : 0 < c) (hWm : ∀ a, c ≤ W m a) (hΛ : 8 * Λ * ε ≤ c ^ 2)
    (hxM : ∀ᵐ ω ∂P, ∀ k a, (pullCount A a k ω : ℝ) • (x k ω a - m a) = M k ω a) {k₀ q n₁ : ℕ}
    (hwx : ∀ᵐ ω ∂P, ∀ k ≥ k₀, x k ω ∈ closedBall m ε → w k (history O A Y k ω) = W (x k ω))
    (hq : 2 * (16 * Fintype.card α) ≤ c ^ 2 * q) (hq' : 2 * (4 * Fintype.card α) ≤ c * q)
    (hn₁ : 1 ≤ n₁) (hk₀ : k₀ ≤ n₁) (hn₁' : 16 * (Fintype.card α : ℝ) ^ 2 ≤ c ^ 2 * n₁) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, n₁ ≤ t / q → (∀ k ≥ t / q, x k ω ∈ closedBall m ε) →
      (∀ a, c * t / 2 ≤ pullCount A a t ω) ∧
      ∀ a, |(pullCount A a t ω : ℝ) - t * W (x t ω) a| ≤
        (Fintype.card α - 1) * (1 + noiseLag (2 * Λ / c) (c / 2) M t ω) := by
  rcases lt_or_ge ε 0 with hε | hε
  · exact .of_forall fun ω t _ hball ↦
      (by simpa [closedBall_eq_empty.2 hε] using hball _ le_rfl : False).elim
  have hm1 := hW1 m (mem_closedBall_self hε)
  filter_upwards [hxM, hwx, mul_div_two_le_pullCount h hW hm1 hc hWm hΛ,
    abs_pullCount_sub_mul_le h hW hW1 hc hWm hΛ] with ω hωM hωw hcount herror t ht hball
  have hn₀ : 16 * (Fintype.card α : ℝ) ^ 2 ≤ c ^ 2 * (t / q : ℕ) := hn₁'.trans (by gcongr)
  have hwball : ∀ k ≥ t / q, w k (history O A Y k ω) = W (x k ω) := fun k hk ↦
    hωw k (hk₀.trans (ht.trans hk)) (hball k hk)
  exact ⟨hcount (x · ω) (t / q) hn₀ hball hwball t
      (mul_div_add_one_le (by positivity) hc.le hq' (hn₁.trans ht)),
    herror (x · ω) (M · ω) (t / q) hn₀ hball hwball (fun k _ ↦ hωM k) t
      (noiseLag (2 * Λ / c) (c / 2) M t ω)
      (mul_div_add_one_le (by positivity) (by positivity) hq (hn₁.trans ht))
      fun u _ hu ↦ le_noiseLag _ _ M hu.le ω⟩

end Run

/-- **The expected stopping time of D-tracking, up to a constant**
[EVR26, Note 67, proof of Theorem 6]. Let `b, c, s, d₁ > 0`, `L ≥ 0` and `8 Λ ε ≤ c²`. There is a
constant `K` with the following property, for all bandit environments, target rules, probability
measures, processes, and functions `W`, `V` and `G`. Consider a run of D-tracking, with the number
`N_a(t)` of pulls of `a` in the first `t` rounds, and suppose that:

* on the closed ball of center `m` and radius `ε`, the function `W` is `Λ`-Lipschitz and the sum of
  its entries is `1`; the entries of `W m` are at least `c`;
* `V m ∈ [d₁, d₂]`, and `V y ≥ V m + ∑ a, W m a * G a (y a - m a) - L ‖y - m‖²` on this ball, for
  continuous linear forms `G a` of norms at most `g`;
* the increments of the strongly adapted process `M` have Bernstein tails given the past, with the
  constants `B` and `b`, and `∑ a, G a (M t a)` is a submartingale;
* almost surely, `N_a(k) (x k a - m a) = M k a` for all `k` and `a`, and the target after `k ≥ k₀`
  rounds is `W (x k)` if `x k` is in the ball.

Let `y ≥ 1`, and let `T t` and `S t` be events such that, almost surely, if `T t` occurs at a time
`t ≥ k₀` with `x t` in the ball, with `N_a(t) ≥ c t / 2` and with
`|N_a(t) - t W (x t) a| ≤ (K₀ - 1) (1 + lag)` for every arm `a`, for the number `K₀` of arms and the
lag of `M` for the constants `2 Λ / c` and `c / 2`, then `S t` occurs, or `2 t V m < y`, or
`t V (x t) < y + κ (1 + lag' + ‖M t‖² / t + log⁺ (t / y))`, for the lag `lag'` of `M` for the
constants `C` and `s`. Then
`∑' t, P (T t) ≤ ∑' t, P (S t) + y / V m + K (1 + ∑' n, P {∃ k ≥ n, x k ∉ closedBall m ε})`. -/
theorem exists_tsum_measure_le (B L g d₂ C κ : ℝ) {b c ε s d₁ : ℝ} {Λ : ℝ≥0} (k₀ : ℕ)
    (hb : 0 < b) (hc : 0 < c) (hL : 0 ≤ L) (hΛ : 8 * Λ * ε ≤ c ^ 2) (hs : 0 < s) (hd₁ : 0 < d₁) :
    ∃ K : ℝ≥0, ∀ {w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ} {hw : ∀ n, Measurable (w n)}
      {env : Environment Unit α 𝓨} {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit}
      {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {ℱ : Filtration ℕ mΩ} {x M : ℕ → Ω → (a : α) → E a}
      {m : (a : α) → E a} {W : ((a : α) → E a) → α → ℝ} {V : ((a : α) → E a) → ℝ}
      {G : (a : α) → E a →L[ℝ] ℝ},
      IsAlgEnvSeq O A Y (dTracking w hw) env P →
      LipschitzOnWith Λ W (closedBall m ε) → (∀ y ∈ closedBall m ε, ∑ a, W y a = 1) →
      (∀ a, c ≤ W m a) → (∀ a, ‖G a‖ ≤ g) → d₁ ≤ V m → V m ≤ d₂ →
      (∀ y ∈ closedBall m ε,
        V m + ∑ a, W m a * G a (y a - m a) - L * ‖y - m‖ ^ 2 ≤ V y) →
      HasBernsteinIncrements ℱ M B b P → StronglyAdapted ℱ M →
      Submartingale (fun t ω ↦ ∑ a, G a (M t ω a)) ℱ P →
      (∀ᵐ ω ∂P, ∀ k a, (pullCount A a k ω : ℝ) • (x k ω a - m a) = M k ω a) →
      (∀ᵐ ω ∂P, ∀ k ≥ k₀, x k ω ∈ closedBall m ε → w k (history O A Y k ω) = W (x k ω)) →
      ∀ y ≥ (1 : ℝ), ∀ T S : ℕ → Set Ω,
      (∀ᵐ ω ∂P, ∀ t ≥ k₀, ω ∈ T t → x t ω ∈ closedBall m ε →
        (∀ a, c * t / 2 ≤ pullCount A a t ω) →
        (∀ a, |(pullCount A a t ω : ℝ) - t * W (x t ω) a| ≤
          (Fintype.card α - 1) * (1 + noiseLag (2 * Λ / c) (c / 2) M t ω)) →
        ω ∈ S t ∨ 2 * (V m * t) < y ∨ t * V (x t ω) <
          y + κ * (1 + noiseLag C s M t ω + ‖M t ω‖ ^ 2 / t + log⁺ (t / y))) →
      ∑' t, P (T t) ≤ ∑' t, P (S t) + ENNReal.ofReal (y / V m) +
        K * (1 + ∑' n, P {ω | ∃ k ≥ n, x k ω ∉ closedBall m ε}) := by
  set K₀ : ℝ := (Fintype.card α : ℝ)
  have hK₀ : 0 < K₀ := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨K₁, hK₁⟩ := exists_tsum_measure_le_of_drift (mΩ := mΩ) (V := (a : α) → E a) B (K₀ * g)
    (max C (2 * Λ / c)) d₂ (|κ| + K₀ * g * ε * (K₀ - 1) + 4 * (L + Λ * (K₀ * g)) / c ^ 2) hb
    (lt_min hs (half_pos hc)) hd₁
  -- the initial round of the time `t` is `t / q`, and it is large enough if it is at least `n₁`
  obtain ⟨q, hq⟩ := exists_nat_ge (max (2 * (16 * K₀) / c ^ 2) (2 * (4 * K₀) / c))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max 1 (max (k₀ : ℝ) (16 * K₀ ^ 2 / c ^ 2)))
  rw [max_le_iff, div_le_iff₀' (by positivity), div_le_iff₀' hc] at hq
  simp only [max_le_iff, Nat.cast_le, Nat.one_le_cast, div_le_iff₀' (by positivity : 0 < c ^ 2)]
    at hn₁
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, mul_zero] at hq
    linarith [hq.1]
  refine ⟨K₁ + q * n₁ + q, ?_⟩
  intro w hw env P _ O A Y ℱ x M m W V G h hW hW1 hWm hG hVd₁ hVd₂ hV hMB hMa hMX hxM hwx y hy
    T S hT
  set F : ℕ → Set Ω := fun n ↦ {ω | ∃ k ≥ n, x k ω ∉ closedBall m ε}
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [hxM] with ω hω
    ext a
    simp [← hω 0 a]
  have hmain := hK₁ hMB hMa hMX (fun u t ω ↦ norm_sum_apply_sub_sum_apply_le hG _ _)
    (hM0.mono fun ω hω ↦ by simp [hω]) hVd₁ hVd₂ y hy T
    (fun t ↦ S t ∪ F (t / q) ∪ {_ω | t / q < n₁}) ?_
  · rw [measure_univ, mul_one] at hmain
    calc ∑' t, P (T t)
    _ ≤ ∑' t, P (S t) + q * ∑' n, P (F n) + q * n₁ + (ENNReal.ofReal (y / V m) + K₁) :=
      hmain.trans (by gcongr; exact tsum_measure_union_le S F hq0 n₁)
    _ ≤ ∑' t, P (S t) + q * ∑' n, P (F n) + q * n₁ + (ENNReal.ofReal (y / V m) + K₁) +
        (q + (K₁ + q * n₁) * ∑' n, P (F n)) := le_self_add
    _ = _ := by push_cast; ring
  filter_upwards [hT, hM0, hxM, ae_mul_div_two_le_and_abs_sub_mul_le h hW hW1 hc hWm hΛ hxM hwx hq.1
    hq.2 hn₁.1 hn₁.2.1 hn₁.2.2] with ω hω hω0 hωM hrun t hωt
  by_cases ht : t / q < n₁
  · exact .inl (.inr ht)
  by_cases hball : ω ∈ F (t / q)
  · exact .inl (.inl (.inr hball))
  simp only [F, Set.mem_ofPred_eq] at hball
  push Not at ht hball
  have hqt := Nat.div_le_self t q
  obtain ⟨hN, hR⟩ := hrun t ht hball
  rcases hω t (hn₁.2.1.trans (ht.trans hqt)) hωt (hball t hqt) hN hR with hS | hlt | hlt
  · exact .inl (.inl (.inl hS))
  · exact .inr (.inl hlt)
  · refine .inr (.inr ?_)
    rw [hω0, sub_zero]
    exact lt_add_mul_one_add_noiseLag hW hc hL hG (hball t hqt) (hωM t) (hV _ (hball t hqt)) hN hR
      hlt

end LMLExplore.Identification.DTracking
