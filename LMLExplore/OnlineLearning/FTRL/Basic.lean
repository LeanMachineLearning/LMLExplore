/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Bregman.Directional
public import LMLExplore.Analysis.Convex.Bregman.Euclidean
public import LMLExplore.Analysis.Convex.Bregman.Projection
public import LMLExplore.Analysis.Convex.Bregman.StrongConvex
public import LMLExplore.Analysis.Convex.Strong
public import LMLExplore.OnlineLearning.FTRL.Stability
public import Mathlib.Topology.Order.Compact
import LMLExplore.Analysis.Convex.Extrema
import LMLExplore.Analysis.Real.Sqrt

/-!
# Follow the regularized leader

Online linear optimization on a set `K` of a real normed space `E`, with losses in the dual of
`E`: at each round `t`, the learner plays `a t ∈ K`, then the loss `y t : E →L[ℝ] ℝ` is revealed
and the learner suffers the loss `y t (a t)`. The regret against `u ∈ K` after `n` rounds is
`∑ t < n, y t (a t - u)`. All statements hold for every sequence of losses, in particular for
losses chosen adaptively from the past plays.

Follow the regularized leader (FTRL) with regularizers `ψ t` plays at round `t` a minimizer over
`K` of the cumulative loss plus the regularizer, `b ↦ ∑ s < t, y s b + ψ t b`. With a potential
`F` and a learning rate `η > 0`, it plays a minimizer of `b ↦ η ∑ s < t, y s b + F b`
[LS, (28.3)]. The learning rate may change over the rounds: with nonincreasing learning rates
`η t`, the play of round `t` uses `η t`, which is FTRL with the regularizers
`(F - F (a 0)) / η t`. These are nondecreasing in `t` on `K` since the first play `a 0` minimizes
`F` over `K`, and the regret bounds hold for every horizon, without tuning the rates to it. The
bounds for a constant learning rate are their constant cases.

The norm of `E` only enters through strong convexity: the bound for an `m`-strongly convex
potential measures the losses in the operator norm, the dual norm of the norm of `E`. Choosing the
norm of `E` chooses the pair of dual norms; for example `PiLp 1 (fun _ : α ↦ ℝ)` carries the `ℓ¹`
norm, whose dual norm is the sup norm.

The regret analysis of FTRL rests on the FTRL equality of
`LMLExplore.OnlineLearning.FTRL.Equality`, which needs no structure at all
[Ora, Lemma 7.1]. The bounds for linear losses on a normed space below are derived from it, those
for strongly convex potentials through the stability bounds of
`LMLExplore.OnlineLearning.FTRL.Stability`.

## Main definitions

* `IsFTRLPlay K F η y t x`: `x` is a play of FTRL on `K` at round `t`, with potential `F`,
  learning rate `η` and losses `y`.

## Main statements

* `sum_apply_sub_le_ftrl`: the **FTRL lemma** for linear losses on a normed space, for
  regularizers that may change over the rounds: the regret is at most `ψ n u - ψ 0 (a 0)` plus
  the sum of the stability terms `y t (a t) - (m (t + 1) - m t)`, where `m t` is the value of the
  objective of round `t` at its play.
* `ftrl_regret_le_of_le_sub`: the FTRL lemma with a lower bound `D t` on the increase of the
  objective of round `t` from `a t` to `a (t + 1)`, the regret is at most
  `ψ n u - ψ 0 (a 0) - ∑ t < n, (ψ (t + 1) - ψ t) (a (t + 1))
    + ∑ t < n, (y t (a t - a (t + 1)) - D t)`. The Bregman divergences below are such bounds.
* `ftrl_regret_le_of_isMinOn`: for a convex `K` and regularizers `ψ t` with derivatives `ψ' t`
  within `K` at the plays, the regret is at most
  `ψ n u - ψ 0 (a 0) - ∑ t < n, (ψ (t + 1) - ψ t) (a (t + 1))
    + ∑ t < n, (y t (a t - a (t + 1)) - D_{ψ t}(a (t + 1), a t))`, with `D_ψ` the Bregman
  divergence [Ora, Lemma 7.1].
* `ftrl_regret_le_of_isMinOn_of_convexOn`: the same bound for regularizers `ψ t` convex on `K`,
  with no derivatives, with the Bregman divergences `dirBregDiv (ψ t)` with directional
  derivatives of `LMLExplore.Analysis.Convex.Bregman.Directional`.
* `ftrl_regret_le_of_monotone_of_le_sub`: the case of `ftrl_regret_le_of_le_sub` for regularizers
  `ψ t` nondecreasing in `t` on `K`, with the bound
  `ψ n u - ψ 0 (a 0) + ∑ t < n, (y t (a t - a (t + 1)) - D t)`.
* `ftrl_regret_le_of_monotone`: its case of the Bregman divergences, for regularizers `ψ t` with
  derivatives `ψ' t` within `K` at the plays, with the bound
  `ψ n u - ψ 0 (a 0) + ∑ t < n, (y t (a t - a (t + 1)) - D_{ψ t}(a (t + 1), a t))`.
* `ftrl_regret_le_of_antitone`: the anytime form of [LS, Theorem 28.5]. With nonincreasing
  learning rates `η t` and a potential `F` with a derivative `F' t` within `K` at each play, the
  regret is at most
  `(F u - F (a 0)) / η n + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η t)`.
  The potential need not be convex.
* `ftrl_regret_le`: [LS, Theorem 28.5], its case of a constant learning rate `η`.
* `ftrl_regret_le_of_antitone_of_convexOn`, `ftrl_regret_le_of_convexOn`: the same two bounds for
  a potential `F` convex on `K`, with no derivative, with the Bregman divergence `dirBregDiv F`
  with directional derivatives. The second is [LS, Theorem 28.5] as stated there, for convex
  potentials.
* `ftrl_regret_succ_le_sum_inv_sub_inv`: for positive learning rates, not necessarily monotone,
  the regret after `n + 1` rounds with the penalty of each change of rate at the play of its
  round, `(F u - F (a 0)) / η 0 + ∑ t < n, (1 / η (t + 1) - 1 / η t) (F u - F (a (t + 1)))`, the
  comparator `u` taking the place of a play of round `n + 1` in the last stability term.
* `ftrl_regret_succ_le_of_antitone`: its case of nonincreasing learning rates, with the penalty
  `(F u - F (a 0)) / η n` of the rate `η n` of the last play, by
  `div_add_sum_inv_sub_inv_mul_le_div`: for nonincreasing learning rates, terms `d t ≤ D` summed
  by parts, `d 0 / η 0 + ∑ t < n, (1 / η (t + 1) - 1 / η t) * d (t + 1)`, are at most `D / η n`.
* `div_add_sum_div_mul_norm_sq_le`: with the learning rates `√(m D) / (L √(t + 1))`, which do not
  depend on the horizon, the regret bound `V / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2` of
  strongly convex potentials is at most `L √(n / m) (V / √D + √D)` for losses of norm at most `L`.
* `ftrl_regret_le_of_strongConvexOn_of_antitone`: [Ora, Corollary 7.6]. For an `m`-strongly
  convex potential with respect to the norm of `E` and nonincreasing learning rates, the regret is
  at most `(F u - F (a 0)) / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2`, with no derivative of
  the potential, from the bound for convex losses of `LMLExplore.OnlineLearning.FTRL.Stability`.
* `ftrl_regret_le_of_strongConvexOn`: [LS, Corollary 28.8], its case of a constant learning
  rate, with the bound `(F u - F (a 0)) / η + η / (2 m) ∑ t < n, ‖y t‖ ^ 2`.
* `sum_apply_sub_sub_bregDiv_le_of_strongConvexOn`: the summed stability bound for a strongly
  convex potential and a constant learning rate, used by mirror descent. It follows from
  `sum_apply_sub_sub_bregDiv_le_of_mul_norm_sq_le`, which allows a strong convexity modulus that
  changes over the rounds.
* `isFTRLPlay_iff_eq_of_mem_nhds`: for `F` convex on `K`, a point `x` interior to `K` where `F` has
  derivative `G` is a play if and only if `G = -(η ∑ s < t, y s)`.
* `exists_ftrl`: on a nonempty compact set, FTRL with a potential continuous on that set has
  plays.
* `exists_ftrl_of_strongConvexOn`: in finite dimension, on a nonempty closed set that need not be
  bounded, FTRL with a lower semicontinuous strongly convex potential has plays.
* `ftrl_regret_le_sqrt_of_closedBall`: [LS, Proposition 28.6] for FTRL. On the closed unit ball
  of a real inner product space, with the potential `‖b‖ ^ 2 / 2` and the learning rate `1 / √n`,
  the regret after `n` rounds against every point of the ball is at most `√n` for the losses
  `⟪g t, ·⟫` of vectors of norm at most `1`.

## Implementation notes

The FTRL lemma is adapted from the LMLPapers project (same author), where it is stated for gains
on the probability simplex. Its telescoping proof, also adapted from there, now proves the FTRL
equality for losses on any type, in `LMLExplore.OnlineLearning.FTRL.Equality`; this file states
the case of linear losses on a subset `K` of a real normed space `E`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/
public section

open Finset Metric
open scoped RealInnerProductSpace Topology

namespace LMLExplore.OnlineLearning

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {n : ℕ} {u : E}

/-- `x` is a play of **follow the regularized leader** [LS, (28.3)] on `K` at round `t`, with
potential `F`, learning rate `η` and losses `y`: `x ∈ K` minimizes the objective
`b ↦ η ∑ s < t, y s b + F b` over `K`. -/
structure IsFTRLPlay (K : Set E) (F : E → ℝ) (η : ℝ) (y : ℕ → E →L[ℝ] ℝ) (t : ℕ) (x : E) :
    Prop where
  /-- The play lies in `K`. -/
  mem : x ∈ K
  /-- The play minimizes the FTRL objective of round `t` over `K`. -/
  isMinOn : IsMinOn (fun b ↦ η * ∑ s ∈ range t, y s b + F b) K x

/-- **FTRL lemma for linear losses** [Ora, Lemma 7.1], the case of `regret_le_ftrl` for linear
losses on a normed space. Let the point `a n` of round `n` do at least as well as `u`
on the objective `b ↦ ∑ s < n, y s b + ψ n b`, for instance a minimizer of it over a set containing
`u`. Then the regret against `u` after `n` rounds is at most `ψ n u - ψ 0 (a 0)` plus the sum over
the rounds of the stability terms `y t (a t) - (m (t + 1) - m t)`, where
`m t = ∑ s < t, y s (a t) + ψ t (a t)` is the value of the objective of round `t` at `a t`. -/
theorem sum_apply_sub_le_ftrl (ψ : ℕ → E → ℝ) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (ha : ∑ s ∈ range n, y s (a n) + ψ n (a n) ≤ ∑ s ∈ range n, y s u + ψ n u) :
    ∑ t ∈ range n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) + ∑ t ∈ range n, (y t (a t) -
      ((∑ s ∈ range (t + 1), y s (a (t + 1)) + ψ (t + 1) (a (t + 1))) -
        (∑ s ∈ range t, y s (a t) + ψ t (a t)))) := by
  have h := regret_le_ftrl ψ (fun t ↦ y t) a a (u := u) (by linarith)
  rw [regret_eq_sum_apply_sub] at h
  refine h.trans_eq (congrArg (_ + ·) (sum_congr rfl fun t _ ↦ ?_))
  ring

/-- **Regret of FTRL from lower bounds on the increases of the objectives** [Ora, Lemma 7.1]. For
`t < n`, let `D t` be at most the increase of the objective `b ↦ ∑ s < t, y s b + ψ t b` of round
`t` from `a t` to `a (t + 1)`, and let `a n` do at least as well as `u` on the objective of round
`n`. Then
`∑ t < n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) - ∑ t < n, (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1)))
  + ∑ t < n, (y t (a t - a (t + 1)) - D t)`.
When `a t` minimizes the objective of round `t` over a convex set, such bounds are the Bregman
divergences `D_{ψ t}(a (t + 1), a t)`: with the derivative of `ψ t`
(`ftrl_regret_le_of_isMinOn`), or with its directional derivative when `ψ t` is convex
(`ftrl_regret_le_of_isMinOn_of_convexOn`). -/
theorem ftrl_regret_le_of_le_sub (ψ : ℕ → E → ℝ) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E) (D : ℕ → ℝ)
    (hD : ∀ t < n, D t ≤ (∑ s ∈ range t, y s (a (t + 1)) + ψ t (a (t + 1))) -
      (∑ s ∈ range t, y s (a t) + ψ t (a t)))
    (han : ∑ s ∈ range n, y s (a n) + ψ n (a n) ≤ ∑ s ∈ range n, y s u + ψ n u) :
    ∑ t ∈ range n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) -
      ∑ t ∈ range n, (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1))) +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - D t) := by
  have h_term : ∑ t ∈ range n, (y t (a t) -
      ((∑ s ∈ range (t + 1), y s (a (t + 1)) + ψ (t + 1) (a (t + 1))) -
        (∑ s ∈ range t, y s (a t) + ψ t (a t)))) ≤
      ∑ t ∈ range n, ((y t (a t - a (t + 1)) - D t) -
        (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1)))) := by
    refine sum_le_sum fun t ht ↦ ?_
    have := hD t (mem_range.mp ht)
    rw [sum_range_succ, map_sub]
    linarith
  have e := sum_sub_distrib (s := range n) (fun t ↦ y t (a t - a (t + 1)) - D t)
    (fun t ↦ ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1)))
  linarith [sum_apply_sub_le_ftrl ψ y a han]

/-- At a minimizer `a` over a convex set `K` of the objective `b ↦ ∑ s < t, y s b + ψ b`, for `ψ`
with derivative `ψ'` within `K` at `a`, the objective increases from `a` to `b ∈ K` by at least the
Bregman divergence `D_ψ(b, a)`. -/
private lemma bregDiv_le_sub_of_isMinOn_sum (hK : Convex ℝ K) {ψ : E → ℝ} {y : ℕ → E →L[ℝ] ℝ}
    {t : ℕ} {a b : E} {ψ' : E →L[ℝ] ℝ} (haK : a ∈ K) (hbK : b ∈ K)
    (ha : IsMinOn (fun b ↦ ∑ s ∈ range t, y s b + ψ b) K a) (hψ' : HasFDerivWithinAt ψ ψ' K a) :
    bregDiv ψ b a ψ' ≤ (∑ s ∈ range t, y s b + ψ b) - (∑ s ∈ range t, y s a + ψ a) := by
  have h_min : IsMinOn (fun c ↦ (∑ s ∈ range t, y s) c + ψ c) K a := by
    simpa using ha
  have h_breg := bregDiv_le_sub_of_isMinOn (hK.segment_subset haK hbK) h_min hψ'
  simpa only [FunLike.coe_sum, Finset.sum_apply] using h_breg

/-- **Regret of FTRL with the penalties of the changes of regularizer** [Ora, Lemma 7.1]. Let `K`
be convex. Let each `a t`, for `t < n`, minimize over `K` the objective
`b ↦ ∑ s < t, y s b + ψ t b`, where `ψ t` has derivative `ψ' t` within `K` at `a t`, and let
`a n ∈ K` do at least as well as `u` on the objective of round `n`. Then, with `D_ψ` the Bregman
divergence,
`∑ t < n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) - ∑ t < n, (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1)))
  + ∑ t < n, (y t (a t - a (t + 1)) - D_{ψ t}(a (t + 1), a t))`.
The regularizers need not be monotone: the increments `ψ (t + 1) - ψ t` at the next plays are
kept. For regularizers that grow with `t` they are nonnegative, and `ftrl_regret_le_of_monotone`
drops them; keeping them is what bounds the regret of Tsallis-INF in stochastic environments. -/
theorem ftrl_regret_le_of_isMinOn (hK : Convex ℝ K) (ψ : ℕ → E → ℝ) (y : ℕ → E →L[ℝ] ℝ)
    (a : ℕ → E) (ha : ∀ t < n, IsMinOn (fun b ↦ ∑ s ∈ range t, y s b + ψ t b) K (a t))
    (haK : ∀ t ≤ n, a t ∈ K)
    (han : ∑ s ∈ range n, y s (a n) + ψ n (a n) ≤ ∑ s ∈ range n, y s u + ψ n u)
    (ψ' : ℕ → E →L[ℝ] ℝ) (hψ' : ∀ t < n, HasFDerivWithinAt (ψ t) (ψ' t) K (a t)) :
    ∑ t ∈ range n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) -
      ∑ t ∈ range n, (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1))) +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - bregDiv (ψ t) (a (t + 1)) (a t) (ψ' t)) := by
  -- the objective of round `t` increases from `a t` to `a (t + 1)` by at least the Bregman
  -- divergence of `ψ t`
  exact ftrl_regret_le_of_le_sub ψ y a _
    (fun t ht ↦ bregDiv_le_sub_of_isMinOn_sum hK (haK t ht.le) (haK (t + 1) ht) (ha t ht)
      (hψ' t ht)) han

/-- **Regret of FTRL with convex regularizers, with the penalties of the changes of regularizer**
[Ora, Lemma 7.1; LS, Theorem 28.5]. Let each `a t`, for `t < n`, minimize over `K` the objective
`b ↦ ∑ s < t, y s b + ψ t b`, where `ψ t` is convex on `K`, and let `a n ∈ K` do at least as well
as `u` on the objective of round `n`. Then, with `D_ψ` the Bregman divergence with the directional
derivatives of `ψ` (`dirBregDiv`),
`∑ t < n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) - ∑ t < n, (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1)))
  + ∑ t < n, (y t (a t - a (t + 1)) - D_{ψ t}(a (t + 1), a t))`.
No derivative of the regularizers is assumed. -/
theorem ftrl_regret_le_of_isMinOn_of_convexOn (ψ : ℕ → E → ℝ) (y : ℕ → E →L[ℝ] ℝ)
    (a : ℕ → E) (ha : ∀ t < n, IsMinOn (fun b ↦ ∑ s ∈ range t, y s b + ψ t b) K (a t))
    (haK : ∀ t ≤ n, a t ∈ K)
    (han : ∑ s ∈ range n, y s (a n) + ψ n (a n) ≤ ∑ s ∈ range n, y s u + ψ n u)
    (hψ : ∀ t < n, ConvexOn ℝ K (ψ t)) :
    ∑ t ∈ range n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) -
      ∑ t ∈ range n, (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1))) +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - dirBregDiv (ψ t) (a (t + 1)) (a t)) := by
  refine ftrl_regret_le_of_le_sub ψ y a _ (fun t ht ↦ ?_) han
  have h_min : IsMinOn (fun c ↦ ((∑ s ∈ range t, y s : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) c + ψ t c) K
      (a t) := by
    simpa using ha t ht
  have h_breg := (hψ t ht).dirBregDiv_le_sub_of_isMinOn _
    ((hψ t ht).1.segment_subset (haK t ht.le) (haK (t + 1) ht)) h_min
  simpa only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply] using h_breg

/-- **Regret of FTRL with nondecreasing regularizers, from lower bounds on the increases of the
objectives** [Ora, Lemma 7.1]. Let the regularizers `ψ t` be nondecreasing in `t` on `K`, and let
`a t ∈ K` for `t ≤ n`. For `t < n`, let `D t` be at most the increase of the objective
`b ↦ ∑ s < t, y s b + ψ t b` of round `t` from `a t` to `a (t + 1)`, and let `a n` do at least as
well as `u` on the objective of round `n`. Then
`∑ t < n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) + ∑ t < n, (y t (a t - a (t + 1)) - D t)`:
the penalties of the changes of regularizer in `ftrl_regret_le_of_le_sub` are nonpositive. -/
theorem ftrl_regret_le_of_monotone_of_le_sub (ψ : ℕ → E → ℝ) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (D : ℕ → ℝ) (hD : ∀ t < n, D t ≤ (∑ s ∈ range t, y s (a (t + 1)) + ψ t (a (t + 1))) -
      (∑ s ∈ range t, y s (a t) + ψ t (a t)))
    (haK : ∀ t ≤ n, a t ∈ K)
    (han : ∑ s ∈ range n, y s (a n) + ψ n (a n) ≤ ∑ s ∈ range n, y s u + ψ n u)
    (hψ : ∀ b ∈ K, Monotone fun t ↦ ψ t b) :
    ∑ t ∈ range n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - D t) := by
  have h := ftrl_regret_le_of_le_sub ψ y a D hD han
  have h_pen : 0 ≤ ∑ t ∈ range n, (ψ (t + 1) (a (t + 1)) - ψ t (a (t + 1))) :=
    sum_nonneg fun t ht ↦
      sub_nonneg.mpr (hψ _ (haK (t + 1) (mem_range.mp ht)) (Nat.le_succ t))
  linarith

/-- **Regret of FTRL with time-varying regularizers** [Ora, Lemma 7.1]. Let `K` be convex and let
the regularizers `ψ t` be nondecreasing in `t` on `K`. Let each `a t`, for `t < n`, minimize over
`K` the objective `b ↦ ∑ s < t, y s b + ψ t b`, where `ψ t` has derivative `ψ' t` within `K` at
`a t`, and let `a n ∈ K` do at least as well as `u` on the objective of round `n`. Then, with
`D_ψ` the Bregman divergence,
`∑ t < n, y t (a t - u)
  ≤ ψ n u - ψ 0 (a 0) + ∑ t < n, (y t (a t - a (t + 1)) - D_{ψ t}(a (t + 1), a t))`.
The last point `a n` is typically the minimizer of the objective of round `n` over `K`, for
`u ∈ K`; the regularizer `ψ n` may also be any regularizer that keeps the sequence nondecreasing
on `K`, for example `ψ n = ψ (n - 1)` with `a n = u`. -/
theorem ftrl_regret_le_of_monotone (hK : Convex ℝ K) (ψ : ℕ → E → ℝ) (y : ℕ → E →L[ℝ] ℝ)
    (a : ℕ → E) (ha : ∀ t < n, IsMinOn (fun b ↦ ∑ s ∈ range t, y s b + ψ t b) K (a t))
    (haK : ∀ t ≤ n, a t ∈ K)
    (han : ∑ s ∈ range n, y s (a n) + ψ n (a n) ≤ ∑ s ∈ range n, y s u + ψ n u)
    (hψ : ∀ b ∈ K, Monotone fun t ↦ ψ t b) (ψ' : ℕ → E →L[ℝ] ℝ)
    (hψ' : ∀ t < n, HasFDerivWithinAt (ψ t) (ψ' t) K (a t)) :
    ∑ t ∈ range n, y t (a t - u) ≤ ψ n u - ψ 0 (a 0) +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - bregDiv (ψ t) (a (t + 1)) (a t) (ψ' t)) := by
  exact ftrl_regret_le_of_monotone_of_le_sub ψ y a _
    (fun t ht ↦ bregDiv_le_sub_of_isMinOn_sum hK (haK t ht.le) (haK (t + 1) ht) (ha t ht)
      (hψ' t ht)) haK han hψ

/-- A play of FTRL with potential `F` and learning rate `η > 0` minimizes the objective with the
regularizer `(F - c) / η`, for any constant `c`. -/
lemma IsFTRLPlay.isMinOn_sum_add_sub_div {F : E → ℝ} {η : ℝ} {y : ℕ → E →L[ℝ] ℝ} {t : ℕ}
    {x : E} (h : IsFTRLPlay K F η y t x) (hη : 0 < η) (c : ℝ) :
    IsMinOn (fun b ↦ ∑ s ∈ range t, y s b + (F b - c) / η) K x := by
  have h_obj (b : E) :
      ∑ s ∈ range t, y s b + (F b - c) / η = (η * ∑ s ∈ range t, y s b + F b - c) / η := by
    field_simp
    ring
  refine isMinOn_iff.mpr fun b hb ↦ ?_
  rw [h_obj, h_obj]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (isMinOn_iff.mp h.isMinOn b hb) c) hη.le

/-- The first play of FTRL minimizes the potential. -/
lemma IsFTRLPlay.isMinOn_zero {F : E → ℝ} {η : ℝ} {y : ℕ → E →L[ℝ] ℝ} {x : E}
    (h : IsFTRLPlay K F η y 0 x) : IsMinOn F K x := by
  simpa using h.isMinOn

/-- **An interior play of FTRL** is a point where the derivative of the potential is the opposite of
the cumulative loss scaled by the learning rate. Let `F` be convex on a neighbourhood `K` of `x`,
with derivative `G` at `x`. Then `x` is a play of FTRL on `K` at round `t`, with learning rate `η`
and losses `y`, if and only if `G = -(η ∑ s < t, y s)`. This applies to every `x` when `K` is the
whole space. -/
theorem isFTRLPlay_iff_eq_of_mem_nhds {F : E → ℝ} {η : ℝ} {y : ℕ → E →L[ℝ] ℝ} {t : ℕ} {x : E}
    {G : E →L[ℝ] ℝ} (hF : ConvexOn ℝ K F) (hK : K ∈ 𝓝 x) (hG : HasFDerivAt F G x) :
    IsFTRLPlay K F η y t x ↔ G = -(η • ∑ s ∈ range t, y s) := by
  have h_obj : (fun b ↦ η * ∑ s ∈ range t, y s b + F b) =
      fun b ↦ (η • ∑ s ∈ range t, y s) b + F b := by
    ext b
    simp
  have h_conv : ConvexOn ℝ K fun b ↦ (η • ∑ s ∈ range t, y s) b + F b :=
    ((η • ∑ s ∈ range t, y s).toLinearMap.convexOn hF.1).add hF
  rw [← add_eq_zero_iff_eq_neg, add_comm,
    ← h_conv.isMinOn_iff_eq_zero hK ((η • ∑ s ∈ range t, y s).hasFDerivAt.add hG), ← h_obj]
  exact ⟨fun h ↦ h.isMinOn, fun h ↦ ⟨mem_of_mem_nhds hK, h⟩⟩

/-- FTRL with nonincreasing learning rates `η t` is FTRL with the nondecreasing regularizers
`(F - c) / η t`, for any `c ≤ F` on `K`: `ftrl_regret_le_of_monotone_of_le_sub` for these
regularizers, with lower bounds `D t` on the increases of the objectives
`b ↦ η t ∑ s < t, y s b + F b` from `a t` to `a (t + 1)` and a last point `a n ∈ K` that only
needs to do at least as well as `u`. -/
private lemma ftrl_regret_le_of_antitone_aux {F : E → ℝ} {η : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) (hη_anti : Antitone η) {c : ℝ} (hc : ∀ b ∈ K, c ≤ F b)
    (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E) (ha : ∀ t < n, IsFTRLPlay K F (η t) y t (a t))
    (haK : a n ∈ K)
    (han : ∑ s ∈ range n, y s (a n) + (F (a n) - c) / η n ≤
      ∑ s ∈ range n, y s u + (F u - c) / η n)
    (D : ℕ → ℝ) (hD : ∀ t < n, D t ≤ (η t * ∑ s ∈ range t, y s (a (t + 1)) + F (a (t + 1))) -
      (η t * ∑ s ∈ range t, y s (a t) + F (a t))) :
    ∑ t ∈ range n, y t (a t - u) ≤ (F u - c) / η n - (F (a 0) - c) / η 0 +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - D t / η t) := by
  refine ftrl_regret_le_of_monotone_of_le_sub (fun t b ↦ (F b - c) / η t) y a
    (fun t ↦ D t / η t) (fun t ht ↦ by
      have h_obj : (∑ s ∈ range t, y s (a (t + 1)) + (F (a (t + 1)) - c) / η t) -
          (∑ s ∈ range t, y s (a t) + (F (a t) - c) / η t) =
          ((η t * ∑ s ∈ range t, y s (a (t + 1)) + F (a (t + 1))) -
            (η t * ∑ s ∈ range t, y s (a t) + F (a t))) / η t := by
        field_simp [(hη t).ne']
        ring
      rw [h_obj]
      exact div_le_div_of_nonneg_right (hD t ht) (hη t).le)
    (fun t ht ↦ by rcases ht.lt_or_eq with ht | rfl; exacts [(ha t ht).mem, haK]) han
    fun b hb t₁ t₂ ht ↦ div_le_div_of_nonneg_left (sub_nonneg.mpr (hc b hb)) (hη t₂) (hη_anti ht)

/-- The increase of the FTRL objective of round `t`, with potential `F` and learning rate `η`,
from a play `a` of that round to a point `b` with `[a, b] ⊆ K` is at least the Bregman divergence
`D_F(b, a)`, for a derivative `F'` of `F` within `K` at `a`. -/
private lemma IsFTRLPlay.bregDiv_le_sub {F : E → ℝ} {η : ℝ} {y : ℕ → E →L[ℝ] ℝ} {t : ℕ}
    {a b : E} {F' : E →L[ℝ] ℝ} (h : IsFTRLPlay K F η y t a) (h_seg : segment ℝ a b ⊆ K)
    (hF' : HasFDerivWithinAt F F' K a) :
    bregDiv F b a F' ≤ (η * ∑ s ∈ range t, y s b + F b) - (η * ∑ s ∈ range t, y s a + F a) := by
  have h_min : IsMinOn (fun c ↦ (η • ∑ s ∈ range t, y s) c + F c) K a := by
    simpa using h.isMinOn
  simpa using bregDiv_le_sub_of_isMinOn h_seg h_min hF'

/-- The increase of the FTRL objective of round `t`, with a potential `F` convex on `K` and a
learning rate `η`, from a play `a` of that round to a point `b` with `[a, b] ⊆ K` is at least the
Bregman divergence `D_F(b, a)` with the directional derivative of `F`. -/
private lemma IsFTRLPlay.dirBregDiv_le_sub {F : E → ℝ} {η : ℝ} {y : ℕ → E →L[ℝ] ℝ} {t : ℕ}
    {a b : E} (h : IsFTRLPlay K F η y t a) (hF : ConvexOn ℝ K F) (h_seg : segment ℝ a b ⊆ K) :
    dirBregDiv F b a ≤ (η * ∑ s ∈ range t, y s b + F b) - (η * ∑ s ∈ range t, y s a + F a) := by
  have h_min : IsMinOn
      (fun c ↦ ((η • ∑ s ∈ range t, y s : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) c + F c) K a := by
    simpa using h.isMinOn
  simpa using hF.dirBregDiv_le_sub_of_isMinOn _ h_seg h_min

/-- **Regret of FTRL with nonincreasing learning rates**, the anytime form of
[LS, Theorem 28.5]. Let `K` be convex and let the learning rates `η t > 0` be nonincreasing. Let
each `a t`, for `t ≤ n`, be a play of FTRL on `K` with potential `F` and learning rate `η t`
(`IsFTRLPlay`), where `F` has derivative `F' t` within `K` at `a t` for `t < n`. Then for every
`u ∈ K`, with `D_F` the Bregman divergence,
`∑ t < n, y t (a t - u)
  ≤ (F u - F (a 0)) / η n + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η t)`.
The potential need not be convex or nonnegative: FTRL with rates `η t` is FTRL with the
regularizers `(F - F (a 0)) / η t`, which are nondecreasing in `t` on `K` since `a 0` minimizes
`F` over `K`. -/
theorem ftrl_regret_le_of_antitone {F : E → ℝ} (hK : Convex ℝ K) {η : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) (hη_anti : Antitone η) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (ha : ∀ t ≤ n, IsFTRLPlay K F (η t) y t (a t))
    (F' : ℕ → E →L[ℝ] ℝ) (hF' : ∀ t < n, HasFDerivWithinAt F (F' t) K (a t)) (hu : u ∈ K) :
    ∑ t ∈ range n, y t (a t - u) ≤ (F u - F (a 0)) / η n +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - bregDiv F (a (t + 1)) (a t) (F' t) / η t) := by
  have h := ftrl_regret_le_of_antitone_aux hη hη_anti
    (fun b hb ↦ isMinOn_iff.mp (ha 0 n.zero_le).isMinOn_zero b hb) y a (fun t ht ↦ ha t ht.le)
    (ha n le_rfl).mem (isMinOn_iff.mp ((ha n le_rfl).isMinOn_sum_add_sub_div (hη n) _) u hu) _
    fun t ht ↦ (ha t ht.le).bregDiv_le_sub
      (hK.segment_subset (ha t ht.le).mem (ha (t + 1) ht).mem) (hF' t ht)
  rwa [sub_self, zero_div, sub_zero] at h

/-- **Regret of FTRL with a convex potential and nonincreasing learning rates**, the anytime form
of [LS, Theorem 28.5] for convex potentials with directional derivatives. Let the potential `F` be
convex on `K` and let the learning rates `η t > 0` be nonincreasing. Let each `a t`, for `t ≤ n`,
be a play of FTRL on `K` with potential `F` and learning rate `η t` (`IsFTRLPlay`). Then for every
`u ∈ K`, with `D_F` the Bregman divergence with the directional derivatives of `F`
(`dirBregDiv`),
`∑ t < n, y t (a t - u)
  ≤ (F u - F (a 0)) / η n + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η t)`.
No derivative of `F` is assumed; where `F` has a derivative within `K`, `D_F` is the Bregman
divergence of `ftrl_regret_le_of_antitone` (`HasFDerivWithinAt.dirBregDiv_eq_bregDiv`). -/
theorem ftrl_regret_le_of_antitone_of_convexOn {F : E → ℝ} (hF : ConvexOn ℝ K F) {η : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) (hη_anti : Antitone η) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (ha : ∀ t ≤ n, IsFTRLPlay K F (η t) y t (a t)) (hu : u ∈ K) :
    ∑ t ∈ range n, y t (a t - u) ≤ (F u - F (a 0)) / η n +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - dirBregDiv F (a (t + 1)) (a t) / η t) := by
  have h := ftrl_regret_le_of_antitone_aux hη hη_anti
    (fun b hb ↦ isMinOn_iff.mp (ha 0 n.zero_le).isMinOn_zero b hb) y a (fun t ht ↦ ha t ht.le)
    (ha n le_rfl).mem (isMinOn_iff.mp ((ha n le_rfl).isMinOn_sum_add_sub_div (hη n) _) u hu) _
    fun t ht ↦ (ha t ht.le).dirBregDiv_le_sub hF
      (hF.1.segment_subset (ha t ht.le).mem (ha (t + 1) ht).mem)
  rwa [sub_self, zero_div, sub_zero] at h

/-- **Regret of FTRL with changing learning rates, with the penalties of the changes of rate.**
Let `K` be convex and let the learning rates `η t` be positive. Let each `a t`, for `t ≤ n`, be a
play of FTRL on `K` with potential `F` and learning rate `η t` (`IsFTRLPlay`), where `F` has
derivative `F' t` within `K` at `a t`. Then for every `u ∈ K`, with `D_F` the Bregman divergence,
`∑ t < n + 1, y t (a t - u) ≤ (F u - F (a 0)) / η 0
  + ∑ t < n, (1 / η (t + 1) - 1 / η t) * (F u - F (a (t + 1)))
  + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η t)
  + (y n (a n - u) - D_F(u, a n) / η n)`.
The learning rates need not be monotone. The penalty of round `t + 1` is the change
`1 / η (t + 1) - 1 / η t` of the inverse rate times the gap `F u - F (a (t + 1))` at the play of
that round, which the minimax bounds replace by its maximum over `K`; the comparator `u` takes the
place of a play of round `n + 1` in the last stability term. -/
theorem ftrl_regret_succ_le_sum_inv_sub_inv {F : E → ℝ} (hK : Convex ℝ K) {η : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (ha : ∀ t ≤ n, IsFTRLPlay K F (η t) y t (a t))
    (F' : ℕ → E →L[ℝ] ℝ) (hF' : ∀ t ≤ n, HasFDerivWithinAt F (F' t) K (a t)) (hu : u ∈ K) :
    ∑ t ∈ range (n + 1), y t (a t - u) ≤ (F u - F (a 0)) / η 0 +
      ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * (F u - F (a (t + 1))) +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - bregDiv F (a (t + 1)) (a t) (F' t) / η t) +
      (y n (a n - u) - bregDiv F u (a n) (F' n) / η n) := by
  -- the learning rate after the last round is free: keep `η n` and take `u` as the last point, so
  -- that the last point does as well as `u` and the last stability term is between `a n` and `u`
  set a' := Function.update a (n + 1) u with ha'_def
  have ha' (t : ℕ) (ht : t < n + 1) : a' t = a t := Function.update_of_ne ht.ne _ _
  have h_last : a' (n + 1) = u := by simp [ha'_def]
  have hmin (t : ℕ) (ht : t < n + 1) : min t n = t := min_eq_left (Nat.le_of_lt_succ ht)
  have h := ftrl_regret_le_of_isMinOn hK (n := n + 1) (u := u)
    (fun t b ↦ F b / η (min t n)) y a'
    (fun t ht ↦ by
      rw [ha' t ht, hmin t ht]
      simpa only [sub_zero] using (ha t (Nat.le_of_lt_succ ht)).isMinOn_sum_add_sub_div (hη t) 0)
    (fun t ht ↦ by
      rcases ht.lt_or_eq with ht | rfl
      · rw [ha' t ht]
        exact (ha t (Nat.le_of_lt_succ ht)).mem
      · rwa [h_last])
    (by rw [h_last]) (fun t ↦ (η t)⁻¹ • F' t) fun t ht ↦ by
      rw [ha' t ht, hmin t ht]
      simpa only [div_eq_mul_inv] using
        (hF' t (Nat.le_of_lt_succ ht)).mul_const (η t)⁻¹
  -- rewrite the bound in terms of `a`, `F` and `η`
  have h_breg (t : ℕ) (b c : E) :
      bregDiv (fun b ↦ F b / η t) b c ((η t)⁻¹ • F' t) = bregDiv F b c (F' t) / η t := by
    simp only [bregDiv, smul_apply, smul_eq_mul]
    ring
  have e_lhs : ∑ t ∈ range (n + 1), y t (a' t - u) = ∑ t ∈ range (n + 1), y t (a t - u) :=
    sum_congr rfl fun t ht ↦ by rw [ha' t (mem_range.mp ht)]
  have e_pen : ∑ t ∈ range (n + 1), (F (a' (t + 1)) / η (min (t + 1) n) -
      F (a' (t + 1)) / η (min t n)) =
      ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * F (a (t + 1)) := by
    rw [sum_range_succ, min_eq_right n.le_succ, min_self, sub_self, add_zero]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht := mem_range.mp ht
    rw [ha' (t + 1) (Nat.succ_lt_succ ht), hmin (t + 1) (Nat.succ_lt_succ ht),
      hmin t (ht.trans n.lt_succ_self)]
    ring
  have e_stab : ∑ t ∈ range (n + 1), (y t (a' t - a' (t + 1)) -
      bregDiv (fun b ↦ F b / η (min t n)) (a' (t + 1)) (a' t) ((η t)⁻¹ • F' t)) =
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - bregDiv F (a (t + 1)) (a t) (F' t) / η t) +
      (y n (a n - u) - bregDiv F u (a n) (F' n) / η n) := by
    rw [sum_range_succ, ha' n n.lt_succ_self, h_last, min_self, h_breg]
    congr 1
    refine sum_congr rfl fun t ht ↦ ?_
    have ht := mem_range.mp ht
    rw [ha' t (ht.trans n.lt_succ_self), ha' (t + 1) (Nat.succ_lt_succ ht),
      hmin t (ht.trans n.lt_succ_self), h_breg]
  rw [e_lhs, e_pen, e_stab, ha' 0 n.succ_pos, min_eq_right n.le_succ, Nat.zero_min] at h
  -- the penalty `F u / η n - F (a 0) / η 0` telescopes along the inverse rates
  have h_tel : ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * F u = ((η n)⁻¹ - (η 0)⁻¹) * F u := by
    rw [← sum_mul, sum_range_sub (fun t ↦ (η t)⁻¹)]
  have h_split : ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * (F u - F (a (t + 1))) =
      ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * F u -
        ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * F (a (t + 1)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ ↦ by ring
  rw [h_split, h_tel]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

/-- **Summation by parts for nonincreasing learning rates.** If the learning rates `η t > 0` are
nonincreasing and `d t ≤ D` for `t ≤ n`, then
`d 0 / η 0 + ∑ t < n, (1 / η (t + 1) - 1 / η t) * d (t + 1) ≤ D / η n`. These are the penalty
terms of FTRL and the terms of the divergences to the comparator of mirror descent, summed by
parts, in their regret bounds for nonincreasing learning rates. -/
theorem div_add_sum_inv_sub_inv_mul_le_div {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hη_anti : Antitone η) {d : ℕ → ℝ} {D : ℝ} (hd : ∀ t ≤ n, d t ≤ D) :
    d 0 / η 0 + ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * d (t + 1) ≤ D / η n := by
  -- the coefficients `1 / η (t + 1) - 1 / η t` are nonnegative and telescope
  have h_sum : ∑ t ∈ range n, ((η (t + 1))⁻¹ - (η t)⁻¹) * d (t + 1) ≤
      D * ((η n)⁻¹ - (η 0)⁻¹) := by
    rw [← sum_range_sub (fun t ↦ (η t)⁻¹), mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (hd (t + 1) (mem_range.mp ht))
      (sub_nonneg.mpr (inv_anti₀ (hη (t + 1)) (hη_anti t.le_succ)))
  have h_init : d 0 / η 0 ≤ D / η 0 := div_le_div_of_nonneg_right (hd 0 n.zero_le) (hη 0).le
  have h_eq : D / η 0 + D * ((η n)⁻¹ - (η 0)⁻¹) = D / η n := by ring
  linarith

omit [NormedSpace ℝ E] in
/-- **Tuning the learning rates of a strongly convex potential, at every horizon.** Let `y t` have
norm at most `L` for `t < n`, with `n > 0`. With the learning rates `η t = √(m D) / (L √(t + 1))`,
which do not depend on `n`, for every `V`,
`V / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2 ≤ L √(n / m) (V / √D + √D)`.
The left-hand side is the regret bound of FTRL and mirror descent for an `m`-strongly convex
potential, with a penalty `V`; for `V = D` the right-hand side is `2 L √(D n / m)`. -/
theorem div_add_sum_div_mul_norm_sq_le {m D L : ℝ} (hm : 0 < m) (hD : 0 < D) (hL : 0 < L)
    (hn : 0 < n) {y : ℕ → E} (hy : ∀ t < n, ‖y t‖ ≤ L) (V : ℝ) :
    V / (√(m * D) / (L * √(((n - 1 : ℕ) : ℝ) + 1))) +
        ∑ t ∈ range n, √(m * D) / (L * √((t : ℝ) + 1)) / (2 * m) * ‖y t‖ ^ 2 ≤
      L * √(n / m) * (V / √D + √D) := by
  have hm' : 0 < √m := Real.sqrt_pos.mpr hm
  have hD' : 0 < √D := Real.sqrt_pos.mpr hD
  have h_pen : V / (√(m * D) / (L * √(((n - 1 : ℕ) : ℝ) + 1))) = L * √(n / m) * (V / √D) := by
    have hn' : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    rw [hn', Real.sqrt_div' _ hm.le, Real.sqrt_mul hm.le]
    field_simp
  have h_stab : ∑ t ∈ range n, √(m * D) / (L * √((t : ℝ) + 1)) / (2 * m) * ‖y t‖ ^ 2 ≤
      L * √(n / m) * √D := by
    calc ∑ t ∈ range n, √(m * D) / (L * √((t : ℝ) + 1)) / (2 * m) * ‖y t‖ ^ 2
    _ ≤ ∑ t ∈ range n, √(m * D) / (L * √((t : ℝ) + 1)) / (2 * m) * L ^ 2 := by
      gcongr with t ht
      exact hy t (mem_range.mp ht)
    _ = √(m * D) * L / (2 * m) * ∑ t ∈ range n, (√((t : ℝ) + 1))⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      field_simp
    _ ≤ √(m * D) * L / (2 * m) * (2 * √n) := by
      gcongr
      exact Real.sum_range_inv_sqrt_add_one_le n
    _ = L * √(n / m) * √D := by
      rw [Real.sqrt_div' _ hm.le, Real.sqrt_mul hm.le]
      field_simp
      rw [Real.sq_sqrt hm.le]
  rw [h_pen, mul_add]
  linarith

/-- **Regret of FTRL with nonincreasing learning rates, with the rate of the last play.** Let `K`
be convex and let the learning rates `η t > 0` be nonincreasing. Let each `a t`, for `t ≤ n`, be a
play of FTRL on `K` with potential `F` and learning rate `η t` (`IsFTRLPlay`), where `F` has
derivative `F' t` within `K` at `a t`. Then for every `u ∈ K`, with `D_F` the Bregman divergence,
`∑ t < n + 1, y t (a t - u) ≤ (F u - F (a 0)) / η n
  + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η t)
  + (y n (a n - u) - D_F(u, a n) / η n)`.
Unlike `ftrl_regret_le_of_antitone`, the penalty term uses the rate `η n` of the last play rather
than a rate after the last round, and no play of round `n + 1` is needed: the comparator `u` takes
the place of that play in the last stability term. -/
theorem ftrl_regret_succ_le_of_antitone {F : E → ℝ} (hK : Convex ℝ K) {η : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) (hη_anti : Antitone η) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (ha : ∀ t ≤ n, IsFTRLPlay K F (η t) y t (a t))
    (F' : ℕ → E →L[ℝ] ℝ) (hF' : ∀ t ≤ n, HasFDerivWithinAt F (F' t) K (a t)) (hu : u ∈ K) :
    ∑ t ∈ range (n + 1), y t (a t - u) ≤ (F u - F (a 0)) / η n +
      ∑ t ∈ range n, (y t (a t - a (t + 1)) - bregDiv F (a (t + 1)) (a t) (F' t) / η t) +
      (y n (a n - u) - bregDiv F u (a n) (F' n) / η n) := by
  refine (ftrl_regret_succ_le_sum_inv_sub_inv hK hη y a ha F' hF' hu).trans ?_
  -- `a 0` minimizes `F` over `K`, so each penalty `F u - F (a t)` is at most `F u - F (a 0)`
  have h_pen := div_add_sum_inv_sub_inv_mul_le_div hη hη_anti (d := fun t ↦ F u - F (a t))
    (D := F u - F (a 0)) fun t ht ↦ by
      have := isMinOn_iff.mp (ha 0 n.zero_le).isMinOn_zero (a t) (ha t ht).mem
      linarith
  linarith

/-- **Regret of follow the regularized leader** [LS, Theorem 28.5]. Let `K` be convex and
`η > 0`. Let each `a t`, for `t ≤ n`, be a play of FTRL on `K` with potential `F` and learning
rate `η` (`IsFTRLPlay`), where `F` has derivative `F' t` within `K` at `a t` for `t < n`.
Then for every `u ∈ K`, with `D_F` the Bregman divergence,
`∑ t < n, y t (a t - u) ≤ (F u - F (a 0)) / η + ∑ t < n, y t (a t - a (t + 1))
  - (∑ t < n, D_F(a (t + 1), a t)) / η`.
[LS] assumes the potential convex; the proof only uses the derivatives at the plays. This is the
case of constant learning rates of `ftrl_regret_le_of_antitone`. -/
theorem ftrl_regret_le {F : E → ℝ} (hK : Convex ℝ K) {η : ℝ} (hη : 0 < η)
    (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E) (ha : ∀ t ≤ n, IsFTRLPlay K F η y t (a t))
    (F' : ℕ → E →L[ℝ] ℝ) (hF' : ∀ t < n, HasFDerivWithinAt F (F' t) K (a t)) (hu : u ∈ K) :
    ∑ t ∈ range n, y t (a t - u) ≤ (F u - F (a 0)) / η +
      ∑ t ∈ range n, y t (a t - a (t + 1)) -
        (∑ t ∈ range n, bregDiv F (a (t + 1)) (a t) (F' t)) / η := by
  have h := ftrl_regret_le_of_antitone hK (fun _ ↦ hη) antitone_const y a ha F' hF' hu
  rwa [sum_sub_distrib, ← sum_div, ← add_sub_assoc] at h

/-- **Regret of follow the regularized leader with a convex potential** [LS, Theorem 28.5]. Let
the potential `F` be convex on `K` and `η > 0`. Let each `a t`, for `t ≤ n`, be a play of FTRL on
`K` with potential `F` and learning rate `η` (`IsFTRLPlay`). Then for every `u ∈ K`, with `D_F`
the Bregman divergence with the directional derivatives of `F` (`dirBregDiv`),
`∑ t < n, y t (a t - u) ≤ (F u - F (a 0)) / η + ∑ t < n, y t (a t - a (t + 1))
  - (∑ t < n, D_F(a (t + 1), a t)) / η`.
No derivative of `F` is assumed, as in [LS]. This is the case of constant learning rates of
`ftrl_regret_le_of_antitone_of_convexOn`. -/
theorem ftrl_regret_le_of_convexOn {F : E → ℝ} (hF : ConvexOn ℝ K F) {η : ℝ} (hη : 0 < η)
    (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E) (ha : ∀ t ≤ n, IsFTRLPlay K F η y t (a t)) (hu : u ∈ K) :
    ∑ t ∈ range n, y t (a t - u) ≤ (F u - F (a 0)) / η +
      ∑ t ∈ range n, y t (a t - a (t + 1)) -
        (∑ t ∈ range n, dirBregDiv F (a (t + 1)) (a t)) / η := by
  have h := ftrl_regret_le_of_antitone_of_convexOn hF (fun _ ↦ hη) antitone_const y a ha hu
  rwa [sum_sub_distrib, ← sum_div, ← add_sub_assoc] at h

/-- **Stability terms for a local strong convexity modulus.** Let `η > 0` and, for `t < n`, let
`m t > 0` be such that the Bregman divergence `D_F(a (t + 1), a t)` dominates
`m t / 2 * ‖a (t + 1) - a t‖ ^ 2`. Then
`∑ t < n, y t (a t - a (t + 1)) - (∑ t < n, D_F(a (t + 1), a t)) / η
  ≤ ∑ t < n, η / (2 m t) * ‖y t‖ ^ 2`,
where `‖y t‖` is the operator norm of the loss, the dual norm of the norm of `E`. -/
theorem sum_apply_sub_sub_bregDiv_le_of_mul_norm_sq_le {F : E → ℝ} {η : ℝ} (hη : 0 < η)
    (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E) (F' : ℕ → E →L[ℝ] ℝ) {m : ℕ → ℝ} (hm : ∀ t < n, 0 < m t)
    (h : ∀ t < n, m t / 2 * ‖a (t + 1) - a t‖ ^ 2 ≤ bregDiv F (a (t + 1)) (a t) (F' t)) :
    ∑ t ∈ range n, y t (a t - a (t + 1)) -
        (∑ t ∈ range n, bregDiv F (a (t + 1)) (a t) (F' t)) / η ≤
      ∑ t ∈ range n, η / (2 * m t) * ‖y t‖ ^ 2 := by
  rw [sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  exact apply_sub_sub_div_le_of_mul_norm_sq_le (hm t ht') hη (y t) (h t ht')

/-- **Stability terms for a strongly convex potential and a constant learning rate**, the
stability step of mirror descent in [LS, Corollary 28.8]. Let `F` be `m`-strongly convex on `K`
for the norm of `E`, with `m > 0`, let `η > 0`, let `a t ∈ K` for `t ≤ n`, and let `F` have
derivative `F' t` within `K` at `a t` for `t < n`. Then
`∑ t < n, y t (a t - a (t + 1)) - (∑ t < n, D_F(a (t + 1), a t)) / η
  ≤ η / (2 m) ∑ t < n, ‖y t‖ ^ 2`,
where `D_F` is the Bregman divergence and `‖y t‖` the operator norm of the loss, the dual norm of
the norm of `E`. -/
theorem sum_apply_sub_sub_bregDiv_le_of_strongConvexOn {F : E → ℝ} {m : ℝ}
    (hF : StrongConvexOn K m F) (hm : 0 < m) {η : ℝ} (hη : 0 < η) (y : ℕ → E →L[ℝ] ℝ)
    (a : ℕ → E) (ha : ∀ t ≤ n, a t ∈ K) (F' : ℕ → E →L[ℝ] ℝ)
    (hF' : ∀ t < n, HasFDerivWithinAt F (F' t) K (a t)) :
    ∑ t ∈ range n, y t (a t - a (t + 1)) -
        (∑ t ∈ range n, bregDiv F (a (t + 1)) (a t) (F' t)) / η ≤
      η / (2 * m) * ∑ t ∈ range n, ‖y t‖ ^ 2 := by
  rw [mul_sum]
  exact sum_apply_sub_sub_bregDiv_le_of_mul_norm_sq_le hη y a F' (fun _ _ ↦ hm) fun t ht ↦
    hF.mul_norm_sub_sq_le_bregDiv (ha t ht.le) (ha (t + 1) ht) (hF' t ht)

/-- **Regret of FTRL with nonincreasing learning rates and a strongly convex potential**
[Ora, Corollary 7.6]. Let the learning rates `η t > 0` be nonincreasing, and let the potential `F`
be `m`-strongly convex on `K` for the norm of `E`, with `m > 0`. Let each `a t`, for `t < n` and
for `t = 0`, be a play of FTRL on `K` with potential `F` and learning rate `η t` (`IsFTRLPlay`).
Then for every `u ∈ K`,
`∑ t < n, y t (a t - u) ≤ (F u - F (a 0)) / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2`,
where `‖y t‖` is the operator norm of the loss, the dual norm of the norm of `E`. The bound holds
for every horizon `n`, without tuning the learning rates to it, and needs no derivative of `F`.
-/
theorem ftrl_regret_le_of_strongConvexOn_of_antitone {F : E → ℝ} {m : ℝ}
    (hF : StrongConvexOn K m F) (hm : 0 < m) {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hη_anti : Antitone η) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (ha0 : IsFTRLPlay K F (η 0) y 0 (a 0)) (ha : ∀ t < n, IsFTRLPlay K F (η t) y t (a t))
    (hu : u ∈ K) :
    ∑ t ∈ range n, y t (a t - u) ≤
      (F u - F (a 0)) / η (n - 1) + ∑ t ∈ range n, η t / (2 * m) * ‖y t‖ ^ 2 := by
  have hF0 : ∀ b ∈ K, F (a 0) ≤ F b := isMinOn_iff.mp ha0.isMinOn_zero
  rcases n with _ | n
  · simpa using div_nonneg (sub_nonneg.mpr (hF0 u hu)) (hη 0).le
  -- the plays up to round `n`, then the comparator; the rates up to round `n`, then `η n`
  set x : ℕ → E := fun t ↦ if t ≤ n then a t else u with hx_def
  set η' : ℕ → ℝ := fun t ↦ η (min t n) with hη'_def
  have hx_le (t : ℕ) (ht : t ≤ n) : x t = a t := by simp [hx_def, ht]
  have hη'_le (t : ℕ) (ht : t ≤ n) : η' t = η t := by simp [hη'_def, ht]
  have hx_mem (t : ℕ) : x t ∈ K := by
    by_cases ht : t ≤ n
    · exact hx_le t ht ▸ (ha t (Nat.lt_succ_of_le ht)).mem
    · simpa [hx_def, ht] using hu
  -- each play minimizes `(F - F (a 0)) / η t + ∑ s < t, y s` over `K`
  have hmin (t : ℕ) (ht : t < n + 1) : IsMinOn
      (fun b ↦ (F b - F (a 0)) / η' t + ∑ s ∈ range t, y s b) K (x t) := by
    rw [hx_le t (Nat.le_of_lt_succ ht), hη'_le t (Nat.le_of_lt_succ ht)]
    simpa only [add_comm] using (ha t ht).isMinOn_sum_add_sub_div (hη t) (F (a 0))
  have h := regret_le_ftrl_of_strongConvexOn_div (F := fun b ↦ F b - F (a 0)) (η := η') (u := u)
    (hF.add_convexOn (convexOn_const _ hF.1)) hm (fun t b ↦ y t b) x y (fun t _ ↦ hη (min t n))
    (fun t _ ↦ (y t).toLinearMap.convexOn hF.1)
    (fun t _ ↦ hx_mem t) hmin (fun t _ ↦ hasSubgradientWithinAt_linear (y t))
    (by simp [hx_def])
  -- the increments of the regularizers are nonpositive
  have h_inc :
      ∑ t ∈ range (n + 1), (1 / η' t - 1 / η' (t + 1)) * (F (x (t + 1)) - F (a 0)) ≤ 0 := by
    refine sum_nonpos fun t _ ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr ?_)
    · exact sub_nonpos.mpr (one_div_le_one_div_of_le (hη _)
        (hη_anti (min_le_min_right n t.le_succ)))
    · exact hF0 _ (hx_mem _)
  have h_eq : ∑ t ∈ range (n + 1), y t (x t - u) = ∑ t ∈ range (n + 1), y t (a t - u) :=
    sum_congr rfl fun t ht ↦ by rw [hx_le t (Nat.le_of_lt_succ (mem_range.mp ht))]
  have h_stab : ∑ t ∈ range (n + 1), η' t / (2 * m) * ‖y t‖ ^ 2 =
      ∑ t ∈ range (n + 1), η t / (2 * m) * ‖y t‖ ^ 2 :=
    sum_congr rfl fun t ht ↦ by rw [hη'_le t (Nat.le_of_lt_succ (mem_range.mp ht))]
  rw [regret_eq_sum_apply_sub, h_eq, h_stab, hx_le 0 n.zero_le, sub_self, zero_div, sub_zero] at h
  simp only [hη'_def, min_eq_right n.le_succ, Nat.add_sub_cancel] at h ⊢
  linarith

/-- **Regret of FTRL with a strongly convex potential** [LS, Corollary 28.8]. Let `F` be
`m`-strongly convex on `K` for the norm of `E`, with `m > 0`, let `η > 0`, and let each `a t`, for
`t ≤ n`, be a play of FTRL on `K` with potential `F` and learning rate `η`. Then for every `u ∈ K`,
`∑ t < n, y t (a t - u) ≤ (F u - F (a 0)) / η + η / (2 m) ∑ t < n, ‖y t‖ ^ 2`,
where `‖y t‖` is the operator norm of the loss, the dual norm of the norm of `E`. [LS] states it
with the diameter of `K` for `F` in place of `F u - F (a 0)`. This is the case of constant
learning rates of `ftrl_regret_le_of_strongConvexOn_of_antitone`. -/
theorem ftrl_regret_le_of_strongConvexOn {F : E → ℝ} {m : ℝ} (hF : StrongConvexOn K m F)
    (hm : 0 < m) {η : ℝ} (hη : 0 < η) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E)
    (ha : ∀ t ≤ n, IsFTRLPlay K F η y t (a t)) (hu : u ∈ K) :
    ∑ t ∈ range n, y t (a t - u) ≤
      (F u - F (a 0)) / η + η / (2 * m) * ∑ t ∈ range n, ‖y t‖ ^ 2 := by
  have h := ftrl_regret_le_of_strongConvexOn_of_antitone hF hm (fun _ ↦ hη) antitone_const y a
    (ha 0 n.zero_le) (fun t ht ↦ ha t ht.le) hu
  rwa [← mul_sum] at h

/-- **Existence of FTRL plays.** On a nonempty compact set `K`, with a potential `F` continuous
on `K`, there is a sequence `a` such that each `a t` is a play of FTRL on `K` at round `t`, with
potential `F`, learning rate `η` and losses `y`. -/
theorem exists_ftrl {F : E → ℝ} (hK : IsCompact K) (hK_ne : K.Nonempty) (hF : ContinuousOn F K)
    (η : ℝ) (y : ℕ → E →L[ℝ] ℝ) :
    ∃ a : ℕ → E, ∀ t, IsFTRLPlay K F η y t (a t) := by
  have h_cont (t : ℕ) : ContinuousOn (fun b ↦ η * ∑ s ∈ range t, y s b + F b) K :=
    (by fun_prop : Continuous fun b ↦ η * ∑ s ∈ range t, y s b).continuousOn.add hF
  choose a ha using fun t ↦ hK.exists_isMinOn hK_ne (h_cont t)
  exact ⟨a, fun t ↦ ⟨(ha t).1, (ha t).2⟩⟩

/-- **Existence of FTRL plays for a strongly convex potential.** In finite dimension, on a nonempty
closed set `K`, with a potential `F` that is `m`-strongly convex for some `m > 0` and lower
semicontinuous on `K`, there is a sequence `a` such that each `a t` is a play of FTRL on `K` at
round `t`, with potential `F`, learning rate `η` and losses `y`. Unlike `exists_ftrl`, `K` need not
be bounded. -/
theorem exists_ftrl_of_strongConvexOn [FiniteDimensional ℝ E] {F : E → ℝ} {m : ℝ}
    (hK : IsClosed K) (hK_ne : K.Nonempty) (hF : StrongConvexOn K m F) (hm : 0 < m)
    (hF_lsc : LowerSemicontinuousOn F K) (η : ℝ) (y : ℕ → E →L[ℝ] ℝ) :
    ∃ a : ℕ → E, ∀ t, IsFTRLPlay K F η y t (a t) := by
  have h (t : ℕ) : ∃ x ∈ K, IsMinOn (fun b ↦ η * ∑ s ∈ range t, y s b + F b) K x := by
    -- The objective is `F` plus the continuous linear map `η ∑ s < t, y s`.
    have hL : (fun b ↦ η * ∑ s ∈ range t, y s b + F b) = F + ⇑(η • ∑ s ∈ range t, y s) := by
      ext b
      simp [add_comm]
    exact hL ▸ hF.exists_isMinOn_add_continuousLinearMap hm hK hK_ne hF_lsc _
  choose a ha using h
  exact ⟨a, fun t ↦ ⟨(ha t).1, (ha t).2⟩⟩

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {u : E}

/-- **FTRL on the unit ball** [LS, Proposition 28.6], which [LS] states for mirror descent and
notes for FTRL. Let the losses be `⟪g t, ·⟫` for vectors `g t` of norm at most `1`, and let each
`a t`, for `t ≤ n`, be a play of FTRL on the closed unit ball with the potential `‖b‖ ^ 2 / 2` and
the learning rate `1 / √n`, that is, a minimizer over the ball of
`b ↦ (√n)⁻¹ ∑ s < t, ⟪g s, b⟫ + ‖b‖ ^ 2 / 2`. Then the regret after `n` rounds against every
point of the ball is at most `√n`. -/
theorem ftrl_regret_le_sqrt_of_closedBall (g a : ℕ → E) (hg : ∀ t < n, ‖g t‖ ≤ 1)
    (ha : ∀ t ≤ n, IsFTRLPlay (closedBall 0 1) (fun b ↦ ‖b‖ ^ 2 / 2) (√n)⁻¹
      (fun s ↦ innerSL ℝ (g s)) t (a t))
    (hu : u ∈ closedBall (0 : E) 1) :
    ∑ t ∈ range n, ⟪g t, a t - u⟫ ≤ √n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h := ftrl_regret_le_of_strongConvexOn
    (strongConvexOn_norm_sq_div_two (convex_closedBall 0 1)) one_pos (inv_pos.mpr hsqrt) _ a ha hu
  simp only [innerSL_apply_apply, innerSL_apply_norm] at h
  -- the penalty is at most `√n / 2` and the stability terms add up to at most `√n / 2`
  have hu' : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  have h_pen : (‖u‖ ^ 2 / 2 - ‖a 0‖ ^ 2 / 2) / (√n)⁻¹ ≤ √n / 2 := by
    rw [div_inv_eq_mul]
    have : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu'
    nlinarith [sq_nonneg ‖a 0‖]
  have h_sum : ∑ t ∈ range n, ‖g t‖ ^ 2 ≤ n := by
    calc ∑ t ∈ range n, ‖g t‖ ^ 2
    _ ≤ ∑ t ∈ range n, (1 : ℝ) :=
      sum_le_sum fun t ht ↦ pow_le_one₀ (norm_nonneg _) (hg t (mem_range.mp ht))
    _ = n := by simp
  have h_stab : (√n)⁻¹ / (2 * 1) * ∑ t ∈ range n, ‖g t‖ ^ 2 ≤ √n / 2 := by
    calc (√n)⁻¹ / (2 * 1) * ∑ t ∈ range n, ‖g t‖ ^ 2
    _ ≤ (√n)⁻¹ / (2 * 1) * n := by gcongr
    _ = √n / 2 := by
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith

end InnerProductSpace

end LMLExplore.OnlineLearning
