/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.GeometricCovering
public import LMLExplore.OnlineLearning.Reduction.Combination
public import LMLExplore.OnlineLearning.SleepingExperts
public import LMLExplore.OnlineLearning.SubgradientDescent
import LMLExplore.Analysis.Normed.Operator.Basic
import LMLExplore.Analysis.SpecialFunctions.Pow.Real
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Data.Finsupp.Indicator

/-!
# Strongly adaptive online learning: coin betting for changing environments

A small regret after `n` rounds says little about the plays of a learner on a shorter interval of
rounds, on which another comparator may be much better. A strongly adaptive learner has a small
regret on every interval `[s, s + τ)`, against the best comparator of this interval
[DGS15; Ora, Section 14.2]. The algorithm CBCE ("coin betting for changing environments")
[JOWW17; Ora, Algorithms 14.2 and 14.3] obtains this property from any learner `B`: it runs copies
of `B` restarted at different rounds, and combines their plays with a parameter-free algorithm for
sleeping experts, in which the experts are the copies.

The learner `OnlineLearner.cbce B L R act start ε` is this construction for an arbitrary type `ι` of
copies: the copy `i` is `B` restarted at round `start i`, the copies `act t` are active at round
`t`, and `ε i` is the initial wealth of the copy `i` in the sleeping-experts algorithm
`OnlineLearner.sleepingKrichevskyTrofimov R ε`. On a set `V` that contains the plays of `B`,
the losses `L g` of the feedback `g` differ by at most `R` at all rounds, and are convex at the
rounds of the interval on which the regret is bounded: for `D` the diameter of `V` and losses that
are `G`-Lipschitz on `V`, one can take `R = D G`.

If the rounds `[s, s + τ)` are the disjoint union of the intervals of activity of finitely many
copies `i ∈ S`, of lengths `len i`, then the regret of CBCE on `[s, s + τ)` is at most the sum of
the regrets of `B` after `len i` rounds, plus
`R ∑ i ∈ S, √(2 len i log (e len i / ε i + 1)) + R ∑ i, ε i`
(`OnlineLearner.intervalRegret_run_cbce_le`). Two schedules of restarts give two algorithms:

* **a copy at every round** (`OnlineLearner.everyRoundCBCE`): the copy `i` is active from round `i`
  on. The copy started at round `s` alone covers `[s, s + τ)`, so the regret on this interval is the
  regret of `B` after `τ` rounds plus `R (√(2 τ log (e τ (s + 1) (s + 2) + 1)) + 1)`
  (`OnlineLearner.intervalRegret_run_everyRoundCBCE_le`). It runs `t + 1` copies at round `t`;
* **a copy for each geometric covering interval** (`OnlineLearner.coveringCBCE`): the copies are
  active on the intervals `coveringInterval k i`, `i ≠ 0`, and `Nat.log 2 (t + 1) + 1` of them are
  active at round `t` (`card_activeCovering`). An interval of `τ` rounds is covered by at most two
  intervals of each length `2 ^ k ≤ τ`. For a learner `B` whose regret after `n` rounds is at most
  `K n ^ α`, `α > 0`, the regret on `[s, s + τ)` is at most
  `2 K ((2 τ) ^ α - 1) / (2 ^ α - 1) + R + 10 R √(τ log (3 e (s + τ + 1) ^ 2 + 1))`
  (`OnlineLearner.intervalRegret_run_coveringCBCE_le`).

A learner `B` for linear losses is enough for convex losses with subgradients: the algorithms are
run on the linear losses given by a subgradient of each loss at the play of CBCE, so that one
subgradient per round is computed. For subgradients of dual norm at most `G` and a set `V` of
diameter at most `D`, the bounds hold with `R = D G`
(`OnlineLearner.intervalRegret_run_everyRoundCBCE_le_of_hasSubgradientWithinAt`,
`OnlineLearner.intervalRegret_run_coveringCBCE_le_of_hasSubgradientWithinAt`).

## Main definitions

* `LMLExplore.OnlineLearning.coveringPrior`: the initial wealths of the copies of `coveringCBCE`, a
  positive weight for each pair of a level and an index, of sum `1`.
* `LMLExplore.OnlineLearning.OnlineLearner.cbce B L R act start ε`: the combination of the restarts
  of `B` by the parameter-free sleeping-experts algorithm.
* `LMLExplore.OnlineLearning.OnlineLearner.everyRoundCBCE B L R`: CBCE with a copy at every round.
* `LMLExplore.OnlineLearning.OnlineLearner.coveringCBCE B L R`: CBCE with a copy for each geometric
  covering interval.

## Main statements

* `OnlineLearner.intervalRegret_run_cbce_le`: the regret of CBCE on an interval of rounds that is
  the disjoint union of the intervals of activity of finitely many copies.
* `OnlineLearner.intervalRegret_run_everyRoundCBCE_le`: the regret on every interval, with a copy at
  every round, and
  `OnlineLearner.intervalRegret_run_everyRoundCBCE_le_of_hasSubgradientWithinAt`
  [Ora, Theorem 14.9]: its form for linearized convex losses.
* `OnlineLearner.intervalRegret_run_coveringCBCE_le_sum`,
  `OnlineLearner.intervalRegret_run_coveringCBCE_le`: the regret on every interval, with the
  geometric covering intervals, for a learner with an arbitrary regret bound in the horizon, and
  with a regret bound `K n ^ α`.
* `OnlineLearner.intervalRegret_run_coveringCBCE_le_of_hasSubgradientWithinAt`
  [Ora, Theorem 14.11]: the last bound for linearized convex losses.
* `OnlineLearner.stronglyAdaptiveRegret_run_coveringCBCE_le`: the resulting bound on the strongly
  adaptive regret within a horizon.

## Implementation notes

The rounds start at `0`, while the covering intervals contain positive integers only: the copy of
the covering interval `[i * 2 ^ k, (i + 1) * 2 ^ k)` is active at the rounds `t` with `t + 1` in
this interval.

The regret against all the copies `i ∈ S` is bounded at once, by the sleeping regret against the
weighting of the copies that is `1` on `S` and `0` elsewhere. The sum `R ∑ i, ε i` of the initial
wealths is then paid once, and not once for each covering interval of the decomposition.

The initial wealths `coveringPrior` are not those of [Ora, Theorem 14.11], which are defined by
recursion on the level. They give the logarithmic factor `log (3 e N ^ 2 + 1)`, with
`N = s + τ + 1`, which is at most the factor `log (e N ^ 4 + 1)` of [Ora, Theorem 14.11] for
`N ≥ 2`. The sleeping-experts algorithm is `sleepingKrichevskyTrofimov`, a variant of
[Ora, Algorithm 13.5].

## References

* [DGS15] A. Daniely, A. Gonen and S. Shalev-Shwartz, *Strongly adaptive online learning*,
  ICML 2015.
* [JOWW17] K.-S. Jun, F. Orabona, S. Wright and R. Willett, *Improved strongly adaptive online
  learning using coin betting*, AISTATS 2017.
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Section 14.2.
-/

public section

open Finset Real

namespace LMLExplore.OnlineLearning

section CoveringPrior

/-- The **prior over the geometric covering intervals**: the pair `(k, i)` of a level and an index
has weight `1 / (2 ^ (k + 1) (i + 1) (i + 2))`. The weights are positive (`coveringPrior_pos`) and
sum to `1` (`hasSum_coveringPrior`). -/
noncomputable def coveringPrior (p : ℕ × ℕ) : ℝ :=
  (2 ^ (p.1 + 1) * (((p.2 : ℝ) + 1) * (p.2 + 2)))⁻¹

lemma coveringPrior_def (p : ℕ × ℕ) :
    coveringPrior p = (2 ^ (p.1 + 1) * (((p.2 : ℝ) + 1) * (p.2 + 2)))⁻¹ := (rfl)

lemma coveringPrior_pos (p : ℕ × ℕ) : 0 < coveringPrior p := by
  rw [coveringPrior_def]
  positivity

/-- The weights of the prior over the geometric covering intervals sum to `1`. -/
lemma hasSum_coveringPrior : HasSum coveringPrior 1 := by
  have h2 : HasSum (fun k : ℕ ↦ ((2 : ℝ) ^ (k + 1))⁻¹) 1 := by
    refine (hasSum_geometric_two' 1).congr_fun fun k ↦ ?_
    rw [pow_succ]
    field_simp
  have h := h2.mul hasSum_inv_add_one_mul_add_two <|
    h2.summable.mul_of_nonneg hasSum_inv_add_one_mul_add_two.summable
      (fun _ ↦ by positivity) fun _ ↦ by positivity
  rw [one_mul] at h
  refine h.congr_fun fun p ↦ ?_
  rw [coveringPrior_def, mul_inv]

/-- The length of a covering interval of nonzero index that ends at or before `N`, divided by its
weight for the prior, is at most `3 * N ^ 2`. -/
private lemma two_pow_div_coveringPrior_le {p : ℕ × ℕ} {N : ℕ} (hp : p.2 ≠ 0)
    (hN : (p.2 + 1) * 2 ^ p.1 ≤ N) : 2 ^ p.1 / coveringPrior p ≤ 3 * (N : ℝ) ^ 2 := by
  have hp : (1 : ℝ) ≤ p.2 := mod_cast Nat.one_le_iff_ne_zero.2 hp
  have hN : ((p.2 : ℝ) + 1) * 2 ^ p.1 ≤ N := mod_cast hN
  calc (2 : ℝ) ^ p.1 / coveringPrior p
      = ((p.2 : ℝ) + 1) * 2 ^ p.1 * (2 * (p.2 + 2) * 2 ^ p.1) := by
        rw [coveringPrior_def, div_inv_eq_mul]
        ring
    _ ≤ ((p.2 : ℝ) + 1) * 2 ^ p.1 * (3 * (p.2 + 1) * 2 ^ p.1) := by
        gcongr ?_ * (?_ * _)
        linarith
    _ = 3 * (((p.2 : ℝ) + 1) * 2 ^ p.1) ^ 2 := by ring
    _ ≤ 3 * (N : ℝ) ^ 2 := by gcongr

end CoveringPrior

namespace OnlineLearner

variable {C G E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Coin betting for changing environments** [JOWW17; Ora, Algorithms 14.2 and 14.3], for a type
`ι` of copies of the learner `B`. The copy `i` is `B` restarted at round `start i`, and the copies
`act t` are active at round `t`. The plays of the active copies are averaged with the distribution
of the parameter-free sleeping-experts learner `sleepingKrichevskyTrofimov R ε`, which receives the
losses `L g x` of the plays `x` of the copies for the feedback `g`, and gives the initial wealth
`ε i` to the copy `i` (`run_cbce`). Each copy receives the feedback `g`. -/
noncomputable def cbce (B : OnlineLearner C G E) (L : G → E → ℝ) (R : ℝ) (act : ℕ → Finset ι)
    (start : ι → ℕ) (ε : ι → ℝ) : OnlineLearner C G E :=
  ((sleepingKrichevskyTrofimov R ε).comapContext fun t _ ↦ Finsupp.indicator (act t)
    fun _ _ ↦ 1).combinationFinsupp L fun i ↦ B.restart (start i)

lemma cbce_def (B : OnlineLearner C G E) (L : G → E → ℝ) (R : ℝ) (act : ℕ → Finset ι)
    (start : ι → ℕ) (ε : ι → ℝ) : B.cbce L R act start ε =
      ((sleepingKrichevskyTrofimov R ε).comapContext fun t _ ↦ Finsupp.indicator (act t)
        fun _ _ ↦ 1).combinationFinsupp L fun i ↦ B.restart (start i) := (rfl)

/-- The plays of CBCE are the averages of the plays of the copies of `B`, with the weights played by
the sleeping-experts learner against the losses of the copies. -/
lemma run_cbce (B : OnlineLearner C G E) (L : G → E → ℝ) (R : ℝ) (act : ℕ → Finset ι)
    (start : ι → ℕ) (ε : ι → ℝ) (c : ℕ → C) (g : ℕ → G) (t : ℕ) :
    (B.cbce L R act start ε).run c g t =
      ((sleepingKrichevskyTrofimov R ε).run (fun r ↦ Finsupp.indicator (act r) fun _ _ ↦ 1)
        (fun r i ↦ L (g r) ((B.restart (start i)).run c g r)) t).sum
          fun i r ↦ r • (B.restart (start i)).run c g t := by
  rw [cbce_def, run_combinationFinsupp]
  simp only [run_comapContext]

variable {B : OnlineLearner C G E} {L : G → E → ℝ} {R : ℝ} {act : ℕ → Finset ι}
  {start : ι → ℕ} {ε : ι → ℝ} {c : ℕ → C} {g : ℕ → G} {V U : Set E} {adm : C → G → Prop} {u : E}
  {s τ : ℕ} {b : ℕ → (ℕ → C) → (ℕ → G) → E → ℝ}

section Indicator

variable {S : Finset ι} {len : ι → ℕ} {n : ℕ}

/-- If each copy `i ∈ S` is active, among the rounds `t < n`, exactly on the interval
`[start i, start i + len i)`, then a sum over the rounds `t < n` and the active copies of `S` is a
sum over the copies of `S` and their intervals. -/
private lemma sum_sum_indicator_mul
    (hact : ∀ i ∈ S, ∀ t < n, i ∈ act t ↔ t ∈ Ico (start i) (start i + len i))
    (hsub : ∀ i ∈ S, Ico (start i) (start i + len i) ⊆ range n) (z : ℕ → ι → ℝ) :
    ∑ t ∈ range n, ∑ i ∈ (Finsupp.indicator (act t) fun _ _ ↦ (1 : ℝ)).support,
        Finsupp.indicator S (fun _ _ ↦ (1 : ℝ)) i *
          Finsupp.indicator (act t) (fun _ _ ↦ (1 : ℝ)) i * z t i =
      ∑ i ∈ S, ∑ t ∈ Ico (start i) (start i + len i), z t i := by
  classical
  have h (t : ℕ) : ∑ i ∈ (Finsupp.indicator (act t) fun _ _ ↦ (1 : ℝ)).support,
      Finsupp.indicator S (fun _ _ ↦ (1 : ℝ)) i *
        Finsupp.indicator (act t) (fun _ _ ↦ (1 : ℝ)) i * z t i =
      ∑ i ∈ S with i ∈ act t, z t i := by
    rw [sum_subset (Finsupp.support_indicator_subset _ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.1 hi, mul_zero, zero_mul], filter_mem_eq_inter, inter_comm,
      ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun i hi ↦ ?_
    by_cases hS : i ∈ S <;> simp [Finsupp.indicator_apply, hi, hS]
  simp only [h]
  refine sum_comm' fun t i ↦ ?_
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨ht, hi, hit⟩
    exact ⟨(hact i hi t ht).1 hit, hi⟩
  · rintro ⟨hit, hi⟩
    have ht := mem_range.1 (hsub i hi hit)
    exact ⟨ht, hi, (hact i hi t ht).2 hit⟩

/-- The total activity of a copy that is active exactly on an interval of `m` rounds is `m`. -/
private lemma sum_range_indicator_one {i : ι} {r m : ℕ}
    (hact : ∀ t < n, i ∈ act t ↔ t ∈ Ico r (r + m)) (hsub : Ico r (r + m) ⊆ range n) :
    ∑ t ∈ range n, Finsupp.indicator (act t) (fun _ _ ↦ (1 : ℝ)) i = m := by
  classical
  have h : {t ∈ range n | i ∈ act t} = Ico r (r + m) := by
    ext t
    simp only [mem_filter, mem_range]
    exact ⟨fun h ↦ (hact t h.1).1 h.2, fun h ↦
      ⟨mem_range.1 (hsub h), (hact t (mem_range.1 (hsub h))).2 h⟩⟩
  simp [Finsupp.indicator_apply, h]

end Indicator

section General

/-- If the plays of `B` are in the convex set `V`, the plays of CBCE at the rounds with an active
copy are in `V`. -/
lemma run_cbce_mem (hV : Convex ℝ V) (hBV : ∀ c g t, B.run c g t ∈ V) {t : ℕ}
    (hact : (act t).Nonempty) (c : ℕ → C) (g : ℕ → G) :
    (B.cbce L R act start ε).run c g t ∈ V := by
  obtain ⟨i, hi⟩ := hact
  rw [run_cbce, Finsupp.sum]
  refine hV.sum_mem (fun j _ ↦ run_sleepingKrichevskyTrofimov_nonneg R ε _
    (fun k ↦ (Finsupp.indicator_one_mem_Icc _ k).1) j)
    (sum_support_run_sleepingKrichevskyTrofimov R ε _
      (fun k ↦ (Finsupp.indicator_one_mem_Icc _ k).1) ?_)
    fun j _ ↦ B.run_restart_mem hBV _ _ _ _
  exact fun h ↦ one_ne_zero ((Finsupp.indicator_of_mem hi _).symm.trans (DFunLike.congr_fun h i))

variable {S : Finset ι} {len : ι → ℕ}

/-- The regret of CBCE on an interval that is the disjoint union of the intervals of activity of the
copies `i ∈ S` is at most the sleeping regret of the weights of the copies against the weighting
that is `1` on `S` and `0` elsewhere, plus the regrets of the copies on their intervals. -/
private lemma intervalRegret_run_cbce_le_sleepingRegret_add (hBV : ∀ c g t, B.run c g t ∈ V)
    (hact : ∀ i ∈ S, ∀ t < s + τ, i ∈ act t ↔ t ∈ Ico (start i) (start i + len i))
    (hdisj : (S : Set ι).PairwiseDisjoint fun i ↦ Ico (start i) (start i + len i))
    (hunion : S.biUnion (fun i ↦ Ico (start i) (start i + len i)) = Ico s (s + τ))
    (hconv : ∀ t ∈ Ico s (s + τ), ConvexOn ℝ V (L (g t))) (u : E) :
    intervalRegret (fun t ↦ L (g t)) ((B.cbce L R act start ε).run c g) u s τ ≤
      sleepingRegret (fun t ↦ Finsupp.indicator (act t) fun _ _ ↦ 1)
        (fun t i ↦ L (g t) ((B.restart (start i)).run c g t))
        ((sleepingKrichevskyTrofimov R ε).run (fun t ↦ Finsupp.indicator (act t) fun _ _ ↦ 1)
          fun t i ↦ L (g t) ((B.restart (start i)).run c g t))
        (Finsupp.indicator S fun _ _ ↦ 1) (s + τ) +
      ∑ i ∈ S, intervalRegret (fun t ↦ L (g t)) ((B.restart (start i)).run c g) u (start i)
        (len i) := by
  have hsub : ∀ i ∈ S, Ico (start i) (start i + len i) ⊆ range (s + τ) := fun i hi t ht ↦
    mem_range.2 (mem_Ico.1 (hunion.subset (mem_biUnion.2 ⟨i, hi, ht⟩))).2
  -- the rounds with an active copy of `S` are in the interval `[s, s + τ)`
  have hconv' : ∀ t < s + τ, ∀ i ∈ (Finsupp.indicator (act t) fun _ _ ↦ (1 : ℝ)).support,
      Finsupp.indicator S (fun _ _ ↦ (1 : ℝ)) i ≠ 0 → ConvexOn ℝ V (L (g t)) := by
    intro t ht i hi hiS
    have hiS : i ∈ S := by_contra fun h ↦ hiS (Finsupp.indicator_of_notMem h _)
    exact hconv t (hunion.subset (mem_biUnion.2
      ⟨i, hiS, (hact i hiS t ht).1 (Finsupp.support_indicator_subset _ _ hi)⟩))
  have h := sum_mul_apply_sum_sub_le_sleepingRegret_add (n := s + τ)
    (a := fun t ↦ Finsupp.indicator (act t) fun _ _ ↦ 1)
    (p := (sleepingKrichevskyTrofimov R ε).run (fun t ↦ Finsupp.indicator (act t) fun _ _ ↦ 1)
      fun t i ↦ L (g t) ((B.restart (start i)).run c g t))
    (xs := fun i ↦ (B.restart (start i)).run c g) (w := Finsupp.indicator S fun _ _ ↦ 1)
    hconv' (fun t _ i ↦ (Finsupp.indicator_one_mem_Icc _ i).1)
    (fun t _ ↦ run_sleepingKrichevskyTrofimov_nonneg R ε _
      fun i ↦ (Finsupp.indicator_one_mem_Icc _ i).1)
    (fun t _ ha ↦ sum_support_run_sleepingKrichevskyTrofimov R ε _
      (fun i ↦ (Finsupp.indicator_one_mem_Icc _ i).1) ha)
    (fun t _ i _ ↦ B.run_restart_mem hBV _ _ _ _) (fun i ↦ (Finsupp.indicator_one_mem_Icc _ i).1)
    fun _ ↦ u
  -- the sums over the active copies of `S` are sums over their intervals of activity
  rw [sum_sum_indicator_mul hact hsub fun t _ ↦ _, sum_sum_indicator_mul hact hsub,
    ← sum_biUnion hdisj, hunion] at h
  simpa only [intervalRegret_def, run_cbce, Finsupp.sum] using h

/-- **The regret of CBCE on an interval of rounds.** Let the rounds `[s, s + τ)` be the disjoint
union of the intervals `[start i, start i + len i)`, `i ∈ S`, for finitely many copies `i ∈ S` that
are active, among the rounds `t < s + τ`, exactly on their interval. Let `b` be a regret bound of
`B` against the comparators of `U`, and let `V` contain the plays of `B`. Let the losses of the
rounds `t ∈ [s, s + τ)` be convex on `V`, and let the losses of all the rounds `t < s + τ` have
differences at most `R > 0` on `V`. For summable initial wealths `ε i > 0`, the regret of CBCE on
`[s, s + τ)` against every `u ∈ U` is at most the sum over `i ∈ S` of the bounds `b` of `len i`
rounds started at round `start i`, plus
`R ∑ i ∈ S, √(2 len i log (e len i / ε i + 1)) + R ∑ i, ε i`. -/
theorem intervalRegret_run_cbce_le (hB : B.HasRegretBound L adm U b)
    (hBV : ∀ c g t, B.run c g t ∈ V) (hR : 0 < R) (hε : ∀ i, 0 < ε i) (hε_sum : Summable ε)
    (hact : ∀ i ∈ S, ∀ t < s + τ, i ∈ act t ↔ t ∈ Ico (start i) (start i + len i))
    (hdisj : (S : Set ι).PairwiseDisjoint fun i ↦ Ico (start i) (start i + len i))
    (hunion : S.biUnion (fun i ↦ Ico (start i) (start i + len i)) = Ico s (s + τ))
    (hconv : ∀ t ∈ Ico s (s + τ), ConvexOn ℝ V (L (g t)))
    (hrange : ∀ t < s + τ, ∀ x ∈ V, ∀ x' ∈ V, L (g t) x - L (g t) x' ≤ R)
    (hg : ∀ t ∈ Ico s (s + τ), adm (c t) (g t)) (hu : u ∈ U) :
    intervalRegret (fun t ↦ L (g t)) ((B.cbce L R act start ε).run c g) u s τ ≤
      ∑ i ∈ S, b (len i) (fun t ↦ c (start i + t)) (fun t ↦ g (start i + t)) u +
        R * ∑ i ∈ S, √(2 * len i * log (exp 1 * len i / ε i + 1)) + R * ∑' i, ε i := by
  have hsub : ∀ i ∈ S, Ico (start i) (start i + len i) ⊆ Ico s (s + τ) := fun i hi t ht ↦
    hunion.subset (mem_biUnion.2 ⟨i, hi, ht⟩)
  have hxsV (i : ι) (t : ℕ) : (B.restart (start i)).run c g t ∈ V := B.run_restart_mem hBV _ _ _ _
  -- the sleeping regret against the copies of `S`, all at once
  have hsleep := sleepingRegret_run_sleepingKrichevskyTrofimov_le (n := s + τ) hR hε hε_sum
    (fun t _ ↦ Finsupp.indicator_one_mem_Icc (act t))
    (fun t ht i _ j _ ↦ hrange t ht _ (hxsV i t) _ (hxsV j t))
    (u := Finsupp.indicator S fun _ _ ↦ 1) fun i ↦ (Finsupp.indicator_one_mem_Icc S i).1
  rw [sum_subset (Finsupp.support_indicator_subset _ _) fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.1 hi, zero_mul], sum_congr rfl fun i hi ↦ by
      rw [sum_range_indicator_one (hact i hi) fun t ht ↦
        mem_range.2 (mem_Ico.1 (hsub i hi ht)).2, Finsupp.indicator_of_mem hi, mul_one,
        one_mul]] at hsleep
  -- the regret of the copies of `S`
  have hcopies : ∑ i ∈ S, intervalRegret (fun t ↦ L (g t)) ((B.restart (start i)).run c g) u
      (start i) (len i) ≤
        ∑ i ∈ S, b (len i) (fun t ↦ c (start i + t)) (fun t ↦ g (start i + t)) u :=
    sum_le_sum fun i hi ↦ hB.intervalRegret_run_restart_le _
      (fun t ht ↦ hg _ (hsub i hi (mem_Ico.2 ⟨by omega, by omega⟩))) hu
  linarith [intervalRegret_run_cbce_le_sleepingRegret_add (R := R) (ε := ε) (c := c) hBV hact hdisj
    hunion hconv u]

end General

section EveryRound

/-- **CBCE with a copy at every round** [Ora, Section 14.2.1]: the copy `i` of `B` starts at round
`i` and is active at all the rounds `t ≥ i`, with the initial wealth `1 / ((i + 1) (i + 2))`. The
losses of the plays differ by at most `R`. -/
noncomputable def everyRoundCBCE (B : OnlineLearner C G E) (L : G → E → ℝ) (R : ℝ) :
    OnlineLearner C G E :=
  B.cbce L R (fun t ↦ range (t + 1)) id fun i ↦ (((i : ℝ) + 1) * (i + 2))⁻¹

lemma everyRoundCBCE_def (B : OnlineLearner C G E) (L : G → E → ℝ) (R : ℝ) :
    B.everyRoundCBCE L R =
      B.cbce L R (fun t ↦ range (t + 1)) id fun i ↦ (((i : ℝ) + 1) * (i + 2))⁻¹ := (rfl)

/-- If the plays of `B` are in the convex set `V`, so are the plays of `B.everyRoundCBCE L R`. -/
lemma run_everyRoundCBCE_mem (hV : Convex ℝ V) (hBV : ∀ c g t, B.run c g t ∈ V) (c : ℕ → C)
    (g : ℕ → G) (t : ℕ) : (B.everyRoundCBCE L R).run c g t ∈ V := by
  rw [everyRoundCBCE_def]
  exact run_cbce_mem (act := fun t ↦ range (t + 1)) hV hBV nonempty_range_add_one c g

/-- **The regret of CBCE on every interval, with a copy at every round**. Let `b` be a regret bound
of `B` against the comparators of `U`, let `V` contain the plays of `B`, and let the losses of the
rounds `t ∈ [s, s + τ)` be convex on `V`, and those of all the rounds `t < s + τ` have differences
at most `R > 0` on `V`. The regret on the rounds `[s, s + τ)` against every `u ∈ U` is at most the
bound `b` of `τ` rounds started at round `s`, plus `R (√(2 τ log (e τ (s + 1) (s + 2) + 1)) + 1)`.
-/
theorem intervalRegret_run_everyRoundCBCE_le (hB : B.HasRegretBound L adm U b)
    (hBV : ∀ c g t, B.run c g t ∈ V) (hR : 0 < R)
    (hconv : ∀ t ∈ Ico s (s + τ), ConvexOn ℝ V (L (g t)))
    (hrange : ∀ t < s + τ, ∀ x ∈ V, ∀ x' ∈ V, L (g t) x - L (g t) x' ≤ R)
    (hg : ∀ t ∈ Ico s (s + τ), adm (c t) (g t)) (hu : u ∈ U) :
    intervalRegret (fun t ↦ L (g t)) ((B.everyRoundCBCE L R).run c g) u s τ ≤
      b τ (fun t ↦ c (s + t)) (fun t ↦ g (s + t)) u +
        R * (√(2 * τ * log (exp 1 * τ * ((s + 1) * (s + 2)) + 1)) + 1) := by
  have h := intervalRegret_run_cbce_le (S := {s}) (len := fun _ ↦ τ) (start := id)
    (act := fun t ↦ range (t + 1)) hB hBV hR (fun i ↦ by positivity)
    hasSum_inv_add_one_mul_add_two.summable
    (fun i hi t ht ↦ by
      rw [mem_singleton.1 hi, mem_range, id, mem_Ico]
      omega) (by simp) (by simp) hconv hrange hg hu
  rw [hasSum_inv_add_one_mul_add_two.tsum_eq] at h
  simp only [sum_singleton, id, div_inv_eq_mul] at h
  rw [everyRoundCBCE_def]
  linarith

end EveryRound

section Covering

/-- **CBCE with the geometric covering intervals** [JOWW17; Ora, Section 14.2.2]: for each level `k`
and index `i ≠ 0`, a copy of `B` starts at round `i * 2 ^ k - 1` and is active at the rounds `t`
with `t + 1 ∈ coveringInterval k i`, with the initial wealth `coveringPrior (k, i)`. The losses of
the plays differ by at most `R`. -/
noncomputable def coveringCBCE (B : OnlineLearner C G E) (L : G → E → ℝ) (R : ℝ) :
    OnlineLearner C G E :=
  B.cbce L R (fun t ↦ activeCovering (t + 1)) (fun p ↦ p.2 * 2 ^ p.1 - 1) coveringPrior

lemma coveringCBCE_def (B : OnlineLearner C G E) (L : G → E → ℝ) (R : ℝ) : B.coveringCBCE L R =
    B.cbce L R (fun t ↦ activeCovering (t + 1)) (fun p ↦ p.2 * 2 ^ p.1 - 1) coveringPrior := (rfl)

/-- If the plays of `B` are in the convex set `V`, so are the plays of `B.coveringCBCE L R`. -/
lemma run_coveringCBCE_mem (hV : Convex ℝ V) (hBV : ∀ c g t, B.run c g t ∈ V) (c : ℕ → C)
    (g : ℕ → G) (t : ℕ) : (B.coveringCBCE L R).run c g t ∈ V := by
  rw [coveringCBCE_def]
  refine run_cbce_mem hV hBV (card_pos.1 ?_) c g
  rw [card_activeCovering t.succ_ne_zero]
  exact Nat.succ_pos _

/-- The rounds of activity of the copy of a covering interval, counted from `0`. -/
private lemma mem_Ico_iff_add_one_mem_coveringInterval {p : ℕ × ℕ} (hp : p.2 ≠ 0) (t : ℕ) :
    t ∈ Ico (p.2 * 2 ^ p.1 - 1) (p.2 * 2 ^ p.1 - 1 + 2 ^ p.1) ↔
      t + 1 ∈ coveringInterval p.1 p.2 := by
  have : 0 < p.2 * 2 ^ p.1 := by positivity
  rw [mem_coveringInterval, mem_Ico, add_one_mul]
  omega

/-- Twice the sum of the terms `√(2 * 2 ^ k * Λ)` over the lengths `2 ^ k ≤ τ` is at most
`10 √(τ Λ)`. -/
private lemma two_mul_sum_range_log_sqrt_le (hτ : τ ≠ 0) (Λ : ℝ) :
    2 * ∑ k ∈ range (Nat.log 2 τ + 1), √(2 * 2 ^ k * Λ) ≤ 10 * √(τ * Λ) := by
  have h := sum_range_natLog_pow_rpow_le one_lt_two hτ one_half_pos
  simp only [← sqrt_eq_rpow, Nat.cast_ofNat] at h
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h2' : 7 / 5 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have h3 : 2 * √2 * ∑ k ∈ range (Nat.log 2 τ + 1), √((2 : ℝ) ^ k) ≤ 10 * √τ := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith), sqrt_mul zero_le_two]
    nlinarith [sqrt_nonneg (τ : ℝ)]
  calc 2 * ∑ k ∈ range (Nat.log 2 τ + 1), √(2 * 2 ^ k * Λ)
      = 2 * √2 * (∑ k ∈ range (Nat.log 2 τ + 1), √((2 : ℝ) ^ k)) * √Λ := by
        simp only [mul_sum, sum_mul]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [sqrt_mul (by positivity), sqrt_mul zero_le_two]
        ring
    _ ≤ 10 * √τ * √Λ := by gcongr
    _ = 10 * √(τ * Λ) := by rw [sqrt_mul (Nat.cast_nonneg τ), mul_assoc]

/-- The cost of the sleeping-experts learner over a family of covering intervals that end at or
before `N`, of lengths at most `τ`, with at most two of each length. -/
private lemma sum_sqrt_coveringPrior_le {S : Finset (ℕ × ℕ)} {N : ℕ} (hτ : τ ≠ 0)
    (hS : ∀ p ∈ S, p.2 ≠ 0 ∧ 2 ^ p.1 ≤ τ) (hS₂ : ∀ k, #{p ∈ S | p.1 = k} ≤ 2)
    (hN : ∀ p ∈ S, (p.2 + 1) * 2 ^ p.1 ≤ N) :
    ∑ p ∈ S, √(2 * (2 ^ p.1 : ℕ) * log (exp 1 * (2 ^ p.1 : ℕ) / coveringPrior p + 1)) ≤
      10 * √(τ * log (3 * exp 1 * N ^ 2 + 1)) := by
  refine (sum_le_sum fun p hp ↦ ?_).trans <| (sum_apply_fst_le_two_mul_sum_range
    (fun p hp ↦ (hS p hp).2) hS₂ fun k ↦ sqrt_nonneg
      (2 * 2 ^ k * log (3 * exp 1 * N ^ 2 + 1))).trans (two_mul_sum_range_log_sqrt_le hτ _)
  have hp' := two_pow_div_coveringPrior_le (hS p hp).1 (hN p hp)
  have := coveringPrior_pos p
  push_cast
  rw [mul_div_assoc, mul_comm 3, mul_assoc (exp 1)]
  gcongr

/-- **The regret of CBCE on every interval, with the geometric covering intervals**, for a learner
`B` whose regret against the comparators of `U` is at most `f n` after `n` rounds, with
`f (2 ^ k) ≥ 0`. Let `V` contain the plays of `B`, let the losses of the rounds `t ∈ [s, s + τ)` be
convex on `V`, and let those of all the rounds `t < s + τ` have differences at most `R > 0` on `V`.
The regret on the rounds `[s, s + τ)` against every `u ∈ U` is at most `2 ∑ f (2 ^ k)`, over the
levels `k ≤ Nat.log 2 τ`, plus `R + 10 R √(τ log (3 e (s + τ + 1) ^ 2 + 1))`. -/
theorem intervalRegret_run_coveringCBCE_le_sum {f : ℕ → ℝ}
    (hB : B.HasRegretBound L adm U fun n _ _ _ ↦ f n) (hf : ∀ k, 0 ≤ f (2 ^ k))
    (hBV : ∀ c g t, B.run c g t ∈ V) (hR : 0 < R)
    (hconv : ∀ t ∈ Ico s (s + τ), ConvexOn ℝ V (L (g t)))
    (hrange : ∀ t < s + τ, ∀ x ∈ V, ∀ x' ∈ V, L (g t) x - L (g t) x' ≤ R)
    (hg : ∀ t ∈ Ico s (s + τ), adm (c t) (g t)) (hu : u ∈ U) :
    intervalRegret (fun t ↦ L (g t)) ((B.coveringCBCE L R).run c g) u s τ ≤
      2 * ∑ k ∈ range (Nat.log 2 τ + 1), f (2 ^ k) + R +
        10 * R * √(τ * log (3 * exp 1 * (s + τ + 1) ^ 2 + 1)) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · rw [intervalRegret_zero_right]
    have := sum_nonneg fun k (_ : k ∈ range (Nat.log 2 0 + 1)) ↦ hf k
    positivity
  obtain ⟨S, hS, hS₂, hSd, hSu⟩ :=
    exists_pairwiseDisjoint_biUnion_coveringInterval_eq_Ico (Nat.add_one_ne_zero s) τ
  have hmem : ∀ p ∈ S, ∀ t, t ∈ Ico (p.2 * 2 ^ p.1 - 1) (p.2 * 2 ^ p.1 - 1 + 2 ^ p.1) ↔
      t + 1 ∈ coveringInterval p.1 p.2 := fun p hp ↦
    mem_Ico_iff_add_one_mem_coveringInterval (hS p hp).1
  have h := intervalRegret_run_cbce_le (S := S) (len := fun p ↦ 2 ^ p.1)
    (start := fun p ↦ p.2 * 2 ^ p.1 - 1) (act := fun t ↦ activeCovering (t + 1)) hB hBV hR
    coveringPrior_pos hasSum_coveringPrior.summable
    (fun p hp t _ ↦ by simp [hmem p hp, (hS p hp).1, -mem_coveringInterval])
    (fun p hp q hq hpq ↦ disjoint_left.2 fun t htp htq ↦ disjoint_left.1 (hSd hp hq hpq)
      ((hmem p hp t).1 htp) ((hmem q hq t).1 htq))
    (by
      ext t
      have := Finset.ext_iff.1 hSu (t + 1)
      simp only [mem_biUnion, mem_Ico (a := s + 1)] at this
      rw [mem_biUnion, mem_Ico, exists_congr fun p ↦ and_congr_right fun hp ↦ hmem p hp t, this]
      omega) hconv hrange hg hu
  rw [hasSum_coveringPrior.tsum_eq] at h
  have hf_sum := sum_apply_fst_le_two_mul_sum_range (fun p hp ↦ (hS p hp).2) hS₂ hf
  have hsqrt := mul_le_mul_of_nonneg_left (sum_sqrt_coveringPrior_le (N := s + τ + 1) hτ hS hS₂
    fun p hp ↦ by
      have := (le_and_le_of_mem_of_biUnion_coveringInterval_eq_Ico hp hSu).2
      omega) hR.le
  push_cast at h hsqrt
  rw [coveringCBCE_def]
  linarith

/-- **The regret of CBCE on every interval, with the geometric covering intervals**, for a learner
`B` whose regret against the comparators of `U` is at most `K n ^ α` after `n` rounds, with `K ≥ 0`
and `α > 0`. Let `V` contain the plays of `B`, let the losses of the rounds `t ∈ [s, s + τ)` be
convex on `V`, and let those of all the rounds `t < s + τ` have differences at most `R > 0` on `V`.
For `τ ≠ 0`, the regret on the rounds `[s, s + τ)` against every `u ∈ U` is at most
`2 K ((2 τ) ^ α - 1) / (2 ^ α - 1) + R + 10 R √(τ log (3 e (s + τ + 1) ^ 2 + 1))`. -/
theorem intervalRegret_run_coveringCBCE_le {K α : ℝ}
    (hB : B.HasRegretBound L adm U fun n _ _ _ ↦ K * (n : ℝ) ^ α) (hK : 0 ≤ K) (hα : 0 < α)
    (hBV : ∀ c g t, B.run c g t ∈ V) (hR : 0 < R)
    (hconv : ∀ t ∈ Ico s (s + τ), ConvexOn ℝ V (L (g t)))
    (hrange : ∀ t < s + τ, ∀ x ∈ V, ∀ x' ∈ V, L (g t) x - L (g t) x' ≤ R)
    (hg : ∀ t ∈ Ico s (s + τ), adm (c t) (g t)) (hu : u ∈ U) (hτ : τ ≠ 0) :
    intervalRegret (fun t ↦ L (g t)) ((B.coveringCBCE L R).run c g) u s τ ≤
      2 * K * (((2 * τ : ℝ) ^ α - 1) / (2 ^ α - 1)) + R +
        10 * R * √(τ * log (3 * exp 1 * (s + τ + 1) ^ 2 + 1)) := by
  refine (intervalRegret_run_coveringCBCE_le_sum hB (fun k ↦ by positivity) hBV hR hconv hrange hg
    hu).trans ?_
  push_cast
  rw [← mul_sum, ← mul_assoc]
  gcongr
  exact_mod_cast sum_range_natLog_pow_rpow_le one_lt_two hτ hα

/-- **The strongly adaptive regret of CBCE with the geometric covering intervals**,
for a learner `B` whose regret against the comparators of `U` is at most
`K n ^ α` after `n` rounds, with `K ≥ 0` and `α > 0`. Let `V` contain the plays of `B`, and let the
losses of the rounds `t < n` be convex on `V` with differences at most `R > 0` on `V`. The regret on
every interval of `τ ≠ 0` rounds within the horizon `n`, against every comparator of `U`, is at most
`2 K ((2 τ) ^ α - 1) / (2 ^ α - 1) + R + 10 R √(τ log (3 e (n + 1) ^ 2 + 1))`. -/
theorem stronglyAdaptiveRegret_run_coveringCBCE_le {K α : ℝ} {n : ℕ}
    (hB : B.HasRegretBound L adm U fun n _ _ _ ↦ K * (n : ℝ) ^ α) (hK : 0 ≤ K) (hα : 0 < α)
    (hBV : ∀ c g t, B.run c g t ∈ V) (hR : 0 < R)
    (hconv : ∀ t < n, ConvexOn ℝ V (L (g t)))
    (hrange : ∀ t < n, ∀ x ∈ V, ∀ x' ∈ V, L (g t) x - L (g t) x' ≤ R)
    (hg : ∀ t < n, adm (c t) (g t)) (hτ : τ ≠ 0) :
    stronglyAdaptiveRegret (fun t ↦ L (g t)) ((B.coveringCBCE L R).run c g) U τ n ≤
      ((2 * K * (((2 * τ : ℝ) ^ α - 1) / (2 ^ α - 1)) + R +
        10 * R * √(τ * log (3 * exp 1 * (n + 1) ^ 2 + 1)) : ℝ) : EReal) := by
  refine stronglyAdaptiveRegret_le_iff.2 fun s hs u hu ↦ EReal.coe_le_coe_iff.2 ?_
  refine (intervalRegret_run_coveringCBCE_le hB hK hα hBV hR
    (fun t ht ↦ hconv t ((mem_Ico.1 ht).2.trans_le hs))
    (fun t ht ↦ hrange t (by omega)) (fun t ht ↦ hg t ((mem_Ico.1 ht).2.trans_le hs)) hu
    hτ).trans ?_
  have hs : (s : ℝ) + τ ≤ n := mod_cast hs
  gcongr

end Covering

section Linearized

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : OnlineLearner C (E →L[ℝ] ℝ) E} {V : Set E} {u : E} {D G : ℝ} {ℓ : ℕ → E → ℝ}
  {y : ℕ → E →L[ℝ] ℝ}

/-- **The regret of CBCE on every interval for linearized convex losses, with a copy at every
round** [Ora, Theorem 14.9]. Let `V` be a convex set that contains the plays of `B` and whose points
are at distance at most `D > 0`, and let `b` be a regret bound of `B` against the comparators of `V`
for linear losses of dual norm at most `G`, `G > 0`. Let CBCE be run on linear losses `y t` with
`‖y t‖ ≤ G` for `t < s + τ`, where `y t` is a subgradient of `ℓ t` within `V` at the play of CBCE
for `t ∈ [s, s + τ)`. The regret for the losses `ℓ t` on the rounds `[s, s + τ)` against every
`u ∈ V` is at most the bound `b` of `τ` rounds started at round `s`, plus
`D G (√(2 τ log (e τ (s + 1) (s + 2) + 1)) + 1)`. -/
theorem intervalRegret_run_everyRoundCBCE_le_of_hasSubgradientWithinAt
    {b : ℕ → (ℕ → C) → (ℕ → E →L[ℝ] ℝ) → E → ℝ}
    (hB : B.HasRegretBound (fun y x ↦ y x) (fun _ y ↦ ‖y‖ ≤ G) V b) (hV : Convex ℝ V)
    (hBV : ∀ c y t, B.run c y t ∈ V) (hD₀ : 0 < D) (hD : ∀ x ∈ V, ∀ x' ∈ V, ‖x - x'‖ ≤ D)
    (hG : 0 < G) (hy : ∀ t < s + τ, ‖y t‖ ≤ G)
    (hℓ : ∀ t ∈ Ico s (s + τ), HasSubgradientWithinAt (ℓ t) (y t) V
      ((B.everyRoundCBCE (fun y x ↦ y x) (D * G)).run c y t)) (hu : u ∈ V) :
    intervalRegret ℓ ((B.everyRoundCBCE (fun y x ↦ y x) (D * G)).run c y) u s τ ≤
      b τ (fun t ↦ c (s + t)) (fun t ↦ y (s + t)) u +
        D * G * (√(2 * τ * log (exp 1 * τ * ((s + 1) * (s + 2)) + 1)) + 1) :=
  (intervalRegret_le_intervalRegret_of_hasSubgradientWithinAt hℓ hu).trans <|
    intervalRegret_run_everyRoundCBCE_le hB hBV (mul_pos hD₀ hG)
      (fun t _ ↦ (y t).toLinearMap.convexOn hV)
      (fun t ht _ hx _ hx' ↦ (ContinuousLinearMap.apply_sub_apply_le_of_opNorm_le_of_norm_sub_le
        (hy t ht) (hD _ hx _ hx')).trans_eq (mul_comm G D))
      (fun t ht ↦ hy t (mem_Ico.1 ht).2) hu

/-- **The regret of CBCE on every interval for linearized convex losses, with the geometric covering
intervals** [Ora, Theorem 14.11]. Let `V` be a convex set that contains the plays of `B` and whose
points are at distance at most `D > 0`. For linear losses of dual norm at most `G`, `G > 0`, let the
regret of `B` against the comparators of `V` be at most `K n ^ α` after `n` rounds, with `K ≥ 0` and
`α > 0`. Let CBCE be run on linear losses `y t` with `‖y t‖ ≤ G` for `t < s + τ`, where `y t` is a
subgradient of `ℓ t` within `V` at the play of CBCE for `t ∈ [s, s + τ)`. For `τ ≠ 0`, the regret
for the losses `ℓ t` on the rounds `[s, s + τ)` against every `u ∈ V` is at most
`2 K ((2 τ) ^ α - 1) / (2 ^ α - 1) + D G + 10 D G √(τ log (3 e (s + τ + 1) ^ 2 + 1))`. -/
theorem intervalRegret_run_coveringCBCE_le_of_hasSubgradientWithinAt {K α : ℝ}
    (hB : B.HasRegretBound (fun y x ↦ y x) (fun _ y ↦ ‖y‖ ≤ G) V fun n _ _ _ ↦ K * (n : ℝ) ^ α)
    (hK : 0 ≤ K) (hα : 0 < α) (hV : Convex ℝ V) (hBV : ∀ c y t, B.run c y t ∈ V) (hD₀ : 0 < D)
    (hD : ∀ x ∈ V, ∀ x' ∈ V, ‖x - x'‖ ≤ D) (hG : 0 < G) (hy : ∀ t < s + τ, ‖y t‖ ≤ G)
    (hℓ : ∀ t ∈ Ico s (s + τ), HasSubgradientWithinAt (ℓ t) (y t) V
      ((B.coveringCBCE (fun y x ↦ y x) (D * G)).run c y t)) (hu : u ∈ V) (hτ : τ ≠ 0) :
    intervalRegret ℓ ((B.coveringCBCE (fun y x ↦ y x) (D * G)).run c y) u s τ ≤
      2 * K * (((2 * τ : ℝ) ^ α - 1) / (2 ^ α - 1)) + D * G +
        10 * (D * G) * √(τ * log (3 * exp 1 * (s + τ + 1) ^ 2 + 1)) :=
  (intervalRegret_le_intervalRegret_of_hasSubgradientWithinAt hℓ hu).trans <|
    intervalRegret_run_coveringCBCE_le hB hK hα hBV (mul_pos hD₀ hG)
      (fun t _ ↦ (y t).toLinearMap.convexOn hV)
      (fun t ht _ hx _ hx' ↦ (ContinuousLinearMap.apply_sub_apply_le_of_opNorm_le_of_norm_sub_le
        (hy t ht) (hD _ hx _ hx')).trans_eq (mul_comm G D))
      (fun t ht ↦ hy t (mem_Ico.1 ht).2) hu hτ

end Linearized

end OnlineLearner

end LMLExplore.OnlineLearning
