/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.KrichevskyTrofimov
public import LMLExplore.OnlineLearning.Reduction.Projection
public import LMLExplore.OnlineLearning.Reduction.Sleeping

/-!
# Parameter-free sleeping experts

This file builds a parameter-free algorithm for prediction with sleeping experts
[Ora, Section 13.8]. The experts form a type `ι`, possibly infinite. At round `t`, activity weights
`a t : ι →₀ ℝ` with values in `[0, 1]` are revealed, the learner plays a distribution over the
active experts, and it suffers losses `y t` of range at most `R` on the active experts. Its sleeping
regret (`sleepingRegret`) compares it with expert `i` only on the rounds where expert `i` is active,
with the weight `a t i`.

The learner `OnlineLearner.sleepingKrichevskyTrofimov R ε` composes three reductions:

* each expert `i` has a copy of the adaptive Krichevsky–Trofimov algorithm
  `OnlineLearner.adaptiveKrichevskyTrofimovOCO R (ε i)`, from the initial wealth `ε i`, clipped to
  `[0, ∞)` (`OnlineLearner.clipNonneg`) [Ora, Example 12.9];
* these one-dimensional learners are run coordinatewise (`OnlineLearner.piFinsupp`);
* the sleeping-experts reduction (`OnlineLearner.sleeping`) [Ora, Theorem 12.13] turns their
  nonnegative plays into a distribution over the active experts.

For `R > 0`, summable initial wealths `ε i > 0` and nonnegative weightings `u` of the experts, with
`N i = ∑ t < n, a t i` the total activity of expert `i`, its sleeping regret against a finitely
supported `u` is at most
`R ∑ i, u i √(2 N i log (e u i N i / ε i + 1)) + R ∑ i, ε i`. The bound against expert `i` grows
with the activity of this expert only, not with the number of rounds, and it depends on the other
experts only through the sum of the initial wealths: for an infinite type of experts, it is enough
that they are summable.

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.sleepingKrichevskyTrofimov R ε`: the parameter-free
  sleeping-experts learner, for losses of range at most `R` and the initial wealths `ε`.

## Main statements

* `OnlineLearner.hasRegretBound_clipNonneg_adaptiveKrichevskyTrofimovOCO`: the regret of the clipped
  one-dimensional learner.
* `OnlineLearner.sleepingRegret_run_sleepingKrichevskyTrofimov_le_sum`: the sleeping regret bound
  as a sum over a finite set containing the active experts.
* `OnlineLearner.sleepingRegret_run_sleepingKrichevskyTrofimov_le` [Ora, Remark 13.16]: the bound
  against finitely supported weightings, for summable initial wealths.
* `OnlineLearner.sleepingRegret_run_sleepingKrichevskyTrofimov_single_le`: the bound against one
  expert.

## Implementation notes

[Ora, Algorithm 13.5] takes activity weights in `{0, 1}` and the Krichevsky–Trofimov algorithm that
skips the rounds of zero loss, `(krichevskyTrofimovOCO R (ε i)).skipZero`, whose clock counts the
rounds of nonzero loss. With activity weights in `[0, 1]`, this clock can be much larger than the
total activity `N i`, and the bound above can fail. The clock of `adaptiveKrichevskyTrofimovOCO`
advances by the absolute value of the coin instead, which is at most `a t i` at round `t`, so that
it is at most `N i`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Sections 12.2 and 13.8.
-/

public section

open Finset Real

namespace LMLExplore.OnlineLearning.OnlineLearner

section Clipped

variable {C : Type*} {ε L : ℝ}

/-- **The regret bound of the adaptive Krichevsky–Trofimov algorithm clipped to `[0, ∞)`**: for
`ε, L > 0`, on linear losses `g t` with `|g t| ≤ L`, the regret against every `u ≥ 0` after `n`
rounds is at most `u L √(2 A log (e u A / ε + 1)) + ε L` with `A = (∑ t < n, |g t|) / L`. -/
theorem hasRegretBound_clipNonneg_adaptiveKrichevskyTrofimovOCO (hε : 0 < ε) (hL : 0 < L) :
    (adaptiveKrichevskyTrofimovOCO (C := C) L ε).clipNonneg.HasRegretBound (fun g x ↦ g * x)
      (fun _ g ↦ |g| ≤ L) (Set.Ici 0) fun n _ g u ↦
        u * L * √(2 * ((∑ t ∈ range n, |g t|) / L) *
          log (exp 1 * u * ((∑ t ∈ range n, |g t|) / L) / ε + 1)) + ε * L := by
  refine ((hasRegretBound_adaptiveKrichevskyTrofimovOCO hε hL).clipNonneg (Set.subset_univ _)
    fun _ g z hg ↦ (abs_clipSurrogate_le z g).trans hg).mono (fun _ _ ↦ id) subset_rfl
    fun n c g u _ hu ↦ ?_
  have hu : 0 ≤ u := Set.mem_Ici.1 hu
  rw [abs_of_nonneg hu]
  gcongr u * L * ?_ + _
  -- the surrogate losses are at most the losses in absolute value
  refine sqrt_mul_log_le_sqrt_mul_log hε.le hu (by positivity) ?_
  gcongr ?_ / L
  refine sum_le_sum fun t _ ↦ ?_
  rw [closedLoopFeedback_eq]
  exact abs_clipSurrogate_le _ _

end Clipped

variable {ι : Type*}

/-- The **parameter-free sleeping-experts learner** [Ora, Section 13.8] for losses of range at most
`R` on the active experts: the sleeping-experts reduction of the coordinatewise product of copies of
the adaptive Krichevsky–Trofimov algorithm clipped to `[0, ∞)`, the copy of expert `i` having the
initial wealth `ε i`. -/
noncomputable def sleepingKrichevskyTrofimov (R : ℝ) (ε : ι → ℝ) :
    OnlineLearner (ι →₀ ℝ) (ι → ℝ) (ι →₀ ℝ) :=
  (piFinsupp fun i ↦ (adaptiveKrichevskyTrofimovOCO R (ε i)).clipNonneg).sleeping

lemma sleepingKrichevskyTrofimov_def (R : ℝ) (ε : ι → ℝ) : sleepingKrichevskyTrofimov R ε =
    (piFinsupp fun i ↦ (adaptiveKrichevskyTrofimovOCO R (ε i)).clipNonneg).sleeping := (rfl)

section Run

variable (R : ℝ) (ε : ι → ℝ) {a : ℕ → ι →₀ ℝ} (y : ℕ → ι → ℝ) {t : ℕ}

/-- The plays of the learner are supported by the active experts. -/
lemma support_run_sleepingKrichevskyTrofimov_subset (a : ℕ → ι →₀ ℝ) (t : ℕ) :
    ((sleepingKrichevskyTrofimov R ε).run a y t).support ⊆ (a t).support := by
  rw [sleepingKrichevskyTrofimov_def, run_sleeping]
  exact support_sleepingPlay_subset _ _

/-- For nonnegative activity weights, the plays of the learner are nonnegative. -/
lemma run_sleepingKrichevskyTrofimov_nonneg (ha : ∀ i, 0 ≤ a t i) (i : ι) :
    0 ≤ (sleepingKrichevskyTrofimov R ε).run a y t i := by
  rw [sleepingKrichevskyTrofimov_def, run_sleeping]
  refine sleepingPlay_nonneg ha (fun j _ ↦ ?_) i
  rw [run_piFinsupp]
  exact run_clipNonneg_nonneg _ _ _ _

/-- For nonnegative activity weights, not all zero, the plays of the learner sum to `1`. -/
lemma sum_run_sleepingKrichevskyTrofimov (ha : ∀ i, 0 ≤ a t i) (ha₀ : a t ≠ 0) :
    ∑ i ∈ (a t).support, (sleepingKrichevskyTrofimov R ε).run a y t i = 1 := by
  rw [sleepingKrichevskyTrofimov_def, run_sleeping]
  exact sum_sleepingPlay ha ha₀ _

/-- For nonnegative activity weights, not all zero, the plays of the learner sum to `1` over the
experts that it plays. -/
lemma sum_support_run_sleepingKrichevskyTrofimov (ha : ∀ i, 0 ≤ a t i) (ha₀ : a t ≠ 0) :
    ∑ i ∈ ((sleepingKrichevskyTrofimov R ε).run a y t).support,
      (sleepingKrichevskyTrofimov R ε).run a y t i = 1 := by
  rw [← sum_run_sleepingKrichevskyTrofimov R ε y ha ha₀]
  exact sum_subset (support_run_sleepingKrichevskyTrofimov_subset R ε y a t)
    fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi

end Run

variable {R : ℝ} {ε : ι → ℝ} {a : ℕ → ι →₀ ℝ} {y : ℕ → ι → ℝ} {n : ℕ}

/-- **Sleeping regret of the parameter-free sleeping-experts learner**, as a sum over a finite set
`s` containing the experts active in the rounds `t < n`. For activity weights in `[0, 1]`, losses of
range at most `R > 0` on the active experts and initial wealths `ε i > 0` for `i ∈ s`, the sleeping
regret against every weighting `u` nonnegative on `s` is at most
`R ∑ i ∈ s, u i √(2 N i log (e u i N i / ε i + 1)) + R ∑ i ∈ s, ε i`, where `N i = ∑ t < n, a t i`
is the total activity of expert `i`. -/
theorem sleepingRegret_run_sleepingKrichevskyTrofimov_le_sum {s : Finset ι} (hR : 0 < R)
    (hε : ∀ i ∈ s, 0 < ε i) (ha : ∀ t < n, ∀ i, a t i ∈ Set.Icc 0 1)
    (hs : ∀ t < n, (a t).support ⊆ s)
    (hy : ∀ t < n, ∀ i ∈ (a t).support, ∀ j ∈ (a t).support, y t i - y t j ≤ R)
    {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) :
    sleepingRegret a y ((sleepingKrichevskyTrofimov R ε).run a y) u n ≤
      R * ∑ i ∈ s, u i * √(2 * (∑ t ∈ range n, a t i) *
        log (exp 1 * u i * (∑ t ∈ range n, a t i) / ε i + 1)) + R * ∑ i ∈ s, ε i := by
  set A : OnlineLearner (ι →₀ ℝ) (ι →₀ ℝ) (ι → ℝ) :=
    piFinsupp fun i ↦ (adaptiveKrichevskyTrofimovOCO R (ε i)).clipNonneg with hA
  -- the surrogate losses fed to the one-dimensional learners
  set g := A.closedLoopFeedback a
    fun s z ↦ sleepingSurrogate (a s) (sleepingPlay (a s) z) (y s) with hg
  have hz (t : ℕ) (i : ι) : 0 ≤ A.run a g t i := by
    rw [hA, run_piFinsupp]
    exact run_clipNonneg_nonneg _ _ _ _
  have hgt (t : ℕ) : g t = sleepingSurrogate (a t) (sleepingPlay (a t) (A.run a g t)) (y t) :=
    closedLoopFeedback_eq ..
  have hg_le : ∀ t < n, ∀ i, |g t i| ≤ a t i * R := fun t ht i ↦ by
    rw [hgt]
    exact abs_sleepingSurrogate_sleepingPlay_le (fun i ↦ (ha t ht i).1) (fun i _ ↦ hz t i)
      (hy t ht) i
  have hg_supp : ∀ t < n, (g t).support ⊆ s := fun t ht ↦ by
    rw [hgt]
    exact (support_sleepingSurrogate_subset _ _ _).trans (hs t ht)
  rw [sleepingKrichevskyTrofimov_def, ← hA,
    A.sleepingRegret_run_sleeping a y (fun t ht i ↦ (ha t ht i).1) (fun t _ i _ ↦ hz t i) u, ← hg]
  refine (regret_run_piFinsupp_le (fun i hi ↦
    hasRegretBound_clipNonneg_adaptiveKrichevskyTrofimovOCO (hε i hi) hR) (fun _ x ↦ zero_mul x)
    hg_supp (fun t ht i _ ↦ (hg_le t ht i).trans (mul_le_of_le_one_left hR.le (ha t ht i).2))
    hu).trans ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  -- the clock of expert `i` is at most its total activity
  have hN : (∑ t ∈ range n, |g t i|) / R ≤ ∑ t ∈ range n, a t i := by
    rw [div_le_iff₀ hR, sum_mul]
    exact sum_le_sum fun t ht ↦ hg_le t (mem_range.1 ht) i
  have hsqrt := sqrt_mul_log_le_sqrt_mul_log (hε i hi).le (hu i hi) (by positivity) hN
  linarith [mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hR.le (hu i hi))]

/-- **Sleeping regret of the parameter-free sleeping-experts learner** [Ora, Remark 13.16], here
with activity weights in `[0, 1]`. For losses of range at most `R > 0` on the active experts and
summable initial wealths `ε i > 0`, the sleeping regret after `n` rounds against every finitely
supported weighting `u ≥ 0` is at most
`R ∑ i, u i √(2 N i log (e u i N i / ε i + 1)) + R ∑ i, ε i`, where `N i = ∑ t < n, a t i` is the
total activity of expert `i`. -/
theorem sleepingRegret_run_sleepingKrichevskyTrofimov_le (hR : 0 < R) (hε : ∀ i, 0 < ε i)
    (hε_sum : Summable ε) (ha : ∀ t < n, ∀ i, a t i ∈ Set.Icc 0 1)
    (hy : ∀ t < n, ∀ i ∈ (a t).support, ∀ j ∈ (a t).support, y t i - y t j ≤ R)
    {u : ι →₀ ℝ} (hu : 0 ≤ u) :
    sleepingRegret a y ((sleepingKrichevskyTrofimov R ε).run a y) u n ≤
      R * ∑ i ∈ u.support, u i * √(2 * (∑ t ∈ range n, a t i) *
        log (exp 1 * u i * (∑ t ∈ range n, a t i) / ε i + 1)) + R * ∑' i, ε i := by
  classical
  refine (sleepingRegret_run_sleepingKrichevskyTrofimov_le_sum
    (s := u.support ∪ (range n).biUnion fun t ↦ (a t).support) hR (fun i _ ↦ hε i) ha
    (fun t ht ↦ (subset_biUnion_of_mem (fun t ↦ (a t).support) (mem_range.2 ht)).trans
      subset_union_right) hy fun i _ ↦ hu i).trans ?_
  rw [← sum_subset subset_union_left fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.1 hi]]
  gcongr
  exact hε_sum.sum_le_tsum _ fun i _ ↦ (hε i).le

/-- **Sleeping regret of the parameter-free sleeping-experts learner against one expert**
[Ora, Section 13.8], here with activity weights in `[0, 1]`. For losses of range at most `R > 0` on
the active experts and summable initial wealths `ε i > 0`, the sleeping regret after `n` rounds
against expert `i` is at most `R √(2 N log (e N / ε i + 1)) + R ∑ j, ε j`, where
`N = ∑ t < n, a t i` is the total activity of expert `i`. -/
theorem sleepingRegret_run_sleepingKrichevskyTrofimov_single_le [DecidableEq ι] (hR : 0 < R)
    (hε : ∀ i, 0 < ε i) (hε_sum : Summable ε) (ha : ∀ t < n, ∀ i, a t i ∈ Set.Icc 0 1)
    (hy : ∀ t < n, ∀ i ∈ (a t).support, ∀ j ∈ (a t).support, y t i - y t j ≤ R) (i : ι) :
    sleepingRegret a y ((sleepingKrichevskyTrofimov R ε).run a y) (Pi.single i 1) n ≤
      R * √(2 * (∑ t ∈ range n, a t i) * log (exp 1 * (∑ t ∈ range n, a t i) / ε i + 1)) +
        R * ∑' j, ε j := by
  have h := sleepingRegret_run_sleepingKrichevskyTrofimov_le hR hε hε_sum ha hy
    (u := Finsupp.single i 1) (Finsupp.single_nonneg.2 zero_le_one)
  rw [Finsupp.support_single i one_ne_zero, sum_singleton, Finsupp.single_eq_same,
    one_mul, mul_one, Finsupp.single_eq_pi_single] at h
  exact h

end LMLExplore.OnlineLearning.OnlineLearner
