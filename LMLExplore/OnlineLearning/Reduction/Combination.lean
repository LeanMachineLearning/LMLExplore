/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.Learner.Basic
import Mathlib.Tactic.Ring

/-!
# Combining online learners

Several online learners for linear losses on a real vector space `E` can be combined by a
meta-learner that plays probability vectors over them [Ora, Section 6.10]. At each round `t`, each
learner `j` plays `xs j t`, the meta-learner plays weights `p t`, and the combination plays the
average `∑ j, p t j • xs j t`. After the linear loss `y t` is revealed, each learner receives `y t`,
and the meta-learner receives the loss vector `j ↦ y t (xs j t)` of the learners.

The regret of the combination splits, for every learner `i`, into the regret of the meta-learner
against the vertex `i`, for these loss vectors, and the regret of the learner `i`
(`sum_apply_sum_smul_sub`). The identity holds against moving comparators `u t`, so it bounds the
dynamic regret as well, and it needs no hypothesis on the weights: summing to one, they make the
first term the regret of a learner on the simplex. For convex losses, the subgradients at the
plays of the combination give the linear losses `y t`. Grids of learners with different
learning rates, combined in this way, adapt to the unknown best learning rate.

For online learners, the combination is the learner `M.combination ℓ A`, for a meta-learner `M`, a
finite family `A` of learners on `E` and the linear loss `ℓ g` of each feedback `g`. When the family
is infinite, a meta-learner that plays finitely supported weights gives the combination
`M.combinationFinsupp ℓ A`, for arbitrary losses `ℓ g : E → ℝ`. Its use is with a meta-learner for
sleeping experts, which puts weight on the active learners of each round only.

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.combination M ℓ A`: the averages of the plays of the
  learners `A j` with the weights played by `M`.
* `LMLExplore.OnlineLearning.OnlineLearner.combinationFinsupp M ℓ A`: the same averages for a
  family of learners indexed by any type, with finitely supported weights.

## Main statements

* `LMLExplore.OnlineLearning.sum_apply_sum_smul_sub`: the regret of the combination against
  comparators `u t` is the regret of the meta-learner against any learner `i` plus the regret of
  the learner `i` against `u t`.
* `LMLExplore.OnlineLearning.OnlineLearner.dynRegret_run_combination`,
  `LMLExplore.OnlineLearning.OnlineLearner.regret_run_combination`: the same identity for the runs
  of `M.combination ℓ A`, for the dynamic regret and the regret.
* `LMLExplore.OnlineLearning.OnlineLearner.HasRegretBound.combination`: the regret guarantee of
  `M.combination ℓ A`, from those of `M` and of one of the learners `A i`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Section 6.10.
-/

public section

open Finset

namespace LMLExplore.OnlineLearning

variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [FunLike F E ℝ] [LinearMapClass F ℝ E ℝ]
  [Fintype ι]

/-- **The regret of a combination of learners** [Ora, Section 6.10]. For linear losses `y t`,
plays `xs j t` of finitely many learners and weights `p t j`, the regret of the combined plays
`∑ j, p t j • xs j t` against comparators `u t` is, for every learner `i`, the regret of the
weights against the vertex `i`, for the losses `j ↦ y t (xs j t)`, plus the regret of the learner
`i` against `u t`:
`∑ t < n, y t (∑ j, p t j • xs j t - u t)
  = ∑ t < n, (∑ j, p t j * y t (xs j t) - y t (xs i t)) + ∑ t < n, y t (xs i t - u t)`. -/
theorem sum_apply_sum_smul_sub (y : ℕ → F) (p : ℕ → ι → ℝ) (xs : ι → ℕ → E) (u : ℕ → E) (i : ι)
    (n : ℕ) :
    ∑ t ∈ range n, y t (∑ j, p t j • xs j t - u t) =
      ∑ t ∈ range n, (∑ j, p t j * y t (xs j t) - y t (xs i t)) +
        ∑ t ∈ range n, y t (xs i t - u t) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  ring

namespace OnlineLearner

variable {C G : Type*}

/-- The **combination of the learners `A j` by the meta-learner `M`** [Ora, Section 6.10], for the
linear loss `ℓ g` of each feedback `g`. At round `t`, the learners play `x j`, the meta-learner
plays weights `p`, and the combination plays `∑ j, p j • x j`. After the feedback `g` is revealed,
each learner receives `g`, and the meta-learner receives the vector `j ↦ ℓ g (x j)` of the losses of
the learners (`run_combination`). All the learners share the contexts. -/
def combination (M : OnlineLearner C (ι → ℝ) (ι → ℝ)) (ℓ : G → E →ₗ[ℝ] ℝ)
    (A : ι → OnlineLearner C G E) : OnlineLearner C G E where
  play t h c := ∑ j, M.play t (fun s ↦ ((h s).1, fun k ↦
    ℓ (h s).2 ((A k).play s (fun r ↦ h (Fin.castLE s.isLt.le r)) (h s).1))) c j • (A j).play t h c

variable (M : OnlineLearner C (ι → ℝ) (ι → ℝ)) (ℓ : G → E →ₗ[ℝ] ℝ) (A : ι → OnlineLearner C G E)

/-- The play of `M.combination ℓ A` from the history `h` and the context `c` of round `t` is the
average of the plays of the learners `A j`, with the weights played by `M` from the losses of the
plays of the learners from the truncated histories. -/
lemma play_combination (t : ℕ) (h : Fin t → C × G) (c : C) :
    (M.combination ℓ A).play t h c = ∑ j, M.play t (fun s ↦ ((h s).1, fun k ↦
      ℓ (h s).2 ((A k).play s (fun r ↦ h (Fin.castLE s.isLt.le r)) (h s).1))) c j •
        (A j).play t h c := (rfl)

/-- The plays of `M.combination ℓ A` against the feedback `g` are the averages of the plays of the
learners `A j` against `g`, with the weights played by `M` against the losses
`k ↦ ℓ (g s) ((A k).run c g s)` of the learners. -/
@[simp]
lemma run_combination (c : ℕ → C) (g : ℕ → G) (t : ℕ) :
    (M.combination ℓ A).run c g t =
      ∑ j, M.run c (fun s k ↦ ℓ (g s) ((A k).run c g s)) t j • (A j).run c g t := by
  simp only [run_def, play_combination, Fin.val_castLE]

variable [DecidableEq ι]

/-- **Dynamic regret of a combination of learners** [Ora, Section 6.10]. For every learner `i`, the
dynamic regret of `M.combination ℓ A` is the regret of the meta-learner against the vertex `i`, for
the losses of the learners, plus the dynamic regret of the learner `i`. -/
theorem dynRegret_run_combination (c : ℕ → C) (g : ℕ → G) (u : ℕ → E) (n : ℕ) (i : ι) :
    dynRegret (fun t ↦ ℓ (g t)) ((M.combination ℓ A).run c g) u n =
      regret (fun t p ↦ ∑ j, p j * ℓ (g t) ((A j).run c g t))
        (M.run c fun s k ↦ ℓ (g s) ((A k).run c g s)) (Pi.single i 1) n +
      dynRegret (fun t ↦ ℓ (g t)) ((A i).run c g) u n := by
  simp [dynRegret_def, regret_def, Pi.single_apply]

/-- **Regret of a combination of learners** [Ora, Section 6.10]. For every learner `i`, the regret
of `M.combination ℓ A` against `u` is the regret of the meta-learner against the vertex `i`, for the
losses of the learners, plus the regret of the learner `i` against `u`. -/
theorem regret_run_combination (c : ℕ → C) (g : ℕ → G) (u : E) (n : ℕ) (i : ι) :
    regret (fun t ↦ ℓ (g t)) ((M.combination ℓ A).run c g) u n =
      regret (fun t p ↦ ∑ j, p j * ℓ (g t) ((A j).run c g t))
        (M.run c fun s k ↦ ℓ (g s) ((A k).run c g s)) (Pi.single i 1) n +
      regret (fun t ↦ ℓ (g t)) ((A i).run c g) u n := by
  simpa only [dynRegret_const] using dynRegret_run_combination M ℓ A c g (fun _ ↦ u) n i

variable {M ℓ A} {admM : C → (ι → ℝ) → Prop} {UM : Set (ι → ℝ)}
  {BM : ℕ → (ℕ → C) → (ℕ → ι → ℝ) → (ι → ℝ) → ℝ} {adm : C → G → Prop} {i : ι} {U : Set E}
  {B : ℕ → (ℕ → C) → (ℕ → G) → E → ℝ}

/-- **Regret guarantee of a combination of learners** [Ora, Section 6.10]. Let the meta-learner `M`
have the regret bound `BM` for prediction with expert advice against comparators including the
vertex `i`, and let the learner `A i` have the regret bound `B` for the losses `ℓ g`. If the loss
vectors of the learners are admissible for `M` whenever the feedback is admissible, then
`M.combination ℓ A` has the regret bound `B` plus the value of `BM` at the vertex `i`. -/
theorem HasRegretBound.combination
    (hM : M.HasRegretBound (fun z p ↦ ∑ j, p j * z j) admM UM BM)
    (hA : (A i).HasRegretBound (fun g x ↦ ℓ g x) adm U B) (hi : Pi.single i 1 ∈ UM)
    (hadm : ∀ (c : ℕ → C) (g : ℕ → G) t, adm (c t) (g t) →
      admM (c t) fun k ↦ ℓ (g t) ((A k).run c g t)) :
    (M.combination ℓ A).HasRegretBound (fun g x ↦ ℓ g x) adm U (fun n c g u ↦
      BM n c (fun s k ↦ ℓ (g s) ((A k).run c g s)) (Pi.single i 1) + B n c g u) := by
  refine hasRegretBound_iff.mpr fun c g n hg u hu ↦ ?_
  rw [regret_run_combination M ℓ A c g u n i]
  exact add_le_add (hM.regret_le (fun t ht ↦ hadm c g t (hg t ht)) hi) (hA.regret_le hg hu)

section Finsupp

variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The **combination of a family of learners `A j`, possibly infinite, by the meta-learner `M`**
that plays finitely supported weights, for the loss `ℓ g` of each feedback `g`. At round `t`, the
learners play `x j`, the meta-learner plays weights `p`, and the combination plays
`∑ j ∈ p.support, p j • x j`. After the feedback `g` is revealed, each learner receives `g`, and the
meta-learner receives the vector `j ↦ ℓ g (x j)` of the losses of the learners
(`run_combinationFinsupp`). All the learners share the contexts. -/
def combinationFinsupp (M : OnlineLearner C (ι → ℝ) (ι →₀ ℝ)) (ℓ : G → E → ℝ)
    (A : ι → OnlineLearner C G E) : OnlineLearner C G E where
  play t h c := (M.play t (fun s ↦ ((h s).1, fun k ↦
    ℓ (h s).2 ((A k).play s (fun r ↦ h (Fin.castLE s.isLt.le r)) (h s).1))) c).sum
      fun j r ↦ r • (A j).play t h c

variable (M : OnlineLearner C (ι → ℝ) (ι →₀ ℝ)) (ℓ : G → E → ℝ) (A : ι → OnlineLearner C G E)

/-- The play of `M.combinationFinsupp ℓ A` from the history `h` and the context `c` of round `t` is
the average of the plays of the learners `A j`, with the weights played by `M` from the losses of
the plays of the learners from the truncated histories. -/
lemma play_combinationFinsupp (t : ℕ) (h : Fin t → C × G) (c : C) :
    (M.combinationFinsupp ℓ A).play t h c = (M.play t (fun s ↦ ((h s).1, fun k ↦
      ℓ (h s).2 ((A k).play s (fun r ↦ h (Fin.castLE s.isLt.le r)) (h s).1))) c).sum
        fun j r ↦ r • (A j).play t h c := (rfl)

/-- The plays of `M.combinationFinsupp ℓ A` against the feedback `g` are the averages of the plays
of the learners `A j` against `g`, with the weights played by `M` against the losses
`k ↦ ℓ (g s) ((A k).run c g s)` of the learners. -/
@[simp]
lemma run_combinationFinsupp (c : ℕ → C) (g : ℕ → G) (t : ℕ) :
    (M.combinationFinsupp ℓ A).run c g t =
      (M.run c (fun s k ↦ ℓ (g s) ((A k).run c g s)) t).sum fun j r ↦ r • (A j).run c g t := by
  simp only [run_def, play_combinationFinsupp, Fin.val_castLE]

end Finsupp

end OnlineLearner

end LMLExplore.OnlineLearning
