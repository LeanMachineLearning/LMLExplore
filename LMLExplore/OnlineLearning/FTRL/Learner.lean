/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.FTRL.Basic
public import LMLExplore.OnlineLearning.Learner.Basic
import LMLExplore.Analysis.Real.Sqrt

/-!
# The FTRL learner

Follow the regularized leader is specified in `LMLExplore.OnlineLearning.FTRL.Basic` by the
predicate `IsFTRLPlay` on its plays, and its regret bounds take the plays as hypotheses. This file
constructs the algorithm as an online learner (`OnlineLearner`) for online linear optimization: the
learner `OnlineLearner.ftrl K F η x₀` plays at round `t` a minimizer over `K` of the FTRL objective
`b ↦ η t * ∑ s < t, y s b + F b` of the past linear losses, chosen among the minimizers when there
is one, and the default point `x₀` when there is none.

* Its plays are FTRL plays at every round where a minimizer exists (`isFTRLPlay_run_ftrl`), in
  particular at every round when `K` is compact and nonempty and `F` is continuous on `K`
  (`isFTRLPlay_run_ftrl_of_isCompact`), and, in finite dimension, when `K` is closed and nonempty
  and `F` is strongly convex and lower semicontinuous on `K`
  (`isFTRLPlay_run_ftrl_of_strongConvexOn`).
* With a strongly convex potential and positive nonincreasing learning rates, it has the anytime
  regret bound of [Ora, Corollary 7.6]
  `(F u - F (x 0)) / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2` against every `u ∈ K`, for every
  sequence of linear losses, whenever FTRL plays exist
  (`hasRegretBound_ftrl_of_strongConvexOn_of_exists`), in particular on compact sets
  (`hasRegretBound_ftrl_of_strongConvexOn`) and, in finite dimension, on closed sets that need not
  be bounded (`hasRegretBound_ftrl_of_strongConvexOn_of_isClosed`). With the learning rates
  `√(m D) / (L √(t + 1))`, which do not depend on the horizon, this is
  `L √(n / m) ((F u - F (x 0)) / √D + √D)` for losses of dual norm at most `L`
  (`hasRegretBound_ftrl_of_strongConvexOn_inv_sqrt`).

For arbitrary losses on an arbitrary type, the learner `OnlineLearner.regularizedLeader K ψ x₀`
receives a loss function `ℓ t` as feedback and plays at round `t` a minimizer over `K` of
`ψ t + ∑ s < t, ℓ s` when there is one, and `x₀` otherwise
(`run_regularizedLeader_mem_and_isMinOn`, `run_regularizedLeader_of_not_exists`). Minimizers exist
on nonempty compact sets for continuous objectives
(`run_regularizedLeader_mem_and_isMinOn_of_isCompact`). Fed surrogate losses that depend on its own
plays through `OnlineLearner.reduce`, it runs algorithms such as the Online Newton Step.

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.ftrl K F η x₀`: the FTRL learner.
* `LMLExplore.OnlineLearning.OnlineLearner.regularizedLeader K ψ x₀`: the FTRL learner for
  arbitrary losses.

## Main statements

* `OnlineLearner.isFTRLPlay_run_ftrl`: the plays of the FTRL learner are FTRL plays.
* `OnlineLearner.hasRegretBound_ftrl_of_strongConvexOn_of_exists`,
  `OnlineLearner.hasRegretBound_ftrl_of_strongConvexOn`,
  `OnlineLearner.hasRegretBound_ftrl_of_strongConvexOn_of_isClosed`: the regret guarantees of the
  FTRL learner with a strongly convex potential.
* `OnlineLearner.hasRegretBound_ftrl_of_strongConvexOn_inv_sqrt`: its anytime regret guarantee for
  bounded losses.
* `OnlineLearner.run_regularizedLeader_mem_and_isMinOn`,
  `OnlineLearner.run_regularizedLeader_mem_and_isMinOn_of_isCompact`: the plays of the FTRL learner
  for arbitrary losses are minimizers of the regularized cumulative loss.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset

namespace LMLExplore.OnlineLearning

namespace OnlineLearner

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {F : E → ℝ}
  {η : ℕ → ℝ} {x₀ : E}

open Classical in
/-- The **FTRL learner** on `K` with potential `F`, learning rates `η` and default play `x₀`, for
online linear optimization: at round `t`, it plays a minimizer over `K` of the FTRL objective
`b ↦ η t * ∑ s < t, y s b + F b` of the past linear losses `y s` when one exists, and `x₀`
otherwise. It ignores the contexts. -/
noncomputable def ftrl (K : Set E) (F : E → ℝ) (η : ℕ → ℝ) (x₀ : E) :
    OnlineLearner C (E →L[ℝ] ℝ) E where
  play t h _ :=
    if hx : ∃ x ∈ K, IsMinOn (fun b ↦ η t * ∑ s, (h s).2 b + F b) K x then hx.choose else x₀

open Classical in
/-- The play of the FTRL learner: a minimizer over `K` of the FTRL objective of the history when
one exists, and `x₀` otherwise. -/
lemma play_ftrl (t : ℕ) (h : Fin t → C × (E →L[ℝ] ℝ)) (c : C) :
    (ftrl K F η x₀).play t h c =
      if hx : ∃ x ∈ K, IsMinOn (fun b ↦ η t * ∑ s, (h s).2 b + F b) K x then hx.choose
      else x₀ := (rfl)

/-- When the FTRL objective of the history has a minimizer over `K`, the FTRL learner plays one. -/
lemma play_ftrl_of_exists {t : ℕ} {h : Fin t → C × (E →L[ℝ] ℝ)}
    (hx : ∃ x ∈ K, IsMinOn (fun b ↦ η t * ∑ s, (h s).2 b + F b) K x) (c : C) :
    (ftrl K F η x₀).play t h c ∈ K ∧
      IsMinOn (fun b ↦ η t * ∑ s, (h s).2 b + F b) K ((ftrl K F η x₀).play t h c) := by
  simp only [play_ftrl, hx, dite_true]
  exact hx.choose_spec

/-- When the FTRL objective of the history has no minimizer over `K`, the FTRL learner plays the
default point `x₀`. -/
lemma play_ftrl_of_not_exists {t : ℕ} {h : Fin t → C × (E →L[ℝ] ℝ)}
    (hx : ¬ ∃ x ∈ K, IsMinOn (fun b ↦ η t * ∑ s, (h s).2 b + F b) K x) (c : C) :
    (ftrl K F η x₀).play t h c = x₀ := by
  simp [play_ftrl, hx]

/-- **The FTRL learner plays FTRL.** At every round where the FTRL objective has a minimizer over
`K`, the play of the FTRL learner is a play of FTRL (`IsFTRLPlay`). -/
theorem isFTRLPlay_run_ftrl (c : ℕ → C) (y : ℕ → E →L[ℝ] ℝ) {t : ℕ}
    (h : ∃ x, IsFTRLPlay K F (η t) y t x) :
    IsFTRLPlay K F (η t) y t ((ftrl K F η x₀).run c y t) := by
  have h_obj : (fun b ↦ η t * ∑ s : Fin t, y s b + F b) =
      fun b ↦ η t * ∑ s ∈ range t, y s b + F b := by
    funext b
    rw [Fin.sum_univ_eq_sum_range (fun s ↦ y s b) t]
  obtain ⟨x, hx⟩ := h
  obtain ⟨hmem, hmin⟩ := play_ftrl_of_exists (x₀ := x₀) (h := fun s ↦ (c s, y s))
    ⟨x, hx.mem, by rw [h_obj]; exact hx.isMinOn⟩ (c t)
  rw [h_obj] at hmin
  rw [run_def]
  exact ⟨hmem, hmin⟩

/-- On a nonempty compact set `K`, with a potential `F` continuous on `K`, every play of the FTRL
learner is a play of FTRL. -/
theorem isFTRLPlay_run_ftrl_of_isCompact (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hF : ContinuousOn F K) (c : ℕ → C) (y : ℕ → E →L[ℝ] ℝ) (t : ℕ) :
    IsFTRLPlay K F (η t) y t ((ftrl K F η x₀).run c y t) :=
  isFTRLPlay_run_ftrl c y <| by
    obtain ⟨a, ha⟩ := exists_ftrl hK hK_ne hF (η t) y
    exact ⟨a t, ha t⟩

/-- In finite dimension, on a nonempty closed set `K` that need not be bounded, with a potential
`F` that is `m`-strongly convex for some `m > 0` and lower semicontinuous on `K`, every play of
the FTRL learner is a play of FTRL. -/
theorem isFTRLPlay_run_ftrl_of_strongConvexOn [FiniteDimensional ℝ E] {m : ℝ} (hK : IsClosed K)
    (hK_ne : K.Nonempty) (hF : StrongConvexOn K m F) (hm : 0 < m)
    (hF_lsc : LowerSemicontinuousOn F K) (c : ℕ → C) (y : ℕ → E →L[ℝ] ℝ) (t : ℕ) :
    IsFTRLPlay K F (η t) y t ((ftrl K F η x₀).run c y t) :=
  isFTRLPlay_run_ftrl c y <| by
    obtain ⟨a, ha⟩ := exists_ftrl_of_strongConvexOn hK hK_ne hF hm hF_lsc (η t) y
    exact ⟨a t, ha t⟩

/-- **Regret guarantee of the FTRL learner** [Ora, Corollary 7.6]. Let the potential `F` be
`m`-strongly convex on `K` (so that `K` is convex) for the norm of `E` with `m > 0`, let FTRL plays
exist on `K` for every learning rate, every sequence of linear losses and every round when `K` is
nonempty (for instance by `exists_ftrl` on a compact set, or by `exists_ftrl_of_strongConvexOn` on
a closed set in finite dimension), and let the learning rates `η t > 0` be nonincreasing. Then for
every sequence of linear losses `y`, every horizon `n` and every `u ∈ K`, the plays `x` of the FTRL
learner satisfy
`∑ t < n, y t (x t - u) ≤ (F u - F (x 0)) / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2`,
where `x 0` minimizes `F` over `K` and `‖y t‖` is the dual norm. -/
theorem hasRegretBound_ftrl_of_strongConvexOn_of_exists {m : ℝ} (hF : StrongConvexOn K m F)
    (hm : 0 < m) (hη : ∀ t, 0 < η t) (hη_anti : Antitone η)
    (hex : K.Nonempty → ∀ (η : ℝ) (y : ℕ → E →L[ℝ] ℝ) (t : ℕ), ∃ x, IsFTRLPlay K F η y t x) :
    (ftrl (C := C) K F η x₀).HasRegretBound (fun y x ↦ y x) (fun _ _ ↦ True) K
      (fun n c y u ↦ (F u - F ((ftrl K F η x₀).run c y 0)) / η (n - 1) +
        ∑ t ∈ range n, η t / (2 * m) * ‖y t‖ ^ 2) := by
  refine hasRegretBound_iff.mpr fun c y n _ u hu ↦ ?_
  have ha (t : ℕ) := isFTRLPlay_run_ftrl (x₀ := x₀) c y (hex ⟨u, hu⟩ (η t) y t)
  rw [regret_eq_sum_apply_sub]
  exact ftrl_regret_le_of_strongConvexOn_of_antitone hF hm hη hη_anti y _ (ha 0)
    (fun t _ ↦ ha t) hu

/-- **Anytime regret guarantee of the FTRL learner for bounded losses** [Ora, Corollary 7.6]. Let
the potential `F` be `m`-strongly convex on `K` for the norm of `E` with `m > 0`, let FTRL plays
exist on `K` for every learning rate, every sequence of linear losses and every round when `K` is
nonempty, and let `D, L > 0`. Then with the learning rates `η t = √(m D) / (L √(t + 1))`, which do
not depend on the horizon, for every sequence of linear losses `y` of dual norm at most `L`, every
horizon `n` and every `u ∈ K`, the plays `x` of the FTRL learner satisfy
`∑ t < n, y t (x t - u) ≤ L √(n / m) ((F u - F (x 0)) / √D + √D)`, where `x 0` minimizes `F` over
`K`. The set `K` need not be bounded, and `D` is a guess of `F u - F (x 0)`: the bound is
`2 L √(D n / m)` against the comparators `u` with `F u - F (x 0) ≤ D`. -/
theorem hasRegretBound_ftrl_of_strongConvexOn_inv_sqrt {m D L : ℝ} (hF : StrongConvexOn K m F)
    (hm : 0 < m) (hD : 0 < D) (hL : 0 < L)
    (hex : K.Nonempty → ∀ (η : ℝ) (y : ℕ → E →L[ℝ] ℝ) (t : ℕ), ∃ x, IsFTRLPlay K F η y t x) :
    (ftrl (C := C) K F (fun t ↦ √(m * D) / (L * √((t : ℝ) + 1))) x₀).HasRegretBound
      (fun y x ↦ y x) (fun _ y ↦ ‖y‖ ≤ L) K
      (fun n c y u ↦ L * √(n / m) *
        ((F u - F ((ftrl K F (fun t ↦ √(m * D) / (L * √((t : ℝ) + 1))) x₀).run c y 0)) / √D +
          √D)) := by
  refine hasRegretBound_iff.mpr fun c y n hy u hu ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [regret_zero]
  have h := hasRegretBound_ftrl_of_strongConvexOn_of_exists (C := C) (x₀ := x₀) hF hm
    (fun t ↦ by positivity) (Real.antitone_div_mul_sqrt_add_one (Real.sqrt_nonneg (m * D)) hL) hex
  exact (h.regret_le (fun _ _ ↦ trivial) hu).trans
    (div_add_sum_div_mul_norm_sq_le hm hD hL hn hy _)

/-- **Regret guarantee of the FTRL learner on compact sets** [Ora, Corollary 7.6]. Let `K` be
compact, let the potential `F` be continuous on `K` and `m`-strongly convex on `K` (so that `K` is
convex) for the norm of `E` with `m > 0`, and let the learning rates `η t > 0` be nonincreasing.
Then for every sequence of linear losses `y`, every horizon `n` and every `u ∈ K`, the plays `x` of
the FTRL learner satisfy
`∑ t < n, y t (x t - u) ≤ (F u - F (x 0)) / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2`,
where `x 0` minimizes `F` over `K` and `‖y t‖` is the dual norm. -/
theorem hasRegretBound_ftrl_of_strongConvexOn (hK : IsCompact K) (hF_cont : ContinuousOn F K)
    {m : ℝ} (hF : StrongConvexOn K m F) (hm : 0 < m) (hη : ∀ t, 0 < η t) (hη_anti : Antitone η) :
    (ftrl (C := C) K F η x₀).HasRegretBound (fun y x ↦ y x) (fun _ _ ↦ True) K
      (fun n c y u ↦ (F u - F ((ftrl K F η x₀).run c y 0)) / η (n - 1) +
        ∑ t ∈ range n, η t / (2 * m) * ‖y t‖ ^ 2) :=
  hasRegretBound_ftrl_of_strongConvexOn_of_exists hF hm hη hη_anti fun hK_ne η y t ↦
    let ⟨a, ha⟩ := exists_ftrl hK hK_ne hF_cont η y
    ⟨a t, ha t⟩

/-- **Regret guarantee of the FTRL learner on unbounded sets** [Ora, Corollary 7.6]. In finite
dimension, let `K` be closed, let the potential `F` be lower semicontinuous on `K` and
`m`-strongly convex on `K` for the norm of `E` with `m > 0`, and let the learning rates `η t > 0`
be nonincreasing. Then for every sequence of linear losses `y`, every horizon `n` and every
`u ∈ K`, the plays `x` of the FTRL learner satisfy
`∑ t < n, y t (x t - u) ≤ (F u - F (x 0)) / η (n - 1) + ∑ t < n, η t / (2 m) * ‖y t‖ ^ 2`,
where `x 0` minimizes `F` over `K` and `‖y t‖` is the dual norm. Unlike
`hasRegretBound_ftrl_of_strongConvexOn`, `K` need not be bounded. -/
theorem hasRegretBound_ftrl_of_strongConvexOn_of_isClosed [FiniteDimensional ℝ E]
    (hK : IsClosed K) (hF_lsc : LowerSemicontinuousOn F K) {m : ℝ} (hF : StrongConvexOn K m F)
    (hm : 0 < m) (hη : ∀ t, 0 < η t) (hη_anti : Antitone η) :
    (ftrl (C := C) K F η x₀).HasRegretBound (fun y x ↦ y x) (fun _ _ ↦ True) K
      (fun n c y u ↦ (F u - F ((ftrl K F η x₀).run c y 0)) / η (n - 1) +
        ∑ t ∈ range n, η t / (2 * m) * ‖y t‖ ^ 2) :=
  hasRegretBound_ftrl_of_strongConvexOn_of_exists hF hm hη hη_anti fun hK_ne η y t ↦
    let ⟨a, ha⟩ := exists_ftrl_of_strongConvexOn hK hK_ne hF hm hF_lsc η y
    ⟨a t, ha t⟩

section ArbitraryLosses

variable {X : Type*} {K : Set X} {ψ : ℕ → X → ℝ} {x₀ : X}

open Classical in
/-- The **FTRL learner for arbitrary losses** on `K ⊆ X` with regularizers `ψ` and default play
`x₀`: its feedback is a loss function `ℓ t : X → ℝ`, and at round `t` it plays a minimizer over `K`
of the objective `y ↦ ψ t y + ∑ s < t, ℓ s y` when one exists, and `x₀` otherwise. It ignores the
contexts. Fed the surrogate losses of a reduction (`OnlineLearner.reduce`), it runs FTRL on
surrogates that depend on its own plays, as the Online Newton Step does. -/
noncomputable def regularizedLeader (K : Set X) (ψ : ℕ → X → ℝ) (x₀ : X) :
    OnlineLearner C (X → ℝ) X where
  play t h _ :=
    if hx : ∃ x ∈ K, IsMinOn (fun y ↦ ψ t y + ∑ s, (h s).2 y) K x then hx.choose else x₀

open Classical in
/-- The play of the FTRL learner for arbitrary losses: a minimizer over `K` of the objective of the
history when one exists, and `x₀` otherwise. -/
lemma play_regularizedLeader (t : ℕ) (h : Fin t → C × (X → ℝ)) (c : C) :
    (regularizedLeader K ψ x₀).play t h c =
      if hx : ∃ x ∈ K, IsMinOn (fun y ↦ ψ t y + ∑ s, (h s).2 y) K x then hx.choose
      else x₀ := (rfl)

/-- The objective of the FTRL learner for arbitrary losses from the history of a run is the sum of
the regularizer and of the past losses. -/
private lemma regularizedLeader_objective_eq (ψ : ℕ → X → ℝ) (ℓ : ℕ → X → ℝ) (c : ℕ → C) (t : ℕ) :
    (fun y ↦ ψ t y + ∑ s : Fin t, ((fun s : Fin t ↦ (c s, ℓ s)) s).2 y) =
      fun y ↦ ψ t y + ∑ s ∈ range t, ℓ s y := by
  funext y
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ℓ s y) t]

/-- When the objective `ψ t + ∑ s < t, ℓ s` has a minimizer over `K`, the play of round `t` of the
FTRL learner for arbitrary losses is a point of `K` that minimizes it. -/
theorem run_regularizedLeader_mem_and_isMinOn (c : ℕ → C) (ℓ : ℕ → X → ℝ) {t : ℕ}
    (h : ∃ x ∈ K, IsMinOn (fun y ↦ ψ t y + ∑ s ∈ range t, ℓ s y) K x) :
    (regularizedLeader K ψ x₀).run c ℓ t ∈ K ∧
      IsMinOn (fun y ↦ ψ t y + ∑ s ∈ range t, ℓ s y) K ((regularizedLeader K ψ x₀).run c ℓ t) := by
  rw [← regularizedLeader_objective_eq ψ ℓ c t] at h ⊢
  simp only [run_def, play_regularizedLeader, h, dite_true]
  exact h.choose_spec

/-- When the objective `ψ t + ∑ s < t, ℓ s` has no minimizer over `K`, the play of round `t` of the
FTRL learner for arbitrary losses is the default play `x₀`. -/
theorem run_regularizedLeader_of_not_exists (c : ℕ → C) (ℓ : ℕ → X → ℝ) {t : ℕ}
    (h : ¬ ∃ x ∈ K, IsMinOn (fun y ↦ ψ t y + ∑ s ∈ range t, ℓ s y) K x) :
    (regularizedLeader K ψ x₀).run c ℓ t = x₀ := by
  rw [← regularizedLeader_objective_eq ψ ℓ c t] at h
  simp only [run_def, play_regularizedLeader, h, dite_false]

/-- On a nonempty compact set `K` of a topological space, with a regularizer and past losses
continuous on `K`, the play of round `t` of the FTRL learner for arbitrary losses is a point of `K`
that minimizes `ψ t + ∑ s < t, ℓ s` over `K`. -/
theorem run_regularizedLeader_mem_and_isMinOn_of_isCompact [TopologicalSpace X] (hK : IsCompact K)
    (hK_ne : K.Nonempty) (c : ℕ → C) (ℓ : ℕ → X → ℝ) {t : ℕ} (hψ : ContinuousOn (ψ t) K)
    (hℓ : ∀ s < t, ContinuousOn (ℓ s) K) :
    (regularizedLeader K ψ x₀).run c ℓ t ∈ K ∧
      IsMinOn (fun y ↦ ψ t y + ∑ s ∈ range t, ℓ s y) K ((regularizedLeader K ψ x₀).run c ℓ t) :=
  run_regularizedLeader_mem_and_isMinOn c ℓ <| hK.exists_isMinOn hK_ne <|
    hψ.add <| continuousOn_finsetSum _ fun s hs ↦ hℓ s (mem_range.mp hs)

end ArbitraryLosses

end OnlineLearner

end LMLExplore.OnlineLearning
