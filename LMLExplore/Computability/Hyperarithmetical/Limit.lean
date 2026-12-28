/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Computability.Hyperarithmetical.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Hyperarithmetical predicates decided by a limit

If a sequence `u a : ℕ → X` in a linear order has a limit that is below a threshold `c a` when
`p a` holds, and above it otherwise, then `p a` holds exactly when `u a t < c a` for all large `t`.
So `p` is hyperarithmetical as soon as the predicate `u a t < c a` of `(a, t)` is.

## Main statements

* `LMLExplore.IsHyperarithmetical.eventually_atTop`: if `p` is a hyperarithmetical predicate of
  `(a, t)`, with `t : ℕ`, then "`p (a, t)` holds for all large `t`" is a hyperarithmetical
  predicate of `a`.
* `LMLExplore.isHyperarithmetical_of_tendsto`: a predicate that is decided by the position of the
  limit of a sequence with respect to a threshold is hyperarithmetical if the comparisons of the
  terms of the sequence with the threshold are.

## Implementation notes

`LMLExplore.isHyperarithmetical_of_tendsto` is adapted from a step of the proof of
`not_isHyperarithmetical_lt_eight_pow` in
`EValuesResearch/Results/ExplicitEProcesses/NotComputable.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`.
-/

public section

open Filter
open scoped Topology

namespace LMLExplore

variable {α : Type*} [Primcodable α]

/-- If `p` is a hyperarithmetical predicate of `(a, t)`, with `t : ℕ`, then "`p (a, t)` holds for
all large `t`" is a hyperarithmetical predicate of `a`. -/
theorem IsHyperarithmetical.eventually_atTop {p : α × ℕ → Prop} (hp : IsHyperarithmetical p) :
    IsHyperarithmetical fun a ↦ ∀ᶠ t in atTop, p (a, t) := by
  have hadd : Computable fun x : (α × ℕ) × ℕ ↦ (x.1.1, x.1.2 + x.2) :=
    ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to_comp
  exact (hp.preimage hadd).forall.exists.of_eq fun a ↦ by
    simp [Filter.eventually_atTop, le_iff_exists_add]

/-- **A predicate decided by a limit.** Let `u a : ℕ → X` be sequences in a linear order that
converge to `l a`, and let `c a` be thresholds with `l a < c a` if `p a` holds and `c a < l a`
otherwise. If `u a t < c a` is a hyperarithmetical predicate of `(a, t)`, then `p` is
hyperarithmetical. -/
theorem isHyperarithmetical_of_tendsto {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] {p : α → Prop} {u : α → ℕ → X} {l c : α → X}
    (hu : ∀ a, Tendsto (u a) atTop (𝓝 (l a))) (hp : ∀ a, p a → l a < c a)
    (hnp : ∀ a, ¬ p a → c a < l a)
    (h : IsHyperarithmetical fun x : α × ℕ ↦ u x.1 x.2 < c x.1) : IsHyperarithmetical p := by
  refine h.eventually_atTop.of_eq fun a ↦
    ⟨fun ha ↦ ?_, fun ha ↦ (hu a).eventually_lt_const (hp a ha)⟩
  by_contra hna
  obtain ⟨t, h1, h2⟩ := (ha.and ((hu a).eventually_const_lt (hnp a hna))).exists
  exact lt_asymm h1 h2

end LMLExplore
