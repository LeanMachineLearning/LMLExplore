/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Computability.Hyperarithmetical.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.Computability.Hyperarithmetical.Limit
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Computability.Primrec.Bitwise

/-!
# Hyperarithmetical functions with values in `[0, ∞]`

A function `F` from a `Primcodable` type to `[0, ∞]` is *hyperarithmetical* if the comparisons of
its values with the nonnegative rational numbers are: `F a < m / (k + 1)` is a hyperarithmetical
predicate of `a` and of the natural numbers `m` and `k`. This is the case if an algorithm decides
these comparisons (`ComputablePred.isHyperarithmetical`), possibly with a hyperarithmetical oracle
(`LMLExplore.isHyperarithmetical_of_computableIn`), or if they are recursively enumerable
(`REPred.isHyperarithmetical`).

The growth rates of the sequences `t ↦ F (a, t)` of such a function, the limits of
`(1/t) log F (a, t)`, can decide a predicate `p` of `a` only if `p` is hyperarithmetical.

## Main definitions

* `LMLExplore.IsHyperarithmeticalENNReal F`: the function `F` with values in `[0, ∞]` is
  hyperarithmetical.

## Main statements

* `LMLExplore.IsHyperarithmeticalENNReal.comp`: the composition of a hyperarithmetical function
  with a computable function is hyperarithmetical.
* `LMLExplore.isHyperarithmeticalENNReal_natCast`: a function with values in `ℕ` and a `Σ¹₁` graph
  is hyperarithmetical as a function with values in `[0, ∞]`.
* `LMLExplore.IsHyperarithmeticalENNReal.isHyperarithmetical_of_tendsto_log_div`: if `F` is
  hyperarithmetical and `(1/t) log F (a, t)` has a limit for every `a`, at most `r₁` when `p a`
  holds and at least `r₂ > r₁` otherwise, then `p` is hyperarithmetical.

## Implementation notes

The statement on growth rates is adapted from `not_isHyperarithmetical_lt_eight_pow` in
`EValuesResearch/Results/ExplicitEProcesses/NotComputable.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`, which is about the growth rates `log 2` and `(n + 2) log 2`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace LMLExplore

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- A function `F` with values in `[0, ∞]` on a `Primcodable` type is *hyperarithmetical* if
`F a < m / (k + 1)` is a hyperarithmetical predicate of `(a, m, k)`, for `m k : ℕ`. -/
def IsHyperarithmeticalENNReal (F : α → ℝ≥0∞) : Prop :=
  IsHyperarithmetical fun x : α × ℕ × ℕ ↦ F x.1 < (x.2.1 : ℝ≥0∞) / (x.2.2 + 1)

/-- A function `F` with values in `[0, ∞]` is hyperarithmetical exactly when `F a < m / (k + 1)` is
a hyperarithmetical predicate of `(a, m, k)`, for `m k : ℕ`. -/
lemma isHyperarithmeticalENNReal_iff {F : α → ℝ≥0∞} : IsHyperarithmeticalENNReal F ↔
    IsHyperarithmetical fun x : α × ℕ × ℕ ↦ F x.1 < (x.2.1 : ℝ≥0∞) / (x.2.2 + 1) := Iff.rfl

/-- The composition of a hyperarithmetical function with values in `[0, ∞]` with a computable
function is hyperarithmetical. -/
lemma IsHyperarithmeticalENNReal.comp {F : α → ℝ≥0∞} (hF : IsHyperarithmeticalENNReal F)
    {g : β → α} (hg : Computable g) : IsHyperarithmeticalENNReal fun b ↦ F (g b) :=
  hF.preimage ((hg.comp .fst).pair .snd)

/-- A function `f` with values in `ℕ` and a `Σ¹₁` graph, in particular a hyperarithmetical one, is
hyperarithmetical as a function with values in `[0, ∞]`. -/
lemma isHyperarithmeticalENNReal_natCast {f : α → ℕ}
    (hf : IsSigmaOneOne fun x : α × ℕ ↦ f x.1 = x.2) :
    IsHyperarithmeticalENNReal fun a ↦ (f a : ℝ≥0∞) := by
  have h1 : IsHyperarithmetical fun x : (α × ℕ × ℕ) × ℕ ↦ f x.1.1 = x.2 :=
    hf.isHyperarithmetical_graph.preimage ((Computable.fst.comp .fst).pair .snd)
  have h2 : ComputablePred fun x : (α × ℕ × ℕ) × ℕ ↦ x.2 * (x.1.2.2 + 1) < x.1.2.1 :=
    (Primrec.nat_lt.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).computablePred
  refine (h1.and h2.isHyperarithmetical).exists.of_eq fun x ↦ ?_
  rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  simp only [exists_eq_left']
  norm_cast

/-- **A predicate decided by growth rates.** Let `F` be a hyperarithmetical function of `(a, t)`,
with `t : ℕ` and values in `[0, ∞]`, such that `(1/t) log F (a, t)` tends to `l a` as `t → ∞`, for
every `a`. If, for some `r₁ < r₂`, the limit `l a` is at most `r₁` when `p a` holds and at least
`r₂` otherwise, then `p` is hyperarithmetical. -/
theorem IsHyperarithmeticalENNReal.isHyperarithmetical_of_tendsto_log_div {F : α × ℕ → ℝ≥0∞}
    (hF : IsHyperarithmeticalENNReal F) {p : α → Prop} {l : α → EReal}
    (hl : ∀ a, Tendsto (fun t : ℕ ↦ ENNReal.log (F (a, t)) / (t : EReal)) atTop (𝓝 (l a)))
    {r₁ r₂ : EReal} (hr : r₁ < r₂) (hp : ∀ a, p a → l a ≤ r₁) (hnp : ∀ a, ¬ p a → r₂ ≤ l a) :
    IsHyperarithmetical p := by
  -- a rational number `m / (k + 1)` with `r₁ < log (m / (k + 1)) < r₂`
  obtain ⟨m, k, h1, h2⟩ := ENNReal.exists_natCast_div_add_one_btwn (EReal.exp_strictMono hr)
  rw [← ENNReal.log_lt_log_iff, EReal.log_exp] at h1 h2
  refine isHyperarithmetical_of_tendsto (fun a ↦ (hl a).comp (tendsto_add_atTop_nat 1))
    (c := fun _ ↦ ENNReal.log (m / (k + 1))) (fun a ha ↦ (hp a ha).trans_lt h1)
    (fun a ha ↦ h2.trans_le (hnp a ha)) ?_
  -- `(1/t) log F (a, t) < log (m / (k + 1))` is `F (a, t) < m ^ t / (k + 1) ^ t`, for `t ≠ 0`
  have hpow (b : ℕ) : Primrec fun x : α × ℕ ↦ b ^ (x.2 + 1) :=
    Primrec.nat_pow.comp (.const b) (Primrec.succ.comp .snd)
  refine (hF.preimage (f := fun x : α × ℕ ↦
    ((x.1, x.2 + 1), m ^ (x.2 + 1), (k + 1) ^ (x.2 + 1) - 1))
    ((Primrec.fst.pair (Primrec.succ.comp .snd)).pair ((hpow m).pair
      (Primrec.pred.comp (hpow (k + 1))))).to_comp).of_eq fun x ↦ ?_
  have hx : (0 : EReal) < ((x.2 + 1 : ℕ) : EReal) := by exact_mod_cast x.2.succ_pos
  have hq : ((m ^ (x.2 + 1) : ℕ) : ℝ≥0∞) / (((k + 1) ^ (x.2 + 1) - 1 : ℕ) + 1) =
      (m / (k + 1)) ^ (x.2 + 1) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_pow _ _ k.succ_pos)]
    simp [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  have hlog : ENNReal.log (m / (k + 1)) * ((x.2 + 1 : ℕ) : EReal) =
      ENNReal.log ((m / (k + 1)) ^ (x.2 + 1)) := by rw [ENNReal.log_pow, mul_comm]
  rw [Function.comp_apply, EReal.div_lt_iff hx (EReal.natCast_ne_top _), hlog,
    ENNReal.log_lt_log_iff]
  simp only [hq]

end LMLExplore
