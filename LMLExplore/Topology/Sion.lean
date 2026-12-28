/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Simplex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Sion
import LMLExplore.Basic.ENNReal.BigOperators

/-!
# Minimax theorems on the probability simplex

A player who chooses a mixed strategy `w` in the probability simplex of a finite type `α` against
an opponent choosing a vector `y` in a convex set `Y ⊆ α → ℝ` receives the payoff
`w ⬝ᵥ y = ∑ a, w a * y a`. Von Neumann's minimax theorem states that the order of play does not
matter:
`sup_{w ∈ Δ_α} inf_{y ∈ Y} w ⬝ᵥ y = inf_{y ∈ Y} sup_{w ∈ Δ_α} w ⬝ᵥ y = inf_{y ∈ Y} max_a y a`.
No compactness of `Y` is needed: the simplex is compact.

The file proves this theorem for payoffs `ENNReal.ofReal (w ⬝ᵥ y)` valued in `ℝ≥0∞`, the form of
nonnegative games. It is a consequence of Mathlib's `Sion.minimax'`, applied in the order dual of
`ℝ≥0∞`.

The second theorem has no linear structure and no topology on the side of the minimizer. Each
decision `i` of a set `T` has finitely many costs `k i a ∈ [0, ∞]`, and the costs are *convex-like*
in the sense of Fan [Fan53]: a mixture of the costs of two decisions is at least the costs of a
third one. Then `sup_{w ∈ Δ_α} inf_{i ∈ T} ∑ a, w a * k i a = inf_{i ∈ T} max_a k i a`. This is the
form in which such games appear in bandit identification, where the costs are relative entropies,
which can be infinite: the decisions are the distributions on the alternative models in the pure
exploration game (`LMLExplore/Identification/Task/Minimax.lean`), and the tuples of measures that
dominate the alternatives in [EVR26, Note 59, proof of Proposition 8].

## Main statements

* `LMLExplore.iSup_simplex_iInf_ofReal_dotProduct`: von Neumann's minimax theorem on the simplex.
* `LMLExplore.iSup_simplex_iInf_sum_ofReal_mul_of_convexLike`: the minimax theorem for finitely many
  convex-like costs in `[0, ∞]`.

## Implementation notes

The second theorem follows from the first one, for the convex set of the nonnegative vectors above
the costs of a decision, once the decisions with an infinite cost are removed
(`LMLExplore.iSup_simplex_iInf_sum_ofReal_mul_sep_ne_top`). With infinite costs, a lower bound on
the costs is needed: for two costs and the decisions of costs `(0, -n)`, `n ∈ ℕ`, and `(-1, ∞)`, the
left-hand side is `-1` and the right-hand side `0`. The supremum over the simplex is not always
attained: for the decisions of costs `(1, 0)` and `(0, ∞)`, both sides are `1` and every `w` gives
less than `1`.

`LMLExplore.JointlyConvexLikeOn` (`LMLExplore/Analysis/Convex/LagrangeDuality.lean`) is the same
condition for real-valued functions, one of which is the objective of a convex program.

The statement of the second theorem is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Convex/WeightedMinimax.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [Fan53] K. Fan, *Minimax theorems*, Proc. Natl. Acad. Sci. USA 39 (1953), 42–47.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 59, on identification with several correct answers.
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928), 295–320.
* M. Sion, *On general minimax theorems*, Pacific J. Math. 8 (1958), 171–176.
-/

public section

open OrderDual

open scoped ENNReal NNReal

namespace LMLExplore

variable {α ι : Type*} [Fintype α]

/-- **Von Neumann's minimax theorem** on the probability simplex, for payoffs in `ℝ≥0∞`: for a
convex set `Y` of vectors,
`sup_{w ∈ Δ_α} inf_{y ∈ Y} w ⬝ᵥ y = inf_{y ∈ Y} max_a y a = inf_{y ∈ Y} sup_{w ∈ Δ_α} w ⬝ᵥ y`. -/
theorem iSup_simplex_iInf_ofReal_dotProduct [Nonempty α] {Y : Set (α → ℝ)} (hY : Convex ℝ Y) :
    ⨆ w ∈ simplex α, ⨅ y ∈ Y, ENNReal.ofReal (w ⬝ᵥ y) = ⨅ y ∈ Y, ⨆ a, ENNReal.ofReal (y a) := by
  simp_rw [← iSup_simplex_ofReal_dotProduct]
  -- Sion's theorem in `ℝ≥0∞ᵒᵈ`, with the simplex as the compact set, exchanges `⨆` and `⨅`.
  have hcont (w y : α → ℝ) : Continuous (fun z : α → ℝ ↦ toDual (ENNReal.ofReal (z ⬝ᵥ y))) ∧
      Continuous (fun z : α → ℝ ↦ toDual (ENNReal.ofReal (w ⬝ᵥ z))) :=
    ⟨continuous_toDual.comp (ENNReal.continuous_ofReal.comp (by fun_prop)),
      continuous_toDual.comp (ENNReal.continuous_ofReal.comp (by fun_prop))⟩
  have hlin (w y : α → ℝ) (s : Set (α → ℝ)) (hs : Convex ℝ s) :
      QuasilinearOn ℝ s (fun z : α → ℝ ↦ toDual (ENNReal.ofReal (z ⬝ᵥ y))) ∧
      QuasilinearOn ℝ s (fun z : α → ℝ ↦ toDual (ENNReal.ofReal (w ⬝ᵥ z))) := by
    have h₁ : QuasilinearOn ℝ s fun z : α → ℝ ↦ z ⬝ᵥ y :=
      ⟨((dotProductBilin ℝ ℝ).flip y).convexOn hs |>.quasiconvexOn,
        ((dotProductBilin ℝ ℝ).flip y).concaveOn hs |>.quasiconcaveOn⟩
    have h₂ : QuasilinearOn ℝ s fun z : α → ℝ ↦ w ⬝ᵥ z :=
      ⟨(dotProductBilin ℝ ℝ w).convexOn hs |>.quasiconvexOn,
        (dotProductBilin ℝ ℝ w).concaveOn hs |>.quasiconcaveOn⟩
    have hmono : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
    exact ⟨(h₁.monotone_comp hmono).dual, (h₂.monotone_comp hmono).dual⟩
  have h := Sion.minimax' (f := fun w y : α → ℝ ↦ toDual (ENNReal.ofReal (w ⬝ᵥ y)))
    (simplex_nonempty α) (convex_simplex α) (isCompact_simplex α)
    (fun y _ ↦ (hcont 0 y).1.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ ↦ (hlin 0 y _ (convex_simplex α)).1.1) hY
    (fun w _ ↦ (hcont w 0).2.upperSemicontinuous.upperSemicontinuousOn _)
    (fun w _ ↦ (hlin w 0 Y hY).2.2)
  simpa only [ofDual_iInf, ofDual_iSup, ofDual_toDual] using congrArg ofDual h

/-- **Minimax theorem for finitely many convex-like costs in `[0, ∞]`.** Let the decisions `i ∈ T`
have costs `k i a ∈ [0, ∞]`, `a : α`, for a nonempty finite type `α`. Suppose that for two decisions
`i, j ∈ T` and weights `p + q = 1`, some decision `l ∈ T` has costs `k l a ≤ p * k i a + q * k j a`
for all `a`. Then the smallest largest cost of a decision is the supremum over the probability
vectors `w` of the smallest average cost for `w`:
`sup_{w ∈ Δ_α} inf_{i ∈ T} ∑ a, w a * k i a = inf_{i ∈ T} max_a k i a`. There is no structure on the
type of the decisions, and `T` can be empty: both sides are then `∞`. -/
theorem iSup_simplex_iInf_sum_ofReal_mul_of_convexLike [Nonempty α] {T : Set ι}
    {k : ι → α → ℝ≥0∞} (hk : ∀ i ∈ T, ∀ j ∈ T, ∀ p q : ℝ≥0, p + q = 1 →
      ∃ l ∈ T, ∀ a, k l a ≤ p * k i a + q * k j a) :
    ⨆ w ∈ simplex α, ⨅ i ∈ T, ∑ a, ENNReal.ofReal (w a) * k i a = ⨅ i ∈ T, ⨆ a, k i a := by
  refine le_antisymm (iSup₂_le fun w hw ↦ iInf₂_mono fun i _ ↦ sum_ofReal_mul_le_iSup hw (k i)) ?_
  rw [← iSup_simplex_iInf_sum_ofReal_mul_sep_ne_top]
  -- The convex set of the nonnegative vectors above the costs of a decision.
  set Y : Set (α → ℝ) := {y | 0 ≤ y ∧ ∃ i ∈ T, ∀ a, k i a ≤ ENNReal.ofReal (y a)}
  have hY : Convex ℝ Y := by
    rintro y ⟨hy, i, hi, hiy⟩ z ⟨hz, j, hj, hjz⟩ p q hp hq hpq
    lift p to ℝ≥0 using hp
    lift q to ℝ≥0 using hq
    obtain ⟨l, hl, hlk⟩ := hk i hi j hj p q (by exact_mod_cast hpq)
    refine ⟨add_nonneg (smul_nonneg p.coe_nonneg hy) (smul_nonneg q.coe_nonneg hz), l, hl,
      fun a ↦ (hlk a).trans ?_⟩
    calc p * k i a + q * k j a ≤ p * ENNReal.ofReal (y a) + q * ENNReal.ofReal (z a) := by
          gcongr
          exacts [hiy a, hjz a]
      _ = ENNReal.ofReal (p * y a + q * z a) := by
          rw [ENNReal.ofReal_add (mul_nonneg p.coe_nonneg (hy a)) (mul_nonneg q.coe_nonneg (hz a)),
            ENNReal.ofReal_mul p.coe_nonneg, ENNReal.ofReal_mul q.coe_nonneg]
          simp
  calc ⨅ i ∈ T, ⨆ a, k i a ≤ ⨅ y ∈ Y, ⨆ a, ENNReal.ofReal (y a) :=
        le_iInf₂ fun y ⟨_, i, hi, hiy⟩ ↦ iInf₂_le_of_le i hi (iSup_mono hiy)
    _ = ⨆ w ∈ simplex α, ⨅ y ∈ Y, ENNReal.ofReal (w ⬝ᵥ y) :=
        (iSup_simplex_iInf_ofReal_dotProduct hY).symm
    _ ≤ _ := iSup₂_mono fun w hw ↦ le_iInf₂ fun i ⟨hi, hfin⟩ ↦
        iInf₂_le_of_le (fun a ↦ (k i a).toReal)
          ⟨fun _ ↦ ENNReal.toReal_nonneg, i, hi, fun a ↦ (ENNReal.ofReal_toReal (hfin a)).ge⟩
          (ENNReal.ofReal_sum_mul_toReal (fun a _ ↦ (mem_simplex_iff.1 hw).1 a)
            fun a _ ↦ hfin a).le

end LMLExplore
