/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Optimization.SaddlePoint
public import LMLExplore.Topology.Sion

/-!
# Matrix games

A **matrix game** is given by a payoff matrix `A : Matrix α β ℝ` with finite index types. The row
player chooses a mixed strategy `x` in the probability simplex of `α`, the column player a mixed
strategy `y` in the simplex of `β`, and the row player pays `x ⬝ᵥ A *ᵥ y = ∑ a, ∑ b, x a A a b y b`
to the column player: the row player minimizes and the column player maximizes. This is the
saddle-point problem of `LMLExplore.Optimization.SaddlePoint` for the bilinear payoff
`fun x y ↦ x ⬝ᵥ A *ᵥ y` on `simplex α × simplex β` [Ora, Section 15.3].

* **Von Neumann's minimax theorem** (`Matrix.exists_isSaddlePointOn_simplex`): every matrix game
  with nonempty index types has a saddle point in mixed strategies, a consequence of Mathlib's
  `Sion.exists_isSaddlePointOn` since the simplices are compact and convex and the payoff is
  bilinear. In its pure form (`Matrix.exists_mem_simplex_forall_le_mulVec`): if against every mixed
  strategy of the row player some column pays at least `γ`, then some mixed strategy of the column
  player is paid at least `γ` against every row.
* **Deviations to pure strategies suffice.** The duality gap of a pair of mixed strategies is at
  most `B` if and only if `(x ᵥ* A) b - (A *ᵥ y) a ≤ B` for every row `a` and column `b`
  (`Matrix.dualityGap_simplex_le_coe_iff`): the best responses to a mixed strategy include a pure
  one. Likewise, a pair of mixed strategies is an `ε`-Nash equilibrium of the game, that is an
  `ε`-saddle point (`LMLExplore.IsApproxSaddlePointOn`), if and only if no player gains more than
  `ε` by deviating to a pure strategy (`Matrix.isApproxSaddlePointOn_simplex_iff`).
* **The `ℝ≥0∞` form** (`Matrix.iSup_simplex_iInf_ofReal_dotProduct_vecMul_eq`). The minimax
  theorem `LMLExplore.iSup_simplex_iInf_ofReal_dotProduct`, for payoffs truncated in `ℝ≥0∞`, applies
  to the column player against the convex set `(· ᵥ* A) '' simplex α` of the payoff vectors of the
  row player; its common value is `ENNReal.ofReal` of the value `x ⬝ᵥ A *ᵥ y` of the game at any
  saddle point `(x, y)`.

## Main statements

* `Matrix.exists_isSaddlePointOn_simplex`: von Neumann's minimax theorem.
* `Matrix.exists_mem_simplex_forall_le_mulVec`: von Neumann's minimax theorem, pure form.
* `Matrix.dualityGap_simplex_le_coe_iff`: the duality gap of a matrix game through pure
  strategies.
* `Matrix.isApproxSaddlePointOn_simplex_iff`: the `ε`-Nash equilibria through pure deviations.
* `Matrix.iSup_simplex_iInf_ofReal_dotProduct_vecMul_eq`: the value of the game in `ℝ≥0∞`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928), 295–320.
-/

public section

open Finset LMLExplore

namespace Matrix

variable {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) {x : α → ℝ} {y : β → ℝ}

/-- The payoff `x ⬝ᵥ A *ᵥ y` of a matrix game is convex in the strategy `x` of the row player, on
every convex set: it is linear in `x`. -/
lemma convexOn_dotProduct_mulVec {s : Set (α → ℝ)} (hs : Convex ℝ s) (y : β → ℝ) :
    ConvexOn ℝ s fun x ↦ x ⬝ᵥ A *ᵥ y :=
  (IsLinearMap.mk' (fun x : α → ℝ ↦ x ⬝ᵥ A *ᵥ y)
    ⟨fun _ _ ↦ add_dotProduct _ _ _, fun _ _ ↦ smul_dotProduct _ _ _⟩).convexOn hs

/-- The payoff `x ⬝ᵥ A *ᵥ y` of a matrix game is concave in the strategy `y` of the column player,
on every convex set: it is linear in `y`. -/
lemma concaveOn_dotProduct_mulVec {t : Set (β → ℝ)} (ht : Convex ℝ t) (x : α → ℝ) :
    ConcaveOn ℝ t fun y ↦ x ⬝ᵥ A *ᵥ y :=
  (IsLinearMap.mk' (fun y : β → ℝ ↦ x ⬝ᵥ A *ᵥ y) ⟨fun _ _ ↦ by rw [mulVec_add, dotProduct_add],
    fun _ _ ↦ by rw [mulVec_smul, dotProduct_smul]⟩).concaveOn ht

omit [Fintype α] in
/-- For payoffs in `[m, M]`, every row `a` pays an amount `(A *ᵥ y) a` in `[m, M]` against a mixed
strategy `y` of the column player. -/
lemma mulVec_apply_mem_Icc_of_mem_simplex {m M : ℝ} (hA : ∀ a b, A a b ∈ Set.Icc m M)
    (hy : y ∈ simplex β) (a : α) : (A *ᵥ y) a ∈ Set.Icc m M := by
  rw [mulVec_apply, row_apply', dotProduct_comm]
  exact dotProduct_mem_Icc_of_mem_simplex hy (hA a)

omit [Fintype β] in
/-- For payoffs in `[m, M]`, every column `b` is paid an amount `(x ᵥ* A) b` in `[m, M]` against a
mixed strategy `x` of the row player. -/
lemma vecMul_apply_mem_Icc_of_mem_simplex {m M : ℝ} (hA : ∀ a b, A a b ∈ Set.Icc m M)
    (hx : x ∈ simplex α) (b : β) : (x ᵥ* A) b ∈ Set.Icc m M := by
  rw [vecMul_apply, col_apply']
  exact dotProduct_mem_Icc_of_mem_simplex hx fun a ↦ hA a b

/-- **The duality gap of a matrix game through pure strategies.** The duality gap of a pair
`(x, y)` of mixed strategies for the payoff `x ⬝ᵥ A *ᵥ y` on `simplex α × simplex β` is at most `B`
if and only if the payoff `(x ᵥ* A) b` of `x` against every column `b` exceeds the payoff
`(A *ᵥ y) a` of every row `a` against `y` by at most `B`. -/
theorem dualityGap_simplex_le_coe_iff {B : ℝ} :
    dualityGap (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y) x y ≤ B ↔
      ∀ a b, (x ᵥ* A) b - (A *ᵥ y) a ≤ B := by
  classical
  rw [dualityGap_le_coe_iff]
  refine ⟨fun h a b ↦ ?_, fun h x' hx' y' hy' ↦ ?_⟩
  · have hab := h _ (single_mem_simplex a) _ (single_mem_simplex b)
    rwa [dotProduct_mulVec, dotProduct_single_one, single_one_dotProduct] at hab
  -- Average the bound over the rows with the weights `x'` and over the columns with `y'`.
  have hb (b : β) : (x ᵥ* A) b - B ≤ x' ⬝ᵥ A *ᵥ y :=
    le_dotProduct_of_mem_simplex hx' fun a ↦ by linarith [h a b]
  rw [dotProduct_mulVec, dotProduct_comm, sub_le_iff_le_add]
  exact dotProduct_le_of_mem_simplex hy' fun b ↦ by linarith [hb b]

/-- **The `ε`-Nash equilibria of a matrix game through pure deviations.** A pair `(x, y)` is an
`ε`-saddle point of the payoff `x ⬝ᵥ A *ᵥ y` on `simplex α × simplex β` if and only if the column
player gains at most `ε` by deviating to any column `b` and the row player gains at most `ε` by
deviating to any row `a`. -/
theorem isApproxSaddlePointOn_simplex_iff {ε : ℝ} :
    IsApproxSaddlePointOn (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y) ε x y ↔
      (∀ b, (x ᵥ* A) b ≤ x ⬝ᵥ A *ᵥ y + ε) ∧ ∀ a, x ⬝ᵥ A *ᵥ y ≤ (A *ᵥ y) a + ε := by
  rw [isApproxSaddlePointOn_iff]
  refine and_congr ?_ ?_
  · rw [← forall_mem_simplex_dotProduct_le_iff]
    refine forall₂_congr fun w _ ↦ ?_
    rw [dotProduct_mulVec, dotProduct_comm]
  · simp_rw [← sub_le_iff_le_add (c := ε)]
    exact forall_mem_simplex_le_dotProduct_iff

/-- **Von Neumann's minimax theorem** [Ora, Section 15.3]. A matrix game with nonempty index types
has a saddle point in mixed strategies: there are `x` in `simplex α` and `y` in `simplex β` with
`x ⬝ᵥ A *ᵥ y' ≤ x' ⬝ᵥ A *ᵥ y` for all `x'` in `simplex α` and `y'` in `simplex β`. -/
theorem exists_isSaddlePointOn_simplex [Nonempty α] [Nonempty β] :
    ∃ x ∈ simplex α, ∃ y ∈ simplex β,
      IsSaddlePointOn (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y) x y := by
  have hcx (y : β → ℝ) : Continuous fun x : α → ℝ ↦ x ⬝ᵥ A *ᵥ y := by fun_prop
  have hcy (x : α → ℝ) : Continuous fun y : β → ℝ ↦ x ⬝ᵥ A *ᵥ y := by fun_prop
  exact Sion.exists_isSaddlePointOn (simplex_nonempty α) (convex_simplex α) (isCompact_simplex α)
    (fun y _ ↦ (hcx y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ ↦ (A.convexOn_dotProduct_mulVec (convex_simplex α) y).quasiconvexOn) (convex_simplex β)
    (simplex_nonempty β) (isCompact_simplex β)
    (fun x _ ↦ (hcy x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ ↦ (A.concaveOn_dotProduct_mulVec (convex_simplex β) x).quasiconcaveOn)

/-- **Von Neumann's minimax theorem, pure form.** If against every mixed strategy `x` of the row
player some column `b` pays at least `γ`, `γ ≤ (x ᵥ* A) b`, then some mixed strategy `y` of the
column player is paid at least `γ` against every row: `γ ≤ (A *ᵥ y) a` for all `a`. -/
theorem exists_mem_simplex_forall_le_mulVec [Nonempty β] {γ : ℝ}
    (h : ∀ x ∈ simplex α, ∃ b, γ ≤ (x ᵥ* A) b) : ∃ y ∈ simplex β, ∀ a, γ ≤ (A *ᵥ y) a := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨_, uniform_mem_simplex β, isEmptyElim⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := A.exists_isSaddlePointOn_simplex
  obtain ⟨b, hb⟩ := h x hx
  -- At the saddle point, the duality gap vanishes: every column against `x` pays at most every
  -- row against `y`.
  have hgap := (A.dualityGap_simplex_le_coe_iff (B := 0)).1 <| by
    rw [EReal.coe_zero]
    exact isSaddlePointOn_iff_dualityGap_nonpos.1 hxy
  exact ⟨y, hy, fun a ↦ hb.trans (sub_nonpos.1 (hgap a b))⟩

/-- **The value of a matrix game in `ℝ≥0∞`.** For a saddle point `(x, y)` of the payoff
`x ⬝ᵥ A *ᵥ y` in `simplex α × simplex β`, the maximin value of the column player against the payoff
vectors `x' ᵥ* A` of the row player, with payoffs truncated in `ℝ≥0∞`, is
`ENNReal.ofReal (x ⬝ᵥ A *ᵥ y)`. By `LMLExplore.iSup_simplex_iInf_ofReal_dotProduct`, this is also
the minimax value `⨅ z ∈ (· ᵥ* A) '' simplex α, ⨆ b, ENNReal.ofReal (z b)`. -/
theorem iSup_simplex_iInf_ofReal_dotProduct_vecMul_eq (hx : x ∈ simplex α) (hy : y ∈ simplex β)
    (hxy : IsSaddlePointOn (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y) x y) :
    ⨆ w ∈ simplex β, ⨅ z ∈ (· ᵥ* A) '' simplex α, ENNReal.ofReal (w ⬝ᵥ z) =
      ENNReal.ofReal (x ⬝ᵥ A *ᵥ y) := by
  have hpay (x' : α → ℝ) (w : β → ℝ) : w ⬝ᵥ x' ᵥ* A = x' ⬝ᵥ A *ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec]
  refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (le_iSup₂_of_le y hy ?_)
  · -- Against `w`, the row player can play `x`, which pays at most the value.
    refine iInf₂_le_of_le _ ⟨x, hx, rfl⟩ (ENNReal.ofReal_le_ofReal ?_)
    rw [hpay]
    exact hxy x hx w hw
  · -- Against `y`, every strategy of the row player pays at least the value.
    simp only [Set.mem_image, iInf_exists, iInf_and, forall_apply_eq_imp_iff₂, le_iInf_iff]
    intro x' hx'
    rw [hpay]
    exact ENNReal.ofReal_le_ofReal (hxy x' hx' y hy)

end Matrix
