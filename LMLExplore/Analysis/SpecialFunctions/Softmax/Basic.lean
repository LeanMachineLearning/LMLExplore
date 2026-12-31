/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Simplex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic

/-!
# The softmax map: simplex, multiplicative updates and measurability

Complements to `TauCeti.Analysis.SpecialFunctions.Softmax.Basic`, which defines the softmax
`TauCeti.softmax v = a ↦ exp (v a) / ∑ b, exp (v b)` of a vector `v : α → ℝ` over a finite type `α`.
On a nonempty type the softmax is a point of the simplex, and adding `u` to `v` multiplies the
coordinates of the softmax by `exp u`, up to normalization.

## Main statements

* `LMLExplore.softmax_mem_simplex`: on a nonempty finite type, the softmax is a probability vector.
* `LMLExplore.softmax_zero`: the softmax of the zero vector is uniform.
* `LMLExplore.softmax_log_add_apply`: for `w` with positive coordinates, the softmax of `log w + v`
  is the multiplicative update `a ↦ w a * exp (v a)` of `w`, normalized.
* `LMLExplore.softmax_log_softmax_add`: a multiplicative update of a softmax is a softmax.
* `LMLExplore.softmax_add_apply`: the softmax of `v + u` is the multiplicative update of `softmax v`
  by `exp u`, normalized.
* `LMLExplore.measurable_softmax`: the softmax is measurable.

## Implementation notes

The lemmas `softmax_log_add_apply` and `softmax_log_softmax_add` are adapted from the
formalization of [SSKM26] in the paper project `RemyDegenne/Schlisselberg2026Hidden`
(same author).

## References

* [SSKM26] O. Schlisselberg, U. Sherman, T. Koren and Y. Mansour, *The hidden cost of
  approximation in online mirror descent*, arXiv:2511.22283v2, 2026.
-/

public section

open Finset Real TauCeti

namespace LMLExplore

variable {α : Type*} [Fintype α]

lemma softmax_mem_simplex [Nonempty α] (v : α → ℝ) : softmax v ∈ simplex α :=
  mem_simplex_iff.2 ⟨fun a ↦ (softmax_pos v a).le, sum_softmax v⟩

/-- The softmax of the zero vector is uniform: `TauCeti.softmax_const`, in the form that `simp`
matches. -/
@[simp]
lemma softmax_zero : softmax (0 : α → ℝ) = fun _ ↦ (Fintype.card α : ℝ)⁻¹ := softmax_const 0

/-- The softmax of `log w + v`, for `w` with positive coordinates, is the multiplicative update
of `w` by `exp v`: the vector `a ↦ w a * exp (v a)` normalized. -/
lemma softmax_log_add_apply {w : α → ℝ} (hw : ∀ a, 0 < w a) (v : α → ℝ) (a : α) :
    softmax (fun a ↦ log (w a) + v a) a = w a * exp (v a) / ∑ b, w b * exp (v b) := by
  simp only [softmax_apply, exp_add, exp_log (hw _)]

/-- A multiplicative update of a softmax is a softmax:
`softmax (log (softmax v) + u) = softmax (v + u)`. -/
lemma softmax_log_softmax_add (v u : α → ℝ) :
    softmax (fun a ↦ log (softmax v a) + u a) = softmax (fun a ↦ v a + u a) := by
  simp_rw [log_softmax, sub_add_eq_add_sub, sub_eq_add_neg, softmax_add_const]

/-- The softmax of `v + u` is the multiplicative update of the softmax of `v` by `exp u`: the
vector `a ↦ softmax v a * exp (u a)` normalized. -/
lemma softmax_add_apply (v u : α → ℝ) (a : α) :
    softmax (fun b ↦ v b + u b) a = softmax v a * exp (u a) / ∑ b, softmax v b * exp (u b) := by
  rw [← softmax_log_softmax_add, softmax_log_add_apply (softmax_pos v)]

@[fun_prop]
lemma measurable_softmax : Measurable (softmax (ι := α)) :=
  differentiable_softmax.continuous.measurable

end LMLExplore
