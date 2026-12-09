/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# The Euclidean norm and inner product as dot products

On `ι → ℝ` the default norm is the sup norm, so a bound on the Euclidean norm of a vector `u` is
naturally stated through `u ⬝ᵥ u`. This file bounds the norm of `toLp 2 u : EuclideanSpace ℝ ι`
through the dot product `u ⬝ᵥ u`, and relates the inner product with `toLp 2 u` to the dot product
with `u`. The identity `ofLp x ⬝ᵥ ofLp x = ‖x‖ ^ 2` itself is Tau Ceti's
`EuclideanSpace.dotProduct_ofLp_self`.

## Main statements

* `EuclideanSpace.inner_toLp_left_eq_dotProduct`: `⟪toLp 2 u, y⟫ = ofLp y ⬝ᵥ u`.
* `EuclideanSpace.norm_toLp_le_abs_of_dotProduct_le_sq`: `u ⬝ᵥ u ≤ L ^ 2` implies
  `‖toLp 2 u‖ ≤ |L|`.
-/

public section

open WithLp
open scoped RealInnerProductSpace

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The inner product with `toLp 2 u` is the dot product with `u`. -/
theorem inner_toLp_left_eq_dotProduct (u : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    ⟪toLp 2 u, y⟫ = ofLp y ⬝ᵥ u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, star_trivial]

/-- A bound `u ⬝ᵥ u ≤ L ^ 2` is the bound `‖toLp 2 u‖ ≤ |L|` on the Euclidean norm. -/
theorem norm_toLp_le_abs_of_dotProduct_le_sq {u : ι → ℝ} {L : ℝ} (hu : u ⬝ᵥ u ≤ L ^ 2) :
    ‖(toLp 2 u : EuclideanSpace ℝ ι)‖ ≤ |L| := by
  rw [← abs_norm]
  exact sq_le_sq.1 (by rwa [← dotProduct_ofLp_self, ofLp_toLp])

end EuclideanSpace
