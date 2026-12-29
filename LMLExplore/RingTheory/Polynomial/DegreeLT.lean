/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# The functions given by the polynomials of degree less than `n`

`Polynomial.functionsDegreeLT R n` is the submodule of `R → R` of the functions `x ↦ p.eval x`,
for `p` in Mathlib's submodule `Polynomial.degreeLT R n` of the polynomials of degree less than `n`.
Over a finite field, it is the Reed-Solomon code with all the points of the field as evaluation
points.

## Main definitions

* `Polynomial.functionsDegreeLT`: the functions given by the polynomials of degree less than `n`.

## Main statements

* `Polynomial.exists_mem_degreeLT_forall_eval_eq`: over a field, some polynomial of degree less than
  `n` takes given values at finitely many distinct points, if there are at most `n` points.
* `Polynomial.ncard_functionsDegreeLT_le`: over a finite semiring `R`, there are at most
  `Nat.card R ^ n` functions given by the polynomials of degree less than `n`.
-/

public section

namespace Polynomial

/-- The functions `x ↦ p.eval x` given by the polynomials `p` of degree less than `n`, as a
submodule of `R → R`. -/
noncomputable def functionsDegreeLT (R : Type*) [Semiring R] (n : ℕ) : Submodule R (R → R) :=
  (degreeLT R n).map (LinearMap.pi leval)

/-- A function is in `functionsDegreeLT R n` if and only if it is the evaluation of a polynomial of
degree less than `n`. -/
@[simp]
lemma mem_functionsDegreeLT {R : Type*} [Semiring R] {n : ℕ} {f : R → R} :
    f ∈ functionsDegreeLT R n ↔ ∃ p ∈ degreeLT R n, (fun x ↦ p.eval x) = f := by
  -- `LinearMap.pi leval p` is `fun x ↦ p.eval x` by definition
  exact Submodule.mem_map

/-- Over a finite semiring `R`, there are at most `Nat.card R ^ n` functions given by the
polynomials of degree less than `n`. -/
lemma ncard_functionsDegreeLT_le (R : Type*) [Semiring R] [Finite R] (n : ℕ) :
    (functionsDegreeLT R n : Set (R → R)).ncard ≤ Nat.card R ^ n := by
  have hfin : Finite (degreeLT R n) := .of_equiv _ (degreeLTEquiv R n).toEquiv.symm
  calc (functionsDegreeLT R n : Set (R → R)).ncard
      ≤ (degreeLT R n : Set R[X]).ncard := by
        rw [functionsDegreeLT, Submodule.map_coe]
        exact Set.ncard_image_le (Set.toFinite _)
    _ = Nat.card R ^ n := by
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
          Nat.card_congr (degreeLTEquiv R n).toEquiv, Nat.card_fun, Nat.card_fin]

/-- **Interpolation.** Over a field, for finitely many distinct points `v i`, at most `n` of them,
some polynomial of degree less than `n` takes given values `r i` at the points `v i`. -/
lemma exists_mem_degreeLT_forall_eval_eq {K ι : Type*} [Field K] [Fintype ι] {n : ℕ}
    (hn : Fintype.card ι ≤ n) {v : ι → K} (hv : Function.Injective v) (r : ι → K) :
    ∃ p ∈ degreeLT K n, ∀ i, p.eval (v i) = r i := by
  classical
  refine ⟨Lagrange.interpolate Finset.univ v r, mem_degreeLT.2 ?_, fun i ↦
    Lagrange.eval_interpolate_at_node r hv.injOn (Finset.mem_univ i)⟩
  exact (Lagrange.degree_interpolate_lt r hv.injOn).trans_le (by exact_mod_cast hn)

end Polynomial
