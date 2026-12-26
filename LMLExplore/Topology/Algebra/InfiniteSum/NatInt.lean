/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import LMLExplore.Data.ENat.Basic

/-!
# Series over the natural numbers below an extended natural number, and series of `f (n / m)`

## Main statements

* `LMLExplore.hasSum_indicator_natCast_lt`, `LMLExplore.tsum_indicator_natCast_lt_eq_sum_range`: for
  a finite `n : WithTop ℕ`, the series of `f` restricted to `{t : ℕ | t < n}` has the sum
  `∑ t ∈ range (ENat.toNat n), f t`.
* `HasSum.comp_nat_div`, `HasProd.comp_nat_div`: for `m ≠ 0`, if `∑ k, f k = a` then
  `∑ n, f (n / m) = m • a` (and `∏ n, f (n / m) = a ^ m`), as each `k` is the number `n / m` of
  complete blocks of `m` among the first `n` for `m` values of `n`.
-/

public section

open Finset

namespace LMLExplore

/-- For a finite `n : WithTop ℕ`, the set of the natural numbers `t < n` is
`range (ENat.toNat n)`. -/
private lemma setOf_natCast_lt_eq_coe_range {n : WithTop ℕ} (hn : n ≠ ⊤) :
    {t : ℕ | (t : WithTop ℕ) < n} = range (ENat.toNat n) := by
  obtain ⟨m, rfl⟩ := WithTop.exists_eq_natCast_of_ne_top hn
  ext t
  simp

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {n : WithTop ℕ}

/-- For a finite `n : WithTop ℕ`, the family `f` restricted to the natural numbers `t < n` has a
sum, the finite sum of `f` over `range (ENat.toNat n)`. -/
lemma hasSum_indicator_natCast_lt (hn : n ≠ ⊤) (f : ℕ → E) :
    HasSum ({t : ℕ | (t : WithTop ℕ) < n}.indicator f) (∑ t ∈ range (ENat.toNat n), f t) := by
  rw [setOf_natCast_lt_eq_coe_range hn, ← hasSum_subtype_iff_indicator]
  exact Finset.hasSum _ f

/-- For a finite `n : WithTop ℕ`, the series of `f` restricted to the natural numbers `t < n` is the
finite sum of `f` over `range (ENat.toNat n)`. -/
lemma tsum_indicator_natCast_lt_eq_sum_range (hn : n ≠ ⊤) (f : ℕ → E) :
    ∑' t : ℕ, {t : ℕ | (t : WithTop ℕ) < n}.indicator f t = ∑ t ∈ range (ENat.toNat n), f t := by
  rw [setOf_natCast_lt_eq_coe_range hn, ← _root_.tsum_subtype, Finset.tsum_subtype']

end LMLExplore

/-- For `m ≠ 0`, if `∏ k, f k = a` then `∏ n, f (n / m) = a ^ m`: each `k` is `n / m` for `m`
values of `n`. -/
@[to_additive HasSum.comp_nat_div /-- For `m ≠ 0`, if `∑ k, f k = a` then
`∑ n, f (n / m) = m • a`: each `k` is `n / m` for `m` values of `n`. -/]
theorem HasProd.comp_nat_div {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    {f : ℕ → M} {a : M} (hf : HasProd f a) {m : ℕ} (hm : m ≠ 0) :
    HasProd (fun n ↦ f (n / m)) (a ^ m) := by
  -- split the product along the residue classes `n % m = i`, on each of which it is `∏ k, f k`
  have hi (i : ℕ) (hi : i < m) : HasProd (fun n ↦ if n % m = i then f (n / m) else 1) a := by
    have hinj : Function.Injective fun k : ℕ ↦ m * k + i := fun k l h ↦
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) (Nat.add_right_cancel h)
    refine (hinj.hasProd_iff fun n hn ↦ ite_eq_right fun h ↦ hn ⟨n / m, ?_⟩).1 ?_
    · exact h ▸ Nat.div_add_mod n m
    · convert hf using 1
      funext k
      simp [Nat.mul_add_div (Nat.pos_of_ne_zero hm), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  simpa [Finset.prod_ite_eq, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)] using
    hasProd_prod (s := Finset.range m) fun i h ↦ hi i (Finset.mem_range.1 h)
