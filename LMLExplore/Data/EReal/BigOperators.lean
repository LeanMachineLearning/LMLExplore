/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.EReal.BigOperators
import LMLExplore.Data.EReal.Operations
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Finite sums in `EReal`

A finite sum in `EReal` is `⊥` exactly when one of its terms is, since `⊥ + x = ⊥` for every `x`
and a sum of terms above `⊥` stays above `⊥`. This is Mathlib's
`WithBot.sum_eq_bot_iff` and `WithBot.sum_lt_bot` for `EReal = WithBot (WithTop ℝ)`, recorded
with the `⊥` of `EReal` so that it applies to sums of extended integrals. A sum of terms above `⊥`
is `⊤` exactly when one of its terms is. The coercion from
`ℝ≥0∞` to `EReal` commutes with finite sums, as Mathlib's `EReal.coe_finsetSum` records for the
coercion from `ℝ`. So it carries weighted sums of the values in `ℝ≥0∞` of nonnegative terms of
`EReal` to the weighted sums of these terms, and the same holds for infima of such sums and for
suprema of these infima over a nonempty set of nonnegative real weights.

## Main statements

* `EReal.sum_ne_bot`: `∑ i ∈ s, f i ≠ ⊥ ↔ ∀ i ∈ s, f i ≠ ⊥`.
* `EReal.sum_eq_top_iff`: for terms `f i ≠ ⊥`, `∑ i ∈ s, f i = ⊤ ↔ ∃ i ∈ s, f i = ⊤`.
* `EReal.coe_ennreal_finsetSum`: the coercion of a finite sum in `ℝ≥0∞` is the sum of the
  coercions.
* `EReal.coe_ennreal_sum_mul_toENNReal`: for terms `k i ≥ 0`, the coercion of
  `∑ i ∈ s, x i * (k i).toENNReal` is `∑ i ∈ s, x i * k i`.
* `EReal.coe_ennreal_biInf_sum_mul_toENNReal`: the same for the infimum of such sums over a set of
  families of terms.
* `EReal.coe_ennreal_biSup_biInf_sum_ofReal_mul_toENNReal`: the same for the supremum of these
  infima over a nonempty set of nonnegative real weights.
-/

public section

open scoped ENNReal

namespace EReal

variable {ι : Type*} {s : Finset ι} {f : ι → EReal}

/-- A finite sum in `EReal` is not `⊥` exactly when none of its terms is: `EReal` is
`WithBot (WithTop ℝ)`, and this is `WithBot.sum_eq_bot_iff` and `WithBot.sum_lt_bot`. -/
lemma sum_ne_bot : ∑ i ∈ s, f i ≠ ⊥ ↔ ∀ i ∈ s, f i ≠ ⊥ :=
  ⟨fun h i hi hb ↦ h (WithBot.sum_eq_bot_iff.2 ⟨i, hi, hb⟩), fun h ↦ (WithBot.sum_lt_bot h).ne'⟩

/-- A finite sum in `EReal` of terms that are not `⊥` is `⊤` exactly when one of its terms is. -/
lemma sum_eq_top_iff (h : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  refine ⟨fun hs ↦ ?_, fun ⟨i, hi, htop⟩ ↦ ?_⟩
  · -- a sum of real terms is real
    by_contra! hne
    rw [← Finset.sum_congr rfl fun i hi ↦ coe_toReal (hne i hi) (h i hi), ← coe_finsetSum] at hs
    exact coe_ne_top _ hs
  · rw [← Finset.add_sum_erase s f hi, htop]
    exact top_add_of_ne_bot (sum_ne_bot.2 fun j hj ↦ h j (Finset.mem_of_mem_erase hj))

/-- The coercion from `ℝ≥0∞` to `EReal` commutes with finite sums. -/
@[simp, norm_cast]
lemma coe_ennreal_finsetSum (s : Finset ι) (g : ι → ℝ≥0∞) :
    ((∑ i ∈ s, g i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (g i : EReal) :=
  map_sum (⟨⟨(↑), coe_ennreal_zero⟩, coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) g s

/-- For terms `k i ≥ 0` in `EReal`, the coercion of the weighted sum of their values in `ℝ≥0∞` is
the weighted sum of the terms. -/
lemma coe_ennreal_sum_mul_toENNReal (x : ι → ℝ≥0∞) {k : ι → EReal} (hk : ∀ i ∈ s, 0 ≤ k i) :
    ((∑ i ∈ s, x i * (k i).toENNReal : ℝ≥0∞) : EReal) = ∑ i ∈ s, (x i : EReal) * k i := by
  rw [coe_ennreal_finsetSum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [coe_ennreal_mul, coe_toENNReal (hk i hi)]

/-- For families `k j`, `j ∈ T`, of nonnegative terms in `EReal`, the coercion of the infimum over
`T` of the weighted sums of their values in `ℝ≥0∞` is the infimum of the weighted sums of the
terms. -/
lemma coe_ennreal_biInf_sum_mul_toENNReal {κ : Type*} {T : Set κ} (x : ι → ℝ≥0∞)
    {k : κ → ι → EReal} (hk : ∀ j ∈ T, ∀ i ∈ s, 0 ≤ k j i) :
    ((⨅ j ∈ T, ∑ i ∈ s, x i * (k j i).toENNReal : ℝ≥0∞) : EReal) =
      ⨅ j ∈ T, ∑ i ∈ s, (x i : EReal) * k j i := by
  simp_rw [coe_ennreal_iInf]
  exact iInf_congr fun j ↦ iInf_congr fun hj ↦ coe_ennreal_sum_mul_toENNReal x (hk j hj)

/-- For a nonempty set `W` of real weights that are nonnegative on `s` and families `k j`, `j ∈ T`,
of nonnegative terms in `EReal`, the coercion of the supremum over `W` of the infima over `T` of the
weighted sums, computed in `ℝ≥0∞`, is the same expression computed in `EReal`. -/
lemma coe_ennreal_biSup_biInf_sum_ofReal_mul_toENNReal {κ : Type*} {W : Set (ι → ℝ)}
    (hW : W.Nonempty) (hW0 : ∀ w ∈ W, ∀ i ∈ s, 0 ≤ w i) {T : Set κ} {k : κ → ι → EReal}
    (hk : ∀ j ∈ T, ∀ i ∈ s, 0 ≤ k j i) :
    ((⨆ w ∈ W, ⨅ j ∈ T, ∑ i ∈ s, ENNReal.ofReal (w i) * (k j i).toENNReal : ℝ≥0∞) : EReal) =
      ⨆ w ∈ W, ⨅ j ∈ T, ∑ i ∈ s, (w i : EReal) * k j i := by
  rw [coe_ennreal_biSup hW]
  refine iSup_congr fun w ↦ iSup_congr fun hw ↦ ?_
  rw [coe_ennreal_biInf_sum_mul_toENNReal _ hk]
  refine iInf_congr fun j ↦ iInf_congr fun _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coe_ennreal_ofReal, max_eq_left (hW0 w hw i hi)]

end EReal
