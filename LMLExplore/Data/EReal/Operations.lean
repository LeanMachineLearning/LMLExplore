/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Operations with real constants and suprema in `EReal`

Tau Ceti's `EReal.iInf_sub_coe` lets a real constant subtracted from every term of a family in
`EReal` be pulled out of the infimum. This file records the same statement for addition, for the
infimum and the supremum, which conjugates of translated functions use, that a supremum subtracted
from a real constant is an infimum, and the passage from a nonnegative extended real `d`
with `c d < x`, for a real `c > 0`, to the real number `d.toReal`, and from `1 < c d` to a real
`L > 0` below `d` with `1 < c L`. The coercion from `ℝ≥0∞` to
`EReal` commutes with nonempty suprema, as Tau Ceti's `EReal.coe_ennreal_iInf` records for infima.

## Main statements

* `EReal.iSup_add_coe`: `⨆ i, (g i + c) = (⨆ i, g i) + c` for a real `c`, and
  `EReal.iInf_add_coe`: the same for the infimum.
* `EReal.coe_sub_iSup`: `c - ⨆ i, g i = ⨅ i, (c - g i)` for a real `c`.
* `EReal.coe_ennreal_iSup`: the coercion of the supremum of a family in `ℝ≥0∞` indexed by a
  nonempty type is the supremum of the coercions, and `EReal.coe_ennreal_biSup`: the same for the
  supremum over a nonempty set.
* `EReal.coe_toReal_eq_and_mul_toReal_lt_of_coe_mul_lt`: if `0 ≤ d` and `c d < x` with a real
  `c > 0` and a real `x`, then `d` is the real `d.toReal ≥ 0`, and `c d.toReal < x`.
* `EReal.exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul`: if `0 ≤ d` and `1 < c d` with a
  real `c`, then some real `L > 0` below `d` has `1 < c L`.
-/

public section

open scoped ENNReal

namespace EReal

/-- Adding a real constant commutes with a supremum in `EReal`; both sides are `⊥` when the index
type is empty. -/
theorem iSup_add_coe {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    ⨆ i, (g i + (c : EReal)) = (⨆ i, g i) + (c : EReal) :=
  -- adding `c` is left adjoint to subtracting `c`
  (GaloisConnection.l_iSup (l := (· + (c : EReal))) (u := (· - (c : EReal))) fun _ _ ↦
    (le_sub_iff_add_le (.inl (coe_ne_bot c)) (.inl (coe_ne_top c))).symm).symm

/-- Adding a real constant commutes with an infimum in `EReal`; both sides are `⊤` when the index
type is empty. -/
theorem iInf_add_coe {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    ⨅ i, (g i + (c : EReal)) = (⨅ i, g i) + (c : EReal) := by
  simpa [sub_eq_add_neg] using iInf_sub_coe g (-c)

/-- Subtracting a supremum from a real constant gives the infimum of the differences; both sides are
`⊤` when the index type is empty. -/
theorem coe_sub_iSup {ι : Sort*} (c : ℝ) (g : ι → EReal) :
    (c : EReal) - ⨆ i, g i = ⨅ i, ((c : EReal) - g i) := by
  rw [← neg_sub_coe, sub_eq_add_neg, ← coe_neg, ← iSup_add_coe]
  simp only [coe_neg, ← sub_eq_add_neg, ← neg_sub_coe _ c]
  exact negOrderIso.map_iSup _

/-- The coercion from `ℝ≥0∞` to `EReal` commutes with the supremum of a family indexed by a
nonempty type. For an empty index type the two sides are `0` and `⊥`. -/
@[norm_cast]
theorem coe_ennreal_iSup {ι : Sort*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ((⨆ i, f i : ℝ≥0∞) : EReal) = ⨆ i, (f i : EReal) :=
  coe_ennreal_strictMono.monotone.map_ciSup_of_continuousAt
    continuous_coe_ennreal_ereal.continuousAt

/-- The coercion from `ℝ≥0∞` to `EReal` commutes with the supremum over a nonempty set. -/
theorem coe_ennreal_biSup {ι : Type*} {s : Set ι} (hs : s.Nonempty) (f : ι → ℝ≥0∞) :
    ((⨆ i ∈ s, f i : ℝ≥0∞) : EReal) = ⨆ i ∈ s, (f i : EReal) := by
  have := hs.to_subtype
  rw [iSup_subtype', iSup_subtype', coe_ennreal_iSup]

/-- An extended real `d ≥ 0` with `c d < x`, for reals `c > 0` and `x`, is the real
`d.toReal ≥ 0`, and `c d.toReal < x`. -/
theorem coe_toReal_eq_and_mul_toReal_lt_of_coe_mul_lt {c x : ℝ} {d : EReal} (hc : 0 < c)
    (hd : 0 ≤ d) (h : (c : EReal) * d < x) :
    (d.toReal : EReal) = d ∧ 0 ≤ d.toReal ∧ c * d.toReal < x := by
  have hdr : (d.toReal : EReal) = d :=
    coe_toReal (ne_top_of_coe_mul_ne_top hc (ne_top_of_lt h)) (ne_bot_of_le_ne_bot zero_ne_bot hd)
  refine ⟨hdr, toReal_nonneg hd, ?_⟩
  rw [← hdr, ← coe_mul] at h
  exact_mod_cast h

/-- For a real `c` and an extended real `d ≥ 0` with `1 < c d`, there is a real `L > 0` below `d`
with `1 < c L`. -/
theorem exists_pos_and_one_lt_mul_and_coe_lt_of_one_lt_coe_mul {c : ℝ} {d : EReal} (hd : 0 ≤ d)
    (h : 1 < (c : EReal) * d) : ∃ L : ℝ, 0 < L ∧ 1 < c * L ∧ (L : EReal) < d := by
  have hc : 0 < c := by
    by_contra! hc
    exact h.not_ge ((mul_nonpos_iff.2 (.inr ⟨EReal.coe_nonpos.2 hc, hd⟩)).trans zero_le_one)
  -- `1 / c < d`, and `L` lies strictly between them
  have hcd : ((c⁻¹ : ℝ) : EReal) < d := by
    by_contra! hdc
    have h' := mul_le_mul_of_nonneg_left hdc (EReal.coe_nonneg.2 hc.le)
    rw [← coe_mul, mul_inv_cancel₀ hc.ne', coe_one] at h'
    exact h.not_ge h'
  obtain ⟨L, hcL, hLd⟩ := lt_iff_exists_real_btwn.1 hcd
  rw [EReal.coe_lt_coe_iff] at hcL
  exact ⟨L, (inv_pos.2 hc).trans hcL, (inv_lt_iff_one_lt_mul₀' hc).1 hcL, hLd⟩

end EReal
