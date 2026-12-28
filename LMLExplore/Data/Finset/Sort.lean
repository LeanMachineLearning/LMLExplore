/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Increasing enumerations of elements of a finite set by natural numbers

A finite set of at least `k` elements of a linear order has an increasing enumeration of `k`
elements. Mathlib's `Finset.orderEmbOfCardLe` is such an enumeration by `Fin k`. This file states
its existence for a function on `ℕ` that is increasing on the integers `m < k`, for constructions
that compute with the indices.

## Main statements

* `Finset.exists_strictMonoOn_Iio_forall_mem`: the existence of the enumeration.
-/

public section

namespace Finset

/-- A finite set `s` of at least `k` elements of a nonempty linear order has an increasing
enumeration of `k` elements by the integers `m < k`. -/
theorem exists_strictMonoOn_Iio_forall_mem {α : Type*} [LinearOrder α] [Nonempty α] {s : Finset α}
    {k : ℕ} (hk : k ≤ #s) : ∃ y : ℕ → α, StrictMonoOn y (Set.Iio k) ∧ ∀ m < k, y m ∈ s := by
  let y : ℕ → α := Function.extend Fin.val (s.orderEmbOfCardLe hk) fun _ ↦ Classical.arbitrary α
  have h (m : ℕ) (hm : m < k) : y m = s.orderEmbOfCardLe hk ⟨m, hm⟩ :=
    Fin.val_injective.extend_apply _ _ (⟨m, hm⟩ : Fin k)
  refine ⟨y, fun a ha b hb hab ↦ ?_, fun m hm ↦ ?_⟩
  · rw [h a ha, h b hb]
    exact (s.orderEmbOfCardLe hk).strictMono hab
  · rw [h m hm]
    exact s.orderEmbOfCardLe_mem hk _

end Finset
