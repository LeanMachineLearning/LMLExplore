/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Pointed cones minus the positive cone

In an ordered module, the supremum of a pointed cone `C` and of the cone of the nonpositive elements
is the set `C - Ici 0` of the members of `C` minus the nonnegative elements, that is, of the
elements below a member of `C`.

## Main statements

* `PointedCone.coe_sup_neg_positive`: `C ⊔ -PointedCone.positive R E` is the set `C - Ici 0`.
* `PointedCone.mem_sup_neg_positive_iff`: its members are the elements below a member of `C`.
-/

public section

open Set
open scoped Pointwise

namespace PointedCone

variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [AddCommGroup E]
  [PartialOrder E] [IsOrderedAddMonoid E] [Module R E] [PosSMulMono R E]

/-- The supremum of a pointed cone `C` and of the cone of the nonpositive elements is the set of the
members of `C` minus the nonnegative elements. -/
theorem coe_sup_neg_positive (C : PointedCone R E) :
    ((C ⊔ -positive R E : PointedCone R E) : Set E) = (C : Set E) - Ici 0 := by
  have h : (positive R E : Set E) = Ici 0 := Set.ext fun _ ↦ mem_positive R E
  rw [Submodule.coe_sup, Submodule.coe_set_neg, h, sub_eq_add_neg]

/-- The members of the supremum of a pointed cone `C` and of the cone of the nonpositive elements
are the elements below a member of `C`. -/
@[simp]
theorem mem_sup_neg_positive_iff {C : PointedCone R E} {x : E} :
    x ∈ C ⊔ -positive R E ↔ ∃ c ∈ C, x ≤ c := by
  rw [← SetLike.mem_coe, coe_sup_neg_positive, mem_sub]
  constructor
  · rintro ⟨c, hc, y, hy, rfl⟩
    exact ⟨c, hc, sub_le_self c hy⟩
  · rintro ⟨c, hc, hxc⟩
    exact ⟨c, hc, c - x, sub_nonneg.2 hxc, sub_sub_cancel c x⟩

end PointedCone
