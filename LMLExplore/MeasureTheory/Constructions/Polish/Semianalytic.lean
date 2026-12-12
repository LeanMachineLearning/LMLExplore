/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Semianalytic functions and the analytic sandwich

A function `f : α → β` from a topological space to an order is *upper semianalytic* if each of
its strict superlevel sets `{x | c < f x}` is analytic (`MeasureTheory.AnalyticSet`), and *lower
semianalytic* if each strict sublevel set `{x | f x < c}` is [Cle26c, §2]. Borel functions on a
Polish space are both. The classes are closed under operations of dynamic programming. For functions
into a complete linear order, upper semianalytic functions are closed under countable suprema and
suprema over an analytic set of parameters in a Hausdorff space, and lower semianalytic functions
under the corresponding infima. Both classes are closed under precomposition by Borel maps from a
Polish space into a space where equality is a measurable relation (`MeasurableEq`).

This file defines the two classes, gives that API, and proves the analytic sandwich
[Cle26c, Lemma 1]: on a Hausdorff space, between an upper semianalytic real or extended real
function and a larger lower semianalytic one lies a Borel function. With `u = l`, a real or extended
real function on a Hausdorff space that is both upper and lower semianalytic is Borel, the
functional form of Souslin's theorem. In [Cle26c] the sandwich is a step of the Borel selection of
dominating hyperplanes for functions that are only upper semianalytic.

## Main definitions

* `MeasureTheory.UpperSemianalytic f`: every `{x | c < f x}` is analytic.
* `MeasureTheory.LowerSemianalytic f`: every `{x | f x < c}` is analytic.

## Main statements

* `Measurable.upperSemianalytic`, `Measurable.lowerSemianalytic`: Borel functions on a Polish space
  are semianalytic.
* `MeasureTheory.UpperSemianalytic.iSup`, `MeasureTheory.UpperSemianalytic.biSup_right`: countable
  suprema, and suprema over an analytic set of parameters in a Hausdorff space, of upper
  semianalytic functions into a complete linear order are upper semianalytic.
* `MeasureTheory.UpperSemianalytic.analyticSet_lt`: `{x | g x < f x}` is analytic for `f` upper
  semianalytic and `g` Borel.
* `MeasureTheory.UpperSemianalytic.finsetSum_ennreal`,
  `MeasureTheory.UpperSemianalytic.mul_left_ennreal`: finite sums on a Hausdorff space, and products
  by Borel functions, of upper semianalytic functions with values in `[0, ∞]` are upper
  semianalytic.
* `MeasureTheory.exists_measurable_ereal_rat_le_le_of_analyticSet`: on a Hausdorff space, for
  analytic sets `P q` and `N q` indexed by the rationals, with `P q` disjoint from `N q` and `N`
  monotone, there is a Borel function into `EReal` at least `q` on `P q` and at most `q` on `N q`.
* `MeasureTheory.UpperSemianalytic.exists_measurable_between`,
  `MeasureTheory.UpperSemianalytic.exists_measurable_between_ereal`: [Cle26c, Lemma 1], the
  analytic sandwich on a Hausdorff space, for real and extended real functions; it extends
  [Cle25, Proposition 4].
* `MeasureTheory.UpperSemianalytic.measurable_of_lowerSemianalytic`,
  `MeasureTheory.UpperSemianalytic.measurable_of_lowerSemianalytic_ereal`: a real or extended real
  function on a Hausdorff space that is both upper and lower semianalytic is Borel.

## Implementation notes

The levels `c` range over the whole codomain. For `EReal` this is equivalent to asking it for real
levels only (`MeasureTheory.upperSemianalytic_iff_forall_coe`), as [Cle26c] does. The sandwich is
proved directly from Lusin's separation theorem at each rational level, without the successive
reductions of [Cle26c] to indicator, simple and bounded functions.

This file is adapted from `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` in
the formalization of [Cle25] in the paper project `RemyDegenne/Clerico2025Optimality`, at commit
`adeeeff5ab6867d52212768a32732f391a2a4992` (Apache 2.0). The upper semianalyticity of sums and
products with values in `[0, ∞]` is adapted from the file of the same path in
`RemyDegenne/Clerico2026Sequential`, at commit `d77bc2019d5c3e131ab38271fa9e7ad156007832`
(Apache 2.0).

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
* [Cle26c] E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
-/

public section

open Set Filter Topology TopologicalSpace

namespace MeasureTheory

variable {α β γ ι : Type*} [TopologicalSpace α] [TopologicalSpace γ]

/-! ### Definitions -/

section Def

variable [LT β]

/-- A function is *upper semianalytic* if each of its strict superlevel sets `{x | c < f x}` is
analytic [Cle26c, §2]. -/
def UpperSemianalytic (f : α → β) : Prop :=
  ∀ c, AnalyticSet {x | c < f x}

/-- A function is *lower semianalytic* if each of its strict sublevel sets `{x | f x < c}` is
analytic [Cle26c, §2]. -/
def LowerSemianalytic (f : α → β) : Prop :=
  ∀ c, AnalyticSet {x | f x < c}

/-- A function is upper semianalytic exactly when each of its strict superlevel sets is
analytic. -/
lemma upperSemianalytic_iff {f : α → β} :
    UpperSemianalytic f ↔ ∀ c, AnalyticSet {x | c < f x} :=
  Iff.rfl

/-- A function is lower semianalytic exactly when each of its strict sublevel sets is analytic. -/
lemma lowerSemianalytic_iff {f : α → β} :
    LowerSemianalytic f ↔ ∀ c, AnalyticSet {x | f x < c} :=
  Iff.rfl

/-- Each strict superlevel set of an upper semianalytic function is analytic. -/
lemma UpperSemianalytic.analyticSet {f : α → β} (hf : UpperSemianalytic f) (c : β) :
    AnalyticSet {x | c < f x} :=
  upperSemianalytic_iff.1 hf c

/-- Each strict sublevel set of a lower semianalytic function is analytic. -/
lemma LowerSemianalytic.analyticSet {f : α → β} (hf : LowerSemianalytic f) (c : β) :
    AnalyticSet {x | f x < c} :=
  lowerSemianalytic_iff.1 hf c

/-- Upper semianalytic functions are the lower semianalytic functions into the order dual. -/
@[simp] lemma lowerSemianalytic_toDual_comp_iff {f : α → β} :
    LowerSemianalytic (OrderDual.toDual ∘ f) ↔ UpperSemianalytic f := by
  simp [upperSemianalytic_iff, lowerSemianalytic_iff, OrderDual.forall]

/-- Lower semianalytic functions are the upper semianalytic functions into the order dual. -/
@[simp] lemma upperSemianalytic_toDual_comp_iff {f : α → β} :
    UpperSemianalytic (OrderDual.toDual ∘ f) ↔ LowerSemianalytic f := by
  simp [upperSemianalytic_iff, lowerSemianalytic_iff, OrderDual.forall]

/-- A constant function on a Polish space is upper semianalytic. -/
lemma upperSemianalytic_const [PolishSpace α] (b : β) : UpperSemianalytic fun _ : α ↦ b := by
  refine upperSemianalytic_iff.2 fun c ↦ ?_
  by_cases h : c < b
  · simpa [h] using isClosed_univ.analyticSet
  · simpa [h] using analyticSet_empty

/-- A constant function on a Polish space is lower semianalytic. -/
lemma lowerSemianalytic_const [PolishSpace α] (b : β) : LowerSemianalytic fun _ : α ↦ b :=
  upperSemianalytic_toDual_comp_iff.1 (upperSemianalytic_const (OrderDual.toDual b))

/-- An upper semianalytic function on a Hausdorff space composed with a continuous map from a
Polish space is upper semianalytic. -/
lemma UpperSemianalytic.comp_continuous [PolishSpace γ] [T2Space α] {f : α → β}
    (hf : UpperSemianalytic f) {g : γ → α} (hg : Continuous g) : UpperSemianalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage hg

/-- A lower semianalytic function on a Hausdorff space composed with a continuous map from a
Polish space is lower semianalytic. -/
lemma LowerSemianalytic.comp_continuous [PolishSpace γ] [T2Space α] {f : α → β}
    (hf : LowerSemianalytic f) {g : γ → α} (hg : Continuous g) : LowerSemianalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage hg

/-- An upper semianalytic function composed with a Borel map from a Polish space is upper
semianalytic, when the equality of points of the intermediate space is a measurable relation (for
instance in a second-countable Hausdorff space). -/
lemma UpperSemianalytic.comp_measurable [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [MeasurableSpace α] [BorelSpace α] [MeasurableEq α] {f : α → β} (hf : UpperSemianalytic f)
    {g : γ → α} (hg : Measurable g) : UpperSemianalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage_of_measurable hg

/-- A lower semianalytic function composed with a Borel map from a Polish space is lower
semianalytic, when the equality of points of the intermediate space is a measurable relation (for
instance in a second-countable Hausdorff space). -/
lemma LowerSemianalytic.comp_measurable [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [MeasurableSpace α] [BorelSpace α] [MeasurableEq α] {f : α → β} (hf : LowerSemianalytic f)
    {g : γ → α} (hg : Measurable g) : LowerSemianalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage_of_measurable hg

end Def

/-! ### Borel functions -/

section Measurable

variable [LinearOrder β] [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
  [PolishSpace α] [MeasurableSpace α] [BorelSpace α]

/-- A Borel function on a Polish space is upper semianalytic. -/
lemma _root_.Measurable.upperSemianalytic [ClosedIicTopology β] {f : α → β} (hf : Measurable f) :
    UpperSemianalytic f :=
  fun _ ↦ (hf measurableSet_Ioi).analyticSet

/-- A Borel function on a Polish space is lower semianalytic. -/
lemma _root_.Measurable.lowerSemianalytic [ClosedIciTopology β] {f : α → β} (hf : Measurable f) :
    LowerSemianalytic f :=
  fun _ ↦ (hf measurableSet_Iio).analyticSet

end Measurable

/-! ### Lattice operations and suprema -/

section Lattice

variable [LinearOrder β] {f g : α → β}

/-- The maximum of two upper semianalytic functions is upper semianalytic. -/
lemma UpperSemianalytic.sup (hf : UpperSemianalytic f) (hg : UpperSemianalytic g) :
    UpperSemianalytic (f ⊔ g) := by
  intro c
  simpa only [Pi.sup_apply, lt_sup_iff, ofPred_or] using
    (hf.analyticSet c).union (hg.analyticSet c)

/-- The minimum of two upper semianalytic functions on a Hausdorff space is upper
semianalytic. -/
lemma UpperSemianalytic.inf [T2Space α] (hf : UpperSemianalytic f) (hg : UpperSemianalytic g) :
    UpperSemianalytic (f ⊓ g) := by
  intro c
  simpa only [Pi.inf_apply, lt_inf_iff, ofPred_and] using
    (hf.analyticSet c).inter (hg.analyticSet c)

/-- The minimum of two lower semianalytic functions is lower semianalytic. -/
lemma LowerSemianalytic.inf (hf : LowerSemianalytic f) (hg : LowerSemianalytic g) :
    LowerSemianalytic (f ⊓ g) := by
  intro c
  simpa only [Pi.inf_apply, inf_lt_iff, ofPred_or] using
    (hf.analyticSet c).union (hg.analyticSet c)

/-- The maximum of two lower semianalytic functions on a Hausdorff space is lower
semianalytic. -/
lemma LowerSemianalytic.sup [T2Space α] (hf : LowerSemianalytic f) (hg : LowerSemianalytic g) :
    LowerSemianalytic (f ⊔ g) := by
  intro c
  simpa only [Pi.sup_apply, sup_lt_iff, ofPred_and] using
    (hf.analyticSet c).inter (hg.analyticSet c)

end Lattice

section CompleteLattice

variable [CompleteLinearOrder β]

/-- A countable supremum of upper semianalytic functions is upper semianalytic. -/
lemma UpperSemianalytic.iSup [Countable ι] {f : ι → α → β}
    (hf : ∀ i, UpperSemianalytic (f i)) : UpperSemianalytic fun x ↦ ⨆ i, f i x := by
  intro c
  simpa only [lt_iSup_iff, ofPred_exists] using AnalyticSet.iUnion fun i ↦ (hf i).analyticSet c

/-- A countable infimum of lower semianalytic functions is lower semianalytic. -/
lemma LowerSemianalytic.iInf [Countable ι] {f : ι → α → β}
    (hf : ∀ i, LowerSemianalytic (f i)) : LowerSemianalytic fun x ↦ ⨅ i, f i x := by
  intro c
  simpa only [iInf_lt_iff, ofPred_exists] using AnalyticSet.iUnion fun i ↦ (hf i).analyticSet c

/-- The supremum over the second variable of an upper semianalytic function on a product is upper
semianalytic. -/
lemma UpperSemianalytic.iSup_right {f : α × γ → β} (hf : UpperSemianalytic f) :
    UpperSemianalytic fun x ↦ ⨆ y, f (x, y) := by
  intro c
  convert (hf.analyticSet c).image_fst using 1
  ext x
  simp [lt_iSup_iff]

/-- The supremum over an analytic set of parameters, in a Hausdorff space, of an upper
semianalytic function on a product is upper semianalytic [Cle26c, §2]. -/
lemma UpperSemianalytic.biSup_right [T2Space γ] {f : α × γ → β} (hf : UpperSemianalytic f)
    {C : Set γ} (hC : AnalyticSet C) : UpperSemianalytic fun x ↦ ⨆ y ∈ C, f (x, y) := by
  intro c
  convert ((hf.analyticSet c).inter_preimage continuous_snd hC).image_fst using 1
  ext x
  simp [lt_iSup_iff, and_comm]

/-- The infimum over the second variable of a lower semianalytic function on a product is lower
semianalytic. -/
lemma LowerSemianalytic.iInf_right {f : α × γ → β} (hf : LowerSemianalytic f) :
    LowerSemianalytic fun x ↦ ⨅ y, f (x, y) := by
  intro c
  convert (hf.analyticSet c).image_fst using 1
  ext x
  simp [iInf_lt_iff]

/-- The infimum over an analytic set of parameters, in a Hausdorff space, of a lower semianalytic
function on a product is lower semianalytic [Cle26c, §2]. -/
lemma LowerSemianalytic.biInf_right [T2Space γ] {f : α × γ → β} (hf : LowerSemianalytic f)
    {C : Set γ} (hC : AnalyticSet C) : LowerSemianalytic fun x ↦ ⨅ y ∈ C, f (x, y) := by
  intro c
  convert ((hf.analyticSet c).inter_preimage continuous_snd hC).image_fst using 1
  ext x
  simp [iInf_lt_iff, and_comm]

end CompleteLattice

/-! ### Comparison with a Borel function -/

section Dense

variable [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [DenselyOrdered β]
  [SeparableSpace β] [MeasurableSpace β] [OpensMeasurableSpace β] [MeasurableSpace α]
  [BorelSpace α] {f g : α → β}

/-- The set where a Borel function lies below an upper semianalytic one is analytic. -/
lemma UpperSemianalytic.analyticSet_lt (hf : UpperSemianalytic f) (hg : Measurable g) :
    AnalyticSet {x | g x < f x} := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense β
  have : Countable D := hDc.to_subtype
  have h : {x | g x < f x} = ⋃ d : D, {x | (d : β) < f x} ∩ {x | g x < d} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Subtype.exists, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨d, _, hd, hd'⟩ ↦ hd'.trans hd⟩
    obtain ⟨d, hd, hd'⟩ := hD.exists_between hx
    exact ⟨d, hd, hd'.2, hd'.1⟩
  rw [h]
  exact AnalyticSet.iUnion fun d ↦ (hf.analyticSet d).inter_measurableSet (hg measurableSet_Iio)

/-- The set where a Borel function lies above a lower semianalytic one is analytic. -/
lemma LowerSemianalytic.analyticSet_lt (hf : LowerSemianalytic f) (hg : Measurable g) :
    AnalyticSet {x | f x < g x} := by
  -- `OrderDual.toDual ∘ g` is `g`, measurable for the σ-algebra of `βᵒᵈ`, which is that of `β`
  simpa using (upperSemianalytic_toDual_comp_iff.2 hf).analyticSet_lt
    (g := OrderDual.toDual ∘ g) hg

end Dense

/-! ### Real and extended real functions -/

section Real

/-- The negation of an upper semianalytic function into a group whose addition is strictly
monotone on both sides is lower semianalytic. -/
lemma UpperSemianalytic.neg [AddGroup β] [LT β] [AddLeftStrictMono β]
    [AddRightStrictMono β] {f : α → β} (hf : UpperSemianalytic f) : LowerSemianalytic (-f) := by
  intro c
  simpa only [Pi.neg_apply, neg_lt] using hf.analyticSet (-c)

/-- The negation of a lower semianalytic function into a group whose addition is strictly
monotone on both sides is upper semianalytic. -/
lemma LowerSemianalytic.neg [AddGroup β] [LT β] [AddLeftStrictMono β]
    [AddRightStrictMono β] {f : α → β} (hf : LowerSemianalytic f) : UpperSemianalytic (-f) := by
  intro c
  simpa only [Pi.neg_apply, lt_neg] using hf.analyticSet (-c)

/-- The negation of an upper semianalytic extended real function is lower semianalytic. -/
lemma UpperSemianalytic.neg_ereal {f : α → EReal} (hf : UpperSemianalytic f) :
    LowerSemianalytic (-f) := by
  intro c
  simpa only [Pi.neg_apply, EReal.neg_lt_comm] using hf.analyticSet (-c)

/-- The negation of a lower semianalytic extended real function is upper semianalytic. -/
lemma LowerSemianalytic.neg_ereal {f : α → EReal} (hf : LowerSemianalytic f) :
    UpperSemianalytic (-f) := by
  intro c
  simpa only [Pi.neg_apply, EReal.lt_neg_comm] using hf.analyticSet (-c)

/-- A sum of upper semianalytic real functions on a Hausdorff space is upper semianalytic. -/
lemma UpperSemianalytic.add [T2Space α] {f g : α → ℝ} (hf : UpperSemianalytic f)
    (hg : UpperSemianalytic g) : UpperSemianalytic (f + g) := by
  intro c
  have h : {x | c < (f + g) x} = ⋃ q : ℚ, {x | (q : ℝ) < f x} ∩ {x | c - q < g x} := by
    ext x
    simp only [Pi.add_apply, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hq'⟩ ↦ by linarith⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show c - g x < f x by linarith)
    exact ⟨q, hq', by linarith⟩
  rw [h]
  exact AnalyticSet.iUnion fun q ↦ (hf.analyticSet q).inter (hg.analyticSet _)

/-- A sum of lower semianalytic real functions on a Hausdorff space is lower semianalytic. -/
lemma LowerSemianalytic.add [T2Space α] {f g : α → ℝ} (hf : LowerSemianalytic f)
    (hg : LowerSemianalytic g) : LowerSemianalytic (f + g) := by
  simpa [neg_add_rev, add_comm] using (hf.neg.add hg.neg).neg

/-- The product of an upper semianalytic real function by a nonnegative Borel function is upper
semianalytic. -/
lemma UpperSemianalytic.mul_left_of_nonneg [MeasurableSpace α] [BorelSpace α]
    {f w : α → ℝ} (hf : UpperSemianalytic f) (hw : Measurable w) (hw₀ : 0 ≤ w) :
    UpperSemianalytic fun x ↦ w x * f x := by
  intro c
  -- Where `w` vanishes the product is `0`, and the levels `-n` of `f` cover the space.
  have h : {x | c < w x * f x} = ({x | c / w x < f x} ∩ {x | 0 < w x}) ∪
      ⋃ n : ℕ, {x | -(n : ℝ) < f x} ∩ {x | w x = 0 ∧ c < 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion, exists_and_right]
    have hn : ∃ n : ℕ, -(n : ℝ) < f x := (exists_nat_gt (-f x)).imp fun _ ↦ neg_lt.1
    rcases (hw₀ x).lt_or_eq with hx | hx
    · rw [Pi.zero_apply] at hx
      rw [div_lt_iff₀' hx]
      simp [hx, hx.ne']
    · simp [← hx, hn]
  rw [h]
  exact ((hf.analyticSet_lt (by fun_prop)).inter_measurableSet (hw measurableSet_Ioi)).union <|
    AnalyticSet.iUnion fun n ↦ (hf.analyticSet _).inter_measurableSet <|
      (hw (measurableSet_singleton 0)).inter (MeasurableSet.const _)

/-- The product of a lower semianalytic real function by a nonnegative Borel function is lower
semianalytic. -/
lemma LowerSemianalytic.mul_left_of_nonneg [MeasurableSpace α] [BorelSpace α]
    {f w : α → ℝ} (hf : LowerSemianalytic f) (hw : Measurable w) (hw₀ : 0 ≤ w) :
    LowerSemianalytic fun x ↦ w x * f x := by
  simpa [Pi.neg_def] using (hf.neg.mul_left_of_nonneg hw hw₀).neg

/-- An extended real function is upper semianalytic as soon as its superlevel sets at real levels
are analytic, which is the definition of [Cle26c, §2]. -/
lemma upperSemianalytic_iff_forall_coe {f : α → EReal} :
    UpperSemianalytic f ↔ ∀ c : ℝ, AnalyticSet {x | (c : EReal) < f x} := by
  refine ⟨fun h c ↦ h.analyticSet c, fun h ↦ upperSemianalytic_iff.2 fun c ↦ ?_⟩
  induction c using EReal.rec with
  | bot =>
    have : {x | ⊥ < f x} = ⋃ n : ℕ, {x | ((-n : ℝ) : EReal) < f x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ (EReal.bot_lt_coe _).trans hn⟩
      induction hfx : f x using EReal.rec with
      | bot => simp [hfx] at hx
      | top => exact ⟨0, by simp⟩
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        exact ⟨n, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    rw [this]
    exact AnalyticSet.iUnion fun n ↦ h _
  | top => simpa using analyticSet_empty
  | coe c => exact h c

/-- An extended real function is lower semianalytic as soon as its sublevel sets at real levels
are analytic. -/
lemma lowerSemianalytic_iff_forall_coe {f : α → EReal} :
    LowerSemianalytic f ↔ ∀ c : ℝ, AnalyticSet {x | f x < (c : EReal)} := by
  refine ⟨fun h c ↦ h.analyticSet c, fun h ↦ ?_⟩
  have hneg : UpperSemianalytic (-f) := by
    refine upperSemianalytic_iff_forall_coe.2 fun c ↦ ?_
    simpa only [Pi.neg_apply, EReal.lt_neg_comm, EReal.coe_neg] using h (-c)
  simpa only [neg_neg] using hneg.neg_ereal

/-- A real function is upper semianalytic exactly when it is so as an extended real function. -/
@[simp] lemma upperSemianalytic_coe_real_ereal_iff {f : α → ℝ} :
    UpperSemianalytic (fun x ↦ (f x : EReal)) ↔ UpperSemianalytic f := by
  rw [upperSemianalytic_iff_forall_coe, upperSemianalytic_iff]
  simp only [EReal.coe_lt_coe_iff]

/-- A real function is lower semianalytic exactly when it is so as an extended real function. -/
@[simp] lemma lowerSemianalytic_coe_real_ereal_iff {f : α → ℝ} :
    LowerSemianalytic (fun x ↦ (f x : EReal)) ↔ LowerSemianalytic f := by
  rw [lowerSemianalytic_iff_forall_coe, lowerSemianalytic_iff]
  simp only [EReal.coe_lt_coe_iff]

end Real

/-! ### Functions with values in `[0, ∞]` -/

section ENNReal

open scoped ENNReal

variable {f g w : α → ℝ≥0∞}

/-- A sum of two upper semianalytic functions with values in `[0, ∞]`, on a Hausdorff space, is
upper semianalytic. -/
lemma UpperSemianalytic.add_ennreal [T2Space α] (hf : UpperSemianalytic f)
    (hg : UpperSemianalytic g) : UpperSemianalytic (f + g) := by
  intro c
  -- Either one of the two terms is above `c`, or `c - g x < q < f x` for some rational `q`.
  have h : {x | c < (f + g) x} = {x | c < f x} ∪ {x | c < g x} ∪
      ⋃ q : ℚ, {x | ENNReal.ofReal q < f x} ∩ {x | c - ENNReal.ofReal q < g x} := by
    ext x
    simp only [Pi.add_apply, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [or_iff_not_imp_left, not_or, not_lt, not_lt]
      rintro ⟨hfc, hgc⟩
      have hg_top : g x ≠ ∞ := fun h ↦ by simp [top_le_iff.1 (h ▸ hgc)] at hx
      obtain ⟨q, -, hq, hqf⟩ :=
        ENNReal.lt_iff_exists_rat_btwn.1 ((ENNReal.sub_lt_iff_lt_right hg_top hgc).2 hx)
      refine ⟨q, hqf, (ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top (hqf.le.trans hfc)).2 ?_⟩
      rw [add_comm]
      exact (ENNReal.sub_lt_iff_lt_right hg_top hgc).1 hq
    · rintro ((h | h) | ⟨q, hq, hq'⟩)
      · exact h.trans_le le_self_add
      · exact h.trans_le le_add_self
      · calc c ≤ ENNReal.ofReal q + (c - ENNReal.ofReal q) := le_add_tsub
          _ < f x + g x := ENNReal.add_lt_add hq hq'
  rw [h]
  exact ((hf.analyticSet c).union (hg.analyticSet c)).union <|
    AnalyticSet.iUnion fun q ↦ (hf.analyticSet _).inter (hg.analyticSet _)

/-- A sum of two lower semianalytic functions with values in `[0, ∞]`, on a Hausdorff space, is
lower semianalytic. -/
lemma LowerSemianalytic.add_ennreal [T2Space α] (hf : LowerSemianalytic f)
    (hg : LowerSemianalytic g) : LowerSemianalytic (f + g) := by
  intro c
  have h : {x | (f + g) x < c} =
      ⋃ q : ℚ, {x | f x < ENNReal.ofReal q} ∩ {x | g x < c - ENNReal.ofReal q} := by
    ext x
    simp only [Pi.add_apply, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hq'⟩ ↦ ?_⟩
    · obtain ⟨q, -, hfq, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_tsub_iff_right.2 hx)
      exact ⟨q, hfq, lt_tsub_comm.1 hq⟩
    · exact (add_le_add_left hq.le _).trans_lt (lt_tsub_iff_left.1 hq')
  rw [h]
  exact AnalyticSet.iUnion fun q ↦ (hf.analyticSet _).inter (hg.analyticSet _)

/-- A finite sum of upper semianalytic functions with values in `[0, ∞]`, on a Hausdorff space, is
upper semianalytic. -/
lemma UpperSemianalytic.finsetSum_ennreal [T2Space α] {s : Finset ι} {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, UpperSemianalytic (f i)) : UpperSemianalytic (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ .add_ennreal) (fun c ↦ by simpa using analyticSet_empty) hf

/-- A finite sum of lower semianalytic functions with values in `[0, ∞]`, on a Polish space, is
lower semianalytic. -/
lemma LowerSemianalytic.finsetSum_ennreal [PolishSpace α] {s : Finset ι} {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, LowerSemianalytic (f i)) : LowerSemianalytic (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ .add_ennreal) (lowerSemianalytic_const 0) hf

/-- The product of an upper semianalytic function with values in `[0, ∞]` by a Borel one is upper
semianalytic. -/
lemma UpperSemianalytic.mul_left_ennreal [MeasurableSpace α] [BorelSpace α]
    (hf : UpperSemianalytic f) (hw : Measurable w) : UpperSemianalytic fun x ↦ w x * f x := by
  intro c
  rcases eq_or_ne c ∞ with rfl | hc
  · simpa using analyticSet_empty
  have h : {x | c < w x * f x} = {x | c / w x < f x} ∩ {x | 0 < w x} := by
    ext x
    rcases eq_or_ne (w x) 0 with hx | hx
    · simp [hx]
    · simp [pos_iff_ne_zero, hx, ENNReal.div_lt_iff (.inl hx) (.inr hc), mul_comm]
  rw [h]
  exact (hf.analyticSet_lt (by fun_prop)).inter_measurableSet (hw measurableSet_Ioi)

/-- The product of a lower semianalytic function with values in `[0, ∞]`, on a Polish space, by a
Borel one is lower semianalytic. -/
lemma LowerSemianalytic.mul_left_ennreal [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    (hf : LowerSemianalytic f) (hw : Measurable w) : LowerSemianalytic fun x ↦ w x * f x := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using analyticSet_empty
  -- The product is `0` where one of the factors vanishes.
  have h : {x | w x * f x < c} =
      {x | w x = 0} ∪ {x | f x < c / w x} ∪ ⋂ n : ℕ, {x | f x < (n : ℝ≥0∞)⁻¹} := by
    ext x
    have hf₀ : (∀ n : ℕ, f x < (n : ℝ≥0∞)⁻¹) ↔ f x = 0 :=
      ⟨fun h ↦ by_contra fun h₀ ↦ (ENNReal.exists_inv_nat_lt h₀).elim fun n hn ↦ hn.not_gt (h n),
        fun h ↦ by simp [h]⟩
    simp only [mem_ofPred_eq, mem_union, mem_iInter, hf₀]
    rcases eq_or_ne (w x) 0 with hx | hx
    · simp [hx, pos_iff_ne_zero, hc]
    rcases eq_or_ne (f x) 0 with hx' | hx'
    · simp [hx', pos_iff_ne_zero, hc]
    · simp [hx, hx', ENNReal.lt_div_iff_mul_lt (.inl hx) (.inr hx'), mul_comm (w x)]
  rw [h]
  exact ((hw (measurableSet_singleton 0)).analyticSet.union
    (hf.analyticSet_lt (by fun_prop))).union (.iInter fun n ↦ hf.analyticSet _)

end ENNReal

/-! ### The analytic sandwich -/

section Sandwich

variable [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- Let `P q` and `N q`, for rational `q`, be analytic sets, `P q` disjoint from `N q` and `N`
monotone. Then some Borel function `F` into `EReal` is at least `q` on `P q` and at most `q` on
`N q`. -/
lemma exists_measurable_ereal_rat_le_le_of_analyticSet {P N : ℚ → Set α}
    (hP : ∀ q, AnalyticSet (P q)) (hN : ∀ q, AnalyticSet (N q))
    (hPN : ∀ q, Disjoint (P q) (N q)) (hN_mono : Monotone N) :
    ∃ F : α → EReal, Measurable F ∧ (∀ q, ∀ x ∈ P q, ((q : ℝ) : EReal) ≤ F x) ∧
      ∀ q, ∀ x ∈ N q, F x ≤ ((q : ℝ) : EReal) := by
  -- By Lusin's separation theorem, `P q` lies in a Borel set `B q` disjoint from `N q`; `F x` is
  -- the supremum of the `q` with `x ∈ B q`.
  choose B hPB hNB hB using fun q ↦ (hP q).measurablySeparable (hN q) (hPN q)
  classical
  refine ⟨fun x ↦ ⨆ q : ℚ, if x ∈ B q then ((q : ℝ) : EReal) else ⊥, ?_, ?_, ?_⟩
  · exact Measurable.iSup fun q ↦ Measurable.ite (hB q) measurable_const measurable_const
  · intro q x hx
    exact le_iSup_of_le q (by simp [hPB q hx])
  · intro r x hx
    refine iSup_le fun q ↦ ?_
    split_ifs with hq
    · refine EReal.coe_le_coe_iff.2 (Rat.cast_le.2 ?_)
      by_contra! hrq
      exact (hNB q).ne_of_mem (hN_mono hrq.le hx) hq rfl
    · exact bot_le

/-- **Analytic sandwich** [Cle26c, Lemma 1], for extended real functions on a Hausdorff space:
between an upper semianalytic function and a larger lower semianalytic one lies a Borel
function. -/
lemma UpperSemianalytic.exists_measurable_between_ereal {u l : α → EReal}
    (hu : UpperSemianalytic u) (hl : LowerSemianalytic l) (hul : u ≤ l) :
    ∃ f : α → EReal, Measurable f ∧ u ≤ f ∧ f ≤ l := by
  obtain ⟨F, hF, hPF, hNF⟩ := exists_measurable_ereal_rat_le_le_of_analyticSet
    (P := fun q : ℚ ↦ {x | ((q : ℝ) : EReal) < u x}) (N := fun q : ℚ ↦ {x | l x < (q : ℝ)})
    (fun q ↦ hu.analyticSet _) (fun q ↦ hl.analyticSet _)
    (fun q ↦ disjoint_left.2 fun x hx hx' ↦ (hx.trans_le (hul x)).not_gt hx')
    (fun q r hqr x (hx : l x < _) ↦ hx.trans_le (EReal.coe_le_coe_iff.2 (Rat.cast_le.2 hqr)))
  refine ⟨F, hF, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := EReal.lt_iff_exists_rat_btwn.1 h
    exact (hPF q x hq').not_gt hq
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := EReal.lt_iff_exists_rat_btwn.1 h
    exact (hNF q x hq).not_gt hq'

/-- **Analytic sandwich** [Cle26c, Lemma 1], on a Hausdorff space: between an upper semianalytic
real function and a larger lower semianalytic one lies a Borel function. This extends
[Cle25, Proposition 4]. -/
lemma UpperSemianalytic.exists_measurable_between {u l : α → ℝ} (hu : UpperSemianalytic u)
    (hl : LowerSemianalytic l) (hul : u ≤ l) :
    ∃ f : α → ℝ, Measurable f ∧ u ≤ f ∧ f ≤ l := by
  obtain ⟨F, hF, huF, hFl⟩ :=
    (upperSemianalytic_coe_real_ereal_iff.2 hu).exists_measurable_between_ereal
      (lowerSemianalytic_coe_real_ereal_iff.2 hl) fun x ↦ EReal.coe_le_coe_iff.2 (hul x)
  -- `F` lies between two real functions, so it is finite.
  have hF_coe (x : α) : ((F x).toReal : EReal) = F x :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hFl x))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (huF x))
  refine ⟨fun x ↦ (F x).toReal, hF.ereal_toReal, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [← EReal.coe_le_coe_iff, hF_coe] using huF x
  · simpa only [← EReal.coe_le_coe_iff, hF_coe] using hFl x

/-- An extended real function on a Hausdorff space that is both upper and lower semianalytic is
Borel. -/
lemma UpperSemianalytic.measurable_of_lowerSemianalytic_ereal {f : α → EReal}
    (hu : UpperSemianalytic f) (hl : LowerSemianalytic f) : Measurable f := by
  obtain ⟨g, hg, hfg, hgf⟩ := hu.exists_measurable_between_ereal hl le_rfl
  rwa [le_antisymm hgf hfg] at hg

/-- A real function on a Hausdorff space that is both upper and lower semianalytic is Borel, the
functional form of Souslin's theorem [Cle26c, §3]. -/
lemma UpperSemianalytic.measurable_of_lowerSemianalytic {f : α → ℝ} (hu : UpperSemianalytic f)
    (hl : LowerSemianalytic f) : Measurable f := by
  simpa using ((upperSemianalytic_coe_real_ereal_iff.2 hu).measurable_of_lowerSemianalytic_ereal
    (lowerSemianalytic_coe_real_ereal_iff.2 hl)).ereal_toReal

end Sandwich

end MeasureTheory
