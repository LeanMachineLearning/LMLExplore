/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Semi-analytic functions and the analytic sandwich

A function `f : α → β` from a topological space to an order is *upper semi-analytic* if each of
its strict superlevel sets `{x | c < f x}` is analytic (`MeasureTheory.AnalyticSet`), and *lower
semi-analytic* if each strict sublevel set `{x | f x < c}` is [Cle26c, §2]. Borel functions on a
Polish space are both, and the classes are closed under the operations of dynamic programming:
countable suprema, suprema over an analytic set of parameters, precomposition by Borel maps. This
file defines them, gives that API, and proves the analytic sandwich [Cle26c, Lemma 1]: between an
upper semi-analytic function and a larger lower semi-analytic one lies a Borel function. With
`u = l`, a function that is both upper and lower semi-analytic is Borel, the functional form of
Souslin's theorem. The sandwich is the tool by which Borel selections are made from envelopes of
dynamic programming, whose values are in general only upper semi-analytic.

Two facts on analytic sets come first: the image of an analytic set under a Borel map into a
second-countable space is analytic, and so is its preimage under a Borel map from a Polish space
into a space where equality is a measurable relation (`MeasurableEq`).

## Main definitions

* `MeasureTheory.UpperSemiAnalytic f`: every `{x | c < f x}` is analytic.
* `MeasureTheory.LowerSemiAnalytic f`: every `{x | f x < c}` is analytic.

## Main statements

* `MeasureTheory.AnalyticSet.image_of_measurable`,
  `MeasureTheory.AnalyticSet.preimage_of_measurable`: Borel images and preimages of analytic sets
  are analytic.
* `Measurable.upperSemiAnalytic`, `Measurable.lowerSemiAnalytic`: Borel functions on a Polish space
  are semi-analytic.
* `MeasureTheory.UpperSemiAnalytic.iSup`, `MeasureTheory.UpperSemiAnalytic.biSup_right`: countable
  suprema, and suprema over an analytic set of parameters, of upper semi-analytic functions are
  upper semi-analytic.
* `MeasureTheory.UpperSemiAnalytic.analyticSet_lt`: `{x | g x < f x}` is analytic for `f` upper
  semi-analytic and `g` Borel.
* `MeasureTheory.exists_measurable_rat_le_le_of_analyticSet`: a Borel function at least `q` on
  analytic sets `P q` and at most `q` on disjoint analytic sets `N q`, for rational `q`.
* `MeasureTheory.UpperSemiAnalytic.exists_measurable_between`,
  `MeasureTheory.UpperSemiAnalytic.exists_measurable_between_ereal`: [Cle26c, Lemma 1], the
  analytic sandwich, for real and extended real functions; it extends [Cle25, Proposition 4].
* `MeasureTheory.UpperSemiAnalytic.measurable_of_lowerSemiAnalytic`: a real function both upper
  and lower semi-analytic is Borel.

## Implementation notes

The levels `c` range over the whole codomain. For `EReal` this is equivalent to asking it for real
levels only (`MeasureTheory.upperSemiAnalytic_iff_forall_coe`), as [Cle26c] does. The sandwich is
proved directly from Lusin's separation theorem at each rational level, without the successive
reductions of [Cle26c] to indicator, simple and bounded functions.

This file is adapted from `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` in
the formalization of [Cle25] in the paper project `RemyDegenne/Clerico2025Optimality`, at commit
`adeeeff5ab6867d52212768a32732f391a2a4992` (Apache 2.0).

## References

* [Cle25] E. Clerico, *On the optimality of coin-betting for mean estimation*,
  arXiv:2412.02640v4.
* [Cle26c] E. Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973v2.
-/

public section

open Set Filter Topology TopologicalSpace

namespace MeasureTheory

variable {α β γ ι : Type*} [TopologicalSpace α] [TopologicalSpace γ]

/-! ### Borel images and preimages of analytic sets -/

/-- The image of an analytic set under a Borel map into a second-countable space is analytic. -/
lemma AnalyticSet.image_of_measurable [MeasurableSpace α] [BorelSpace α]
    [MeasurableSpace γ] [OpensMeasurableSpace γ] [SecondCountableTopology γ] {s : Set α}
    (hs : AnalyticSet s) {g : α → γ} (hg : Measurable g) : AnalyticSet (g '' s) := by
  obtain ⟨δ, _, _, h, hh, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  borelize δ
  rw [← range_comp, ← image_univ]
  exact MeasurableSet.univ.analyticSet_image (hg.comp hh.measurable)

/-- The preimage of an analytic set under a Borel map from a Polish space is analytic, when the
equality of points of the codomain is a measurable relation (for instance in a second-countable
Hausdorff space). -/
lemma AnalyticSet.preimage_of_measurable [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [MeasurableSpace α] [BorelSpace α] [MeasurableEq α] {s : Set α} (hs : AnalyticSet s)
    {g : γ → α} (hg : Measurable g) : AnalyticSet (g ⁻¹' s) := by
  obtain ⟨δ, _, _, h, hh, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  borelize δ
  have hE : MeasurableSet {p : γ × δ | g p.1 = h p.2} :=
    measurableSet_eq_fun (hg.comp measurable_fst) (hh.measurable.comp measurable_snd)
  convert hE.analyticSet_image measurable_fst using 1
  ext z
  simp [eq_comm]

/-! ### Definitions -/

section Def

variable [LT β]

/-- A function is *upper semi-analytic* if each of its strict superlevel sets `{x | c < f x}` is
analytic [Cle26c, §2]. -/
def UpperSemiAnalytic (f : α → β) : Prop :=
  ∀ c, AnalyticSet {x | c < f x}

/-- A function is *lower semi-analytic* if each of its strict sublevel sets `{x | f x < c}` is
analytic [Cle26c, §2]. -/
def LowerSemiAnalytic (f : α → β) : Prop :=
  ∀ c, AnalyticSet {x | f x < c}

/-- A function is upper semi-analytic exactly when each of its strict superlevel sets is
analytic. -/
lemma upperSemiAnalytic_iff {f : α → β} :
    UpperSemiAnalytic f ↔ ∀ c, AnalyticSet {x | c < f x} :=
  Iff.rfl

/-- A function is lower semi-analytic exactly when each of its strict sublevel sets is analytic. -/
lemma lowerSemiAnalytic_iff {f : α → β} :
    LowerSemiAnalytic f ↔ ∀ c, AnalyticSet {x | f x < c} :=
  Iff.rfl

/-- Each strict superlevel set of an upper semi-analytic function is analytic. -/
lemma UpperSemiAnalytic.analyticSet {f : α → β} (hf : UpperSemiAnalytic f) (c : β) :
    AnalyticSet {x | c < f x} :=
  upperSemiAnalytic_iff.1 hf c

/-- Each strict sublevel set of a lower semi-analytic function is analytic. -/
lemma LowerSemiAnalytic.analyticSet {f : α → β} (hf : LowerSemiAnalytic f) (c : β) :
    AnalyticSet {x | f x < c} :=
  lowerSemiAnalytic_iff.1 hf c

/-- Upper semi-analytic functions are the lower semi-analytic functions into the order dual. -/
lemma lowerSemiAnalytic_toDual_comp_iff {f : α → β} :
    LowerSemiAnalytic (OrderDual.toDual ∘ f) ↔ UpperSemiAnalytic f := by
  simp [upperSemiAnalytic_iff, lowerSemiAnalytic_iff, OrderDual.forall]

/-- Lower semi-analytic functions are the upper semi-analytic functions into the order dual. -/
lemma upperSemiAnalytic_toDual_comp_iff {f : α → β} :
    UpperSemiAnalytic (OrderDual.toDual ∘ f) ↔ LowerSemiAnalytic f := by
  simp [upperSemiAnalytic_iff, lowerSemiAnalytic_iff, OrderDual.forall]

/-- A constant function on a Polish space is upper semi-analytic. -/
lemma upperSemiAnalytic_const [PolishSpace α] (b : β) : UpperSemiAnalytic fun _ : α ↦ b := by
  refine upperSemiAnalytic_iff.2 fun c ↦ ?_
  by_cases h : c < b
  · simpa [h] using isClosed_univ.analyticSet
  · simpa [h] using analyticSet_empty

/-- A constant function on a Polish space is lower semi-analytic. -/
lemma lowerSemiAnalytic_const [PolishSpace α] (b : β) : LowerSemiAnalytic fun _ : α ↦ b :=
  upperSemiAnalytic_toDual_comp_iff.1 (upperSemiAnalytic_const (OrderDual.toDual b))

/-- An upper semi-analytic function on a Hausdorff space composed with a continuous map from a
Polish space is upper semi-analytic. -/
lemma UpperSemiAnalytic.comp_continuous [PolishSpace γ] [T2Space α] {f : α → β}
    (hf : UpperSemiAnalytic f) {g : γ → α} (hg : Continuous g) : UpperSemiAnalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage hg

/-- A lower semi-analytic function on a Hausdorff space composed with a continuous map from a
Polish space is lower semi-analytic. -/
lemma LowerSemiAnalytic.comp_continuous [PolishSpace γ] [T2Space α] {f : α → β}
    (hf : LowerSemiAnalytic f) {g : γ → α} (hg : Continuous g) : LowerSemiAnalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage hg

/-- An upper semi-analytic function composed with a Borel map from a Polish space is upper
semi-analytic, when the equality of points of the intermediate space is a measurable relation (for
instance in a second-countable Hausdorff space). -/
lemma UpperSemiAnalytic.comp_measurable [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [MeasurableSpace α] [BorelSpace α] [MeasurableEq α] {f : α → β} (hf : UpperSemiAnalytic f)
    {g : γ → α} (hg : Measurable g) : UpperSemiAnalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage_of_measurable hg

/-- A lower semi-analytic function composed with a Borel map from a Polish space is lower
semi-analytic, when the equality of points of the intermediate space is a measurable relation (for
instance in a second-countable Hausdorff space). -/
lemma LowerSemiAnalytic.comp_measurable [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [MeasurableSpace α] [BorelSpace α] [MeasurableEq α] {f : α → β} (hf : LowerSemiAnalytic f)
    {g : γ → α} (hg : Measurable g) : LowerSemiAnalytic (f ∘ g) :=
  fun c ↦ (hf.analyticSet c).preimage_of_measurable hg

end Def

/-! ### Borel functions -/

section Measurable

variable [LinearOrder β] [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
  [PolishSpace α] [MeasurableSpace α] [BorelSpace α]

/-- A Borel function on a Polish space is upper semi-analytic. -/
lemma _root_.Measurable.upperSemiAnalytic [ClosedIicTopology β] {f : α → β} (hf : Measurable f) :
    UpperSemiAnalytic f :=
  fun _ ↦ (hf measurableSet_Ioi).analyticSet

/-- A Borel function on a Polish space is lower semi-analytic. -/
lemma _root_.Measurable.lowerSemiAnalytic [ClosedIciTopology β] {f : α → β} (hf : Measurable f) :
    LowerSemiAnalytic f :=
  fun _ ↦ (hf measurableSet_Iio).analyticSet

end Measurable

/-! ### Lattice operations and suprema -/

section Lattice

variable [LinearOrder β] {f g : α → β}

/-- The maximum of two upper semi-analytic functions is upper semi-analytic. -/
lemma UpperSemiAnalytic.sup (hf : UpperSemiAnalytic f) (hg : UpperSemiAnalytic g) :
    UpperSemiAnalytic (f ⊔ g) := by
  intro c
  simpa only [Pi.sup_apply, lt_sup_iff, ofPred_or] using
    (hf.analyticSet c).union (hg.analyticSet c)

/-- The minimum of two upper semi-analytic functions on a Hausdorff space is upper
semi-analytic. -/
lemma UpperSemiAnalytic.inf [T2Space α] (hf : UpperSemiAnalytic f) (hg : UpperSemiAnalytic g) :
    UpperSemiAnalytic (f ⊓ g) := by
  intro c
  simpa only [Pi.inf_apply, lt_inf_iff, ofPred_and] using
    (hf.analyticSet c).inter (hg.analyticSet c)

/-- The minimum of two lower semi-analytic functions is lower semi-analytic. -/
lemma LowerSemiAnalytic.inf (hf : LowerSemiAnalytic f) (hg : LowerSemiAnalytic g) :
    LowerSemiAnalytic (f ⊓ g) := by
  intro c
  simpa only [Pi.inf_apply, inf_lt_iff, ofPred_or] using
    (hf.analyticSet c).union (hg.analyticSet c)

/-- The maximum of two lower semi-analytic functions on a Hausdorff space is lower
semi-analytic. -/
lemma LowerSemiAnalytic.sup [T2Space α] (hf : LowerSemiAnalytic f) (hg : LowerSemiAnalytic g) :
    LowerSemiAnalytic (f ⊔ g) := by
  intro c
  simpa only [Pi.sup_apply, sup_lt_iff, ofPred_and] using
    (hf.analyticSet c).inter (hg.analyticSet c)

end Lattice

section CompleteLattice

variable [CompleteLinearOrder β]

/-- A countable supremum of upper semi-analytic functions is upper semi-analytic. -/
lemma UpperSemiAnalytic.iSup [Countable ι] {f : ι → α → β}
    (hf : ∀ i, UpperSemiAnalytic (f i)) : UpperSemiAnalytic fun x ↦ ⨆ i, f i x := by
  intro c
  simpa only [lt_iSup_iff, ofPred_exists] using AnalyticSet.iUnion fun i ↦ (hf i).analyticSet c

/-- A countable infimum of lower semi-analytic functions is lower semi-analytic. -/
lemma LowerSemiAnalytic.iInf [Countable ι] {f : ι → α → β}
    (hf : ∀ i, LowerSemiAnalytic (f i)) : LowerSemiAnalytic fun x ↦ ⨅ i, f i x := by
  intro c
  simpa only [iInf_lt_iff, ofPred_exists] using AnalyticSet.iUnion fun i ↦ (hf i).analyticSet c

/-- The supremum over the second variable of an upper semi-analytic function on a product is upper
semi-analytic. -/
lemma UpperSemiAnalytic.iSup_right {f : α × γ → β} (hf : UpperSemiAnalytic f) :
    UpperSemiAnalytic fun x ↦ ⨆ y, f (x, y) := by
  intro c
  convert (hf.analyticSet c).image_fst using 1
  ext x
  simp [lt_iSup_iff]

/-- The supremum over an analytic set of parameters, in a Hausdorff space, of an upper
semi-analytic function on a product is upper semi-analytic [Cle26c, §2]. -/
lemma UpperSemiAnalytic.biSup_right [T2Space γ] {f : α × γ → β} (hf : UpperSemiAnalytic f)
    {C : Set γ} (hC : AnalyticSet C) : UpperSemiAnalytic fun x ↦ ⨆ y ∈ C, f (x, y) := by
  intro c
  convert ((hf.analyticSet c).inter_preimage continuous_snd hC).image_fst using 1
  ext x
  simp [lt_iSup_iff, and_comm]

/-- The infimum over the second variable of a lower semi-analytic function on a product is lower
semi-analytic. -/
lemma LowerSemiAnalytic.iInf_right {f : α × γ → β} (hf : LowerSemiAnalytic f) :
    LowerSemiAnalytic fun x ↦ ⨅ y, f (x, y) := by
  intro c
  convert (hf.analyticSet c).image_fst using 1
  ext x
  simp [iInf_lt_iff]

/-- The infimum over an analytic set of parameters, in a Hausdorff space, of a lower semi-analytic
function on a product is lower semi-analytic [Cle26c, §2]. -/
lemma LowerSemiAnalytic.biInf_right [T2Space γ] {f : α × γ → β} (hf : LowerSemiAnalytic f)
    {C : Set γ} (hC : AnalyticSet C) : LowerSemiAnalytic fun x ↦ ⨅ y ∈ C, f (x, y) := by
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

/-- The set where a Borel function lies below an upper semi-analytic one is analytic. -/
lemma UpperSemiAnalytic.analyticSet_lt (hf : UpperSemiAnalytic f) (hg : Measurable g) :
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

/-- The set where a Borel function lies above a lower semi-analytic one is analytic. -/
lemma LowerSemiAnalytic.analyticSet_lt (hf : LowerSemiAnalytic f) (hg : Measurable g) :
    AnalyticSet {x | f x < g x} := by
  -- `OrderDual.toDual ∘ g` is `g`, measurable for the σ-algebra of `βᵒᵈ`, which is that of `β`
  simpa using (upperSemiAnalytic_toDual_comp_iff.2 hf).analyticSet_lt
    (g := OrderDual.toDual ∘ g) hg

end Dense

/-! ### Real and extended real functions -/

section Real

/-- The negation of an upper semi-analytic function into an ordered group is lower
semi-analytic. -/
lemma UpperSemiAnalytic.neg [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] {f : α → β}
    (hf : UpperSemiAnalytic f) : LowerSemiAnalytic (-f) := by
  intro c
  simpa only [Pi.neg_apply, neg_lt] using hf.analyticSet (-c)

/-- The negation of a lower semi-analytic function into an ordered group is upper
semi-analytic. -/
lemma LowerSemiAnalytic.neg [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] {f : α → β}
    (hf : LowerSemiAnalytic f) : UpperSemiAnalytic (-f) := by
  intro c
  simpa only [Pi.neg_apply, lt_neg] using hf.analyticSet (-c)

/-- A sum of upper semi-analytic real functions on a Hausdorff space is upper semi-analytic. -/
lemma UpperSemiAnalytic.add [T2Space α] {f g : α → ℝ} (hf : UpperSemiAnalytic f)
    (hg : UpperSemiAnalytic g) : UpperSemiAnalytic (f + g) := by
  intro c
  have h : {x | c < (f + g) x} = ⋃ q : ℚ, {x | (q : ℝ) < f x} ∩ {x | c - q < g x} := by
    ext x
    simp only [Pi.add_apply, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hq'⟩ ↦ by linarith⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show c - g x < f x by linarith)
    exact ⟨q, hq', by linarith⟩
  rw [h]
  exact AnalyticSet.iUnion fun q ↦ (hf.analyticSet q).inter (hg.analyticSet _)

/-- A sum of lower semi-analytic real functions on a Hausdorff space is lower semi-analytic. -/
lemma LowerSemiAnalytic.add [T2Space α] {f g : α → ℝ} (hf : LowerSemiAnalytic f)
    (hg : LowerSemiAnalytic g) : LowerSemiAnalytic (f + g) := by
  simpa [neg_add_rev, add_comm] using (hf.neg.add hg.neg).neg

/-- The product of an upper semi-analytic real function by a nonnegative Borel function on a Polish
space is upper semi-analytic. -/
lemma UpperSemiAnalytic.mul_left_of_nonneg [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    {f w : α → ℝ} (hf : UpperSemiAnalytic f) (hw : Measurable w) (hw₀ : 0 ≤ w) :
    UpperSemiAnalytic fun x ↦ w x * f x := by
  intro c
  have h : {x | c < w x * f x} =
      ({x | c / w x < f x} ∩ {x | 0 < w x}) ∪ {x | w x = 0 ∧ c < 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
    rcases (hw₀ x).lt_or_eq with hx | hx
    · rw [Pi.zero_apply] at hx
      rw [div_lt_iff₀' hx]
      simp [hx, hx.ne']
    · simp [← hx]
  rw [h]
  refine (((hf.analyticSet_lt (by fun_prop)).inter_measurableSet
    (hw measurableSet_Ioi))).union (MeasurableSet.analyticSet ?_)
  exact (hw (measurableSet_singleton 0)).inter (MeasurableSet.const _)

/-- The product of a lower semi-analytic real function by a nonnegative Borel function on a Polish
space is lower semi-analytic. -/
lemma LowerSemiAnalytic.mul_left_of_nonneg [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    {f w : α → ℝ} (hf : LowerSemiAnalytic f) (hw : Measurable w) (hw₀ : 0 ≤ w) :
    LowerSemiAnalytic fun x ↦ w x * f x := by
  simpa [Pi.neg_def] using (hf.neg.mul_left_of_nonneg hw hw₀).neg

/-- An extended real function is upper semi-analytic as soon as its superlevel sets at real levels
are analytic, which is the definition of [Cle26c, §2]. -/
lemma upperSemiAnalytic_iff_forall_coe {f : α → EReal} :
    UpperSemiAnalytic f ↔ ∀ c : ℝ, AnalyticSet {x | (c : EReal) < f x} := by
  refine ⟨fun h c ↦ h.analyticSet c, fun h ↦ upperSemiAnalytic_iff.2 fun c ↦ ?_⟩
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

/-- An extended real function is lower semi-analytic as soon as its sublevel sets at real levels
are analytic. -/
lemma lowerSemiAnalytic_iff_forall_coe {f : α → EReal} :
    LowerSemiAnalytic f ↔ ∀ c : ℝ, AnalyticSet {x | f x < (c : EReal)} := by
  refine ⟨fun h c ↦ h.analyticSet c, fun h ↦ lowerSemiAnalytic_iff.2 fun c ↦ ?_⟩
  have hneg : UpperSemiAnalytic fun x ↦ -f x := by
    refine upperSemiAnalytic_iff_forall_coe.2 fun d ↦ ?_
    have : {x | (d : EReal) < -f x} = {x | f x < ((-d : ℝ) : EReal)} := by
      ext x
      rw [EReal.coe_neg]
      exact EReal.lt_neg_comm
    rw [this]
    exact h (-d)
  convert hneg.analyticSet (-c) using 2
  ext x
  exact EReal.neg_lt_neg_iff.symm

/-- A real function is upper semi-analytic exactly when it is so as an extended real function. -/
@[simp] lemma upperSemiAnalytic_coe_ereal_iff {f : α → ℝ} :
    UpperSemiAnalytic (fun x ↦ (f x : EReal)) ↔ UpperSemiAnalytic f := by
  rw [upperSemiAnalytic_iff_forall_coe, upperSemiAnalytic_iff]
  simp only [EReal.coe_lt_coe_iff]

/-- A real function is lower semi-analytic exactly when it is so as an extended real function. -/
@[simp] lemma lowerSemiAnalytic_coe_ereal_iff {f : α → ℝ} :
    LowerSemiAnalytic (fun x ↦ (f x : EReal)) ↔ LowerSemiAnalytic f := by
  rw [lowerSemiAnalytic_iff_forall_coe, lowerSemiAnalytic_iff]
  simp only [EReal.coe_lt_coe_iff]

end Real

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

/-- Let `P q` and `N q`, for rational `q`, be analytic sets, `P q` disjoint from `N q` and `N`
monotone, such that every point lies in some `P q` and in some `N q`. Then some Borel real
function `f` is at least `q` on `P q` and at most `q` on `N q`. -/
lemma exists_measurable_rat_le_le_of_analyticSet {P N : ℚ → Set α}
    (hP : ∀ q, AnalyticSet (P q)) (hN : ∀ q, AnalyticSet (N q))
    (hPN : ∀ q, Disjoint (P q) (N q)) (hN_mono : Monotone N) (hP_ex : ∀ x, ∃ q, x ∈ P q)
    (hN_ex : ∀ x, ∃ q, x ∈ N q) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ q, ∀ x ∈ P q, (q : ℝ) ≤ f x) ∧ ∀ q, ∀ x ∈ N q, f x ≤ q := by
  obtain ⟨F, hF, hPF, hNF⟩ := exists_measurable_ereal_rat_le_le_of_analyticSet hP hN hPN hN_mono
  have hfin : ∀ x, F x ≠ ⊥ ∧ F x ≠ ⊤ := fun x ↦ by
    obtain ⟨q, hq⟩ := hP_ex x
    obtain ⟨r, hr⟩ := hN_ex x
    exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hPF q x hq),
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hNF r x hr)⟩
  refine ⟨fun x ↦ (F x).toReal, hF.ereal_toReal, fun q x hx ↦ ?_, fun q x hx ↦ ?_⟩
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hfin x).2 (hfin x).1]
    exact hPF q x hx
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hfin x).2 (hfin x).1]
    exact hNF q x hx

/-- **Analytic sandwich** [Cle26c, Lemma 1], for extended real functions on a Hausdorff space:
between an upper semi-analytic function and a larger lower semi-analytic one lies a Borel
function. -/
lemma UpperSemiAnalytic.exists_measurable_between_ereal {u l : α → EReal}
    (hu : UpperSemiAnalytic u) (hl : LowerSemiAnalytic l) (hul : u ≤ l) :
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

/-- **Analytic sandwich** [Cle26c, Lemma 1], on a Hausdorff space: between an upper semi-analytic
real function and a larger lower semi-analytic one lies a Borel function. This extends
[Cle25, Proposition 4]. -/
lemma UpperSemiAnalytic.exists_measurable_between {u l : α → ℝ} (hu : UpperSemiAnalytic u)
    (hl : LowerSemiAnalytic l) (hul : u ≤ l) :
    ∃ f : α → ℝ, Measurable f ∧ u ≤ f ∧ f ≤ l := by
  obtain ⟨f, hf, hPf, hNf⟩ := exists_measurable_rat_le_le_of_analyticSet
    (P := fun q : ℚ ↦ {x | (q : ℝ) < u x}) (N := fun q : ℚ ↦ {x | l x < q})
    (fun q ↦ hu.analyticSet _) (fun q ↦ hl.analyticSet _)
    (fun q ↦ disjoint_left.2 fun x hx hx' ↦ (hx.trans_le (hul x)).not_gt hx')
    (fun q r hqr x (hx : l x < _) ↦ hx.trans_le (Rat.cast_le.2 hqr))
    (fun x ↦ (exists_rat_lt (u x)).imp fun _ h ↦ h) (fun x ↦ exists_rat_gt (l x))
  refine ⟨f, hf, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact (hPf q x hq').not_gt hq
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact (hNf q x hq).not_gt hq'

/-- An extended real function on a Hausdorff space that is both upper and lower semi-analytic is
Borel. -/
lemma UpperSemiAnalytic.measurable_of_lowerSemiAnalytic_ereal {f : α → EReal}
    (hu : UpperSemiAnalytic f) (hl : LowerSemiAnalytic f) : Measurable f := by
  obtain ⟨g, hg, hfg, hgf⟩ := hu.exists_measurable_between_ereal hl le_rfl
  rwa [le_antisymm hgf hfg] at hg

/-- A real function on a Hausdorff space that is both upper and lower semi-analytic is Borel, the
functional form of Souslin's theorem [Cle26c, §3]. -/
lemma UpperSemiAnalytic.measurable_of_lowerSemiAnalytic {f : α → ℝ} (hu : UpperSemiAnalytic f)
    (hl : LowerSemiAnalytic f) : Measurable f := by
  obtain ⟨g, hg, hfg, hgf⟩ := hu.exists_measurable_between hl le_rfl
  rwa [le_antisymm hgf hfg] at hg

end Sandwich

end MeasureTheory
