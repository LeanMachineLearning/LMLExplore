/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import LMLExplore.MeasureTheory.Constructions.Polish.Novikov
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Borel selection under analytic conditions

The Kuratowski–Ryll-Nardzewski theorem [Kec95, Theorem 12.13]
(`TauCeti.exists_measurable_forall_mem`) selects a point of a nonempty closed set `K x` of a Polish
space, measurably in `x`, when the sets `{x | K x ∩ U = ∅}`, for `U` open, are measurable. This file
proves the same conclusion when these sets are only analytic. They are so when `K x` is the set of
the solutions `w`, in a σ-compact Polish space, of closed constraints indexed by a section of an
analytic set. In particular, let `f (x, y)` be a function whose strict superlevel sets are analytic,
that is, an upper semi-analytic function. Consider the functions `y ↦ g (φ y, w)`, where `g` is
upper semicontinuous, `φ` is a Borel map into a second countable space, and the parameter `w` ranges
over a σ-compact Polish space. If, for each `x`, the section `f (x, ·)` lies below one of these
functions, then the parameter can be chosen as a Borel function of `x`.

Upper semi-analytic functions arise as suprema of Borel functions over a parameter. They are not
Borel in general, so the theorem for measurable sets does not apply to them. The Jankov–von Neumann
uniformization theorem (`MeasureTheory.AnalyticSet.exists_measurable_uniformization`) selects from
the sections of an analytic set, and only measurably for the σ-algebra that the analytic sets
generate.

## Main statements

In a Hausdorff space `X` whose open sets are measurable:

* `MeasureTheory.exists_measurable_forall_mem_of_analyticSet_disjoint`: nonempty closed subsets
  `K x` of a Polish space have a measurable selection if `{x | K x ∩ U = ∅}` is analytic for every
  nonempty open `U`.
* `MeasureTheory.AnalyticSet.exists_measurable_forall_mem`: if, for each `x`, some `w` satisfies the
  closed constraints `(z, w) ∈ F` for all `z` in the section at `x` of an analytic set, then such a
  `w` can be chosen measurably in `x`. Here `w` ranges over a σ-compact Polish space.
* `MeasureTheory.exists_measurable_forall_le_of_analyticSet`: if `f` is upper semi-analytic and, for
  each `x`, some `w` satisfies `f (x, y) ≤ g (φ y, w)` for all `y`, then such a `w` can be chosen
  measurably in `x`. Here `g` is upper semicontinuous, `φ` is a Borel map from a topological space
  into a second countable space, and `w` ranges over a σ-compact Polish space. The values of `f` and
  `g` are in a densely ordered linear order with a separable topology for which `≤` is closed, such
  as `ℝ`, `ℝ≥0∞` or `EReal`.

## Implementation notes

The first theorem follows the proof of the Kuratowski–Ryll-Nardzewski theorem by successive
approximations. There, the approximation of order `n` takes the first point of a dense sequence that
satisfies a measurable condition. Here the points that fail the condition form an analytic set, and
Novikov's separation theorem, in the form of
`MeasureTheory.AnalyticSet.exists_measurable_forall_notMem`, makes the choice measurable.

For the second theorem, an open set is a countable union of compact sets `C`. The closed constraints
at `x` have no solution in `C` exactly when countably many of them have none, and the sequences of
constraints with no solution in `C` form an open set, so that the points `x` with no solution in `C`
are a continuous image of a Borel subset of a Polish space.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
-/

public section

open Filter Function Metric Set Topology

namespace MeasureTheory

variable {X Y Z V W γ : Type*} [TopologicalSpace X] [T2Space X]

/-- For a nonempty compact set `C`, the points `x` such that no `w ∈ C` satisfies all the closed
constraints `(z, w) ∈ F`, for `(x, z) ∈ A`, are an analytic set when `A` is. -/
private lemma AnalyticSet.setOf_disjoint_isCompact [TopologicalSpace Z] [TopologicalSpace W]
    {A : Set (X × Z)} (hA : AnalyticSet A) {F : Set (Z × W)} (hF : IsClosed F) {C : Set W}
    (hC : IsCompact C) (hCne : C.Nonempty) :
    AnalyticSet {x | Disjoint {w | ∀ z, (x, z) ∈ A → (z, w) ∈ F} C} := by
  obtain ⟨P, _, _, h, hh, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hA
  have hFz (z : Z) : IsClosed {w | (z, w) ∈ F} := hF.preimage (by fun_prop)
  -- The sequences of constraints for which no `w ∈ C` satisfies all of them are an open set.
  have hO : IsOpen {p : ℕ → P | ∀ w ∈ C, ∃ i, ((h (p i)).2, w) ∉ F} := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    have hcl : IsClosed {q : (ℕ → P) × C | ∀ i, ((h (q.1 i)).2, (q.2 : W)) ∈ F} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun i ↦ hF.preimage (by fun_prop)
    rw [← isClosed_compl_iff]
    convert isClosedMap_fst_of_compactSpace _ hcl using 1
    ext p
    simp
  -- The set is the image of those of these sequences whose constraints are at one point `x`.
  have hE : IsClosed {p : ℕ → P | ∀ i, (h (p i)).1 = (h (p 0)).1} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)
  borelize (ℕ → P)
  convert (hE.measurableSet.inter hO.measurableSet).analyticSet.image_of_continuous
    (f := fun p ↦ (h (p 0)).1) (by fun_prop) using 1
  ext x
  simp only [disjoint_right, mem_ofPred_eq, mem_image, mem_inter_iff]
  constructor
  · intro hx
    let D := {p // (h p).1 = x}
    obtain ⟨u, hu⟩ := hC.elim_finite_subfamily_closed (fun p : D ↦ {w | ((h p.val).2, w) ∈ F})
      (fun p ↦ hFz _) <| disjoint_left.2 fun w hwC hw ↦ hx hwC <| by
        rintro z ⟨p, hp⟩
        simpa [hp] using mem_iInter.1 hw ⟨p, by simp [hp]⟩
    have hune : (u : Set D).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.ne_empty_iff_nonempty]
      rintro rfl
      simp [hCne.ne_empty] at hu
    obtain ⟨p, hp⟩ := u.countable_toSet.exists_eq_range hune
    refine ⟨fun i ↦ (p i).val, ⟨fun i ↦ (p i).property.trans (p 0).property.symm, fun w hw ↦ ?_⟩,
      (p 0).property⟩
    by_contra! H
    refine disjoint_left.1 hu hw (mem_iInter₂.2 fun q hq ↦ ?_)
    obtain ⟨i, rfl⟩ : q ∈ range p := hp ▸ hq
    exact H i
  · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩ w hw H
    obtain ⟨i, hi⟩ := hpC w hw
    exact hi (H _ ⟨p i, by simp [← hp i]⟩)

variable [MeasurableSpace X]

/-! ### Closed-valued maps -/

/-- If, for every `x`, the set `K x` has a point in the ball of radius `r` around `d (f x)`, then it
also has one in the intersection of this ball with a ball of radius `s` around some `d (g x)`, with
`g` measurable when `f` is. -/
private lemma exists_measurable_forall_nonempty_inter_ball [BorelSpace X] [MetricSpace W]
    {K : X → Set W}
    (hK : ∀ U, IsOpen U → U.Nonempty → AnalyticSet {x | Disjoint (K x) U}) {d : ℕ → W}
    (hd : DenseRange d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {f : X → ℕ} (hf : Measurable f)
    (hKf : ∀ x, (K x ∩ ball (d (f x)) r).Nonempty) :
    ∃ g : X → ℕ, Measurable g ∧ ∀ x, (K x ∩ (ball (d (f x)) r ∩ ball (d (g x)) s)).Nonempty := by
  -- Where `f` has the value `j`, the next index `k` is such that the balls around `d j` and `d k`
  -- intersect, and the points where `k` fails are an analytic set.
  let N (j : ℕ) := {k // (ball (d j) r ∩ ball (d k) s).Nonempty}
  have hA (j : ℕ) (k : N j) :
      AnalyticSet ({x | Disjoint (K x) (ball (d j) r ∩ ball (d k.val) s)} ∩ f ⁻¹' {j}) :=
    (hK _ (isOpen_ball.inter isOpen_ball) k.property).inter_measurableSet
      (hf (measurableSet_singleton j))
  have hempty (j : ℕ) :
      ⋂ k : N j, {x | Disjoint (K x) (ball (d j) r ∩ ball (d k.val) s)} ∩ f ⁻¹' {j} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_iInter] at hx
    obtain rfl : f x = j := by
      simpa using (hx ⟨j, d j, mem_ball_self hr, mem_ball_self hs⟩).2
    obtain ⟨y, hyK, hy⟩ := hKf x
    obtain ⟨k, hk⟩ := hd.exists_dist_lt y hs
    exact disjoint_left.1 (hx ⟨k, y, hy, mem_ball.2 hk⟩).1 hyK ⟨hy, mem_ball.2 hk⟩
  choose g hg hgA using fun j ↦ AnalyticSet.exists_measurable_forall_notMem (hA j) (hempty j)
  refine ⟨fun x ↦ (g (f x) x).val, ?_, fun x ↦ ?_⟩
  · exact (measurable_from_prod_countable_left (f := fun p : X × ℕ ↦ (g p.2 p.1).val)
      fun j ↦ measurable_subtypeVal.comp (hg j)).comp (measurable_id.prodMk hf)
  · exact not_disjoint_iff_nonempty_inter.1 fun h ↦ hgA (f x) x ⟨h, by simp⟩

variable [OpensMeasurableSpace X]

/-- **Borel selection of a closed-valued map.** Let `K x` be a nonempty closed subset of a Polish
space `W`, for each point `x` of a Hausdorff space `X` whose open sets are measurable. If the set of
the `x` such that `K x` and `U` are disjoint is analytic for every nonempty open `U ⊆ W`, then `K`
has a measurable selection. -/
theorem exists_measurable_forall_mem_of_analyticSet_disjoint [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W] {K : X → Set W} (hKc : ∀ x, IsClosed (K x))
    (hKne : ∀ x, (K x).Nonempty)
    (hK : ∀ U, IsOpen U → U.Nonempty → AnalyticSet {x | Disjoint (K x) U}) :
    ∃ f : X → W, Measurable f ∧ ∀ x, f x ∈ K x := by
  -- It suffices to find a selection that is measurable for the Borel σ-algebra of `X`.
  suffices ∃ f : X → W, Measurable[borel X] f ∧ ∀ x, f x ∈ K x from
    this.imp fun _ hf ↦ ⟨hf.1.mono OpensMeasurableSpace.borel_le le_rfl, hf.2⟩
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable W
  cases isEmpty_or_nonempty X
  · exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  have : Nonempty W := ⟨(hKne (Classical.arbitrary X)).some⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq W
  -- `f n x` is the index of a point at distance less than `2⁻ⁿ` from `K x`.
  let S (n : ℕ) := {f : X → ℕ //
    Measurable f ∧ ∀ x, (K x ∩ ball (d (f x)) (2⁻¹ ^ n)).Nonempty}
  have hS (n : ℕ) (f : S n) : ∃ g : S (n + 1), ∀ x,
      (K x ∩ (ball (d (f.val x)) (2⁻¹ ^ n) ∩ ball (d (g.val x)) (2⁻¹ ^ (n + 1)))).Nonempty := by
    obtain ⟨g, hg, h⟩ := exists_measurable_forall_nonempty_inter_ball hK hd (by positivity)
      (by positivity : (0 : ℝ) < 2⁻¹ ^ (n + 1)) f.property.1 f.property.2
    exact ⟨⟨g, hg, fun x ↦ (h x).mono (inter_subset_inter_right _ inter_subset_right)⟩, h⟩
  choose next hnext using hS
  obtain ⟨f₀, hf₀, hf₀K⟩ := AnalyticSet.exists_measurable_forall_notMem
    (fun k ↦ hK (ball (d k) 1) isOpen_ball ⟨d k, mem_ball_self one_pos⟩)
    (eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨y, hy⟩ := hKne x
      obtain ⟨k, hk⟩ := hd.exists_dist_lt y one_pos
      exact disjoint_left.1 (mem_iInter.1 hx k) hy (mem_ball.2 hk))
  let f (n : ℕ) : S n :=
    n.rec ⟨f₀, hf₀, fun x ↦ by simpa using not_disjoint_iff_nonempty_inter.1 (hf₀K x)⟩ next
  have hf (n : ℕ) (x : X) :
      dist (d ((f n).val x)) (d ((f (n + 1)).val x)) ≤ 4 / 2 / 2 ^ n := by
    obtain ⟨y, -, hy, hy'⟩ := hnext n (f n) x
    have h := dist_triangle_left (d ((f n).val x)) (d ((f (n + 1)).val x)) y
    have h' : (2⁻¹ : ℝ) ^ n + 2⁻¹ ^ (n + 1) ≤ 4 / 2 / 2 ^ n := by
      rw [pow_succ, inv_pow]
      have : (0 : ℝ) < (2 ^ n)⁻¹ := by positivity
      rw [div_eq_mul_inv (4 / 2)]
      linarith
    exact h.trans ((add_lt_add (mem_ball.1 hy) (mem_ball.1 hy')).le.trans h')
  -- These points converge, to a point of `K x` since `K x` is closed.
  choose l hl using fun x ↦ cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hf · x))
  refine ⟨l, measurable_of_tendsto_metrizable (fun n ↦ measurable_from_nat.comp (f n).property.1)
    (tendsto_pi_nhds.2 hl), fun x ↦ ?_⟩
  choose y hyK hy using fun n ↦ (f n).property.2 x
  refine (hKc x).mem_of_tendsto (b := atTop) (f := y) ?_ (.of_forall hyK)
  refine (hl x).congr_dist <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_comm _ _).trans_le (mem_ball.1 (hy n)).le) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ### Closed constraints indexed by analytic sets -/

/-- **Borel selection under closed constraints indexed by an analytic set.** Let `A ⊆ X × Z` be
analytic, with `X` a Hausdorff space whose open sets are measurable, and let `F ⊆ Z × W` be closed,
with `W` a σ-compact Polish space. If, for every `x`, some `w` satisfies `(z, w) ∈ F` for all `z`
such that `(x, z) ∈ A`, then such a `w` can be chosen measurably in `x`. -/
theorem AnalyticSet.exists_measurable_forall_mem [TopologicalSpace Z] [TopologicalSpace W]
    [PolishSpace W] [SigmaCompactSpace W] [MeasurableSpace W] [BorelSpace W] {A : Set (X × Z)}
    (hA : AnalyticSet A) {F : Set (Z × W)} (hF : IsClosed F)
    (hAF : ∀ x, ∃ w, ∀ z, (x, z) ∈ A → (z, w) ∈ F) :
    ∃ f : X → W, Measurable f ∧ ∀ x z, (x, z) ∈ A → (z, f x) ∈ F := by
  refine exists_measurable_forall_mem_of_analyticSet_disjoint
    (K := fun x ↦ {w | ∀ z, (x, z) ∈ A → (z, w) ∈ F}) (fun x ↦ ?_) hAF fun U hU hUne ↦ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ hF.preimage (by fun_prop)
  -- An open set is a countable union of compact sets.
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric W
  obtain ⟨E, hEc, -, hEU, -⟩ := hU.exists_iUnion_isClosed
  let C (p : ℕ × ℕ) : Set W := E p.1 ∩ compactCovering W p.2
  have hCU : ⋃ p, C p = U := by
    simp only [C, iUnion_prod', ← inter_iUnion, iUnion_compactCovering, inter_univ, hEU]
  have : Nonempty {p // (C p).Nonempty} := by
    obtain ⟨w, hw⟩ := hUne
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hCU ▸ hw)
    exact ⟨p, w, hp⟩
  convert AnalyticSet.iInter fun p : {p // (C p).Nonempty} ↦ hA.setOf_disjoint_isCompact hF
    ((isCompact_compactCovering W _).inter_left (hEc _)) p.property using 1
  ext x
  rw [← hCU]
  simp only [mem_ofPred_eq, disjoint_iUnion_right, mem_iInter, Subtype.forall]
  refine forall_congr' fun p ↦ ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  rcases (C p).eq_empty_or_nonempty with hp | hp
  · simp [hp]
  · exact h hp

/-- **Borel selection of a dominating function.** Let `X` be a Hausdorff space whose open sets are
measurable, `Y` a topological space with its Borel σ-algebra, and `γ` a densely ordered linear order
with a separable topology for which `≤` is closed, such as `ℝ`, `ℝ≥0∞` or `EReal`. Let
`f : X × Y → γ` have analytic strict superlevel sets (an upper semi-analytic function). Let
`g : V × W → γ` be upper semicontinuous, with `W` a σ-compact Polish space, and let `φ : Y → V` be
measurable, with `V` a second countable space whose open sets are measurable. If, for every `x`,
some `w` satisfies `f (x, y) ≤ g (φ y, w)` for all `y`, then such a `w` can be chosen measurably in
`x`. -/
theorem exists_measurable_forall_le_of_analyticSet [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace V] [SecondCountableTopology V] [MeasurableSpace V]
    [OpensMeasurableSpace V] [TopologicalSpace W] [PolishSpace W] [SigmaCompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [LinearOrder γ] [DenselyOrdered γ] [TopologicalSpace γ]
    [OrderClosedTopology γ] [TopologicalSpace.SeparableSpace γ] {f : X × Y → γ}
    (hf : ∀ c, AnalyticSet {p | c < f p}) {φ : Y → V} (hφ : Measurable φ) {g : V × W → γ}
    (hg : UpperSemicontinuous g) (hfg : ∀ x, ∃ w, ∀ y, f (x, y) ≤ g (φ y, w)) :
    ∃ w : X → W, Measurable w ∧ ∀ x y, f (x, y) ≤ g (φ y, w x) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense γ
  have : Countable D := hDc.to_subtype
  -- `f (x, y) ≤ g (φ y, w)` is the conjunction, over `c ∈ D` with `c < f (x, y)`, of the closed
  -- constraints `c ≤ g (φ y, w)` on `((φ y, c), w)`.
  let A : Set (X × V × γ) := ⋃ c : D, (fun p ↦ (p.1, φ p.2, (c : γ))) '' {p | c < f p}
  have hA : AnalyticSet A := by
    refine AnalyticSet.iUnion fun c ↦ ?_
    obtain ⟨P, _, _, h, hh, hhr⟩ := analyticSet_iff_exists_polishSpace_range.1 (hf c)
    borelize P
    -- `φ ∘ Prod.snd ∘ h` is continuous for a finer Polish topology on `P`.
    obtain ⟨t, ht, hφt, _⟩ := (hφ.comp (continuous_snd.comp hh).measurable).exists_continuous
    rw [← hhr, ← range_comp]
    exact analyticSet_range_of_polishSpace ((continuous_fst.comp (continuous_le_dom ht hh)).prodMk
      (hφt.prodMk continuous_const))
  have hle {x : X} {w : W} : (∀ z, (x, z) ∈ A → z.2 ≤ g (z.1, w)) ↔
      ∀ y, f (x, y) ≤ g (φ y, w) := by
    refine ⟨fun h y ↦ le_of_not_gt fun hy ↦ ?_, ?_⟩
    · obtain ⟨c, hcD, hgc, hcf⟩ := hD.exists_between hy
      exact hgc.not_ge (h (φ y, c) (mem_iUnion.2 ⟨⟨c, hcD⟩, (x, y), hcf, rfl⟩))
    · rintro h z hz
      obtain ⟨c, ⟨x', y⟩, hc, hxz⟩ := mem_iUnion.1 hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxz
      exact hc.le.trans (h y)
  obtain ⟨w, hw, hAw⟩ := hA.exists_measurable_forall_mem
    (F := {q : (V × γ) × W | q.1.2 ≤ g (q.1.1, q.2)})
    (hg.IsClosed_hypograph.preimage
      (f := fun q : (V × γ) × W ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop))
    fun x ↦ (hfg x).imp fun _ ↦ hle.2
  exact ⟨w, hw, fun x ↦ hle.1 (hAw x)⟩

end MeasureTheory
