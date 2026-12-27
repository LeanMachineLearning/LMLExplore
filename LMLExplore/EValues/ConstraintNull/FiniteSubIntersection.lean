/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Admissible
public import LMLExplore.EValues.ConstraintNull.Finitary.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import LMLExplore.EValues.ConstraintNull.Admissible
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Measure.LowerSemicontinuousLintegral
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finite sub-intersections of constraint nulls

Let `g i`, for `i` in any index type `ι`, be real constraints on a measurable space `X`. The null
`constraintNull (range g)` is the intersection of the *finite sub-nulls*
`constraintNull (g '' F)`, for the finite sets `F` of indices, whose e-variables increase with `F`
and are e-variables of the null. Are the e-variables of the null limits of e-variables of finite
sub-nulls? Not in general: mass can escape to infinity
(`LMLExplore.EValues.Examples.MassEscape`, [EVR26, Note 56, Counterexample 11]). This file proves
that they are under tightness [EVR26, Note 56, Lemma 12, Theorem 13].

Let `X` be a metric space (a Hausdorff pseudometric space) with its Borel σ-algebra, and let the
constraints be lower semicontinuous and bounded below. Then the null of a set of constraints, seen
as a set of probability measures with the topology of convergence in distribution, is closed, and
compact as soon as it is tight (Prokhorov's theorem; the source asks `X` to be Polish, which
Mathlib's form of the theorem does not need). Suppose that some finite sub-null is tight. Then:

* a bound `∫⁻ f ∂μ < c` on the members of the null, for a bounded upper semicontinuous `f`, holds
  on the members of the finite sub-nulls of all large enough finite sets of indices, so that the
  supremum of `∫⁻ f ∂μ` over a finite sub-null tends to its supremum over the null;
* every upper semicontinuous e-variable of the null is the limit of an increasing sequence of
  e-variables of finite sub-nulls, along an increasing sequence of finite sets of indices;
* when every e-variable of the null is quasi-surely below an upper semicontinuous one, the
  e-variables of the null are the measurable functions quasi-surely below a pointwise limit of
  e-variables of finite sub-nulls;
* under (C), that every point is charged by a law of `finSuppConstraintLaws (range g)`, an upper
  semicontinuous e-variable `h` that no other finitary bet dominates is the pointwise limit of
  admissible bets `1 + ∑ i ∈ F k, π k i * g i` of finite sub-nulls, nonnegative everywhere.

## Main statements

* `ProbabilityTheory.isClosed_setOfPred_mem_constraintNull`,
  `ProbabilityTheory.isCompact_setOfPred_mem_constraintNull`: for lower semicontinuous constraints
  bounded below, the null is closed, and compact when it is tight: the compactness of
  [EVR26, Note 56, Lemma 12], for any set of constraints.
* `ProbabilityTheory.eventually_forall_mem_constraintNull_image_lintegral_lt`,
  `ProbabilityTheory.tendsto_iSup_lintegral_constraintNull_image`: the finite sub-nulls
  approximate the means of bounded upper semicontinuous functions under the null: the convergence
  part of [EVR26, Note 56, Lemma 12].
* `ProbabilityTheory.IsEVar.exists_monotone_tendsto_isEVar_constraintNull_image`: an upper
  semicontinuous e-variable is an increasing limit of e-variables of finite sub-nulls
  [EVR26, Note 56, Theorem 13 (a)].
* `ProbabilityTheory.isEVar_constraintNull_range_iff_exists_tendsto`: the e-variables of the null
  from the e-variables of finite sub-nulls [EVR26, Note 56, Theorem 13 (b)].
* `ProbabilityTheory.IsEVar.exists_tendsto_isAdmissibleEVar_ofReal_one_add`: a maximal upper
  semicontinuous e-variable is a pointwise limit of admissible bets of finite sub-nulls
  [EVR26, Note 56, Theorem 13 (c)].

## Implementation notes

The closedness rests on Tau Ceti's lower semicontinuity of `μ ↦ ∫⁻ f ∂μ` for a lower
semicontinuous `f` (`TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`), through
`MeasureTheory.isClosed_setOfPred_integrable_integral_le_probabilityMeasure` and
`MeasureTheory.upperSemicontinuous_lintegral_probabilityMeasure`. The approximation of the means
is the finite intersection property in the compact tight finite sub-null, where the null and the
measures with `∫⁻ f ∂μ ≥ c` are closed and disjoint; this replaces the cluster point argument of
the source. For the admissible bets, the complete class theorem of finitely many constraints
(`ProbabilityTheory.IsEVar.exists_mem_constraintBets_isAdmissibleEVar_ae_le`) gives an admissible
bet above each e-variable of a finite sub-null, everywhere under (C); the bets lie in the compact
space `X → ℝ≥0∞`, and every cluster point is a finitary bet above `h`, hence `h`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*, §9.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Closed and compact constraint nulls -/

section Compact

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {Φ : Set (X → ℝ)}

/-- For lower semicontinuous constraints bounded below on a pseudometric space whose open sets are
measurable, the probability measures of the null form a closed set for the topology of
convergence in distribution. -/
theorem isClosed_setOfPred_mem_constraintNull [OpensMeasurableSpace X]
    (hΦ : ∀ g ∈ Φ, LowerSemicontinuous g) (hΦb : ∀ g ∈ Φ, BddBelow (range g)) :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) ∈ constraintNull Φ} := by
  have h : {μ : ProbabilityMeasure X | (μ : Measure X) ∈ constraintNull Φ} =
      ⋂ g ∈ Φ, {μ : ProbabilityMeasure X |
        Integrable g (μ : Measure X) ∧ ∫ x, g x ∂(μ : Measure X) ≤ 0} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter, mem_constraintNull_iff]
    exact and_iff_right inferInstance
  rw [h]
  exact isClosed_biInter fun g hg ↦
    isClosed_setOfPred_integrable_integral_le_probabilityMeasure (hΦ g hg) (hΦb g hg) 0

/-- **A tight constraint null is compact**: the compactness part of [EVR26, Note 56, Lemma 12],
for any set of constraints. On a metric space with its Borel σ-algebra, if the constraints are lower
semicontinuous and bounded below and their null is tight, the probability measures of the null
form a compact set for the topology of convergence in distribution. -/
theorem isCompact_setOfPred_mem_constraintNull [T2Space X] [BorelSpace X]
    (hΦ : ∀ g ∈ Φ, LowerSemicontinuous g) (hΦb : ∀ g ∈ Φ, BddBelow (range g))
    (htight : IsTightMeasureSet (constraintNull Φ)) :
    IsCompact {μ : ProbabilityMeasure X | (μ : Measure X) ∈ constraintNull Φ} := by
  refine (isCompact_closure_of_isTightMeasureSet (htight.subset ?_)).of_isClosed_subset
    (isClosed_setOfPred_mem_constraintNull hΦ hΦb) subset_closure
  rintro _ ⟨μ, hμ, rfl⟩
  exact hμ

end Compact

/-! ### Finite sub-nulls -/

section FiniteSub

variable {X ι : Type*} [PseudoMetricSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {g : ι → X → ℝ} {F₀ : Finset ι}

/-- **The finite sub-nulls approximate the means**, the main step of the proof of
[EVR26, Note 56, Lemma 12]. On a metric space with its Borel σ-algebra, let the constraints `g i`
be lower semicontinuous and bounded below, with a tight finite sub-null
`constraintNull (g '' F₀)`, and let `f` be upper semicontinuous and bounded. If every member of
the null has `∫⁻ f ∂μ < c`, then so does every member of `constraintNull (g '' F)` for every large
enough finite set `F` of indices. -/
theorem eventually_forall_mem_constraintNull_image_lintegral_lt
    (hg : ∀ i, LowerSemicontinuous (g i)) (hgb : ∀ i, BddBelow (range (g i)))
    (htight : IsTightMeasureSet (constraintNull (g '' F₀))) {f : X → ℝ≥0∞}
    (hf : UpperSemicontinuous f) {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ x, f x ≤ C) {c : ℝ≥0∞}
    (hc : ∀ μ ∈ constraintNull (range g), ∫⁻ x, f x ∂μ < c) :
    ∀ᶠ F : Finset ι in atTop, ∀ μ ∈ constraintNull (g '' F), ∫⁻ x, f x ∂μ < c := by
  classical
  set K₀ := {μ : ProbabilityMeasure X | (μ : Measure X) ∈ constraintNull (g '' F₀)}
  set U := (fun μ : ProbabilityMeasure X ↦ ∫⁻ x, f x ∂(μ : Measure X)) ⁻¹' Ici c
  set t : ι → Set (ProbabilityMeasure X) := fun i ↦
    {μ | Integrable (g i) (μ : Measure X) ∧ ∫ x, g i x ∂(μ : Measure X) ≤ 0}
  have hK₀ : IsCompact (K₀ ∩ U) :=
    (isCompact_setOfPred_mem_constraintNull (forall_mem_image.2 fun i _ ↦ hg i)
      (forall_mem_image.2 fun i _ ↦ hgb i) htight).inter_right
      ((upperSemicontinuous_lintegral_probabilityMeasure hf hC hfC).isClosed_preimage c)
  -- a probability measure that satisfies every constraint has `∫⁻ f < c`
  have hdisj : Disjoint (K₀ ∩ U) (⋂ i, t i) := by
    refine disjoint_left.2 fun μ hμ hμt ↦ (not_le.2 (hc μ ?_)) hμ.2
    exact mem_constraintNull_range_iff.2 ⟨inferInstance, mem_iInter.1 hμt⟩
  obtain ⟨u, hu⟩ := hK₀.elim_finite_subfamily_closed t
    (fun i ↦ isClosed_setOfPred_integrable_integral_le_probabilityMeasure (hg i) (hgb i) 0) hdisj
  refine eventually_atTop.2 ⟨F₀ ∪ u, fun F hF μ hμ ↦ not_le.1 fun hle ↦ ?_⟩
  have := isProbabilityMeasure_of_mem_constraintNull hμ
  have hμK : (⟨μ, this⟩ : ProbabilityMeasure X) ∈ K₀ ∩ U :=
    ⟨constraintNull_anti (image_mono (Finset.coe_subset.2 (Finset.union_subset_left hF))) hμ, hle⟩
  have hi (i : ι) (hi : i ∈ u) : g i ∈ g '' F :=
    mem_image_of_mem g (hF (Finset.mem_union_right _ hi))
  exact disjoint_left.1 hu hμK (mem_iInter₂.2 fun i hiu ↦
    ⟨integrable_of_mem_constraintNull hμ (hi i hiu),
      integral_nonpos_of_mem_constraintNull hμ (hi i hiu)⟩)

/-- **The finite sub-nulls approximate the suprema of the means**: the convergence part of
[EVR26, Note 56, Lemma 12]. On a metric space with its Borel σ-algebra, let the constraints `g i`
be lower semicontinuous and bounded below, with a tight finite sub-null, and let `f` be upper
semicontinuous and bounded. Then the supremum of `∫⁻ f ∂μ` over `constraintNull (g '' F)` tends,
along the finite sets `F` of indices, to its supremum over the null. -/
theorem tendsto_iSup_lintegral_constraintNull_image
    (hg : ∀ i, LowerSemicontinuous (g i)) (hgb : ∀ i, BddBelow (range (g i)))
    (htight : IsTightMeasureSet (constraintNull (g '' F₀))) {f : X → ℝ≥0∞}
    (hf : UpperSemicontinuous f) {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ x, f x ≤ C) :
    Tendsto (fun F : Finset ι ↦ ⨆ μ ∈ constraintNull (g '' F), ∫⁻ x, f x ∂μ) atTop
      (𝓝 (⨆ μ ∈ constraintNull (range g), ∫⁻ x, f x ∂μ)) := by
  refine tendsto_order.2 ⟨fun b hb ↦ .of_forall fun F ↦ hb.trans_le ?_, fun b hb ↦ ?_⟩
  · exact biSup_mono fun μ hμ ↦ constraintNull_anti (image_subset_range g F) hμ
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  filter_upwards [eventually_forall_mem_constraintNull_image_lintegral_lt hg hgb htight hf hC hfC
    fun μ hμ ↦ (le_biSup (fun μ ↦ ∫⁻ x, f x ∂μ) hμ).trans_lt hc] with F hF
  exact (iSup₂_le fun μ hμ ↦ (hF μ hμ).le).trans_lt hcb

/-- **Upper semicontinuous e-variables are increasing limits of e-variables of finite sub-nulls**
[EVR26, Note 56, Theorem 13 (a)]. On a metric space with its Borel σ-algebra, let the constraints
`g i` be lower semicontinuous and bounded below, with a tight finite sub-null. Every upper
semicontinuous e-variable `h` of the null is the pointwise limit of an increasing sequence of
functions `a k`, each an e-variable of the finite sub-null `constraintNull (g '' F k)`, for an
increasing sequence of finite sets `F k` of indices. -/
theorem IsEVar.exists_monotone_tendsto_isEVar_constraintNull_image
    (hg : ∀ i, LowerSemicontinuous (g i)) (hgb : ∀ i, BddBelow (range (g i)))
    (htight : IsTightMeasureSet (constraintNull (g '' F₀))) {h : X → ℝ≥0∞}
    (hh : UpperSemicontinuous h) (hE : IsEVar h (constraintNull (range g))) :
    ∃ (F : ℕ → Finset ι) (a : ℕ → X → ℝ≥0∞), Monotone F ∧ Monotone a ∧
      (∀ k, IsEVar (a k) (constraintNull (g '' F k))) ∧
      ∀ x, Tendsto (fun k ↦ a k x) atTop (𝓝 (h x)) := by
  classical
  obtain ⟨u, hu_anti, hu1, hu⟩ := exists_seq_strictAnti_tendsto' ENNReal.one_lt_two
  -- the truncation `min h k`, divided by `u k > 1`, is an e-variable of the large finite sub-nulls
  have hev (k : ℕ) : ∀ᶠ F : Finset ι in atTop,
      IsEVar (fun x ↦ min (h x) k / u k) (constraintNull (g '' F)) := by
    filter_upwards [eventually_forall_mem_constraintNull_image_lintegral_lt hg hgb htight
      (hh.inf upperSemicontinuous_const) (ENNReal.natCast_ne_top k) (fun x ↦ min_le_right _ _)
      fun μ hμ ↦ ((hE.min_const k).lintegral_le_one hμ).trans_lt (hu1 k).1] with F hF
    refine ⟨(hE.measurable.min measurable_const).div_const _, fun μ hμ ↦ ?_⟩
    rw [lintegral_div_const _ (zero_lt_one.trans (hu1 k).1).ne']
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (hF μ hμ).le)
  choose F hF using fun k ↦ eventually_atTop.1 (hev k)
  refine ⟨fun k ↦ (Finset.range (k + 1)).sup F, fun k x ↦ min (h x) k / u k,
    fun j k hjk ↦ Finset.sup_mono (Finset.range_subset_range.2 (by omega)),
    fun j k hjk x ↦ ENNReal.div_le_div (min_le_min_left _ (Nat.cast_le.2 hjk))
      (hu_anti.antitone hjk),
    fun k ↦ hF k _ (Finset.le_sup (Finset.self_mem_range_succ k)), fun x ↦ ?_⟩
  simpa using ENNReal.Tendsto.div (tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top)
    (.inr one_ne_zero) hu (.inl ENNReal.one_ne_top)

/-- **The e-variables of the null from those of the finite sub-nulls**
[EVR26, Note 56, Theorem 13 (b)]. On a metric space with its Borel σ-algebra, let the constraints
`g i` be lower semicontinuous and bounded below, with a tight finite sub-null, and suppose that
every e-variable of the null is quasi-surely below an upper semicontinuous one. Then the
e-variables of the null are the measurable functions quasi-surely below the pointwise limit `L` of
a sequence of functions `a k`, each an e-variable of a finite sub-null
`constraintNull (g '' F k)`. -/
theorem isEVar_constraintNull_range_iff_exists_tendsto
    (hg : ∀ i, LowerSemicontinuous (g i)) (hgb : ∀ i, BddBelow (range (g i)))
    (htight : IsTightMeasureSet (constraintNull (g '' F₀)))
    (husc : ∀ E, IsEVar E (constraintNull (range g)) → ∃ h, UpperSemicontinuous h ∧
      IsEVar h (constraintNull (range g)) ∧ E ≤ᶠ[quasiSure (constraintNull (range g))] h)
    {E : X → ℝ≥0∞} :
    IsEVar E (constraintNull (range g)) ↔ Measurable E ∧
      ∃ (F : ℕ → Finset ι) (a : ℕ → X → ℝ≥0∞) (L : X → ℝ≥0∞),
        (∀ k, IsEVar (a k) (constraintNull (g '' F k))) ∧
        (∀ x, Tendsto (fun k ↦ a k x) atTop (𝓝 (L x))) ∧
        E ≤ᶠ[quasiSure (constraintNull (range g))] L := by
  refine ⟨fun hE ↦ ?_, fun ⟨hEm, F, a, L, ha, haL, hEL⟩ ↦ ?_⟩
  · obtain ⟨h, hh, hhE, hEh⟩ := husc E hE
    obtain ⟨F, a, -, -, ha, hlim⟩ :=
      hhE.exists_monotone_tendsto_isEVar_constraintNull_image hg hgb htight hh
    exact ⟨hE.measurable, F, a, h, ha, hlim, hEh⟩
  -- the limit inferior of e-variables of the null is one, by Fatou's lemma
  have hL : IsEVar (fun x ↦ liminf (fun k ↦ a k x) atTop) (constraintNull (range g)) :=
    isEVar_liminf fun k ↦ (ha k).anti_set (constraintNull_anti (image_subset_range g _))
  exact hL.mono_ae hEm (hEL.mono fun x hx ↦ hx.trans (haL x).liminf_eq.ge)

/-- **Maximal upper semicontinuous e-variables are limits of admissible bets of finite sub-nulls**
[EVR26, Note 56, Theorem 13 (c)]. On a metric space with its Borel σ-algebra, let the constraints
`g i` be lower semicontinuous and bounded below, with a tight finite sub-null, and let every point
be charged by a law of `finSuppConstraintLaws (range g)`. Let `h` be an upper semicontinuous
e-variable of the null that no other finitary bet of the constraints dominates. Then `h` is the
pointwise limit of `1 + ∑ i, π k i * g i`, for an increasing sequence of finite sets `F k` of
indices and weights `π k` on `F k`, where each of these functions is nonnegative everywhere and
is an admissible e-variable of the finite sub-null `constraintNull (g '' F k)`. -/
theorem IsEVar.exists_tendsto_isAdmissibleEVar_ofReal_one_add
    (hg : ∀ i, LowerSemicontinuous (g i)) (hgb : ∀ i, BddBelow (range (g i)))
    (htight : IsTightMeasureSet (constraintNull (g '' F₀)))
    (hC : ∀ x, ∃ q ∈ finSuppConstraintLaws (range g), 0 < q x) {h : X → ℝ≥0∞}
    (hh : UpperSemicontinuous h) (hE : IsEVar h (constraintNull (range g)))
    (hmax : ∀ f ∈ finitaryBets (range g), h ≤ f → f = h) :
    ∃ (F : ℕ → Finset ι) (π : (k : ℕ) → F k → ℝ≥0), Monotone F ∧
      (∀ k x, 0 ≤ 1 + ∑ i, (π k i : ℝ) * g i x) ∧
      (∀ k, IsAdmissibleEVar (fun x ↦ ENNReal.ofReal (1 + ∑ i, (π k i : ℝ) * g i x))
        (constraintNull (g '' F k))) ∧
      ∀ x, Tendsto (fun k ↦ ENNReal.ofReal (1 + ∑ i, (π k i : ℝ) * g i x)) atTop (𝓝 (h x)) := by
  have hgm (i : ι) : Measurable (g i) := (hg i).measurable
  obtain ⟨F, a, hF, ha, haE, hlim⟩ :=
    hE.exists_monotone_tendsto_isEVar_constraintNull_image hg hgb htight hh
  have hrange (k : ℕ) : range (fun i : F k ↦ g i) = g '' F k := (image_eq_range g _).symm
  -- by (C), a quasi-sure property of a finite sub-null holds everywhere
  have hqs (k : ℕ) {p : X → Prop}
      (hp : ∀ᶠ x in quasiSure (constraintNull (range fun i : F k ↦ g i)), p x) (x : X) : p x := by
    refine principal_le_quasiSure_iff.2 (fun y _ ↦ ?_) hp (mem_univ x)
    obtain ⟨q, hq, hqy⟩ := hC y
    exact mem_effectiveDomain_constraintNull_of_mem_finSuppConstraintLaws
      (G := range fun i : F k ↦ g i) (forall_mem_range.2 fun i ↦ hgm i)
      (finSuppConstraintLaws_anti (range_subset_iff.2 fun i ↦ mem_range_self _) hq) hqy
  -- an admissible bet of the `k`-th finite sub-null above `a k`
  have haE' (k : ℕ) : IsEVar (a k) (constraintNull (range fun i : F k ↦ g i)) := by
    rw [hrange]
    exact haE k
  choose π hπ hadm hle using fun k ↦
    (haE' k).exists_mem_constraintBets_isAdmissibleEVar_ae_le fun i : F k ↦ hgm i
  set b : ℕ → X → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (1 + ∑ i, (π k i : ℝ) * g i x)
  have hab (k : ℕ) : a k ≤ b k := hqs k (hle k)
  have hbB (k : ℕ) : b k ∈ finitaryBets (range g) :=
    ((hadm k).mem.anti_set (constraintNull_anti (range_subset_iff.2 fun i ↦ mem_range_self _))
      ).mem_finitaryBets (forall_mem_range.2 hgm)
  -- the sequence `b` lies in the compact space `X → ℝ≥0∞`, and its only cluster point is `h`
  have hlimb : Tendsto b atTop (𝓝 h) := by
    refine tendsto_nhds_of_unique_mapClusterPt fun f hf ↦ ?_
    have hfa (j : ℕ) : a j ≤ f := isClosed_Ici.mem_of_mapClusterPt hf
      (eventually_atTop.2 ⟨j, fun k hk ↦ (ha hk).trans (hab k)⟩)
    exact hmax f (isClosed_finitaryBets.mem_of_mapClusterPt hf (.of_forall hbB))
      fun x ↦ le_of_tendsto' (hlim x) fun j ↦ hfa j x
  refine ⟨F, π, hF, fun k ↦ hqs k ((mem_constraintBets_iff_eventually_quasiSure).1 (hπ k)),
    fun k ↦ ?_, fun x ↦ tendsto_pi_nhds.1 hlimb x⟩
  rw [← hrange]
  exact hadm k

end FiniteSub

end ProbabilityTheory
