/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.AddContent.YosidaHewitt
import TauCeti.MeasureTheory.SetAlgebra

/-!
# Limits of measures along an ultrafilter

Let `P i` be measures on a measurable space `Ω` and `𝒰` an ultrafilter on the indices. Since
`ℝ≥0∞` is compact, `P i s` has a limit along `𝒰` for every set `s`. These limits form an additive
content on the measurable sets, `ultrafilterContent 𝒰 P`, but not a measure in general: along a free
ultrafilter on `ℕ`, the limit of the Dirac masses at `i : ℕ` gives mass `0` to every point and mass
`1` to `ℕ`.

The limit is a measure when the `P i` are uniformly absolutely continuous, along `𝒰`, with respect
to one finite measure `ξ`, in particular when the limit of the `P i s` is at most `ξ s` for every
measurable `s`. The measures `P i` then converge setwise along `𝒰` to a measure `μ`, and the
integrals of a bounded measurable function converge as well when `μ` is finite
(`MeasureTheory.tendsto_lintegral_of_tendsto_measure`,
`MeasureTheory.tendsto_integral_of_tendsto_measure`).

No bound on the masses of the `P i` is assumed.

The limits of finite products `Measure.pi (P i)` are determined by those of their factors when they
are measures. This gives the setwise convergence of finite products along an arbitrary filter, when
the factors are below measures whose products converge.

## Main definitions

* `MeasureTheory.ultrafilterContent 𝒰 P`: the limit of the measures `P i` along the ultrafilter `𝒰`,
  as an additive content on the measurable sets.

## Main statements

* `MeasureTheory.tendsto_ultrafilterContent`: `P i s` tends to `ultrafilterContent 𝒰 P s` along `𝒰`,
  for every set `s`.
* `MeasureTheory.exists_measure_forall_tendsto_ultrafilter`: the limit is a measure when the `P i`
  are uniformly absolutely continuous, along `𝒰`, with respect to one finite measure.
* `MeasureTheory.exists_measure_le_forall_tendsto_ultrafilter`: the limit is a measure when it is at
  most one finite measure on the measurable sets.
* `MeasureTheory.tendsto_measure_pi_of_le_of_tendsto`: along any filter, finite products of measures
  that converge setwise converge setwise, if the factors are below measures whose products converge
  setwise to a finite measure.

## Implementation notes

The limit measure is `countablyAdditivePart (ultrafilterContent 𝒰 P)`, the largest measure below
the limit content (`LMLExplore/MeasureTheory/Measure/AddContent/YosidaHewitt.lean`). It exists for
every family, and it agrees with the limit content on the measurable sets when the content is
countably additive (`MeasureTheory.countablyAdditivePart_apply_of_iUnion_eq_tsum`).

The hypotheses of the two criteria bound the limit content on each measurable set. They are weaker
than bounds on the `P i` that hold for all measurable sets at once.

The definition and the case of dominated measures are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/AddContent/UltrafilterLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the `P i` are below one finite measure.
-/

public section

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒰 : Ultrafilter ι} {P Q : ι → Measure Ω}
  {ξ : Measure Ω} {s : Set Ω} {c : ℝ≥0∞}

/-! ### The limit content -/

/-- **The limit of measures along an ultrafilter**: the additive content on the measurable sets
whose value at `s` is the limit of `P i s` along the ultrafilter `𝒰`. -/
noncomputable def ultrafilterContent (𝒰 : Ultrafilter ι) (P : ι → Measure Ω) :
    AddContent ℝ≥0∞ {s : Set Ω | MeasurableSet s} :=
  have h (s : Set Ω) : Tendsto (fun i ↦ P i s) 𝒰 (𝓝 (limUnder (𝒰 : Filter ι) fun i ↦ P i s)) :=
    tendsto_nhds_limUnder ⟨_, (𝒰.map fun i ↦ P i s).le_nhds_lim⟩
  isSetRing_measurableSet.addContent_of_union (fun s ↦ limUnder (𝒰 : Filter ι) fun i ↦ P i s)
    (tendsto_nhds_unique (h ∅) (by simp))
    fun {s t} _ ht hst ↦ tendsto_nhds_unique (h (s ∪ t)) <| by
      simpa only [measure_union hst ht] using (h s).add (h t)

/-- The value of the limit content at a set `s`, measurable or not, is the limit of `P i s`. -/
theorem ultrafilterContent_apply (𝒰 : Ultrafilter ι) (P : ι → Measure Ω) (s : Set Ω) :
    ultrafilterContent 𝒰 P s = limUnder (𝒰 : Filter ι) fun i ↦ P i s :=
  (rfl)

/-- **The measures `P i` converge to their limit content along the ultrafilter**, on every set. -/
theorem tendsto_ultrafilterContent (𝒰 : Ultrafilter ι) (P : ι → Measure Ω) (s : Set Ω) :
    Tendsto (fun i ↦ P i s) 𝒰 (𝓝 (ultrafilterContent 𝒰 P s)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map fun i ↦ P i s).le_nhds_lim⟩

/-- The limit content of `s` is `c` exactly when `P i s` tends to `c` along the ultrafilter. -/
theorem ultrafilterContent_eq_iff :
    ultrafilterContent 𝒰 P s = c ↔ Tendsto (fun i ↦ P i s) 𝒰 (𝓝 c) :=
  ⟨fun h ↦ h ▸ tendsto_ultrafilterContent 𝒰 P s,
    tendsto_nhds_unique (tendsto_ultrafilterContent 𝒰 P s)⟩

/-- The limit content is monotone in the measures: it is enough that `P i ≤ Q i` along the
ultrafilter. -/
theorem ultrafilterContent_mono (h : P ≤ᶠ[𝒰] Q) (s : Set Ω) :
    ultrafilterContent 𝒰 P s ≤ ultrafilterContent 𝒰 Q s :=
  le_of_tendsto_of_tendsto (tendsto_ultrafilterContent 𝒰 P s) (tendsto_ultrafilterContent 𝒰 Q s)
    (h.mono fun _ hi ↦ Measure.le_iff'.1 hi s)

/-- The limit content of a constant family is the measure itself. -/
@[simp]
theorem ultrafilterContent_const (𝒰 : Ultrafilter ι) (μ : Measure Ω) :
    ⇑(ultrafilterContent 𝒰 fun _ ↦ μ) = μ :=
  funext fun _ ↦ ultrafilterContent_eq_iff.2 tendsto_const_nhds

/-- The limit content of probability measures has mass one. -/
@[simp]
theorem ultrafilterContent_univ [∀ i, IsProbabilityMeasure (P i)] :
    ultrafilterContent 𝒰 P univ = 1 :=
  ultrafilterContent_eq_iff.2 (by simp)

/-! ### Limits that are measures -/

/-- **The limit along an ultrafilter of uniformly absolutely continuous measures is a measure.** Let
`ξ` be a finite measure such that for every `ε > 0` there is `δ > 0` with the property that every
measurable set `s` with `ξ s ≤ δ` has `P i s ≤ ε` along the ultrafilter `𝒰`. Then there is a measure
`μ`, absolutely continuous with respect to `ξ`, such that `P i s` tends to `μ s` along `𝒰` for every
measurable set `s`. -/
theorem exists_measure_forall_tendsto_ultrafilter (𝒰 : Ultrafilter ι) [IsFiniteMeasure ξ]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s, MeasurableSet s → ξ s ≤ δ → ∀ᶠ i in 𝒰, P i s ≤ ε) :
    ∃ μ : Measure Ω, μ ≪ ξ ∧ ∀ s, MeasurableSet s → Tendsto (fun i ↦ P i s) 𝒰 (𝓝 (μ s)) := by
  set m := ultrafilterContent 𝒰 P
  -- the limit content satisfies the same condition
  have hm (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ s, MeasurableSet s → ξ s ≤ δ → m s ≤ ε := by
    obtain ⟨δ, hδ, h⟩ := h ε hε
    exact ⟨δ, hδ, fun s hs hξ ↦ le_of_tendsto (tendsto_ultrafilterContent 𝒰 P s) (h s hs hξ)⟩
  have hμ (s : Set Ω) (hs : MeasurableSet s) : countablyAdditivePart m s = m s :=
    countablyAdditivePart_apply_of_forall_exists_measure_le ξ hm hs
  refine ⟨countablyAdditivePart m, .mk fun s hs hξ ↦ ?_, fun s hs ↦ ?_⟩
  · refine nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_)
    obtain ⟨δ, -, h⟩ := hm ε hε
    exact (hμ s hs).trans_le (h s hs (hξ.trans_le zero_le))
  · rw [hμ s hs]
    exact tendsto_ultrafilterContent 𝒰 P s

/-- **The limit along an ultrafilter of measures dominated by a finite measure is a measure.** Let
`ξ` be a finite measure such that the limit content of the `P i` is at most `ξ` on every measurable
set, for example with `P i ≤ ξ` for every `i`, or with `P i ≤ R i` for measures `R i` that converge
to `ξ` on every measurable set. Then there is a measure `μ ≤ ξ` such that `P i s` tends to `μ s`
along `𝒰` for every measurable set `s`. -/
theorem exists_measure_le_forall_tendsto_ultrafilter (𝒰 : Ultrafilter ι) [IsFiniteMeasure ξ]
    (h : ∀ s, MeasurableSet s → ultrafilterContent 𝒰 P s ≤ ξ s) :
    ∃ μ ≤ ξ, ∀ s, MeasurableSet s → Tendsto (fun i ↦ P i s) 𝒰 (𝓝 (μ s)) := by
  have hμ (s : Set Ω) (hs : MeasurableSet s) :
      countablyAdditivePart (ultrafilterContent 𝒰 P) s = ultrafilterContent 𝒰 P s :=
    countablyAdditivePart_apply_of_forall_exists_measure_le ξ
      (fun ε hε ↦ ⟨ε, hε, fun s hs hξ ↦ (h s hs).trans hξ⟩) hs
  refine ⟨countablyAdditivePart (ultrafilterContent 𝒰 P),
    Measure.le_iff.2 fun s hs ↦ (hμ s hs).trans_le (h s hs), fun s hs ↦ ?_⟩
  rw [hμ s hs]
  exact tendsto_ultrafilterContent 𝒰 P s

/-- **Setwise convergence of finite products along a filter.** Let the measures `P i k` tend to a
finite measure `Q k` on every measurable set, for every `k` in a finite type. If `P i k ≤ R i k` for
measures `R i k` whose product over `k` tends to a finite measure `ξ` on every measurable set, then
the product over `k` of the `P i k` tends to the product of the `Q k` on every measurable set. The
filter is arbitrary. For a countably generated filter and σ-finite `P i k`, the measures `R i k` are
not needed: see `MeasureTheory.tendsto_measure_pi_of_tendsto_measure`. -/
theorem tendsto_measure_pi_of_le_of_tendsto {κ : Type*} [Fintype κ] {l : Filter ι}
    {P R : ι → κ → Measure Ω} {Q : κ → Measure Ω} {ξ : Measure (κ → Ω)} [IsFiniteMeasure ξ]
    [∀ i k, SigmaFinite (P i k)] [∀ k, IsFiniteMeasure (Q k)] (hPR : ∀ i k, P i k ≤ R i k)
    (hP : ∀ k s, MeasurableSet s → Tendsto (fun i ↦ P i k s) l (𝓝 (Q k s)))
    (hR : ∀ s, MeasurableSet s → Tendsto (fun i ↦ Measure.pi (R i) s) l (𝓝 (ξ s)))
    {s : Set (κ → Ω)} (hs : MeasurableSet s) :
    Tendsto (fun i ↦ Measure.pi (P i) s) l (𝓝 (Measure.pi Q s)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 ↦ ?_
  -- along an ultrafilter, the products have a limit, which is a measure below `ξ`
  obtain ⟨μ, -, hμ⟩ := exists_measure_le_forall_tendsto_ultrafilter 𝒰 (ξ := ξ)
    (P := fun i ↦ Measure.pi (P i)) fun t ht ↦ le_of_tendsto_of_tendsto
      (tendsto_ultrafilterContent 𝒰 _ t) ((hR t ht).mono_left h𝒰)
      (.of_forall fun i ↦ Measure.pi_mono (hPR i) t)
  -- on the boxes, this limit is the product of the limits
  have hQ : Measure.pi Q = μ := by
    refine Measure.pi_eq fun t ht ↦ tendsto_nhds_unique (hμ _ (.univ_pi ht)) ?_
    simp only [Measure.pi_pi]
    exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun k _ ↦ (hP k _ (ht k)).mono_left h𝒰)
      fun k _ ↦ measure_ne_top _ _
  rw [hQ]
  exact hμ s hs

end MeasureTheory
