/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EVariable
public import Statlib.EValues.Numeraire
import LMLExplore.MeasureTheory.Measure.Interval
import Statlib.EValues.NumeraireExistence

/-!
# E-variables bounded in probability

The e-variables for a null `S` are bounded in probability under a measure `Q` when
`⨆ Y, Q {a < Y} → 0` as `a → ∞`, the supremum being over the e-variables `Y` for `S`. For a
finite measure `Q` and a null of measures of mass at most one, this holds exactly when every
e-variable is `Q`-almost surely finite, which is when `Q` is absolutely continuous with respect
to `S`: the equivalence of conditions 2, 3 and 4 of [LRR25, Theorem 2.6]. No absolute
continuity, domination or convexity is assumed.

The finiteness of `Q` cannot be dropped: for `Q` the Lebesgue measure on `ℝ` and `S` the
standard Gaussian law, every e-variable is `Q`-almost surely finite, but for every `a` and `L`
the likelihood ratio against `S` of the uniform law on `[M, M + L]` exceeds `a` on that interval
once `M` is large, so that `⨆ Y, Q {a < Y} = ∞`.

## Main statements

* `ProbabilityTheory.IsNumeraire.measure_gt_le_div_add_measure_gt`: a numeraire `X` bounds every
  e-variable `Y` uniformly, `Q {a < Y} ≤ Q univ / b + Q {a / b < X}` for all `a` and all
  `b ≠ ∞`; for a probability measure the first term is `b⁻¹`.
* `ProbabilityTheory.IsNumeraire.tendsto_iSup_measure_gt`: for a finite measure `Q`, if a
  numeraire is `Q`-almost surely finite, the e-variables are bounded in probability (one
  direction of [LRR25, Theorem 2.6], conditions 1 and 4).
* `ProbabilityTheory.ae_ne_top_of_tendsto_iSup_measure_gt`: for any measure `Q`, if the
  e-variables are bounded in probability, each of them is `Q`-almost surely finite (one direction
  of [LRR25, Theorem 2.6], conditions 4 and 2).
* `ProbabilityTheory.tendsto_iSup_measure_gt_iff_forall_isEVar_ae_ne_top`,
  `ProbabilityTheory.tendsto_iSup_measure_gt_iff_absolutelyContinuousSet`: for a finite measure
  `Q` and a null of measures of mass at most one, the e-variables are bounded in probability
  exactly when they are all `Q`-almost surely finite, and exactly when `Q` is absolutely
  continuous with respect to `S` (part of [LRR25, Theorem 2.6], whose converse direction from
  condition 2 to condition 4 is [LRR25, Lemma 2.7]).

## Implementation notes

The uniform bound goes through the numeraire `X`: `∫⁻ Y / X ∂Q ≤ Q univ`
(`ProbabilityTheory.IsNumeraire.lintegral_div_le_measure_univ`) and Markov's inequality bound
`Q {b ≤ Y / X}`, and `{a < Y}` is contained in `{b ≤ Y / X} ∪ {a / b < X}`. The proof of
[LRR25, Lemma 2.7] uses a decomposition lemma of Brannath and Schachermayer instead of the
numeraire. The numeraire exists for a null of measures of mass at most one
(`ProbabilityTheory.exists_isNumeraire`), which is where that hypothesis enters.

The statements and their proofs are adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/BoundedInProbability.lean` in the paper
project `RemyDegenne/Larsson2025Numeraire` at commit `f099b7483e05afa55e570f224b7dae3be6cb5655`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {S : Set (Measure Ω)}
  {X Y : Ω → ℝ≥0∞}

/-- If the e-variables for `S` are bounded in probability under a measure `Q`, that is
`⨆ Y, Q {a < Y} → 0` as `a → ∞` over the e-variables `Y`, then every e-variable is `Q`-almost
surely finite (condition 4 implies condition 2 in [LRR25, Theorem 2.6]). -/
theorem ae_ne_top_of_tendsto_iSup_measure_gt
    (h : Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0))
    (hY : IsEVar Y S) :
    ∀ᵐ ω ∂Q, Y ω ≠ ∞ := by
  refine ae_iff.mpr (le_antisymm (ge_of_tendsto' h fun a ↦ ?_) zero_le)
  refine (measure_mono fun ω hω ↦ ?_).trans (le_iSup₂_of_le (f := fun Y (_ : IsEVar Y S) ↦
    Q {ω | (a : ℝ≥0∞) < Y ω}) Y hY le_rfl)
  simp only [ne_eq, not_not, mem_ofPred_eq] at hω ⊢
  simp [hω]

/-- **A numeraire bounds the e-variables uniformly in probability**: for a numeraire `X` of `S`
under `Q`, every e-variable `Y`, every `a` and every `b ≠ ∞`,
`Q {a < Y} ≤ Q univ / b + Q {a / b < X}`. -/
theorem IsNumeraire.measure_gt_le_div_add_measure_gt (hX : IsNumeraire X S Q) (hY : IsEVar Y S)
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    Q {ω | a < Y ω} ≤ Q univ / b + Q {ω | a / b < X ω} := by
  rcases eq_or_ne b 0 with rfl | hb0
  · -- For `b = 0` the bound is `⊤` unless `Q = 0`.
    rcases eq_or_ne (Q univ) 0 with hQ | hQ
    · exact (measure_mono (subset_univ _)).trans (hQ.trans_le zero_le)
    · simp [ENNReal.div_zero hQ]
  have h_sub : {ω | a < Y ω} ⊆ {ω | b ≤ Y ω / X ω} ∪ {ω | a / b < X ω} := by
    intro ω hω
    refine or_iff_not_imp_left.mpr fun h ↦ ?_
    rw [mem_ofPred_eq, not_le] at h
    rw [mem_ofPred_eq, ENNReal.div_lt_iff (.inl hb0) (.inl hb), mul_comm]
    exact hω.trans_le ((ENNReal.div_le_iff_le_mul (.inr hb) (.inr hb0)).mp h.le)
  calc Q {ω | a < Y ω}
  _ ≤ Q {ω | b ≤ Y ω / X ω} + Q {ω | a / b < X ω} :=
    (measure_mono h_sub).trans (measure_union_le _ _)
  _ ≤ (∫⁻ ω, Y ω / X ω ∂Q) / b + Q {ω | a / b < X ω} := by
    gcongr
    exact meas_ge_le_lintegral_div (hY.measurable.div hX.measurable).aemeasurable hb0 hb
  _ ≤ Q univ / b + Q {ω | a / b < X ω} := by
    gcongr
    exact hX.lintegral_div_le_measure_univ hY

/-- **E-variables are bounded in probability when the numeraire is finite**: for a finite
measure `Q`, if a numeraire `X` of `S` under `Q` is `Q`-almost surely finite, then
`⨆ Y, Q {a < Y} → 0` as `a → ∞`, the supremum being over the e-variables `Y` for `S` (condition 1
implies condition 4 in [LRR25, Theorem 2.6]). -/
theorem IsNumeraire.tendsto_iSup_measure_gt [IsFiniteMeasure Q] (hX : IsNumeraire X S Q)
    (hX_top : ∀ᵐ ω ∂Q, X ω ≠ ∞) :
    Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0) := by
  -- Step 1: `Q {a < X} → 0` as `a → ∞`, through the law of `X` on `ℝ≥0`.
  have h_lim : Tendsto (fun a : ℝ≥0 ↦ Q {ω | (a : ℝ≥0∞) < X ω}) atTop (𝓝 0) := by
    refine (tendsto_measure_Ioi_atTop (Q.map fun ω ↦ (X ω).toNNReal)).congr fun a ↦ ?_
    rw [Measure.map_apply hX.measurable.ennreal_toNNReal measurableSet_Ioi]
    refine measure_congr ?_
    filter_upwards [hX_top] with ω hω
    simp [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hω]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- Step 2: a level `n ≠ 0` with `Q univ / n < ε / 2`.
  have h_div : Tendsto (fun n : ℕ ↦ Q univ / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (.inr (measure_ne_top Q univ))
  obtain ⟨n, hn, hn0⟩ := ((h_div.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).and
    (eventually_ne_atTop 0)).exists
  -- Step 3: `Q {a / n < X} ≤ ε / 2` for large `a`, and the uniform bound with `b = n`.
  have h_lim_n : Tendsto (fun a : ℝ≥0 ↦ Q {ω | ((a / n : ℝ≥0) : ℝ≥0∞) < X ω}) atTop (𝓝 0) :=
    h_lim.comp (tendsto_id.atTop_div_const (by positivity))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h_lim_n (ε / 2) (ENNReal.half_pos hε.ne')]
    with a ha
  refine iSup₂_le fun Y hY ↦
    (hX.measure_gt_le_div_add_measure_gt hY a (ENNReal.natCast_ne_top n)).trans ?_
  rw [← ENNReal.add_halves ε]
  exact add_le_add hn.le (by simpa [ENNReal.coe_div (Nat.cast_ne_zero.mpr hn0)] using ha)

/-- **E-variables are bounded in probability exactly when they are almost surely finite**, the
equivalence of conditions 2 and 4 of [LRR25, Theorem 2.6]: for a finite measure `Q` and a null
`S` of measures of mass at most one, `⨆ Y, Q {a < Y} → 0` as `a → ∞`, the supremum being over the
e-variables `Y` for `S`, if and only if every e-variable for `S` is `Q`-almost surely finite. -/
theorem tendsto_iSup_measure_gt_iff_forall_isEVar_ae_ne_top [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) :
    Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0) ↔
      ∀ Y, IsEVar Y S → ∀ᵐ ω ∂Q, Y ω ≠ ∞ := by
  refine ⟨fun h _ hY ↦ ae_ne_top_of_tendsto_iSup_measure_gt h hY, fun h ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_isNumeraire Q S hS
  exact hX.tendsto_iSup_measure_gt (h X hX.isEVar)

/-- **E-variables are bounded in probability exactly under absolute continuity**, the
equivalence of conditions 3 and 4 of [LRR25, Theorem 2.6]: for a finite measure `Q` and a null
`S` of measures of mass at most one, `⨆ Y, Q {a < Y} → 0` as `a → ∞`, the supremum being over the
e-variables `Y` for `S`, if and only if `Q` is absolutely continuous with respect to `S`. -/
theorem tendsto_iSup_measure_gt_iff_absolutelyContinuousSet [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) :
    Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0) ↔
      Q.AbsolutelyContinuousSet S := by
  rw [tendsto_iSup_measure_gt_iff_forall_isEVar_ae_ne_top hS,
    absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top]

end ProbabilityTheory
