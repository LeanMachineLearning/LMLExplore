/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Statlib.Divergence.TotalVariation.Integral

/-!
# Sets of measures that are separable in total variation

A set of measures `𝒬` is *separable in total variation* (`MeasureTheory.IsTVSeparable`) when a
countable subset of `𝒬` is dense in it for Mathlib's total variation distance `etvDist`, with
values in `ℝ≥0∞`. Since `etvDist Q R = ∞` as soon as `Q` or `R` is not finite, every member of a
separable set is a finite measure (`MeasureTheory.IsTVSeparable.isFiniteMeasure`), and a countable
set is separable when its members are finite. Separability and domination are close conditions:

* on any measurable space, a nonempty separable set of probability measures is dominated by one
  probability measure, a countable mixture of a dense sequence
  (`MeasureTheory.IsTVSeparable.exists_isProbabilityMeasure_absolutelyContinuous`);
* on a countably generated space, the finite measures dominated by an s-finite measure form a
  separable set (`MeasureTheory.isTVSeparable_setOf_absolutelyContinuous`): their densities lie in
  `L¹` of a finite measure equivalent to it, which is separable, and the total variation distance
  of two of them is the `L¹` distance of their densities.

So on a countably generated space a set of probability measures is separable in total variation
exactly when it is dominated by one s-finite measure. On other spaces domination does not imply
separability: on `{0, 1}^I` with `I` uncountable, the laws with density `2 * 𝟙{x i = 1}` with
respect to the product of fair bits are at distance `1` from each other.

## Main definitions

* `MeasureTheory.IsTVSeparable 𝒬`: some countable subset of `𝒬` is dense in `𝒬` for `etvDist`.

## Main statements

* `MeasureTheory.IsTVSeparable.mono`: a subset of a separable set is separable.
* `MeasureTheory.IsTVSeparable.exists_isProbabilityMeasure_absolutelyContinuous`: separability
  implies domination.
* `MeasureTheory.isTVSeparable_setOf_absolutelyContinuous`: on a countably generated space,
  domination implies separability.

## Implementation notes

The statements and proofs are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/TotalVariation/Separable.lean` (commit
`ac37ef5`) in the paper project `RemyDegenne/evalues_research` [EVR26], rewritten on the API of
LMLExplore, with `etvDist` in place of the real distance `tvDist`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} {mX : MeasurableSpace X} {𝒬 𝒬' : Set (Measure X)}

/-- A set of measures is **separable in total variation** when some countable subset of it is
dense in it for `etvDist`. -/
def IsTVSeparable (𝒬 : Set (Measure X)) : Prop :=
  ∃ D ⊆ 𝒬, D.Countable ∧ ∀ Q ∈ 𝒬, ∀ ε > 0, ∃ R ∈ D, etvDist Q R < ε

/-- The definition of separability in total variation. -/
lemma isTVSeparable_iff :
    IsTVSeparable 𝒬 ↔ ∃ D ⊆ 𝒬, D.Countable ∧ ∀ Q ∈ 𝒬, ∀ ε > 0, ∃ R ∈ D, etvDist Q R < ε :=
  Iff.rfl

/-- The members of a set separable in total variation are finite measures: `etvDist Q R = ∞` when
`Q` is not finite. -/
lemma IsTVSeparable.isFiniteMeasure (h : IsTVSeparable 𝒬) {Q : Measure X} (hQ : Q ∈ 𝒬) :
    IsFiniteMeasure Q := by
  obtain ⟨D, -, -, hdense⟩ := h
  obtain ⟨R, -, hQR⟩ := hdense Q hQ 1 one_pos
  exact (etvDist_lt_top_iff.1 (hQR.trans ENNReal.one_lt_top)).1

/-- The empty set is separable. -/
lemma isTVSeparable_empty : IsTVSeparable (∅ : Set (Measure X)) :=
  ⟨∅, subset_rfl, countable_empty, fun _ h ↦ absurd h (notMem_empty _)⟩

/-- A countable set of finite measures is separable: it is dense in itself. -/
lemma _root_.Set.Countable.isTVSeparable (h : 𝒬.Countable) (hfin : ∀ Q ∈ 𝒬, IsFiniteMeasure Q) :
    IsTVSeparable 𝒬 :=
  ⟨𝒬, subset_rfl, h, fun Q hQ _ hε ↦ ⟨Q, hQ, by have := hfin Q hQ; rwa [etvDist_self]⟩⟩

/-- **A subset of a separable set is separable.** For each member `R` of a countable dense subset
and each `n`, keep one member of the subset at distance less than `n⁻¹` of `R`, when there is
one. -/
lemma IsTVSeparable.mono (h : IsTVSeparable 𝒬) (h𝒬' : 𝒬' ⊆ 𝒬) : IsTVSeparable 𝒬' := by
  classical
  obtain ⟨D, hD𝒬, hDc, hdense⟩ := h
  have : Countable D := hDc.to_subtype
  -- a member of `𝒬'` near `R`, at precision `n⁻¹`, when there is one
  let near : D × ℕ → Option (Measure X) := fun p ↦
    if hp : ∃ Q ∈ 𝒬', etvDist Q p.1 < (p.2 : ℝ≥0∞)⁻¹ then some hp.choose else none
  refine ⟨{Q | ∃ p, near p = some Q}, ?_, ?_, fun Q hQ ε hε ↦ ?_⟩
  · rintro Q ⟨p, hp⟩
    simp only [near] at hp
    split_ifs at hp with h
    exact Option.some_injective _ hp ▸ h.choose_spec.1
  · exact ((countable_range near).preimage (Option.some_injective _))
  · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.half_pos hε.ne').ne'
    obtain ⟨R, hRD, hQR⟩ := hdense Q (h𝒬' hQ) _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have hex : ∃ Q ∈ 𝒬', etvDist Q R < (n : ℝ≥0∞)⁻¹ := ⟨Q, hQ, hQR⟩
    have hnear : near (⟨R, hRD⟩, n) = some hex.choose := dite_eq_left hex
    refine ⟨hex.choose, ⟨_, hnear⟩, ?_⟩
    calc etvDist Q hex.choose ≤ etvDist Q R + etvDist R hex.choose := etvDist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [etvDist_comm R]
        exact ENNReal.add_lt_add (hQR.trans hn) (hex.choose_spec.2.trans hn)
      _ = ε := ENNReal.add_halves ε

/-- **Separability implies domination.** A nonempty set of probability measures that is separable
in total variation is dominated by one probability measure: the mixture `∑ k, 2⁻¹ ^ (k + 1) • R k`
of a dense sequence `R`. A set of mass zero for the mixture has mass zero for each `R k`, hence
mass less than every `ε > 0` for every member of the set, by `Q s ≤ R k s + etvDist Q (R k)`. -/
theorem IsTVSeparable.exists_isProbabilityMeasure_absolutelyContinuous (h : IsTVSeparable 𝒬)
    (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (hne : 𝒬.Nonempty) :
    ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧ ∀ Q ∈ 𝒬, Q ≪ ρ := by
  obtain ⟨D, hD𝒬, hDc, hdense⟩ := h
  obtain ⟨Q₀, hQ₀⟩ := hne
  obtain ⟨R₀, hR₀, -⟩ := hdense Q₀ hQ₀ 1 one_pos
  obtain ⟨R, rfl⟩ := hDc.exists_eq_range ⟨R₀, hR₀⟩
  have hRprob (k : ℕ) : IsProbabilityMeasure (R k) := hprob _ (hD𝒬 ⟨k, rfl⟩)
  let ρ : Measure X := Measure.sum fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • R k
  have hcoef (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2
    ENNReal.ofNat_ne_top)
  refine ⟨ρ, ⟨?_⟩, fun Q hQ ↦ Measure.AbsolutelyContinuous.mk fun s hs hρs ↦ ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  · -- each `R k` gives `s` mass zero
    have hR0 (k : ℕ) : R k s = 0 := by
      rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at hρs
      simpa [smul_apply, hcoef k] using hρs k
    -- `Q s` is less than every `ε > 0`
    refine nonpos_iff_eq_zero.1 (le_of_forall_gt fun ε hε ↦ ?_)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hdense Q hQ ε hε
    calc Q s ≤ R k s + etvDist Q (R k) := measure_le_add_etvDist Q (R k) hs
      _ < ε := by rwa [hR0 k, zero_add]

/-- **On a countably generated space, domination implies separability.** The finite measures
dominated by an s-finite measure `ρ` form a set separable in total variation. Their densities with
respect to the finite measure `ρ.toFinite`, equivalent to `ρ`, lie in `L¹`, which is separable on
a countably generated space; and the total variation distance of two of them is the `L¹` distance
of their densities. -/
theorem isTVSeparable_setOf_absolutelyContinuous [MeasurableSpace.CountablyGenerated X]
    (ρ : Measure X) [SFinite ρ] :
    IsTVSeparable {Q : Measure X | IsFiniteMeasure Q ∧ Q ≪ ρ} := by
  set ν := ρ.toFinite
  set 𝒬 := {Q : Measure X | IsFiniteMeasure Q ∧ Q ≪ ρ}
  by_cases hne : 𝒬.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact isTVSeparable_empty
  have hacν {Q : Measure X} (hQ : Q ∈ 𝒬) : Q ≪ ν := hQ.2.trans (absolutelyContinuous_toFinite ρ)
  -- the density of a member, as a real function
  let dens : Measure X → X → ℝ := fun Q x ↦ (Q.rnDeriv ν x).toReal
  have hint {Q : Measure X} (hQ : Q ∈ 𝒬) : Integrable (dens Q) ν := by
    have := hQ.1
    exact Measure.integrable_toReal_rnDeriv
  -- the total variation distance of two members is the `L¹` distance of their densities
  have hdist {Q R : Measure X} (hQ : Q ∈ 𝒬) (hR : R ∈ 𝒬) {u w : Lp ℝ 1 ν}
      (hu : u =ᵐ[ν] dens Q) (hw : w =ᵐ[ν] dens R) : etvDist Q R = edist u w := by
    have := hQ.1
    have := hR.1
    rw [← ofReal_tvDist, ProbabilityTheory.tvDist_eq_integral_abs_sub_rnDeriv (hacν hQ) (hacν hR),
      Lp.edist_dist, L1.dist_eq_integral_dist]
    refine congrArg ENNReal.ofReal (integral_congr_ae ?_)
    filter_upwards [hu, hw] with x hx hx'
    rw [Real.dist_eq, hx, hx']
  set A : Set (Lp ℝ 1 ν) := {u | ∃ Q ∈ 𝒬, (u : X → ℝ) =ᵐ[ν] dens Q}
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨Q₀, hQ₀⟩ := hne
  have hA : Nonempty A := ⟨⟨(hint hQ₀).toL1 _, Q₀, hQ₀, Integrable.coeFn_toL1 _⟩⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq A
  choose Q hQ hvQ using fun j ↦ (v j).property
  refine ⟨range Q, range_subset_iff.2 hQ, countable_range Q, fun Q' hQ' ε hε ↦ ?_⟩
  let a : A := ⟨(hint hQ').toL1 _, Q', hQ', Integrable.coeFn_toL1 _⟩
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := EMetric.mem_closure_iff.1 (hv a) ε hε
  exact ⟨Q j, ⟨j, rfl⟩, (hdist hQ' (hQ j) (Integrable.coeFn_toL1 (hint hQ')) (hvQ j)).trans_lt hj⟩

end MeasureTheory
