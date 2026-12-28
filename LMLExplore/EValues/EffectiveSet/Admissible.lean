/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Admissible
public import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.Null.Bipolar
import LMLExplore.MeasureTheory.Integral.Lebesgue.Markov
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.WithDensity

/-!
# Admissibility through large multiples of measures of the effective null

Let `E` be an e-variable for a null `S`. Every member `μ` of the effective null of `S` has a
deficit `1 - ∫⁻ E ∂μ`, the room that `E` leaves for a larger e-variable under `μ`. If multiples
`c k • μ k` have deficits `c k * (1 - ∫⁻ E ∂(μ k))` that stay bounded while their densities with
respect to a measure `R` that dominates the null tend to `∞` in `R`-measure, then an e-variable
`F ≥ E` has bounded integrals `∫⁻ (F - E) ∂(c k • μ k)`, so that `F = E` almost everywhere: `E` is
admissible. This file proves this criterion and its converse: for a null with a finite reference
measure `R`, that is, a dominated null, every admissible e-variable has such a certificate, made of
finite mixtures `μ k` of members of `S` and with deficits at most `1` [EVR26, Note 46, Theorem 7].

A reference measure `R` has the same null sets as `S`: it is absolutely continuous with respect to
`S` (`MeasureTheory.Measure.AbsolutelyContinuousSet`) and every member of `S` is absolutely
continuous with respect to it. A null dominated by an s-finite measure has a finite one
(`MeasureTheory.Measure.exists_isFiniteMeasure_absolutelyContinuousSet`). The convergence of the
densities to `∞` in `R`-measure is written with the sets `{d(c k • μ k)/dR ≤ M}`, whose measures
tend to `0` for every finite `M`.

## Main statements

* `ProbabilityTheory.IsEVar.isAdmissibleEVar_of_tendsto_measure_rnDeriv_le`: an e-variable with
  bounded deficits under multiples `c i • μ i` of members of the effective null, whose densities
  tend to `∞` in `R`-measure for some `R` that dominates the null, is admissible.
* `ProbabilityTheory.IsAdmissibleEVar.exists_tendsto_measure_rnDeriv_le`: for a nonempty null with
  a finite reference measure, an admissible e-variable has such multiples, of finite mixtures of
  members of the null, with deficits at most `1`.
* `ProbabilityTheory.isAdmissibleEVar_iff_exists_tendsto_measure_rnDeriv_le`: the resulting
  characterization of admissibility [EVR26, Note 46, Theorem 7].

## Implementation notes

The converse does not use a minimax theorem, unlike the proof of [EVR26, Note 46]. The multiples of
finite mixtures with deficit at most `1` form a convex set of measures. If a finite measure
`ν ≪ R` gives an integral at most `1` to all their densities, then `E + dν/dR` is an e-variable, so
that `ν = 0` by admissibility. By the bipolar theorem of [BS99]
(`ProbabilityTheory.mem_closedSolidConvexHull_of_isEVar`), every constant is then in the closed
solid convex hull of these densities, hence approximately below one of them
(`MeasureTheory.exists_withDensity_le_of_mem_closedSolidConvexHull`).

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 46
  (`results/46-admissibility-criterion.md`), of the paper project
  github.com/RemyDegenne/evalues_research, 2026.
* [BS99] W. Brannath and W. Schachermayer, *A bipolar theorem for `L⁰₊(Ω, F, P)`*, Séminaire de
  Probabilités XXXIII, Lecture Notes in Math. 1709 (1999), Theorem 1.3.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {R : Measure Ω}
  {E : Ω → ℝ≥0∞} {l : Filter ι}

/-! ### Large multiples of nearly exact measures certify admissibility -/

/-- **Large multiples of nearly exact measures certify admissibility** (one direction of
[EVR26, Note 46, Theorem 7]). Let `E` be an e-variable for a null `S` whose members are absolutely
continuous with respect to a measure `R`. Let `μ i` be eventually in the effective null, and `c i`
finite multiples whose deficits `c i * (1 - ∫⁻ E ∂(μ i))` are eventually at most a finite `C`. If
the densities of `c i • μ i` with respect to `R` tend to `∞` in `R`-measure, then `E` is
admissible. -/
theorem IsEVar.isAdmissibleEVar_of_tendsto_measure_rnDeriv_le [l.NeBot] (hSR : ∀ P ∈ S, P ≪ R)
    (hE : IsEVar E S) {μ : ι → Measure Ω} {c : ι → ℝ≥0} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hμ : ∀ᶠ i in l, μ i ∈ effectiveSet S)
    (hc : ∀ᶠ i in l, c i * (1 - ∫⁻ ω, E ω ∂(μ i)) ≤ C)
    (h : ∀ M : ℝ≥0, Tendsto (fun i ↦ R {ω | (c i • μ i).rnDeriv R ω ≤ M}) l (𝓝 0)) :
    IsAdmissibleEVar E S := by
  refine isAdmissibleEVar_iff_forall_le.2 ⟨hE, fun F hF hEF ↦ ?_⟩
  -- the integrals of `F - E` against `c i • μ i` are at most the deficits of `E`
  have h_int : ∀ᶠ i in l, ∫⁻ ω, F ω - E ω ∂(c i • μ i) ≤ C := by
    filter_upwards [hμ, hc] with i hi hci
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      lintegral_sub hE.measurable (ne_top_of_le_ne_top ENNReal.one_ne_top (hi E hE))
        (.of_forall hEF)]
    exact le_trans (by gcongr; exact hi F hF) hci
  -- so `F - E` is `R`-almost everywhere below every `ε > 0`
  have h_ae : ∀ᵐ ω ∂R, F ω - E ω = 0 := by
    have h_lt (n : ℕ) : ∀ᵐ ω ∂R, F ω - E ω < (n : ℝ≥0∞)⁻¹ := by
      have := tendsto_measure_le_of_tendsto_measure_rnDeriv_le h
        (fun _ ↦ (hF.measurable.sub hE.measurable).aemeasurable) hC h_int
        (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
      simpa [ae_iff] using tendsto_nhds_unique tendsto_const_nhds this
    filter_upwards [ae_all_iff.2 h_lt] with ω hω
    exact le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ (hω n).le) zero_le
  refine eventuallyEq_quasiSure_iff.2 fun P hP ↦ ?_
  filter_upwards [(hSR P hP).ae_le h_ae] with ω hω
  exact (tsub_eq_zero_iff_le.1 hω).antisymm (hEF ω)

/-! ### Every admissible e-variable has such a certificate -/

/-- The multiples `c • μ` of the finite mixtures `μ` of members of `S` for which the deficit
`c * (1 - ∫⁻ E ∂μ)` of `E` is at most `1`, written `c ≤ 1 + ∫⁻ E ∂(c • μ)`, which is linear. -/
private def boundedDeficit (E : Ω → ℝ≥0∞) (S : Set (Measure Ω)) : Set (Measure Ω) :=
  {m | ∃ μ ∈ convexHull ℝ≥0∞ S, ∃ c : ℝ≥0, m = c • μ ∧ c ≤ 1 + ∫⁻ ω, E ω ∂m}

/-- The deficit of `E` under `c • μ` is at most `1` exactly when `c ≤ 1 + ∫⁻ E ∂(c • μ)`. -/
private lemma mul_one_sub_lintegral_le_one_iff {c : ℝ≥0} {μ : Measure Ω} :
    c * (1 - ∫⁻ ω, E ω ∂μ) ≤ 1 ↔ c ≤ 1 + ∫⁻ ω, E ω ∂(c • μ) := by
  rw [ENNReal.mul_sub fun _ _ ↦ ENNReal.coe_ne_top, mul_one, tsub_le_iff_right,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

private lemma convex_boundedDeficit : Convex ℝ≥0∞ (boundedDeficit E S) := by
  rintro _ ⟨μ₁, hμ₁, c₁, rfl, h₁⟩ _ ⟨μ₂, hμ₂, c₂, rfl, h₂⟩ a b ha hb hab
  have h_le : a * c₁ + b * c₂ ≤ 1 + ∫⁻ ω, E ω ∂(a • c₁ • μ₁ + b • c₂ • μ₂) := by
    rw [lintegral_add_measure, lintegral_smul_measure a, lintegral_smul_measure b, ← hab]
    calc a * c₁ + b * c₂
        ≤ a * (1 + ∫⁻ ω, E ω ∂(c₁ • μ₁)) + b * (1 + ∫⁻ ω, E ω ∂(c₂ • μ₂)) := by gcongr
      _ = _ := by simp only [smul_eq_mul]; ring
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  simp only [← ENNReal.smul_def] at h_le ⊢
  rcases eq_or_ne (a * c₁ + b * c₂) 0 with hc | hc
  · obtain ⟨h1, h2⟩ := add_eq_zero.1 hc
    exact ⟨μ₁, hμ₁, 0, by simp only [smul_smul, h1, h2, zero_smul, add_zero], by simp⟩
  -- the normalized mixture
  have hμ : ((a * c₁ / (a * c₁ + b * c₂) : ℝ≥0) : ℝ≥0∞) • μ₁ +
      ((b * c₂ / (a * c₁ + b * c₂) : ℝ≥0) : ℝ≥0∞) • μ₂ ∈ convexHull ℝ≥0∞ S :=
    convex_convexHull ℝ≥0∞ S hμ₁ hμ₂ zero_le zero_le
      (by rw [← ENNReal.coe_add, ← add_div, div_self hc, ENNReal.coe_one])
  refine ⟨_, hμ, a * c₁ + b * c₂, ?_, by exact_mod_cast h_le⟩
  simp only [← ENNReal.smul_def, smul_add, smul_smul, mul_div_cancel₀ _ hc]

private lemma absolutelyContinuous_of_mem_boundedDeficit (hSR : ∀ P ∈ S, P ≪ R) {m : Measure Ω}
    (hm : m ∈ boundedDeficit E S) : m ≪ R := by
  obtain ⟨μ, hμ, c, rfl, -⟩ := hm
  exact (absolutelyContinuous_of_mem_effectiveSet (convexHull_subset_effectiveSet hμ)
    hSR).smul_left c

/-- **Nothing can be added to an admissible e-variable.** For a reference measure `R`, a σ-finite
measure `ν ≪ R` that gives an integral at most `1` to the density of every multiple of bounded
deficit of an admissible e-variable is zero. -/
private lemma eq_zero_of_mem_polarNull_boundedDeficit [SigmaFinite R]
    (hRS : R.AbsolutelyContinuousSet S) (hSR : ∀ P ∈ S, P ≪ R) (hE : IsAdmissibleEVar E S)
    {ν : Measure Ω} [SigmaFinite ν] (hνR : ν ≪ R)
    (hν : ν ∈ polarNull ((fun m ↦ m.rnDeriv R) '' boundedDeficit E S)) : ν = 0 := by
  set g := ν.rnDeriv R
  have hg : Measurable g := Measure.measurable_rnDeriv ν R
  -- the deficit of `E` under a member `P` is at least `∫⁻ g ∂P`
  have h_int (P : Measure Ω) (hP : P ∈ S) (c : ℝ≥0) (hc : c * (1 - ∫⁻ ω, E ω ∂P) ≤ 1) :
      c * ∫⁻ ω, g ω ∂P ≤ 1 := by
    have hmem : c • P ∈ boundedDeficit E S :=
      ⟨P, subset_convexHull _ _ hP, c, rfl, mul_one_sub_lintegral_le_one_iff.1 hc⟩
    have hmR := absolutelyContinuous_of_mem_boundedDeficit hSR hmem
    have : SFinite (c • P) := sfinite_of_absolutelyContinuous hmR
    calc c * ∫⁻ ω, g ω ∂P = ∫⁻ ω, g ω ∂(c • P) := by
          rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      _ = ∫⁻ ω, g ω ∂(R.withDensity ((c • P).rnDeriv R)) := by
          rw [Measure.withDensity_rnDeriv_eq _ _ hmR]
      _ = ∫⁻ ω, (c • P).rnDeriv R ω ∂(R.withDensity g) :=
          lintegral_withDensity_comm hg.aemeasurable (Measure.measurable_rnDeriv _ _).aemeasurable
      _ = ∫⁻ ω, (c • P).rnDeriv R ω ∂ν := by rw [Measure.withDensity_rnDeriv_eq _ _ hνR]
      _ ≤ 1 := lintegral_le_one_of_mem_polarNull hν (mem_image_of_mem _ hmem)
  have h_add : IsEVar (fun ω ↦ E ω + g ω) S := by
    refine ⟨hE.mem.measurable.add hg, fun P hP ↦ ?_⟩
    rw [lintegral_add_left hE.mem.measurable]
    have h_le : ∫⁻ ω, g ω ∂P ≤ 1 - ∫⁻ ω, E ω ∂P := by
      refine ENNReal.inv_le_inv.1 (ENNReal.le_of_forall_nnreal_lt fun c hc ↦ ?_)
      exact ENNReal.le_inv_iff_mul_le.2 (h_int P hP c (ENNReal.le_inv_iff_mul_le.1 hc.le))
    exact (add_le_add_right h_le _).trans_eq
      (add_tsub_cancel_of_le (hE.mem.lintegral_le_one hP))
  -- by admissibility, `E + g` is quasi-surely `E`
  have h_eq := (isAdmissibleEVar_iff_forall_le.1 hE).2 _ h_add fun ω ↦ le_self_add
  have hg0 : g =ᵐ[R] 0 := by
    refine hRS.ae_of_forall_ae (hg (measurableSet_singleton 0)) fun P hP ↦ ?_
    filter_upwards [ae_of_eventually_quasiSure h_eq hP, hE.mem.ae_ne_top hP] with ω hω hω_top
    simpa [hω_top] using hω
  rw [← Measure.withDensity_rnDeriv_eq ν R hνR, withDensity_congr_ae hg0, withDensity_zero]

/-- **Every admissible e-variable of a dominated null has a certificate** (one direction of
[EVR26, Note 46, Theorem 7]). Let `S` be a nonempty null and `R` a finite measure with the same
null sets as `S`. For an admissible e-variable `E`, there are finite mixtures `μ k` of members of
`S` and finite multiples `c k` such that the deficits `c k * (1 - ∫⁻ E ∂(μ k))` are at most `1` and
the densities of `c k • μ k` with respect to `R` tend to `∞` in `R`-measure. -/
theorem IsAdmissibleEVar.exists_tendsto_measure_rnDeriv_le [IsFiniteMeasure R]
    (hRS : R.AbsolutelyContinuousSet S) (hSR : ∀ P ∈ S, P ≪ R) (hne : S.Nonempty)
    (hE : IsAdmissibleEVar E S) :
    ∃ (μ : ℕ → Measure Ω) (c : ℕ → ℝ≥0), (∀ k, μ k ∈ convexHull ℝ≥0∞ S) ∧
      (∀ k, c k * (1 - ∫⁻ ω, E ω ∂(μ k)) ≤ 1) ∧
      ∀ M : ℝ≥0, Tendsto (fun k ↦ R {ω | (c k • μ k).rnDeriv R ω ≤ M}) atTop (𝓝 0) := by
  -- by the bipolar theorem, the closed solid convex hull of the densities of the multiples of
  -- bounded deficit contains every constant
  have h_hull (n : ℕ) : (fun _ ↦ (n : ℝ≥0∞)) ∈
      closedSolidConvexHull R ((fun m ↦ m.rnDeriv R) '' boundedDeficit E S) := by
    obtain ⟨P, hP⟩ := hne
    refine mem_closedSolidConvexHull_of_isEVar
      (Nonempty.image _ ⟨0, P, subset_convexHull _ _ hP, 0, by simp, by simp⟩)
      (forall_mem_image.2 fun m _ ↦ Measure.measurable_rnDeriv m R)
      (.of_forall fun _ ↦ ENNReal.natCast_ne_top n) ⟨measurable_const, fun ν ⟨hν, hν_fin, hνR⟩ ↦ ?_⟩
    rw [eq_zero_of_mem_polarNull_boundedDeficit hRS hSR hE hνR hν]
    simp
  -- so some multiple of bounded deficit has a density at least `k + 1` outside a small set
  have h_ex (k : ℕ) : ∃ μ ∈ convexHull ℝ≥0∞ S, ∃ c : ℝ≥0, c * (1 - ∫⁻ ω, E ω ∂μ) ≤ 1 ∧
      R {ω | (c • μ).rnDeriv R ω < k + 1} ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    obtain ⟨m, hm, p, hp, hpm, hpR⟩ := exists_withDensity_le_of_mem_closedSolidConvexHull
      (t := 2⁻¹) (δ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) Measure.AbsolutelyContinuous.rfl
      convex_boundedDeficit (h_hull (2 * (k + 1))) (by simp) (by simp)
    have : SFinite m :=
      sfinite_of_absolutelyContinuous (absolutelyContinuous_of_mem_boundedDeficit hSR hm)
    have hp_le := Measure.le_rnDeriv_of_withDensity_le hp.aemeasurable hpm
    obtain ⟨μ, hμ, c, rfl, hc⟩ := hm
    refine ⟨μ, hμ, c, mul_one_sub_lintegral_le_one_iff.2 hc, (measure_mono_ae ?_).trans hpR⟩
    filter_upwards [hp_le] with ω hω hlt
    refine (hω.trans_lt hlt).trans_eq ?_
    push_cast
    rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  choose μ hμ c hc hR using h_ex
  refine ⟨μ, c, hμ, hc, fun M ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (.of_forall fun _ ↦ zero_le)
    ?_
  filter_upwards [eventually_ge_atTop ⌈M⌉₊] with k hk
  refine (measure_mono fun ω hω ↦ ?_).trans (hR k)
  have hMk : M < k + 1 := (Nat.le_ceil M).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hk)
  rw [mem_ofPred_eq] at hω ⊢
  exact hω.trans_lt (by exact_mod_cast hMk)

/-- **Admissibility for a dominated null** [EVR26, Note 46, Theorem 7]. Let `S` be a nonempty null
and `R` a finite measure with the same null sets as `S`. An e-variable `E` is admissible exactly
when there are finite mixtures `μ k` of members of `S` and finite multiples `c k` such that the
deficits `c k * (1 - ∫⁻ E ∂(μ k))` are at most `1` and the densities of `c k • μ k` with respect to
`R` tend to `∞` in `R`-measure. -/
theorem isAdmissibleEVar_iff_exists_tendsto_measure_rnDeriv_le [IsFiniteMeasure R]
    (hRS : R.AbsolutelyContinuousSet S) (hSR : ∀ P ∈ S, P ≪ R) (hne : S.Nonempty) :
    IsAdmissibleEVar E S ↔ IsEVar E S ∧
      ∃ (μ : ℕ → Measure Ω) (c : ℕ → ℝ≥0), (∀ k, μ k ∈ convexHull ℝ≥0∞ S) ∧
        (∀ k, c k * (1 - ∫⁻ ω, E ω ∂(μ k)) ≤ 1) ∧
        ∀ M : ℝ≥0, Tendsto (fun k ↦ R {ω | (c k • μ k).rnDeriv R ω ≤ M}) atTop (𝓝 0) :=
  ⟨fun hE ↦ ⟨hE.mem, hE.exists_tendsto_measure_rnDeriv_le hRS hSR hne⟩,
    fun ⟨hE, _, _, hμ, hc, h⟩ ↦ hE.isAdmissibleEVar_of_tendsto_measure_rnDeriv_le hSR
      ENNReal.one_ne_top (.of_forall fun k ↦ convexHull_subset_effectiveSet (hμ k))
      (.of_forall hc) h⟩

end ProbabilityTheory
