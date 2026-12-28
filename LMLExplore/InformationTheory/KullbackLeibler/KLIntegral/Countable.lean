/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.LikelihoodRatio
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The relative entropy `klIntegral` on a countable space

On a countable space, Statlib's divergence `klIntegral μ ν` of finite measures is the mean under `μ`
of `log (μ {x} / ν {x})`, with the value `⊤` when `μ` charges a point of mass zero under `ν`.

If the singletons are measurable, it is lower semicontinuous for the convergence of the masses of
the points, in the following sense. Along a filter, let the masses of the points under `νs i` tend
to those under `ν`, where the measures `νs i` have bounded masses, and let the masses of the points
under `μs i` tend to those under `μ`, together with the total masses. Then
`klIntegral μ ν ≤ liminf klIntegral (μs i) (νs i)`.
The limit `ν` can have a smaller mass than the measures `νs i`: mass can escape to infinity. So the
statement does not follow from the lower semicontinuity for the convergence of the measures of all
the measurable sets (`ProbabilityTheory.klIntegral_le_liminf_of_tendsto_measure`).

## Main statements

* `ProbabilityTheory.klIntegral_eq_eintegral_log_measure_singleton_div`: for finite measures on a
  countable space, `klIntegral μ ν = ∫ᵉ x, log (μ {x} / ν {x}) ∂μ`.
* `ProbabilityTheory.klIntegral_le_liminf_of_tendsto_measure_singleton`: the lower semicontinuity
  for the convergence of the masses of the points, on a countable space with measurable singletons.

## Implementation notes

The lower semicontinuity is proved with the variational formula. A test function `f` is replaced by
a function which is `f` on a finite set and a negative constant `-L` elsewhere: its integrals depend
only on the masses of finitely many points and on the total mass, and the integral of its
exponential off the finite set is at most `exp (-L)` times the mass.

Adapted from `EValuesResearch/Results/DependentNulls/CountableBasic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the argument is a step of the lower
semicontinuity of a divergence rate.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {α : Type*} {mα : MeasurableSpace α} [Countable α] [MeasurableSingletonClass α]
  {μ ν : Measure α} [IsFiniteMeasure μ]

omit [MeasurableSingletonClass α] in
/-- On a countable space, `klIntegral μ ν` is the expected logarithm under `μ` of the ratio
`μ {x} / ν {x}` of the masses of the points, for all finite measures `μ` and `ν`: both sides are
`⊤` when `μ` charges a point of mass zero under `ν`. -/
theorem klIntegral_eq_eintegral_log_measure_singleton_div [IsFiniteMeasure ν] :
    klIntegral μ ν = ∫ᵉ x, ENNReal.log (μ {x} / ν {x}) ∂μ := by
  rw [klIntegral_eq_eintegral_log_likelihoodRatio]
  refine eintegral_congr_ae (ae_iff_of_countable.2 fun x hx ↦ ?_)
  rw [likelihoodRatio_eq_div_of_measure_singleton_ne_zero (by simp [hx])]

omit [Countable α] in
/-- The integral of a function that is constant off a finite set `F`, in terms of the masses of the
points of `F` and of the total mass. -/
private lemma integral_ite_mem_finset [DecidableEq α] (F : Finset α) (h : α → ℝ) (a : ℝ) :
    ∫ x, (if x ∈ F then h x else a) ∂μ = ∑ x ∈ F, μ.real {x} * (h x - a) + a * μ.real univ := by
  have hF : IntegrableOn (fun x ↦ h x - a) F μ := .finset
  have h1 (x : α) : (if x ∈ F then h x else a) = (F : Set α).indicator (fun x ↦ h x - a) x + a := by
    by_cases hx : x ∈ F <;> simp [hx]
  simp_rw [h1]
  rw [integral_add ((integrable_indicator_iff F.measurableSet).2 hF) (integrable_const a),
    integral_indicator F.measurableSet, setIntegral_finset _ hF, integral_const, smul_eq_mul,
    mul_comm a]
  simp_rw [smul_eq_mul]

/-- **Truncation of a test function.** For `|f| ≤ C`, a real `m` and `δ > 0`, there are a finite set
`F` and a constant `L ≥ C` with `exp (-L) * m < δ` such that the function equal to `f` on `F` and to
`-L` off `F` has an integral under `μ` larger than that of `f` minus `δ`. -/
private lemma exists_finset_sub_lt_integral_ite [DecidableEq α] {f : α → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset α) (L : ℝ), C ≤ L ∧ Real.exp (-L) * m < δ ∧
      ∫ x, f x ∂μ - δ < ∫ x, (if x ∈ F then f x else -L) ∂μ := by
  obtain ⟨L, hLδ, hCL⟩ : ∃ L : ℝ, Real.exp (-L) * m < δ ∧ C ≤ L := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const m
    rw [zero_mul] at h
    exact ((h.eventually_lt_const hδ).and (eventually_ge_atTop C)).exists
  have hlim : Tendsto (fun F : Finset α ↦ ∫ x, (if x ∈ F then f x else -L) ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L)
      (.of_forall fun F ↦ (measurable_of_countable _).aestronglyMeasurable)
      (.of_forall fun F ↦ .of_forall fun x ↦ ?_) (integrable_const _) (.of_forall fun x ↦ ?_)
    · have hxL := (hC x).trans hCL
      split_ifs
      · exact hxL
      · exact (norm_neg L).trans_le (Real.norm_of_nonneg ((abs_nonneg _).trans hxL)).le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {x}] with F hF
      rw [ite_eq_left (Finset.singleton_subset_iff.1 hF)]
  obtain ⟨F, hF⟩ := (hlim.eventually_const_lt (sub_lt_self _ hδ)).exists
  exact ⟨F, L, hCL, hLδ, hF⟩

/-- **The relative entropy is lower semicontinuous for the convergence of the masses of the
points.** On a countable space with measurable singletons, let `μ` and the `μs i` be finite
measures. Along a filter, let the masses of the points and the total masses of the measures `μs i`
tend to those of `μ`, and let the masses `νs i {x}` of the points tend to `ν {x}`, for measures
`νs i` whose masses are eventually at most a finite constant `c`. Then
`klIntegral μ ν ≤ liminf klIntegral (μs i) (νs i)`. The limit `ν` can have a smaller mass than the
measures `νs i`. -/
theorem klIntegral_le_liminf_of_tendsto_measure_singleton {ι : Type*} {l : Filter ι}
    {μs νs : ι → Measure α} [∀ i, IsFiniteMeasure (μs i)] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x})))
    (hμ_univ : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ))) (hνc : ∀ᶠ i in l, νs i univ ≤ c)
    (hν : ∀ x, Tendsto (fun i ↦ νs i {x}) l (𝓝 (ν {x}))) :
    klIntegral μ ν ≤ liminf (fun i ↦ klIntegral (μs i) (νs i)) l := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have : IsFiniteMeasure ν := ⟨((measure_le_liminf_of_tendsto_measure_singleton hν univ).trans
    (liminf_le_of_frequently_le' hνc.frequently)).trans_lt hc.lt_top⟩
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  induction t using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd ht not_top_lt
  | coe t =>
  rw [EReal.coe_lt_coe_iff] at ht
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧
      t + 2 * δ < ∫ x, f x ∂μ - ∫ x, Real.exp (f x) ∂ν + μ.real univ :=
    ⟨(∫ x, f x ∂μ - ∫ x, Real.exp (f x) ∂ν + μ.real univ - t) / 3, by linarith, by linarith⟩
  obtain ⟨F, L, hCL, hLδ, hF⟩ := exists_finset_sub_lt_integral_ite (μ := μ) hC c.toReal hδ
  -- a lower bound of the value of the truncated function, which converges
  have hreal {ρs : ι → Measure α} {ρ : Measure α} [IsFiniteMeasure ρ] {s : Set α}
      (h : Tendsto (fun i ↦ ρs i s) l (𝓝 (ρ s))) :
      Tendsto (fun i ↦ (ρs i).real s) l (𝓝 (ρ.real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ s)).comp h
  have hlim := (((tendsto_finsetSum F fun x _ ↦ (hreal (hμ x)).mul_const (f x - -L)).add
    ((hreal hμ_univ).const_mul (-L))).sub ((tendsto_finsetSum F fun x _ ↦
      (hreal (hν x)).mul_const (Real.exp (f x))).add_const (Real.exp (-L) * c.toReal))).add
    (hreal hμ_univ)
  rw [← integral_ite_mem_finset] at hlim
  have hint := LMLExplore.integrable_exp_of_abs_le hf hC ν
  have hνF : ∑ x ∈ F, ν.real {x} * Real.exp (f x) ≤ ∫ x, Real.exp (f x) ∂ν := by
    simp only [← smul_eq_mul]
    rw [← setIntegral_finset _ hint.integrableOn]
    exact setIntegral_le_integral hint (.of_forall fun x ↦ (Real.exp_pos _).le)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hνc, hlim.eventually_const_lt (by linarith : t < _)] with i hi hit
  have : IsFiniteMeasure (νs i) := ⟨hi.trans_lt hc.lt_top⟩
  have hg (x : α) : |if x ∈ F then f x else -L| ≤ L := by
    have hxL := (hC x).trans hCL
    split_ifs
    · exact hxL
    · exact (abs_neg L).trans_le (abs_of_nonneg ((abs_nonneg _).trans hxL)).le
  refine (EReal.coe_le_coe_iff.2 (hit.le.trans ?_)).trans
    (integral_sub_integral_exp_add_le_klIntegral
      (LMLExplore.integrable_of_abs_le (measurable_of_countable _) hg (μs i))
      (LMLExplore.integrable_exp_of_abs_le (measurable_of_countable _) hg (νs i)))
  -- the exponential of the truncated function has an integral at most the one in the lower bound
  simp only [apply_ite Real.exp, integral_ite_mem_finset]
  gcongr
  · exact sub_le_self _ (Real.exp_pos _).le
  · exact ENNReal.toReal_mono hc hi

end ProbabilityTheory
