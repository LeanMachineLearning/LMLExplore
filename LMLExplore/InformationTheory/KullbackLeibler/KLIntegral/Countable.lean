/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import LMLExplore.InformationTheory.KullbackLeibler.Continuity
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.LikelihoodRatio
import LMLExplore.MeasureTheory.Integral.Bochner.Set
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import TauCeti.Topology.Instances.EReal

/-!
# The relative entropy `klIntegral` on a countable space

On a countable space, Statlib's divergence `klIntegral μ ν` of finite measures is the mean under `μ`
of `log (μ {x} / ν {x})`, with the value `⊤` when `μ` charges a point of mass zero under `ν`.

If the singletons are measurable, it is lower semicontinuous for the convergence of the masses of
the points, in the following sense. Along a filter, let the masses of the points under `νs i` tend
to those under `ν`, where the measures `νs i` have bounded masses, and let the masses of the points
under `μs i` tend to those under a finite measure `μ`, together with the total masses. Then
`klIntegral μ ν ≤ liminf klIntegral (μs i) (νs i)`.
The limit `ν` can have a smaller mass than the measures `νs i`: mass can escape to infinity. So the
statement does not follow from the lower semicontinuity for the convergence of the measures of all
the measurable sets (`ProbabilityTheory.klIntegral_le_liminf_of_tendsto_measure`).

On a finite space no mass escapes, and `klIntegral (μs i) (νs i)` tends to `klIntegral μ ν` if every
point of mass zero under both `μ` and `ν` has eventually mass zero under `μs i`. In particular, for
a continuous map `g` from a topological space to a finite discrete space, `klIntegral μ (R.map g)`
is a continuous function of the finite measure `R`, for the topology of weak convergence.

## Main statements

* `ProbabilityTheory.klIntegral_eq_eintegral_log_measure_singleton_div`: for finite measures on a
  countable space, `klIntegral μ ν = ∫ᵉ x, log (μ {x} / ν {x}) ∂μ`.
* `ProbabilityTheory.klIntegral_le_liminf_of_tendsto_measure_singleton`: the lower semicontinuity
  for the convergence of the masses of the points, on a countable space with measurable singletons.
* `ProbabilityTheory.tendsto_klIntegral_of_tendsto_measure_singleton`: on a finite space with
  measurable singletons, the relative entropies converge, infinite values included, when the masses
  of the points converge to those under finite measures and every point of mass `0` under both
  limits has eventually mass `0` under the first measures.
* `ProbabilityTheory.continuous_klIntegral_map_right`: for a finite measure `μ` on a finite discrete
  space with measurable singletons and a continuous map `g` to this space, `klIntegral μ (R.map g)`
  is weakly continuous in the finite measure `R`.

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

omit mα [Countable α] [MeasurableSingletonClass α] in
/-- For `|f| ≤ C ≤ L`, the function equal to `f` on `F` and to `-L` off `F` is bounded by `L`. -/
private lemma abs_ite_mem_finset_le [DecidableEq α] {f : α → ℝ} {C L : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hCL : C ≤ L) (F : Finset α) (x : α) : |if x ∈ F then f x else -L| ≤ L := by
  have hxL := (hC x).trans hCL
  split_ifs
  · exact hxL
  · exact (abs_neg L).trans_le (abs_of_nonneg ((abs_nonneg _).trans hxL)).le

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
      (.of_forall fun F ↦ .of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_ite_mem_finset_le hC hCL F x)) (integrable_const _) (.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {x}] with F hF
    rw [ite_eq_left (Finset.singleton_subset_iff.1 hF)]
  obtain ⟨F, hF⟩ := (hlim.eventually_const_lt (sub_lt_self _ hδ)).exists
  exact ⟨F, L, hCL, hLδ, hF⟩

/-- **The relative entropy is lower semicontinuous for the convergence of the masses of the
points.** On a countable space with measurable singletons, let `μ` be a finite measure. Along a
filter, let the masses of the points and the total masses of the measures `μs i` tend to those of
`μ`, and let the masses `νs i {x}` of the points tend to `ν {x}`, for measures `νs i` whose masses
are eventually at most a finite constant `c`. Then
`klIntegral μ ν ≤ liminf klIntegral (μs i) (νs i)`. The limit `ν` can have a smaller mass than the
measures `νs i`. -/
theorem klIntegral_le_liminf_of_tendsto_measure_singleton {ι : Type*} {l : Filter ι}
    {μs νs : ι → Measure α} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x})))
    (hμ_univ : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ))) (hνc : ∀ᶠ i in l, νs i univ ≤ c)
    (hν : ∀ x, Tendsto (fun i ↦ νs i {x}) l (𝓝 (ν {x}))) :
    klIntegral μ ν ≤ liminf (fun i ↦ klIntegral (μs i) (νs i)) l := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have : IsFiniteMeasure ν :=
    ⟨(measure_le_of_tendsto_measure_singleton hν hνc.frequently).trans_lt hc.lt_top⟩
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
  have hμ_real := tendsto_measureReal_of_tendsto_measure (measure_ne_top _ _) hμ_univ
  have hlim := (((tendsto_finsetSum F fun x _ ↦ (tendsto_measureReal_of_tendsto_measure
    (measure_ne_top _ _) (hμ x)).smul_const (f x - -L)).add (hμ_real.smul_const (-L))).sub
      ((tendsto_finsetSum F fun x _ ↦ (tendsto_measureReal_of_tendsto_measure
        (measure_ne_top _ _) (hν x)).mul_const (Real.exp (f x))).add_const
          (c.toReal * Real.exp (-L)))).add hμ_real
  rw [← integral_ite_mem_finset] at hlim
  have hint := LMLExplore.integrable_exp_of_abs_le hf hC ν
  have hνF : ∑ x ∈ F, ν.real {x} * Real.exp (f x) ≤ ∫ x, Real.exp (f x) ∂ν := by
    simp only [← smul_eq_mul]
    rw [← setIntegral_finset _ hint.integrableOn]
    exact setIntegral_le_integral hint (.of_forall fun x ↦ (Real.exp_pos _).le)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hμ_univ.eventually_lt_const (measure_lt_top μ univ), hνc,
    hlim.eventually_const_lt (by linarith : t < _)] with i hμi hi hit
  have : IsFiniteMeasure (μs i) := ⟨hμi⟩
  have : IsFiniteMeasure (νs i) := ⟨hi.trans_lt hc.lt_top⟩
  have hg := abs_ite_mem_finset_le hC hCL F
  refine (EReal.coe_le_coe_iff.2 (hit.le.trans ?_)).trans
    (integral_sub_integral_exp_add_le_klIntegral
      (LMLExplore.integrable_of_abs_le (measurable_of_countable _) hg (μs i))
      (LMLExplore.integrable_exp_of_abs_le (measurable_of_countable _) hg (νs i)))
  -- the exponential of the truncated function has an integral at most the one in the lower bound
  simp only [apply_ite Real.exp, integral_ite_mem_finset, smul_eq_mul]
  gcongr
  · exact sub_le_self _ (Real.exp_pos _).le
  · exact ENNReal.toReal_mono hc hi

omit [Countable α] in
/-- **Continuity of the relative entropy on a finite space.** Let the masses of the points under
`μs i` and `νs i` tend to those under finite measures `μ` and `ν`, on a finite space with measurable
singletons. If every point of mass `0` under both `μ` and `ν` has eventually mass `0` under `μs i`,
then `klIntegral (μs i) (νs i)` tends to `klIntegral μ ν`, which may be infinite. The last
hypothesis holds if `μs i = μ` for every `i`. -/
theorem tendsto_klIntegral_of_tendsto_measure_singleton [Finite α] [IsFiniteMeasure ν]
    {ι : Type*} {l : Filter ι} {μs νs : ι → Measure α}
    (hμ : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x})))
    (hν : ∀ x, Tendsto (fun i ↦ νs i {x}) l (𝓝 (ν {x})))
    (h : ∀ x, μ {x} = 0 → ν {x} = 0 → ∀ᶠ i in l, μs i {x} = 0) :
    Tendsto (fun i ↦ klIntegral (μs i) (νs i)) l (𝓝 (klIntegral μ ν)) := by
  have hμu := tendsto_measure_of_tendsto_measure_singleton hμ univ
  have hνu := tendsto_measure_of_tendsto_measure_singleton hν univ
  have hmass := (tendsto_measureReal_of_tendsto_measure (measure_ne_top μ univ) hμu).sub
    (tendsto_measureReal_of_tendsto_measure (measure_ne_top ν univ) hνu)
  have hlim := EReal.Tendsto.add
    (EReal.tendsto_coe_ennreal.2 (tendsto_klDiv_of_tendsto_measure_singleton hμ hν h))
    (EReal.tendsto_coe.2 hmass) (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  rw [← klIntegral_eq_klDiv_add_coe_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_isFiniteMeasure_of_tendsto_measure_univ hμu,
    eventually_isFiniteMeasure_of_tendsto_measure_univ hνu] with i _ _
    using klIntegral_eq_klDiv_add_coe_sub.symm

omit [Countable α] in
/-- **Weak continuity of the relative entropy between images in a finite space.** For a finite
measure `μ` on a finite discrete space `α` and a continuous map `g` from a topological space to `α`,
the divergence `klIntegral μ (R.map g)`, which may be infinite, is a continuous function of the
finite measure `R`, for the topology of weak convergence. -/
theorem continuous_klIntegral_map_right [Finite α] [TopologicalSpace α] [DiscreteTopology α]
    (μ : Measure α) [IsFiniteMeasure μ] {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {g : Ω → α} (hg : Continuous g) :
    Continuous fun R : FiniteMeasure Ω ↦ klIntegral μ ((R : Measure Ω).map g) := by
  refine continuous_iff_continuousAt.2 fun R ↦ tendsto_klIntegral_of_tendsto_measure_singleton
    (fun _ ↦ tendsto_const_nhds) (fun a ↦ ?_) fun _ hx _ ↦ .of_forall fun _ ↦ hx
  simp only [Measure.map_apply hg.measurable (measurableSet_singleton a)]
  exact (FiniteMeasure.continuous_measure_of_isClopen
    ((isClopen_discrete {a}).preimage hg)).tendsto R

end ProbabilityTheory
