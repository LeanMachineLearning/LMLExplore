/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.TestEnvelope
public import LMLExplore.Identification.Task.TransportationCost
public import LMLExplore.Probability.Distributions.ExponentialFamily.Mean
import LMLExplore.Identification.Task.DesignRate.Basic
import LMLExplore.Identification.Task.DesignRate.TestEnvelope
import LMLExplore.Identification.Task.ExpFamily
import LMLExplore.Probability.Distributions.ExponentialFamily.RateFunction

/-!
# The rate of the designs of an identification task on exponential families

Consider an identification task on vectors of means of per-arm exponential families: for every arm
`a`, `S a` is a set of means of the exponential family of a measure `ρ a` and a measurable
statistic `T a`, with divergence `d_a`, the law of the arm `a` at a vector of means `μ ∈ ∏ a, S a`
is the member of mean `μ a` of that family, and the alternatives to the answer `i` are vectors of
means in `∏ a, S a`. The tasks on the product model `LMLExplore.Identification.productBandit` of
these members, with admissible models in `∏ a, S a`, are examples.

Take the statistic `T a` as the only test function of the arm `a`
(`LMLExplore/EValues/BipolarRate/Design/TestEnvelope.lean`). At the laws of the arms at a vector of
means `θ`, against the laws of the arms at the alternatives to `i`,
`Ψ_w = ⨅ λ ∈ ¬i, ∑ a, w a d_a(θ a, λ a)` is the cost `D(θ, w, ¬i)` of the alternatives, and its
envelope `Ψ^T_w` is the supremum of `⨅ κ ∈ V, ⨅ λ ∈ ¬i, ∑ a, w a KL(κ a, ν_a(λ))` over the sets `V`
of the instances `κ` of probability measures whose means `∫ T a dκ a` are in a box around `θ`. If
every `S a` is a neighbourhood of `θ a` and `θ' ↦ D(θ', w, ¬i)` is lower semicontinuous at `θ` on
`∏ a, S a`, then `Ψ^T_w = Ψ_w`: an instance `κ` with means `y ∈ ∏ a, S a` costs at least the model
`y`, since the member of mean `y a` minimizes the relative entropy to each member of the family
among the laws under which `T a` has mean `y a`
(`MeasureTheory.Measure.klDiv_expFamily_natParam_integral_le_klDiv`). By the bounds `Ψ^T ≤ D ≤ Ψ`
on the growth `D` of the designs [EVR26, Note 55, Proposition 8], the growth of the designs
proportional to `x` is then `D(x) = ⨅ λ ∈ ¬i, ∑ a, x a d_a(θ a, λ a)`, and the rate of the designs
is `D* = D(θ, ¬i)`, which is `1 / T*(θ)` when `i` is the single correct answer of `θ`. The
statistics may be unbounded, and no algorithm is involved. This generalizes [EVR26, Note 55,
Corollary 10], on best arm identification in one exponential family, which is the case of
`LMLExplore/Identification/Task/BestArm/DesignRate.lean`.

When every `S a` is the set of all the means of the family and the divergence `d_a(y, z)` is
unbounded as `z` moves away from `y` on either side within the means, the semicontinuity holds at
every vector of means, for every answer
(`LMLExplore.Identification.IdentTask.continuousOn_altCost_of_isDivergenceOn`).

## Main statements

In the namespace `LMLExplore.Identification.IdentTask`:

* `altCost_integral_le_weightedKLInf_expFamily`: the cost of the alternatives at the means of an
  instance is at most `Ψ_w` at that instance.
* `testEnvelope_eq_weightedKLInf_expFamily`: `Ψ^T_w = Ψ_w` at `θ` where `θ' ↦ D(θ', w, ¬i)` is
  lower semicontinuous.
* `designGrowth_eq_iInf_sum_mul_expFamilyDiv`: `D(x) = ⨅ λ ∈ ¬i, ∑ a, x a d_a(θ a, λ a)` where
  `θ' ↦ D(θ', x, ¬i)` is lower semicontinuous.
* `designRate_eq_answerValue_expFamily`, `designRate_eq_inv_charTime_expFamily`: if the costs are
  lower semicontinuous at `θ` for the allocations with rational coordinates, `D* = D(θ, ¬i)`, and
  `D* = 1 / T*(θ)` when `i` is the single correct answer of `θ`.
* `testEnvelope_eq_weightedKLInf_expFamily_of_unbounded`,
  `designGrowth_eq_iInf_sum_mul_expFamilyDiv_of_unbounded`,
  `designRate_eq_answerValue_expFamily_of_unbounded`,
  `designRate_eq_inv_charTime_expFamily_of_unbounded`: the same at every vector of means, for
  divergences unbounded on each side of every mean.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignExpFamily.lean` (commit
`cb8238f`) in the paper project `RemyDegenne/evalues_research`, which treats best arm
identification in one exponential family, rewritten on the API of LMLExplore for every task on
per-arm exponential families. The laws of the arms are prescribed on `∏ a, S a` only, so that the
bandits of the task need not be `productBandit`, and the models `θ` need not be admissible.

The semicontinuity is assumed at each vector of weights. By
`LMLExplore.Identification.IdentTask.lowerSemicontinuousWithinAt_altCost_of_forall_mem_simplex`, it
holds at every vector of nonnegative weights as soon as it holds at the allocations of the simplex.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Proposition 8 and Corollary 10.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification.IdentTask

variable {α ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {task : IdentTask α (α → ℝ) ℐ 𝓨} {ρ : α → Measure 𝓨} {T : α → 𝓨 → ℝ} {S : α → Set ℝ}
  {θ w : α → ℝ} {i : ℐ} {x : α → ℝ≥0}

/-- For arms in exponential families in the mean parametrization, the statistic of an arm is
integrable under the law of the arm at every vector of means in `∏ a, S a`. -/
lemma integrable_statistic_expFamily (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (hθ : ∀ a, θ a ∈ S a) (a : α) : Integrable (T a) (task.ν θ a) := by
  rw [hν θ hθ a]
  exact Measure.integrable_expFamily
    (Measure.natParam_mem_interior_integrableExpSet (hS a (hθ a)))

variable [Fintype α]

/-! ### The envelope of the statistics -/

/-- **The cost of the alternatives at the means of an instance**, a step of [EVR26, Note 55, proof
of Corollary 10]. For a task on per-arm exponential families, let the alternatives to `i` be in
`∏ a, S a`, and let `κ` be an instance of probability measures under which the statistics are
integrable, with means `y a = ∫ T a dκ a` in `S a`. Then the cost `D(y, w, ¬i)` of the alternatives
at the model `y` is at most `⨅ λ ∈ ¬i, ∑ a, w a KL(κ a, ν_a(λ))`, a negative weight counting
as `0`. -/
theorem altCost_integral_le_weightedKLInf_expFamily
    (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ S a) {κ : α → Measure 𝓨}
    [∀ a, IsProbabilityMeasure (κ a)] (hκ : ∀ a, Integrable (T a) (κ a))
    (hκS : ∀ a, ∫ y, T a y ∂κ a ∈ S a) (w : α → ℝ) :
    task.altCost (fun a ↦ ∫ y, T a y ∂κ a) w i ≤
      weightedKLInf κ ((fun θ' a ↦ task.ν θ' a) '' task.alt i) (fun a ↦ (w a).toNNReal) := by
  rw [weightedKLInf_def, iInf_image, altCost_def]
  refine iInf₂_mono fun θ' hθ' ↦ ?_
  simp_rw [cost_def, ENNReal.ofNNReal_toNNReal]
  gcongr with a
  have hθ'S := h_alt θ' hθ'
  rw [hν _ hκS a, hν θ' hθ'S a]
  exact Measure.klDiv_expFamily_natParam_integral_le_klDiv (hκ a) (hS a (hκS a))
    (interior_subset (Measure.natParam_mem_interior_integrableExpSet (hS a (hθ'S a))))

/-- **The envelope of the statistics of exponential families**, for every task: best arm
identification in one family is a step of [EVR26, Note 55, proof of Corollary 10]. For a task on
per-arm exponential families, let the alternatives to `i` be in `∏ a, S a`, let `θ` be a vector of
means such that `S a` is a neighbourhood of `θ a` for every arm `a`, and let `θ' ↦ D(θ', w, ¬i)` be
lower semicontinuous at `θ` on `∏ a, S a`. Then, at the laws of the arms at `θ` and against the laws
of the arms at the alternatives to `i`, the envelope `Ψ^T_w` of the statistics is `Ψ_w`. -/
theorem testEnvelope_eq_weightedKLInf_expFamily
    (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ S a) (hθ : ∀ a, S a ∈ 𝓝 (θ a))
    (hw : LowerSemicontinuousWithinAt (fun θ' ↦ task.altCost θ' w i) (univ.pi S) θ) :
    testEnvelope (fun a ↦ {T a}) (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
        (fun a ↦ (w a).toNNReal) =
      weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
        (fun a ↦ (w a).toNNReal) := by
  have hθS (a : α) : θ a ∈ S a := mem_of_mem_nhds (hθ a)
  refine le_antisymm (testEnvelope_le_weightedKLInf _ _ _ _)
    (le_of_forall_lt fun b hb ↦ lt_testEnvelope_iff.2 ?_)
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  -- a cube of means around `θ`, in `∏ a, S a`, on which the cost stays above `b'`
  rw [task.weightedKLInf_toNNReal_eq_altCost] at hb'
  have hSθ : univ.pi S ∈ 𝓝 θ := set_pi_mem_nhds finite_univ fun a _ ↦ hθ a
  have hwb' := hw b' hb'
  rw [nhdsWithin_eq_nhds.2 hSθ] at hwb'
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff.1 (hwb'.and hSθ)
  -- the box of the instances whose means are within `δ / 2` of `θ`
  refine ⟨fun a ↦ {T a}, fun a _ ↦ θ a, δ / 2, fun a ↦ by simp,
    ⟨fun a ↦ inferInstance, fun a g hg ↦ ?_, fun a g hg ↦ ?_⟩,
    hbb'.trans_le (le_iInf₂ fun κ hκ ↦ ?_)⟩
  · rw [Finset.mem_singleton.1 hg]
    exact integrable_statistic_expFamily hS hν hθS a
  · rw [Finset.mem_singleton.1 hg, hν θ hθS a,
      Measure.integral_expFamily_natParam (hS a (hθS a)), sub_self, abs_zero]
    exact half_pos hδ
  · rw [ProbabilityTheory.mem_testBox] at hκ
    have (a : α) : IsProbabilityMeasure (κ a) := (hκ a).1
    have hκT (a : α) : Integrable (T a) (κ a) ∧ |∫ y, T a y ∂κ a - θ a| ≤ δ / 2 :=
      (hκ a).2 (T a) (Finset.mem_singleton_self _)
    have hdist : dist (fun a ↦ ∫ y, T a y ∂κ a) θ < δ :=
      (dist_pi_lt_iff hδ).2 fun a ↦ (hκT a).2.trans_lt (half_lt_self hδ)
    obtain ⟨hb'κ, hκS⟩ := hδS hdist
    exact hb'κ.le.trans (altCost_integral_le_weightedKLInf_expFamily hS hν h_alt
      (fun a ↦ (hκT a).1) (fun a ↦ hκS a (mem_univ a)) w)

/-- **The envelope of the statistics for unbounded divergences.** For a task on per-arm exponential
families whose divergences `d_a(y, z)` are unbounded as `z` moves away from `y` on either side
within the means, let the alternatives to `i` be vectors of means. Then, at the laws of the arms at
every vector of means `θ` and against the laws of the arms at the alternatives to `i`, the envelope
`Ψ^T_w` of the statistics is `Ψ_w`, for every `w`. -/
theorem testEnvelope_eq_weightedKLInf_expFamily_of_unbounded
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_lt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), z < y ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_gt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), y < z ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ (ρ a).expFamilyMeans (T a))
    (hθ : ∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) (w : α → ℝ) :
    testEnvelope (fun a ↦ {T a}) (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
        (fun a ↦ (w a).toNNReal) =
      weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
        (fun a ↦ (w a).toNNReal) := by
  -- the statistics are not almost everywhere constant: each family has two means
  have hT (a : α) : ∀ c, ¬ T a =ᵐ[ρ a] fun _ ↦ c := by
    obtain ⟨z, hz, hzθ, -⟩ := h_lt a (θ a) (hθ a) 0
    exact Measure.not_ae_eq_const_of_mem_expFamilyMeans hz (hθ a) hzθ.ne
  have hcont := continuousOn_altCost_of_isDivergenceOn (i := i)
    (fun μ hμ μ' hμ' ↦ klDiv_eq_ofReal_expFamilyDiv hν μ' (fun a ↦ hμ' a (mem_univ a)) μ
      fun a ↦ hμ a (mem_univ a))
    (fun a ↦ isDivergenceOn_expFamilyDiv (hT a))
    (fun _ ↦ Measure.convex_expFamilyMeans.ordConnected) h_lt h_gt fun θ' hθ' a _ ↦ h_alt θ' hθ' a
  have hcont' := ContinuousOn.uncurry_right (f := fun μ v ↦ task.altCost μ v i) w (mem_univ w) hcont
  exact testEnvelope_eq_weightedKLInf_expFamily (fun _ ↦ subset_rfl) hν h_alt
    (fun a ↦ Measure.expFamilyMeans_mem_nhds (hT a) (hθ a))
    (hcont' θ fun a _ ↦ hθ a).lowerSemicontinuousWithinAt

/-! ### The growth of the designs -/

/-- The growth of the designs proportional to `x` where the envelope of the statistics is `Ψ_x`. -/
private lemma designGrowth_eq_iInf_sum_mul_expFamilyDiv_of_testEnvelope_eq
    (hT : ∀ a, Measurable (T a)) (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ S a) (hθ : ∀ a, θ a ∈ S a)
    (hx : testEnvelope (fun a ↦ {T a}) (fun a ↦ task.ν θ a)
        ((fun θ' a ↦ task.ν θ' a) '' task.alt i) (fun a ↦ (x a : ℝ).toNNReal) =
      weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
        (fun a ↦ (x a : ℝ).toNNReal)) :
    designGrowth (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) x =
      ((⨅ θ' ∈ task.alt i, ∑ a, (x a : ℝ≥0∞) *
        ENNReal.ofReal ((ρ a).expFamilyDiv (T a) (θ a) (θ' a)) : ℝ≥0∞) : EReal) := by
  simp only [Real.toNNReal_coe] at hx
  rw [designGrowth_eq_weightedKLInf_of_testEnvelope_eq (G := fun a ↦ {T a})
    (task.isProbabilityMeasure_of_mem_image _) (by simpa using hT) ?_ hx,
    weightedKLInf_def, iInf_image]
  · congr 1
    refine iInf_congr fun θ' ↦ iInf_congr fun hθ' ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [hν θ hθ, hν θ' (h_alt θ' hθ'),
      Measure.klDiv_expFamily_natParam (hS a (hθ a)) (hS a (h_alt θ' hθ' a))]
  · rintro _ ⟨θ', hθ', rfl⟩
    simpa using integrable_statistic_expFamily hS hν (h_alt θ' hθ')

/-- **The growth of the designs in exponential families**, generalizing [EVR26, Note 55,
Corollary 10] to every task. For a task on per-arm exponential families with measurable statistics,
let the alternatives to `i` be in `∏ a, S a`, let `θ` be a vector of means such that `S a` is a
neighbourhood of `θ a` for every arm `a`, and let `θ' ↦ D(θ', x, ¬i)` be lower semicontinuous at `θ`
on `∏ a, S a`. Then the growth of the designs proportional to `x`, at the laws of the arms at `θ`
and against the laws of the arms at the alternatives to `i`, is
`⨅ λ ∈ ¬i, ∑ a, x a d_a(θ a, λ a)`. -/
theorem designGrowth_eq_iInf_sum_mul_expFamilyDiv (hT : ∀ a, Measurable (T a))
    (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ S a) (hθ : ∀ a, S a ∈ 𝓝 (θ a))
    (hx : LowerSemicontinuousWithinAt (fun θ' ↦ task.altCost θ' (fun a ↦ (x a : ℝ)) i)
      (univ.pi S) θ) :
    designGrowth (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) x =
      ((⨅ θ' ∈ task.alt i, ∑ a, (x a : ℝ≥0∞) *
        ENNReal.ofReal ((ρ a).expFamilyDiv (T a) (θ a) (θ' a)) : ℝ≥0∞) : EReal) :=
  designGrowth_eq_iInf_sum_mul_expFamilyDiv_of_testEnvelope_eq hT hS hν h_alt
    (fun a ↦ mem_of_mem_nhds (hθ a)) (testEnvelope_eq_weightedKLInf_expFamily hS hν h_alt hθ hx)

/-- **The growth of the designs in exponential families with unbounded divergences.** For a task on
per-arm exponential families with measurable statistics whose divergences `d_a(y, z)` are unbounded
as `z` moves away from `y` on either side within the means, let the alternatives to `i` be vectors
of means. Then, at the laws of the arms at every vector of means `θ` and against the laws of the
arms at the alternatives to `i`, the growth of the designs proportional to `x` is
`⨅ λ ∈ ¬i, ∑ a, x a d_a(θ a, λ a)`, for every `x`. -/
theorem designGrowth_eq_iInf_sum_mul_expFamilyDiv_of_unbounded (hT : ∀ a, Measurable (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_lt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), z < y ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_gt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), y < z ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ (ρ a).expFamilyMeans (T a))
    (hθ : ∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) (x : α → ℝ≥0) :
    designGrowth (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) x =
      ((⨅ θ' ∈ task.alt i, ∑ a, (x a : ℝ≥0∞) *
        ENNReal.ofReal ((ρ a).expFamilyDiv (T a) (θ a) (θ' a)) : ℝ≥0∞) : EReal) :=
  designGrowth_eq_iInf_sum_mul_expFamilyDiv_of_testEnvelope_eq hT (fun _ ↦ subset_rfl) hν h_alt hθ
    (testEnvelope_eq_weightedKLInf_expFamily_of_unbounded hν h_lt h_gt h_alt hθ _)

/-! ### The rate of the designs -/

/-- **The rate of the designs in exponential families is the value of the game**, generalizing
[EVR26, Note 55, Corollary 10] to every task. For a task on per-arm exponential families with
measurable statistics, let the alternatives to `i` be in `∏ a, S a`, let `θ` be a vector of means
such that `S a` is a neighbourhood of `θ a` for every arm `a`, and let `θ' ↦ D(θ', w, ¬i)` be lower
semicontinuous at `θ` on `∏ a, S a` for every allocation `w` with rational coordinates. Then, at the
laws of the arms at `θ`, the rate of the designs against the alternatives to `i` is the value
`D(θ, ¬i)` of the pure exploration game. -/
theorem designRate_eq_answerValue_expFamily (hT : ∀ a, Measurable (T a))
    (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ S a) (hθ : ∀ a, S a ∈ 𝓝 (θ a))
    (h : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ range ((↑) : ℚ → ℝ)) →
      LowerSemicontinuousWithinAt (fun θ' ↦ task.altCost θ' w i) (univ.pi S) θ) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      (task.answerValue θ i : EReal) :=
  task.designRate_eq_answerValue_of_testEnvelope_eq (G := fun a ↦ {T a}) (by simpa using hT)
    (fun θ' hθ' ↦ by simpa using integrable_statistic_expFamily hS hν (h_alt θ' hθ'))
    fun w hw hwq ↦ testEnvelope_eq_weightedKLInf_expFamily hS hν h_alt hθ (h w hw hwq)

/-- **`D* = 1 / T*` in exponential families**, generalizing [EVR26, Note 55, Corollary 10] to every
task. For a task on per-arm exponential families with measurable statistics, let `i` be the single
correct answer of a vector of means `θ` such that `S a` is a neighbourhood of `θ a` for every arm
`a`, let the alternatives to `i` be in `∏ a, S a`, and let `θ' ↦ D(θ', w, ¬i)` be lower
semicontinuous at `θ` on `∏ a, S a` for every allocation `w` with rational coordinates. Then, at the
laws of the arms at `θ`, the rate of the designs against the alternatives to `i` is the inverse
`1 / T*(θ)` of the characteristic time [GK16]. -/
theorem designRate_eq_inv_charTime_expFamily (hi : task.correct θ = {i})
    (hT : ∀ a, Measurable (T a)) (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ S a) (hθ : ∀ a, S a ∈ 𝓝 (θ a))
    (h : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ range ((↑) : ℚ → ℝ)) →
      LowerSemicontinuousWithinAt (fun θ' ↦ task.altCost θ' w i) (univ.pi S) θ) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      ((task.charTime θ)⁻¹ : ℝ≥0∞) := by
  rw [designRate_eq_answerValue_expFamily hT hS hν h_alt hθ h, task.charTime_eq_inv_answerValue hi,
    inv_inv]

/-- **The rate of the designs in exponential families with unbounded divergences is the value of the
game.** For a task on per-arm exponential families with measurable statistics whose divergences
`d_a(y, z)` are unbounded as `z` moves away from `y` on either side within the means, let the
alternatives to `i` be vectors of means. Then, at the laws of the arms at every vector of means `θ`,
the rate of the designs against the alternatives to `i` is the value `D(θ, ¬i)` of the pure
exploration game. -/
theorem designRate_eq_answerValue_expFamily_of_unbounded (hT : ∀ a, Measurable (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_lt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), z < y ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_gt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), y < z ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ (ρ a).expFamilyMeans (T a))
    (hθ : ∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      (task.answerValue θ i : EReal) :=
  task.designRate_eq_answerValue_of_testEnvelope_eq (G := fun a ↦ {T a}) (by simpa using hT)
    (fun θ' hθ' ↦ by
      simpa using integrable_statistic_expFamily (fun _ ↦ subset_rfl) hν (h_alt θ' hθ'))
    fun w _ _ ↦ testEnvelope_eq_weightedKLInf_expFamily_of_unbounded hν h_lt h_gt h_alt hθ w

/-- **`D* = 1 / T*` in exponential families with unbounded divergences.** For a task on per-arm
exponential families with measurable statistics whose divergences `d_a(y, z)` are unbounded as `z`
moves away from `y` on either side within the means, let `i` be the single correct answer of a
vector of means `θ`, and let the alternatives to `i` be vectors of means. Then, at the laws of the
arms at `θ`, the rate of the designs against the alternatives to `i` is the inverse `1 / T*(θ)` of
the characteristic time [GK16]. -/
theorem designRate_eq_inv_charTime_expFamily_of_unbounded (hi : task.correct θ = {i})
    (hT : ∀ a, Measurable (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_lt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), z < y ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_gt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), y < z ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, θ' a ∈ (ρ a).expFamilyMeans (T a))
    (hθ : ∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      ((task.charTime θ)⁻¹ : ℝ≥0∞) := by
  rw [designRate_eq_answerValue_expFamily_of_unbounded hT hν h_lt h_gt h_alt hθ,
    task.charTime_eq_inv_answerValue hi, inv_inv]

end LMLExplore.Identification.IdentTask
