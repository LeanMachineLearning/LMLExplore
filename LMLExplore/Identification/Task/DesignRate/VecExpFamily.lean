/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.TestEnvelope
public import LMLExplore.Identification.Task.TransportationCost
public import TauCeti.Statistics.ExponentialFamily.Basic
import LMLExplore.Identification.Task.DesignRate.Basic
import LMLExplore.Identification.Task.DesignRate.TestEnvelope
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.KullbackLeibler
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Statistics.ExponentialFamily.Moments

/-!
# The rate of the designs of a task on exponential families with vector statistics

Consider an identification task and a set `S` of models at which every arm `a` has a law in an
exponential family with a vector statistic: for a measure `ρ a` and a statistic `T a` with values in
a finite-dimensional real inner product space `E a`, the law of the arm `a` at the model `θ ∈ S` is
the member of natural parameter `η θ a` of the family of `ρ a` and `T a`, in the interior of
`TauCeti.naturalParameterSpace (ρ a) (T a)`. Let the alternatives to the answer `i` be in `S`. The
space of the models is arbitrary, the arms may have different families, with statistics of different
dimensions, and the families need not be minimal.

Take the coordinates `⟪b a j, T a⟫` of the statistic in an orthonormal basis `b a` of `E a` as the
test functions of the arm `a` (`LMLExplore/EValues/BipolarRate/Design/TestEnvelope.lean`). At every
model `θ ∈ S`, the envelope `Ψ^T_w` of these test functions is the cost
`Ψ_w = D(θ, w, ¬i)` of the alternatives, for every `w`: a law `κ` with a mean of the statistic close
to that of the arm `a` at `θ` satisfies `KL(κ, ρ_η) ≥ (1 - ε) KL(ν_a(θ), ρ_η) - ε` for all the
members `ρ_η` of the family of `a` at once
(`MeasureTheory.Measure.exists_forall_mul_klDiv_exponentialFamilyMeasure_le`). So the growth of the
designs proportional to `x` is `D(θ, x, ¬i)`, and the rate of the designs is `D* = D(θ, ¬i)`, which
is `1 / T*(θ)` when `i` is the single correct answer of `θ`. No algorithm is involved. The costs of
the alternatives are not assumed to be lower semicontinuous at `θ`, a hypothesis of [EVR26, Note 71]
and of the results on families with a real statistic
(`LMLExplore/Identification/Task/DesignRate/ExpFamily.lean`).

## Main statements

In the namespace `LMLExplore.Identification.IdentTask`:

* `testEnvelope_eq_weightedKLInf_exponentialFamilyMeasure`: `Ψ^T_w = Ψ_w`.
* `designGrowth_eq_altCost_exponentialFamilyMeasure`: the growth of the designs proportional to `x`
  is `D(θ, x, ¬i)`.
* `designRate_eq_answerValue_exponentialFamilyMeasure`,
  `designRate_eq_inv_charTime_exponentialFamilyMeasure`: `D* = D(θ, ¬i)`, and `D* = 1 / T*(θ)` when
  `i` is the single correct answer of `θ`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨} {E ι : α → Type*}
  [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)] [∀ a, Fintype (ι a)]
  {task : IdentTask α Θ ℐ 𝓨} {ρ : α → Measure 𝓨} {T : (a : α) → 𝓨 → E a} {η : Θ → (a : α) → E a}
  {S : Set Θ} {θ : Θ} {i : ℐ}

/-- For arms in exponential families with vector statistics at the models of `S`, the coordinates
of the statistic of an arm in an orthonormal basis are integrable under the law of the arm at every
model of `S`. -/
lemma integrable_inner_exponentialFamilyMeasure (b : (a : α) → OrthonormalBasis (ι a) ℝ (E a))
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (hθ : θ ∈ S) (a : α) (j : ι a) : Integrable (fun y ↦ ⟪b a j, T a y⟫) (task.ν θ a) := by
  have := (b a).toBasis.finiteDimensional_of_finite
  rw [hν θ hθ a]
  exact ((memLp_exponentialFamilyMeasure (hη θ hθ a) 1).integrable le_rfl).const_inner _

variable [Fintype α]

/-- **The envelope of the coordinates of vector statistics.** For arms in exponential families with
vector statistics at the models of `S`, let `θ ∈ S` and let the alternatives to `i` be in `S`. Then,
at the laws of the arms at `θ` and against the laws of the arms at the alternatives to `i`, the
envelope of the coordinates of the statistics in orthonormal bases is
`Ψ_x = ⨅ λ ∈ ¬i, ∑ a, x a KL(ν_a(θ), ν_a(λ))`, for every `x`. -/
theorem testEnvelope_eq_weightedKLInf_exponentialFamilyMeasure
    (b : (a : α) → OrthonormalBasis (ι a) ℝ (E a))
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (h_alt : task.alt i ⊆ S) (hθ : θ ∈ S) (x : α → ℝ≥0) :
    testEnvelope (fun a ↦ range fun j y ↦ ⟪b a j, T a y⟫) (fun a ↦ task.ν θ a)
        ((fun θ' a ↦ task.ν θ' a) '' task.alt i) x =
      weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) x := by
  classical
  refine testEnvelope_eq_weightedKLInf_of_forall_mul_klDiv_le (fun a ε hε ↦ ?_) x
  have := (b a).toBasis.finiteDimensional_of_finite
  have hint := integrable_inner_exponentialFamilyMeasure b hν hη hθ a
  obtain ⟨r, hr, h⟩ := Measure.exists_forall_mul_klDiv_exponentialFamilyMeasure_le (hη θ hθ a) hε
  refine ⟨Finset.univ.image (fun j y ↦ ⟪b a j, T a y⟫), by simp, by simpa using hint,
    r / (√(Fintype.card (ι a)) + 1), by positivity, ?_⟩
  rintro R hR hRT _ ⟨θ', hθ', rfl⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, forall_and] at hRT
  obtain ⟨hR_int, hR_le⟩ := hRT
  simp only [hν θ hθ a] at hint
  simp only [hν θ hθ a, hν θ' (h_alt hθ') a] at hR_le ⊢
  -- the statistic is integrable under `R`, with a mean close to its mean at `θ`
  have hT : Integrable (T a) R := (b a).repr.toContinuousLinearEquiv.integrable_comp_iff.1
    (.of_eval_piLp fun j ↦ by simpa [OrthonormalBasis.repr_apply_apply] using hR_int j)
  refine h _ (interior_subset (hη θ' (h_alt hθ') a)) R hR hT ?_
  have h_coord (j : ι a) :
      ‖⟪b a j, ∫ y, T a y ∂R - ∫ y, T a y ∂(exponentialFamilyMeasure (ρ a) (T a) (η θ a))⟫‖ ≤
        r / (√(Fintype.card (ι a)) + 1) := by
    rw [inner_sub_right, ← integral_inner hT,
      ← integral_inner ((memLp_exponentialFamilyMeasure (hη θ hθ a) 1).integrable le_rfl)]
    exact hR_le j
  calc ‖∫ y, T a y ∂R - ∫ y, T a y ∂(exponentialFamilyMeasure (ρ a) (T a) (η θ a))‖
  _ ≤ √(Fintype.card (ι a)) * (r / (√(Fintype.card (ι a)) + 1)) :=
    ((b a).norm_le_card_mul_iSup_norm_inner _).trans
      (by gcongr; exact Real.iSup_le h_coord (by positivity))
  _ ≤ r := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith

/-- **The growth of the designs for arms with vector statistics.** For arms in exponential families
with measurable vector statistics at the models of `S`, let `θ ∈ S` and let the alternatives to `i`
be in `S`. Then, at the laws of the arms at `θ` and against the laws of the arms at the alternatives
to `i`, the growth of the designs proportional to `x` is the cost `D(θ, x, ¬i)` of the alternatives,
for every `x`. -/
theorem designGrowth_eq_altCost_exponentialFamilyMeasure [∀ a, FiniteDimensional ℝ (E a)]
    [∀ a, MeasurableSpace (E a)] [∀ a, BorelSpace (E a)] (hT : ∀ a, Measurable (T a))
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (h_alt : task.alt i ⊆ S) (hθ : θ ∈ S) (x : α → ℝ≥0) :
    designGrowth (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) x =
      (task.altCost θ (fun a ↦ (x a : ℝ)) i : EReal) := by
  have b (a : α) := stdOrthonormalBasis ℝ (E a)
  rw [designGrowth_eq_weightedKLInf_of_testEnvelope_eq (task.isProbabilityMeasure_of_mem_image _)
    ?_ ?_ (testEnvelope_eq_weightedKLInf_exponentialFamilyMeasure b hν hη h_alt hθ x),
    ← task.weightedKLInf_toNNReal_eq_altCost]
  · simp only [Real.toNNReal_coe]
  · rintro a _ ⟨j, rfl⟩
    exact (hT a).const_inner
  · rintro _ ⟨θ', hθ', rfl⟩ a _ ⟨j, rfl⟩
    exact integrable_inner_exponentialFamilyMeasure b hν hη (h_alt hθ') a j

/-- **The rate of the designs for arms with vector statistics is the value of the game.** For arms
in exponential families with measurable vector statistics at the models of `S`, let `θ ∈ S` and let
the alternatives to `i` be in `S`. Then, at the laws of the arms at `θ`, the rate of the designs
against the alternatives to `i` is the value `D(θ, ¬i)` of the pure exploration game. -/
theorem designRate_eq_answerValue_exponentialFamilyMeasure [∀ a, FiniteDimensional ℝ (E a)]
    [∀ a, MeasurableSpace (E a)] [∀ a, BorelSpace (E a)] (hT : ∀ a, Measurable (T a))
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (h_alt : task.alt i ⊆ S) (hθ : θ ∈ S) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      (task.answerValue θ i : EReal) := by
  have b (a : α) := stdOrthonormalBasis ℝ (E a)
  refine task.designRate_eq_answerValue_of_testEnvelope_eq ?_ ?_
    fun w _ _ ↦ testEnvelope_eq_weightedKLInf_exponentialFamilyMeasure b hν hη h_alt hθ _
  · rintro a _ ⟨j, rfl⟩
    exact (hT a).const_inner
  · rintro θ' hθ' a _ ⟨j, rfl⟩
    exact integrable_inner_exponentialFamilyMeasure b hν hη (h_alt hθ') a j

/-- **`D* = 1 / T*` for arms with vector statistics** [EVR26, Note 71]. For arms in exponential
families with measurable vector statistics at the models of `S`, let `i` be the single correct
answer of a model `θ ∈ S`, and let the alternatives to `i` be in `S`. Then, at the laws of the arms
at `θ`, the rate of the designs against the alternatives to `i` is the inverse `1 / T*(θ)` of the
characteristic time [GK16]. -/
theorem designRate_eq_inv_charTime_exponentialFamilyMeasure [∀ a, FiniteDimensional ℝ (E a)]
    [∀ a, MeasurableSpace (E a)] [∀ a, BorelSpace (E a)] (hi : task.correct θ = {i})
    (hT : ∀ a, Measurable (T a))
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (h_alt : task.alt i ⊆ S) (hθ : θ ∈ S) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      ((task.charTime θ)⁻¹ : ℝ≥0∞) := by
  rw [designRate_eq_answerValue_exponentialFamilyMeasure hT hν hη h_alt hθ,
    task.charTime_eq_inv_answerValue hi, inv_inv]

end LMLExplore.Identification.IdentTask
