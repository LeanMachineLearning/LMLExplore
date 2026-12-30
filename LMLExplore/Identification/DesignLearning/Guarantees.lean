/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.StoppingTime
import LMLExplore.Identification.Correctness.Basic
import LMLExplore.Identification.DesignRateLowerBound
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The algorithm that learns the design attains `D*` wherever its experts determine it

Let `designLearning S c g hg a₀ j w δ` be the algorithm that learns the design
(`LMLExplore.Identification.designLearning`) for a sequence of experts `(j e, S e, g e)` of an
identification task with `|g e| ≤ c e`, weights `w` of the answers and an arm `a₀`. At an
admissible model `θ` with a single correct answer `i` of weight `w i ≠ 0`, at which the experts
determine `D* = D*(θ, ¬i)` [DS26, Theorem 6.10]:

* if `D* > 0`, its expected stopping time is finite for every `δ > 0`, so that it stops almost
  surely;
* along every run of its sampling rule, almost surely, for every `b > 1 / D*`,
  `τ_δ ≤ b log (1/δ)` for all small `δ`;
* if `∑' i, w i ≤ 1`, then `E_θ[τ_δ] / log (1/δ) → 1 / D*` in `ℝ≥0∞` as `δ → 0`, with `1/∞ = 0` and
  `1/0 = ∞`. The lower half comes from the lower bound for algorithms `δ`-correct when they stop
  (`IdentTask.eventually_mul_ofReal_log_le_expectedStoppingTime_of_isDeltaCorrectOnStop`).

These upper bounds on the stopping time are cases of those for any decision rule
(`LMLExplore/Identification/DesignLearning/StoppingTime.lean`), with the rate `D*`: for every
`v < D*`, in the large rounds that are good for a small enough tolerance, the admitted expert with
the largest estimate has the answer `i` and a value at least `v`.

On a task whose admissible models all have a single correct answer of weight `w i ≠ 0` at which the
experts determine a positive `D*`, the algorithm is therefore `δ`-PAC for every `δ > 0`, if
`∑' i, w i ≤ 1`.

Throughout, there are finitely many arms and the functions `g e` are measurable. The answers form
any measurable space, countable or not. Its singletons are assumed to be measurable only for the
limit and for the `δ`-PAC statement, not for the finite expected stopping time, the almost sure
stopping and the almost sure bound.

## Main statements

* `LMLExplore.Identification.IdentTask.expectedStoppingTime_designLearning_ne_top`,
  `LMLExplore.Identification.IdentTask.stopsAS_designLearning`: if `D* > 0`, the expected stopping
  time is finite at every level `δ > 0`, and the algorithm stops almost surely.
* `LMLExplore.Identification.IdentTask.ae_eventually_stoppingTime_designLearning_le`: almost
  surely, `τ_δ ≤ b log (1/δ)` for small `δ`, for every `b > 1 / D*`.
* `LMLExplore.Identification.IdentTask.tendsto_expectedStoppingTime_designLearning_div_log`:
  `E_θ[τ_δ] / log (1/δ) → 1 / D*`, if `∑' i, w i ≤ 1`.
* `LMLExplore.Identification.IdentTask.isDeltaPAC_designLearning`: if `∑' i, w i ≤ 1`, the algorithm
  is `δ`-PAC on the tasks at whose admissible models, each with a single correct answer of nonzero
  weight, the experts determine a positive `D*`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearning.lean` (commit
`cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore: the algorithm is the explicit `designLearning`, rather than one given by an existence
statement.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter LMLExplore.Identification.DesignLearning
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨}
  {S : ℕ → α → ℕ} {c : ℕ → ℕ} {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ}
  {hg : ∀ e, Measurable (g e)} {a₀ : α} {j : ℕ → ℐ} {w : ℐ → ℝ≥0∞} {i : ℐ}

namespace IdentTask

variable {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}

/-- At an admissible model `θ` with the single correct answer `i` of weight `w i ≠ 0` at which the
experts determine `D*`, for every `0 ≤ v < D*` and arbitrarily small tolerances, the selection of
the largest estimate selects a good expert, of value at least `v`, in every large enough round. -/
private lemma frequently_selectsGoodExpert_designLearning
    (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) (hw0 : w i ≠ 0) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i) {v : ℝ≥0}
    (hv : v < (designRate (fun a ↦ task.ν θ a)
      ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal) :
    ∃ᶠ η in 𝓝[>] (0 : ℝ), ∃ d ≠ 0, ∀ᶠ t in atTop,
      SelectsGoodExpert S c g (sel S c g) task θ (fun e ↦ w (j e)) η v d t := by
  obtain ⟨e₀, -, he₀⟩ := (determinesDesignRate_iff_forall_lt hj).1 hdet v
    (lt_of_not_ge fun h ↦ hv.not_ge ((EReal.toENNReal_le_toENNReal h).trans_eq (by simp)))
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (task.expertValue (S e₀) (g e₀) θ - v) / 2)]
    with η ⟨hη, hηv⟩
  exact ⟨1, one_ne_zero, (eventually_selectsGoodExpert_sel hη (by linarith [v.coe_nonneg])
    (fun e he ↦ (hj e).expertValue_nonpos_of_ne hθ hi he) hw0).mono
      fun t ht ↦ ht.mono (by linarith)⟩

variable [Nonempty 𝓨] [MeasurableSingletonClass α]

/-- Along a run of the sampling rule against the laws of the arms at an admissible model `θ` with
the single correct answer `i` at which the experts determine `D* > 0`, almost surely, the expert
with the largest estimate has the answer `i` in every large enough round. -/
private lemma ae_eventually_sel_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O X Y (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
      (Environment.bandit (task.ν θ)) P)
    (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) (hc : ∀ e y, |g e y| ≤ c e) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i)
    (hpos : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)) :
    ∀ᵐ ω ∂P, ∀ᶠ t in atTop, j (sel S c g t fun k ↦ Y k ω) = i := by
  obtain ⟨e₀, -, he₀⟩ := (determinesDesignRate_iff_forall_lt hj).1 hdet 0 hpos
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, 2 * η < task.expertValue (S e₀) (g e₀) θ :=
    ⟨task.expertValue (S e₀) (g e₀) θ / 3, by positivity, by linarith⟩
  filter_upwards [h.ae_forall_eventually_isGoodRound hg hc] with ω hω
  filter_upwards [hω η hη0, eventually_sel_of_isGoodRound hη
    fun e he ↦ (hj e).expertValue_nonpos_of_ne hθ hi he] with t ht ht' using (ht' _ ht).1

variable [MeasurableSpace ℐ]

/-- **The expected stopping time of the algorithm that learns the design is finite**
[DS26, proof of Theorem 6.10]. For a sequence of experts with `|g e| ≤ c e`, at an admissible model
`θ` with the single correct answer `i` of weight `w i ≠ 0` at which the experts determine `D* > 0`,
the expected stopping time of `designLearning` is finite at every level `δ > 0`. -/
theorem expectedStoppingTime_designLearning_ne_top (hj : ∀ e, task.IsExpert (j e) (S e) (g e))
    (hc : ∀ e y, |g e y| ≤ c e) (hw0 : w i ≠ 0) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i)
    (hpos : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i))
    {δ : ℝ} (hδ : 0 < δ) :
    expectedStoppingTime (designLearning S c g hg a₀ j w δ) (Environment.bandit (task.ν θ)) ≠
      ∞ := by
  obtain ⟨v, hv0, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (EReal.toENNReal_pos_iff.2 hpos)
  have hv0' : 0 < v := by exact_mod_cast hv0
  obtain ⟨η, ⟨d, hd, hsel⟩, hη, hηv⟩ := ((frequently_selectsGoodExpert_designLearning (c := c) hj
    hw0 hθ hi hdet hv).and_eventually (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < v / 11))).exists
  rw [designLearning_def]
  exact expectedStoppingTime_expertBetting_ne_top hg a₀ j _ hc hη (by linarith) hd hsel hδ

/-- **The algorithm that learns the design stops almost surely** [DS26, Theorem 6.10 (2)]. For a
sequence of experts with `|g e| ≤ c e`, at an admissible model `θ` with the single correct answer
`i` of weight `w i ≠ 0` at which the experts determine `D* > 0`, `designLearning` stops almost
surely at every level `δ > 0`. -/
theorem stopsAS_designLearning (hj : ∀ e, task.IsExpert (j e) (S e) (g e))
    (hc : ∀ e y, |g e y| ≤ c e) (hw0 : w i ≠ 0) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i)
    (hpos : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i))
    {δ : ℝ} (hδ : 0 < δ) :
    StopsAS (designLearning S c g hg a₀ j w δ) (Environment.bandit (task.ν θ)) :=
  .of_expectedStoppingTime_ne_top
    (expectedStoppingTime_designLearning_ne_top hj hc hw0 hθ hi hdet hpos hδ)

/-- **Almost surely, `τ_δ ≤ b log (1/δ)` for small `δ`** [DS26, Theorem 6.10 (2)]. For a sequence of
experts with `|g e| ≤ c e`, at an admissible model `θ` with the single correct answer `i` of weight
`w i ≠ 0` at which the experts determine `D*`, along every run of the sampling rule against the laws
of the arms at `θ`, almost surely, for every `b > 1 / D*`, the stopping times of `designLearning`
satisfy `τ_δ ≤ b log (1/δ)` for all small enough `δ > 0`. Here `1/∞ = 0` and `1/0 = ∞`. -/
theorem ae_eventually_stoppingTime_designLearning_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α}
    {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O X Y (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
      (Environment.bandit (task.ν θ)) P)
    (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) (hc : ∀ e y, |g e y| ≤ c e) (hw0 : w i ≠ 0)
    (hθ : θ ∈ task.M) (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i) :
    ∀ᵐ ω ∂P, ∀ b : ℝ≥0,
      (designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹ <
        b → ∀ᶠ δ in 𝓝[>] 0, ENat.toENNReal ((designLearning S c g hg a₀ j w δ).stoppingTime
          O X Y ω) ≤ b * ENNReal.ofReal (Real.log (1 / δ)) := by
  rcases (designRate_nonneg (fun a ↦ task.ν θ a)
    ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).eq_or_lt with h0 | hpos
  · exact ae_of_all _ fun ω b hb ↦ absurd hb (by simp [← h0])
  simp only [designLearning_def]
  refine ae_eventually_stoppingTime_expertBetting_le hg a₀ j h hc
    (fun v hv ↦ frequently_selectsGoodExpert_designLearning hj hw0 hθ hi hdet hv) ?_
  filter_upwards [ae_eventually_sel_eq (hg := hg) h hj hc hθ hi hdet hpos] with ω hω
  filter_upwards [hω, (tendsto_add_atTop_nat 1).eventually hω] with t ht ht'
  rw [ht, ht']

variable [MeasurableSingletonClass ℐ]

/-- **The algorithm that learns the design attains `D*` wherever its experts determine it**
[DS26, Theorem 6.10]. On an identification task whose answers have measurable singletons, for a
sequence of experts with `|g e| ≤ c e` and weights with `∑' i, w i ≤ 1`, at an admissible model `θ`
with the single correct answer `i` of weight `w i ≠ 0` at which the experts determine `D*`, the
expected stopping times of `designLearning` satisfy `E_θ[τ_δ] / log (1/δ) → 1 / D*` as `δ → 0⁺`, in
`ℝ≥0∞` with `1/∞ = 0` and `1/0 = ∞`. -/
theorem tendsto_expectedStoppingTime_designLearning_div_log
    (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) (hc : ∀ e y, |g e y| ≤ c e)
    (hw : ∑' i, w i ≤ 1) (hw0 : w i ≠ 0) (hθ : θ ∈ task.M) (hi : task.correct θ = {i})
    (hdet : task.DeterminesDesignRate j S g θ i) :
    Tendsto (fun δ ↦ expectedStoppingTime (designLearning S c g hg a₀ j w δ)
        (Environment.bandit (task.ν θ)) / ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0)
      (𝓝 (designRate (fun a ↦ task.ν θ a)
        ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹) := by
  refine tendsto_expectedStoppingTime_div_log_of_forall_eventually
    (fun b hb ↦ eventually_mul_ofReal_log_le_expectedStoppingTime_of_isDeltaCorrectOnStop ?_ hθ hi
      hb) fun b hb ↦ ?_
  · -- the lower half: the algorithm is `δ`-correct when it stops
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact isDeltaCorrectOnStop_designLearning task
      (fun e θ' hθ' ↦ (hj e).lintegral_exp_le_one θ' hθ') hw (le_of_lt hδ)
  -- the upper half: almost surely, the answer is `i` in the large rounds
  have hpos : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) :=
    (designRate_nonneg _ _).lt_of_ne fun h0 ↦ absurd hb (by simp [← h0])
  have hsel := ae_eventually_sel_eq (hg := hg) (IT.isAlgEnvSeq_trajMeasure
    (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀) (Environment.bandit (task.ν θ)))
    hj hc hθ hi hdet hpos
  simp only [designLearning_def]
  refine eventually_expectedStoppingTime_expertBetting_le_of_tendsto hg a₀ j _ hc
    (fun v hv ↦ frequently_selectsGoodExpert_designLearning hj hw0 hθ hi hdet hv) ?_ hb
  rw [← measure_empty (μ := trajMeasure (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
    (Environment.bandit (task.ν θ)))]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ .empty (fun t ↦ ?_) ?_
  · have hmeas (s : ℕ) : Measurable fun ω : ℕ → Round Unit α 𝓨 ↦
        sel S c g s fun k ↦ IT.feedback k ω :=
      (measurable_sel hg s).comp (.of_eval fun k ↦ IT.measurable_feedback k)
    exact ((hmeas (t + 1)).prodMk (hmeas t)) (.of_discrete (s := {p | j p.1 ≠ j p.2}))
  · filter_upwards [hsel] with ω hω
    filter_upwards [hω, (tendsto_add_atTop_nat 1).eventually hω] with t ht ht'
    simp [ht, ht']

/-- **The algorithm that learns the design is `δ`-PAC** on the tasks at whose admissible models
the experts determine a positive `D*` [DS26, Theorem 6.10]. On an identification task whose answers
have measurable singletons, for a sequence of experts with `|g e| ≤ c e` and weights with
`∑' i, w i ≤ 1`, if every admissible model has a single correct answer, of nonzero weight, at which
the experts determine `D* > 0`, then `designLearning` is `δ`-PAC for every `δ > 0`. -/
theorem isDeltaPAC_designLearning (hj : ∀ e, task.IsExpert (j e) (S e) (g e))
    (hc : ∀ e y, |g e y| ≤ c e) (hw : ∑' i, w i ≤ 1)
    (hdet : ∀ θ ∈ task.M, ∃ i, task.correct θ = {i} ∧ w i ≠ 0 ∧
      task.DeterminesDesignRate j S g θ i ∧
      0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i))
    {δ : ℝ} (hδ : 0 < δ) :
    task.IsDeltaPAC (designLearning S c g hg a₀ j w δ) δ :=
  (isDeltaCorrectOnStop_designLearning task (fun e θ' hθ' ↦ (hj e).lintegral_exp_le_one θ' hθ')
    hw hδ.le).isDeltaPAC
    (fun θ hθ ↦ by
      obtain ⟨i, hi, -⟩ := hdet θ hθ
      simp [hi])
    fun θ hθ ↦ by
      obtain ⟨i, hi, hw0, hdetθ, hpos⟩ := hdet θ hθ
      exact stopsAS_designLearning hj hc hw0 hθ hi hdetθ hpos hδ

end IdentTask

end LMLExplore.Identification
