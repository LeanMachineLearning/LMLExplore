/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.Growth
public import LMLExplore.Identification.LowerBound
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.Identification.Correctness.Basic

/-!
# The algorithm that learns the design attains `D*` wherever its experts determine it

Let `designLearning S c g hg a₀ j w δ` be the algorithm that learns the design
(`LMLExplore.Identification.designLearning`) for a sequence of experts `(j e, S e, g e)` of an
identification task with `|g e| ≤ c e`, weights `w` of the answers and an arm `a₀`. At an
admissible model `θ` with a single correct answer `i` of weight `w i ≠ 0`, at which the experts
determine `D* = D*(θ, ¬i)` [EVR26, Note 55, Theorem 5; Note 49, Theorems 2 and 3]:

* if `D* > 0`, it stops almost surely for every `δ > 0`;
* along every run of its sampling rule, almost surely, for every `b > 1 / D*`,
  `τ_δ ≤ b log (1/δ)` for all small `δ`;
* if `∑' i, w i ≤ 1`, then `E_θ[τ_δ] / log (1/δ) → 1 / D*` in `ℝ≥0∞` as `δ → 0`, with `1/∞ = 0`
  and `1/0 = ∞`: the upper half comes from the growth of the log-wealth of `i`, at least `D n` for
  every `D < D*`, and the lower half from the lower bound for algorithms `δ`-correct when they stop
  (`IdentTask.eventually_mul_ofReal_log_le_expectedStoppingTime_of_isDeltaCorrectOnStop`).

On a task whose admissible models all have a single correct answer of weight `w i ≠ 0` at which the
experts determine a positive `D*`, the algorithm is therefore `δ`-PAC for every `δ > 0`, if
`∑' i, w i ≤ 1`.

## Main statements

* `LMLExplore.Identification.IdentTask.stopsAS_designLearning`: almost sure stopping.
* `LMLExplore.Identification.IdentTask.ae_eventually_stoppingTime_designLearning_le`: almost
  surely, `τ_δ ≤ b log (1/δ)` for small `δ`, for every `b > 1 / D*`.
* `LMLExplore.Identification.IdentTask.tendsto_expectedStoppingTime_designLearning_div_log`:
  `E_θ[τ_δ] / log (1/δ) → 1 / D*`.
* `LMLExplore.Identification.IdentTask.isDeltaPAC_designLearning`: the algorithm is `δ`-PAC on the
  tasks at whose admissible models the experts determine a positive `D*`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearning.lean` (commit
`cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore: the algorithm is the explicit `designLearning`, rather than one given by an existence
statement.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 49, *Learning the design*, Theorems 2 and 3, and Note 55, *Classes
  that are not dominated: attaining the rate and `D*` with one procedure*, Theorem 5.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter LMLExplore.Identification.DesignLearning
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨]
  [MeasurableSpace ℐ] {S : ℕ → α → ℕ} {c : ℕ → ℕ} {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ}
  {hg : ∀ e, Measurable (g e)} {a₀ : α} {j : ℕ → ℐ} {w : ℐ → ℝ≥0∞} {i : ℐ}

/-- At level `δ > 0`, `designLearning` has stopped by every time `n` at which the log-wealth of an
answer `i` of an expert, of weight `w i ≠ 0`, is at least `log (1 / δ) + log (1 / w i)`. -/
theorem stoppingTime_designLearning_le_of_le_logWealth {Ω : Type*} {O : ℕ → Ω → Unit}
    {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {δ : ℝ} (hδ : 0 < δ) (hi : i ∈ Set.range j) (hw0 : w i ≠ 0)
    {ω : Ω} {n : ℕ} (h : Real.log (1 / δ) + Real.log (1 / (w i).toReal) ≤
      logWealth S c g j i n fun k ↦ Y k ω) :
    (designLearning S c g hg a₀ j w δ).stoppingTime O X Y ω ≤ n := by
  obtain ⟨e, rfl⟩ := hi
  refine stoppingTime_designLearning_le hg a₀ (e := e) ?_
  rcases eq_or_ne (w (j e)) ∞ with hwt | hwt
  · -- with an infinite weight, the threshold is `0`
    rw [hwt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hδ).ne', ENNReal.inv_top]
    exact zero_le
  have hw : 0 < (w (j e)).toReal := ENNReal.toReal_pos hw0 hwt
  rw [wealth_def, ← ENNReal.ofReal_toReal hwt, ← ENNReal.ofReal_mul hδ.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp (by positivity)).1 (le_trans ?_ h))
  rw [mul_inv, Real.log_mul (inv_ne_zero hδ.ne') (inv_ne_zero hw.ne'), one_div, one_div]

namespace IdentTask

variable {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}

omit [MeasurableSpace α] [Nonempty 𝓨] in
/-- For `b > 1 / D*` with `D*` a rate of the designs, some real `D` with `0 ≤ D < D*` has
`1 < D b`. -/
private lemma exists_lt_designRate_one_lt_mul {μ : α → Measure 𝓨} {Λ : Set (α → Measure 𝓨)}
    {b : ℝ≥0} (hb : (designRate μ Λ).toENNReal⁻¹ < b) :
    ∃ D : ℝ≥0, ((D : ℝ) : EReal) < designRate μ Λ ∧ 1 < D * b := by
  obtain ⟨D, hD, hDb⟩ := ENNReal.exists_nnreal_lt_one_lt_mul_of_inv_lt hb
  refine ⟨D, ?_, hDb⟩
  rw [← EReal.coe_toENNReal (designRate_nonneg μ Λ), ← EReal.coe_nnreal_eq_coe_real]
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hD

/-- **The crossing time of the thresholds `log (1 / δ) + K` by a statistic growing like `D T`**: for
`D b > 1`, a round `n₀` and a finite `C`, for all small enough `δ` there is a round `N ≥ n₀` with
`N + C ≤ b log (1 / δ)` from which on `log (1 / δ) + K ≤ D T`. -/
private lemma eventually_exists_add_le_mul_and_forall_le_mul {D b : ℝ≥0} (hDb : 1 < D * b) (K : ℝ)
    (n₀ : ℕ) {C : ℝ≥0∞} (hC : C ≠ ∞) : ∀ᶠ δ in 𝓝[>] 0, ∃ N ≥ n₀,
      N + C ≤ b * ENNReal.ofReal (Real.log (1 / δ)) ∧
        ∀ T : ℕ, N ≤ T → Real.log (1 / δ) + K ≤ D * T := by
  filter_upwards [Real.eventually_exists_add_le_mul_and_forall_ofReal_add_lt_mul hDb
    (f := fun _ ↦ K) (fun ε hε ↦
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop K) n₀ hC]
    with δ ⟨N, hN, hNb, hNlt⟩
  refine ⟨N, hN, hNb, fun T hT ↦ (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  rw [ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  exact (hNlt T hT).le

variable [MeasurableSingletonClass α]

/-- **The algorithm that learns the design stops almost surely** [EVR26, Note 55, Theorem 5;
Note 49, Theorem 3]. For a sequence of experts with `|g e| ≤ c e`, at an admissible model `θ` with
the single correct answer `i` of weight `w i ≠ 0` at which the experts determine `D* > 0`,
`designLearning` stops almost surely at every level `δ > 0`. -/
theorem stopsAS_designLearning (hj : ∀ e, task.IsExpert (j e) (S e) (g e))
    (hc : ∀ e y, |g e y| ≤ c e) (hw0 : w i ≠ 0) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i)
    (hpos : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i))
    {δ : ℝ} (hδ : 0 < δ) :
    StopsAS (designLearning S c g hg a₀ j w δ) (Environment.bandit (task.ν θ)) := by
  have hseq := IT.isAlgEnvSeq_trajMeasure (designLearning S c g hg a₀ j w δ).alg
    (Environment.bandit (task.ν θ))
  rw [stopsAS_iff_ae_stoppingTime_ne_top hseq]
  rw [alg_designLearning] at hseq ⊢
  -- a positive rate below `D*`, at which the log-wealth of `i` grows
  obtain ⟨D, hD0, hD⟩ := EReal.exists_between_coe_real hpos
  have hD0' : 0 < D := by exact_mod_cast hD0
  filter_upwards [hseq.ae_eventually_le_logWealth hj hc hθ hi hdet hpos] with ω hω
  obtain ⟨n, hn, hDn⟩ := ((hω D hD).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hD0').eventually_ge_atTop
      (Real.log (1 / δ) + Real.log (1 / (w i).toReal)))).exists
  exact ne_top_of_le_ne_top (WithTop.natCast_ne_top n)
    (stoppingTime_designLearning_le_of_le_logWealth hδ (hdet.mem_range hpos) hw0 (hDn.trans hn))

/-- **Almost surely, `τ_δ ≤ b log (1/δ)` for small `δ`** [EVR26, Note 55, Theorem 5; Note 49,
Theorem 3]. For a sequence of experts with `|g e| ≤ c e`, at an admissible model `θ` with the
single correct answer `i` of weight `w i ≠ 0` at which the experts determine `D*`, along every run
of the sampling rule against the laws of the arms at `θ`, almost surely, for every `b > 1 / D*`,
the stopping times of `designLearning` satisfy `τ_δ ≤ b log (1/δ)` for all small enough `δ > 0`.
Here `1/∞ = 0` and `1/0 = ∞`. -/
theorem ae_eventually_stoppingTime_designLearning_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α}
    {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ)) P)
    (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) (hc : ∀ e y, |g e y| ≤ c e) (hw0 : w i ≠ 0)
    (hθ : θ ∈ task.M) (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i) :
    ∀ᵐ ω ∂P, ∀ b : ℝ≥0,
      (designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹ <
        b → ∀ᶠ δ in 𝓝[>] 0, ENat.toENNReal ((designLearning S c g hg a₀ j w δ).stoppingTime
          O X Y ω) ≤ b * ENNReal.ofReal (Real.log (1 / δ)) := by
  rcases (designRate_nonneg (fun a ↦ task.ν θ a)
    ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).eq_or_lt with h0 | hpos
  · exact ae_of_all _ fun ω b hb ↦ absurd hb (by simp [← h0])
  filter_upwards [h.ae_eventually_le_logWealth hj hc hθ hi hdet hpos] with ω hω b hb
  obtain ⟨D, hD, hDb⟩ := exists_lt_designRate_one_lt_mul hb
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hω D hD)
  filter_upwards [self_mem_nhdsWithin, eventually_exists_add_le_mul_and_forall_le_mul hDb
    (Real.log (1 / (w i).toReal)) n₀ ENNReal.zero_ne_top] with δ hδ0 ⟨N, hN, hNb, hND⟩
  -- the log-wealth of `i` has reached its threshold after `N ≤ b log (1 / δ)` rounds
  have hle : (designLearning S c g hg a₀ j w δ).stoppingTime O X Y ω ≤ N :=
    stoppingTime_designLearning_le_of_le_logWealth hδ0 (hdet.mem_range hpos) hw0
      ((hND N le_rfl).trans (hn₀ N hN))
  rw [add_zero] at hNb
  exact (ENat.toENNReal_le_natCast.2 hle).trans hNb

variable [MeasurableSingletonClass ℐ] [Countable ℐ]

/-- **The algorithm that learns the design attains `D*` wherever its experts determine it**
[EVR26, Note 55, Theorem 5; Note 49, Theorems 2 and 3]. For a sequence of experts with
`|g e| ≤ c e` and weights with `∑' i, w i ≤ 1`, at an admissible model `θ` with the single correct
answer `i` of weight `w i ≠ 0` at which the experts determine `D*`, the expected stopping times of
`designLearning` satisfy `E_θ[τ_δ] / log (1/δ) → 1 / D*` as `δ → 0⁺`, in `ℝ≥0∞` with `1/∞ = 0` and
`1/0 = ∞`. -/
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
  -- the upper half, from the growth of the log-wealth of `i` at a rate `D` with `D b > 1`
  have hpos : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) :=
    (designRate_nonneg _ _).lt_of_ne fun h0 ↦ absurd hb (by simp [← h0])
  obtain ⟨D, hD, hDb⟩ := exists_lt_designRate_one_lt_mul hb
  have hseq := IT.isAlgEnvSeq_trajMeasure (samplingRule S c g hg a₀)
    (Environment.bandit (task.ν θ))
  set P := trajMeasure (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ))
  have hsum := hseq.tsum_measure_logWealth_lt_ne_top hj hc hθ hi hdet D.coe_nonneg hD
  filter_upwards [self_mem_nhdsWithin, eventually_exists_add_le_mul_and_forall_le_mul hDb
    (Real.log (1 / (w i).toReal)) 0 hsum] with δ hδ0 ⟨N, _, hNb, hND⟩
  set E : ℕ → Set (ℕ → Round Unit α 𝓨) :=
    fun T ↦ {ω | D * T ≤ logWealth S c g j i T fun k ↦ IT.feedback k ω} with hE
  calc expectedStoppingTime (designLearning S c g hg a₀ j w δ) (Environment.bandit (task.ν θ))
  _ ≤ N + ∑' T, P (E (T + N))ᶜ :=
      expectedStoppingTime_le_add_tsum_measure_compl (by rw [alg_designLearning]; exact hseq)
        fun T hT ω hω ↦ stoppingTime_designLearning_le_of_le_logWealth hδ0 (hdet.mem_range hpos)
          hw0 ((hND T hT).trans hω)
  _ ≤ N + ∑' T, P (E T)ᶜ :=
      add_le_add le_rfl (tsum_comp_le_tsum_of_injective (add_left_injective N) fun T ↦ P (E T)ᶜ)
  _ ≤ b * ENNReal.ofReal (Real.log (1 / δ)) := by
      simpa only [hE, Set.compl_ofPred, not_le] using hNb

/-- **The algorithm that learns the design is `δ`-PAC** on the tasks at whose admissible models
the experts determine a positive `D*` [EVR26, Note 55, Theorem 5]. For a sequence of experts with
`|g e| ≤ c e` and weights with `∑' i, w i ≤ 1`, if every admissible model has a single correct
answer, of nonzero weight, at which the experts determine `D* > 0`, then `designLearning` is
`δ`-PAC for every `δ > 0`. -/
theorem isDeltaPAC_designLearning (hj : ∀ e, task.IsExpert (j e) (S e) (g e))
    (hc : ∀ e y, |g e y| ≤ c e) (hw : ∑' i, w i ≤ 1)
    (hdet : ∀ θ ∈ task.M, ∃ i, task.correct θ = {i} ∧ w i ≠ 0 ∧
      task.DeterminesDesignRate j S g θ i ∧
      0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i))
    {δ : ℝ} (hδ : 0 < δ) :
    task.IsDeltaPAC (designLearning S c g hg a₀ j w δ) δ :=
  (isDeltaCorrectOnStop_designLearning task (fun e θ' hθ' ↦ (hj e).lintegral_exp_le_one θ' hθ')
    hw hδ.le).isDeltaPAC (fun _ _ ↦ (Set.to_countable _).measurableSet) fun θ hθ ↦ by
      obtain ⟨i, hi, hw0, hdetθ, hpos⟩ := hdet θ hθ
      exact stopsAS_designLearning hj hc hw0 hθ hi hdetθ hpos hδ

end IdentTask

end LMLExplore.Identification
