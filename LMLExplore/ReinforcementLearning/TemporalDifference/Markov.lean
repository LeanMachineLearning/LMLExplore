/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.MarkovChain.Decoupling
public import LMLExplore.ReinforcementLearning.TemporalDifference.Projected
public import Mathlib.Probability.HasLaw
import LMLExplore.Algebra.BigOperators.Intervals
import LMLExplore.NumberTheory.Harmonic.Bounds
import LMLExplore.ReinforcementLearning.TemporalDifference.MeanPath
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Projected TD(0) with Markovian observations

Let `X` be a Markov chain on a finite state space `𝓢` with transition kernel `P`, started from an
invariant probability measure `ν`, so that its path has law `markovChainLaw ν P`. Projected TD(0)
(`LMLExplore.ReinforcementLearning.projTD`) runs along the trajectory: at time `t` it observes
the transition `O t = (X t, X (t + 1))`, takes the TD(0) step `α t d (θ t) (O t)` and projects on
the closed ball of radius `B`. Let `θ*` be a zero of the mean-path TD update `g` with `‖θ*‖ ≤ B`,
let the rewards satisfy `|R o| ≤ c` and the features `‖φ s‖ ≤ 1`, and write `G = c + 2 B`, a bound
on the TD(0) directions along the trajectory.

Unlike the case of independent observations, the observation `O t` depends on the current
iterate `θ t`, and the TD(0) direction `d (θ t) (O t)` is a biased estimate of `g (θ t)`. The bias
is controlled by the mixing of the chain [BRS18, §8.3]: the iterate `τ` steps earlier, `θ (t - τ)`,
is a function of the past `(X 0, …, X (t - τ))`, which is nearly independent of the future from
`X t` once the Dobrushin coefficient `δ(P ^ τ)` is small (the β-mixing bound
`ProbabilityTheory.HasLaw.abs_integral_prefix_processShift_sub_integral_prod_le`), and the
iterates move by at most `G α i` per step. This gives
`𝔼 ⟪θ t - θ*, d (θ t) (O t)⟫ ≤ 𝔼 ⟪θ t - θ*, g (θ t)⟫ + 2 G² δ(P ^ τ) + 6 G² ∑_{t - τ ≤ i < t} α i`
for every `τ`, and with it the three finite-time bounds of [BRS18, Theorem 3], for every `τ` with
`δ(P ^ τ)` at most the step size (or at most `1 / (ω (T + 1) (1 - γ))` in (c)).

The source states its uniform mixing assumption as `d(t) ≤ m ρ ^ t` for the distance to
stationarity `d(t) = sup_x tvDist ((P ^ t) x) ν / 2`, and uses
`τ_mix(ε) = min {t | m ρ ^ t ≤ ε}`. Since `δ(P ^ t) ≤ 2 d(t)`
(`ProbabilityTheory.Kernel.dobrushinCoeff_le_two_mul_distToStationary`), every `τ` with
`2 m ρ ^ τ ≤ ε` satisfies the hypothesis `δ(P ^ τ) ≤ ε` used here, and under the geometric mixing
`δ(P ^ t) ≤ m ρ ^ t` the mixing time `τ_mix(ε)` of the source itself does.

## Main statements

* `LMLExplore.ReinforcementLearning.integral_inner_sub_tdUpdate_projTD_le`: the bound on the
  gradient bias [BRS18, Lemmas 12–13].
* `LMLExplore.ReinforcementLearning.integral_norm_sub_projTD_succ_sq_le`: one step of projected
  TD(0) in expectation [BRS18, (27)],
  `𝔼 ‖θ* - θ (t + 1)‖² ≤ 𝔼 ‖θ* - θ t‖² - 2 α t (1 - γ) 𝔼 ‖⟪φ, θ* - θ t⟫‖²_ν + α t² G² + 2 α t b t`,
  with the bias `b t = 2 G² δ(P ^ τ) + 6 G² ∑_{t - τ ≤ i < t} α i`.
* `LMLExplore.ReinforcementLearning.integral_integral_sq_inner_sub_average_projTD_le`: for the
  constant step `1 / √T` and `δ(P ^ τ) ≤ 1 / √T`, the average `θ_avg` of the first `T` iterates
  has `𝔼 ‖⟪φ, θ* - θ_avg⟫‖²_ν ≤ (‖θ* - θ₀‖² + G² (5 + 12 τ)) / (2 √T (1 - γ))`
  [BRS18, Theorem 3 (a)].
* `LMLExplore.ReinforcementLearning.integral_norm_sub_projTD_sq_le_exp_mul_add`: if
  `ω ‖θ‖² ≤ ‖⟪φ, θ⟫‖²_ν` with `ω > 0`, a constant step `a` with `2 a (1 - γ) ω ≤ 1` and
  `δ(P ^ τ) ≤ a` gives
  `𝔼 ‖θ* - θ T‖² ≤ exp (-2 a (1 - γ) ω T) ‖θ* - θ₀‖² + a G² (5 + 12 τ) / (2 (1 - γ) ω)`
  [BRS18, Theorem 3 (b)].
* `LMLExplore.ReinforcementLearning.integral_integral_sq_inner_sub_average_projTD_le_log` and
  `LMLExplore.ReinforcementLearning.integral_norm_sub_projTD_sq_le_log`: under the same condition,
  the steps `1 / (ω (t + 1) (1 - γ))` and `δ(P ^ τ) ≤ 1 / (ω (T + 1) (1 - γ))` give
  `𝔼 ‖⟪φ, θ* - θ_avg⟫‖²_ν ≤ G² (5 + 12 τ) (1 + log T) / (ω T (1 - γ)²)` [BRS18, Theorem 3 (c)]
  and `𝔼 ‖θ* - θ T‖² ≤ G² (5 + 12 τ) (1 + log T) / (ω² T (1 - γ)²)` [BRS18, Remark 1].

## Implementation notes

The constants differ from those printed in [BRS18, Theorem 3], `G² (3 + 8 τ)` in (a) and (b) and
`G² (3 + 16 τ)` in (c). The proof of its Lemma 12 bounds `‖θ - θ*‖` by `R` for parameters in the
ball of radius `R`, where only `2 R` holds, and its Lemma 13 bounds `2 k` by `G²` for `k = 2 G R`,
where only `2 G²` holds. With the correct bounds, the bias term is
`2 G² δ(P ^ τ) + 6 G² ∑_{t - τ ≤ i < t} α i`, and the three bounds hold with `G² (5 + 12 τ)`.

## References

* [J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning
  with linear function approximation*, 2018][BRS18], §8 and Appendix A
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped NNReal InnerProductSpace

namespace LMLExplore.ReinforcementLearning

variable {𝓢 E Ω : Type*} {m𝓢 : MeasurableSpace 𝓢} [Finite 𝓢] [MeasurableSingletonClass 𝓢]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ν : Measure 𝓢}
  [IsProbabilityMeasure ν] {P : Kernel 𝓢 𝓢} [IsMarkovKernel P] {X : ℕ → Ω → 𝓢} {φ : 𝓢 → E}
  {R : 𝓢 × 𝓢 → ℝ} {γ : ℝ≥0} {B c : ℝ} {α : ℕ → ℝ} {θ₀ θ' : E}

/-! ### The gradient bias -/

section Bias

omit [Finite 𝓢] [MeasurableSingletonClass 𝓢] [CompleteSpace E] in
/-- A bounded measurable function of the path of the chain is integrable. -/
private lemma integrable_comp_path (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ)
    {f : (ℕ → 𝓢) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x ↦ f fun n ↦ X n x) μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  exact Integrable.of_bound (hf.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hC _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The correlation `⟪θ - θ*, g θ⟫` with the mean-path TD update is the mean of the correlation
`⟪θ - θ*, d θ o⟫` with the TD(0) direction of a transition `o ∼ ν ⊗ₘ P`. -/
private lemma inner_sub_meanTDUpdate_eq_integral (θ : E) :
    ⟪θ - θ', meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ⟫_ℝ =
      ∫ o, ⟪θ - θ', tdUpdate φ R γ θ o⟫_ℝ ∂(ν ⊗ₘ P) := by
  rw [integral_inner Integrable.of_finite, integral_tdUpdate]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The TD(0) direction of a transition of the stationary chain is unbiased at a fixed
parameter**: `𝔼 ⟪θ - θ*, d θ (X t, X (t + 1))⟫ = ⟪θ - θ*, g θ⟫`. -/
private lemma integral_inner_sub_tdUpdate_eq (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (θ : E) (t : ℕ) :
    ∫ x, ⟪θ - θ', tdUpdate φ R γ θ (X t x, X (t + 1) x)⟫_ℝ ∂μ =
      ⟪θ - θ', meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ⟫_ℝ := by
  have h := hX.pair_succ_markovChainLaw ν P t
  rw [(hP.pow t).def] at h
  rw [inner_sub_meanTDUpdate_eq_integral,
    ← h.integral_comp Measurable.of_discrete.aestronglyMeasurable, Function.comp_def]

omit [CompleteSpace E] in
/-- The correlation `(θ, o) ↦ ⟪θ - θ*, d θ o⟫` is measurable. -/
private lemma measurable_inner_sub_tdUpdate :
    Measurable fun q : E × (𝓢 × 𝓢) ↦ ⟪q.1 - θ', tdUpdate φ R γ q.1 q.2⟫_ℝ :=
  measurable_from_prod_countable_left fun o ↦
    ((continuous_id.sub continuous_const).inner (continuous_tdUpdate o)).measurable

omit [Finite 𝓢] [MeasurableSingletonClass 𝓢] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
/-- For parameters in the closed ball of radius `B`, `|⟪θ - θ*, d θ o⟫| ≤ 2 B (c + 2 B)`. -/
private lemma abs_inner_sub_tdUpdate_le (hφ : ∀ s, ‖φ s‖ ≤ 1) (hR : ∀ o, |R o| ≤ c)
    (hγ : γ ≤ 1) {θ : E} (hθ : ‖θ‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) (o : 𝓢 × 𝓢) :
    |⟪θ - θ', tdUpdate φ R γ θ o⟫_ℝ| ≤ 2 * B * (c + 2 * B) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (by linarith))
    (norm_tdUpdate_le_add_two_mul hφ hR hγ hθ o) (norm_nonneg _) (by linarith [norm_nonneg θ]))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The mean-path correlation is Lipschitz on a ball**: for parameters in the closed ball of
radius `B`, `⟪θ₁ - θ*, g θ₁⟫ - ⟪θ₂ - θ*, g θ₂⟫ ≤ 3 (c + 2 B) ‖θ₁ - θ₂‖`. -/
private lemma inner_sub_meanTDUpdate_sub_le (hφ : ∀ s, ‖φ s‖ ≤ 1) (hR : ∀ o, |R o| ≤ c)
    (hγ : γ ≤ 1) {θ₁ θ₂ : E} (h₁ : ‖θ₁‖ ≤ B) (h₂ : ‖θ₂‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) :
    ⟪θ₁ - θ', meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ₁⟫_ℝ -
        ⟪θ₂ - θ', meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ₂⟫_ℝ ≤
      3 * (c + 2 * B) * ‖θ₁ - θ₂‖ := by
  rw [inner_sub_meanTDUpdate_eq_integral, inner_sub_meanTDUpdate_eq_integral,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  calc _ ≤ ∫ _, 3 * (c + 2 * B) * ‖θ₁ - θ₂‖ ∂(ν ⊗ₘ P) :=
        integral_mono Integrable.of_finite (integrable_const _) fun o ↦ (le_abs_self _).trans
          (abs_inner_sub_tdUpdate_sub_inner_sub_tdUpdate_le hφ hR hγ h₁ h₂ hθ' o)
    _ = _ := by simp

/-- **Decoupling the iterate and a later observation**: the iterate `θ s` and the observation
`τ` steps later, `O (s + τ) = (X (s + τ), X (s + τ + 1))`, correlate up to `2 G² δ(P ^ τ)`:
`𝔼 ⟪θ s - θ*, d (θ s) (O (s + τ))⟫ ≤ 𝔼 ⟪θ s - θ*, g (θ s)⟫ + 2 (c + 2 B)² δ(P ^ τ)`. -/
private lemma integral_inner_sub_tdUpdate_projTD_add_le (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) (s τ : ℕ) :
    ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) s - θ',
        tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) s)
          (X (s + τ) x, X (s + τ + 1) x)⟫_ℝ ∂μ ≤
      ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) s - θ',
        meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
          (projTD φ R γ B α θ₀ (fun n ↦ X n x) s)⟫_ℝ ∂μ +
        2 * (c + 2 * B) ^ 2 * Kernel.dobrushinCoeff (P ^ τ) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hc : 0 ≤ c := (abs_nonneg _).trans (hR (X 0 x₀, X 0 x₀))
  have hB : 0 ≤ B := (norm_nonneg _).trans hθ₀
  -- the iterate at time `s` as a function of the prefix `(X 0, …, X s)`
  let ext : (Fin (s + 1) → 𝓢) → ℕ → 𝓢 := fun w i ↦ w ⟨min i s, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hextm : Measurable ext := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have hext (x : ℕ → 𝓢) :
      projTD φ R γ B α θ₀ (ext fun i : Fin (s + 1) ↦ x i) s = projTD φ R γ B α θ₀ x s :=
    projTD_congr fun i hi ↦ by simp only [ext, min_eq_left hi]
  -- the correlation of the iterate read from a prefix with the first transition of a path
  let f : (Fin (s + 1) → 𝓢) × (ℕ → 𝓢) → ℝ := fun p ↦
    ⟪projTD φ R γ B α θ₀ (ext p.1) s - θ', tdUpdate φ R γ (projTD φ R γ B α θ₀ (ext p.1) s)
      (p.2 0, p.2 1)⟫_ℝ
  have hfm : Measurable f := measurable_inner_sub_tdUpdate.comp
    (((measurable_projTD s).comp (hextm.comp measurable_fst)).prodMk
      (((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_pi_apply 1).comp measurable_snd)))
  have hfb (p) : |f p| ≤ 2 * B * (c + 2 * B) :=
    abs_inner_sub_tdUpdate_le hφ hR hγ (norm_projTD_le hθ₀ s) hθ' _
  have hfc (p q) : f p - f q ≤ 4 * B * (c + 2 * B) := by
    linarith [(abs_le.1 (hfb p)).2, (abs_le.1 (hfb q)).1]
  have key := hX.abs_integral_prefix_processShift_sub_integral_prod_le s τ hfm hfc
  -- Step 1: the mean of `f` under the joint law of the past and the future is the left-hand side
  have hjoint : ∫ x, f ((fun i : Fin (s + 1) ↦ X i x), processShift X (s + τ) x) ∂μ =
      ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) s - θ',
        tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) s)
          (X (s + τ) x, X (s + τ + 1) x)⟫_ℝ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [f, processShift_apply, add_zero, hext fun n ↦ X n x])
  -- Step 2: under the product of the laws, the mean of `f` is the mean-path correlation, since
  -- the TD(0) direction is unbiased at a fixed parameter
  have hpre : AEMeasurable (fun x (i : Fin (s + 1)) ↦ X i x) μ :=
    (measurable_pi_iff.2 fun i : Fin (s + 1) ↦ measurable_pi_apply (i : ℕ)).comp_aemeasurable
      hX.aemeasurable
  have hshift : AEMeasurable (processShift X (s + τ)) μ := by
    rw [processShift_eq_shift_iterate]
    exact (measurable_shift_iterate _).comp_aemeasurable hX.aemeasurable
  have hinner (w : Fin (s + 1) → 𝓢) : ∫ z, f (w, z) ∂(μ.map (processShift X (s + τ))) =
      ⟪projTD φ R γ B α θ₀ (ext w) s - θ', meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
        (projTD φ R γ B α θ₀ (ext w) s)⟫_ℝ := by
    have hfw : AEStronglyMeasurable (fun z ↦ f (w, z)) (μ.map (processShift X (s + τ))) :=
      (hfm.comp measurable_prodMk_left).aestronglyMeasurable
    rw [integral_map hshift hfw]
    simp only [f, processShift_apply, add_zero]
    exact integral_inner_sub_tdUpdate_eq hP hX _ (s + τ)
  have hprod : ∫ p, f p ∂((μ.map fun x (i : Fin (s + 1)) ↦ X i x).prod
      (μ.map (processShift X (s + τ)))) =
      ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) s - θ',
        meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
          (projTD φ R γ B α θ₀ (fun n ↦ X n x) s)⟫_ℝ ∂μ := by
    rw [integral_prod f (Integrable.of_bound hfm.aestronglyMeasurable _
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hfb p)))]
    simp only [hinner]
    have hext' (x : Ω) : projTD φ R γ B α θ₀ (ext fun i : Fin (s + 1) ↦ X i x) s =
        projTD φ R γ B α θ₀ (fun n ↦ X n x) s := hext fun n ↦ X n x
    have hg : AEStronglyMeasurable (fun w ↦ ⟪projTD φ R γ B α θ₀ (ext w) s - θ',
        meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
          (projTD φ R γ B α θ₀ (ext w) s)⟫_ℝ) (μ.map fun x (i : Fin (s + 1)) ↦ X i x) :=
      (((continuous_id.sub continuous_const).inner continuous_meanTDUpdate).measurable.comp
        ((measurable_projTD s).comp hextm)).aestronglyMeasurable
    rw [integral_map hpre hg]
    simp only [hext']
  rw [hjoint, hprod] at key
  have hδ := Kernel.dobrushinCoeff_nonneg (P ^ τ)
  nlinarith [(abs_le.1 key).2, mul_le_mul_of_nonneg_right
    (by nlinarith : 4 * B * (c + 2 * B) ≤ 2 * (c + 2 * B) ^ 2) hδ]

omit [CompleteSpace E] in
/-- The correlation `⟪θ i - θ*, d (θ i) (O t)⟫` of an iterate with an observation is
integrable. -/
private lemma integrable_inner_sub_tdUpdate_projTD
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) (i t : ℕ) :
    Integrable (fun x ↦ ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) i - θ',
      tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) i) (X t x, X (t + 1) x)⟫_ℝ) μ :=
  integrable_comp_path (f := fun x ↦ ⟪projTD φ R γ B α θ₀ x i - θ',
      tdUpdate φ R γ (projTD φ R γ B α θ₀ x i) (x t, x (t + 1))⟫_ℝ) hX
    (measurable_inner_sub_tdUpdate.comp ((measurable_projTD i).prodMk
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))))
    fun _ ↦ abs_inner_sub_tdUpdate_le hφ hR hγ (norm_projTD_le hθ₀ i) hθ' _

/-- The mean-path correlation `⟪θ i - θ*, g (θ i)⟫` of an iterate is integrable. -/
private lemma integrable_inner_sub_meanTDUpdate_projTD
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) (i : ℕ) :
    Integrable (fun x ↦ ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) i - θ',
      meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
        (projTD φ R γ B α θ₀ (fun n ↦ X n x) i)⟫_ℝ) μ := by
  refine integrable_comp_path (f := fun x ↦ ⟪projTD φ R γ B α θ₀ x i - θ',
      meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ (projTD φ R γ B α θ₀ x i)⟫_ℝ)
    (C := 2 * B * (c + 2 * B)) hX
    (((continuous_id.sub continuous_const).inner continuous_meanTDUpdate).measurable.comp
      (measurable_projTD i)) fun x ↦ ?_
  rw [inner_sub_meanTDUpdate_eq_integral, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2 * B * (c + 2 * B))
    (ae_of_all _ fun o ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs]
  exact abs_inner_sub_tdUpdate_le hφ hR hγ (norm_projTD_le hθ₀ i) hθ' o

/-- **The gradient bias of projected TD(0) with Markovian observations** [BRS18, Lemmas 12–13]:
let `ν` be invariant for `P` and the path of `X` have law `markovChainLaw ν P`. Let
`‖φ s‖ ≤ 1`, `|R o| ≤ c`, `γ ≤ 1`, and let the initial parameter `θ₀` and `θ*` lie in the closed
ball of radius `B`. If the steps before `t` are nonnegative, then for every `τ`, the iterates
`θ t` and the observation `O t = (X t, X (t + 1))` satisfy
`𝔼 ⟪θ t - θ*, d (θ t) (O t)⟫ ≤ 𝔼 ⟪θ t - θ*, g (θ t)⟫ + 2 G² δ(P ^ τ) + 6 G² ∑_{t - τ ≤ i < t} α i`,
with `G = c + 2 B`, `g` the mean-path TD update and `δ` the Dobrushin coefficient. -/
theorem integral_inner_sub_tdUpdate_projTD_le (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) {t : ℕ}
    (hα : ∀ i < t, 0 ≤ α i) (τ : ℕ) :
    ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) t - θ',
        tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) t) (X t x, X (t + 1) x)⟫_ℝ ∂μ ≤
      ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) t - θ',
        meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
          (projTD φ R γ B α θ₀ (fun n ↦ X n x) t)⟫_ℝ ∂μ +
        2 * (c + 2 * B) ^ 2 * Kernel.dobrushinCoeff (P ^ τ) +
        6 * (c + 2 * B) ^ 2 * ∑ i ∈ Ico (t - τ) t, α i := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hc : 0 ≤ c := (abs_nonneg _).trans (hR (X 0 x₀, X 0 x₀))
  have hB : 0 ≤ B := (norm_nonneg _).trans hθ₀
  have hδ := Kernel.dobrushinCoeff_nonneg (P ^ τ)
  -- Step 1: the iterate `θ (t - τ)` correlates with `O t` up to `2 G² δ(P ^ τ)`
  have hmid : ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ) - θ',
        tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ))
          (X t x, X (t + 1) x)⟫_ℝ ∂μ ≤
      ∫ x, ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ) - θ',
        meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
          (projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ))⟫_ℝ ∂μ +
        2 * (c + 2 * B) ^ 2 * Kernel.dobrushinCoeff (P ^ τ) := by
    rcases le_or_gt τ t with hτ | hτ
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + τ := ⟨t - τ, by omega⟩
      rw [Nat.add_sub_cancel]
      exact integral_inner_sub_tdUpdate_projTD_add_le hP hX hφ hR hγ hθ₀ hθ' s τ
    · -- before time `τ`, the iterate `θ 0 = θ₀` is deterministic
      simp only [Nat.sub_eq_zero_of_le hτ.le, projTD_zero, integral_inner_sub_tdUpdate_eq hP hX,
        integral_const, probReal_univ, one_smul, le_add_iff_nonneg_right]
      positivity
  -- Step 2: the iterates `θ t` and `θ (t - τ)` are close, and both correlations are Lipschitz
  have hpt (x : Ω) :
      ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) t - θ',
          tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) t) (X t x, X (t + 1) x)⟫_ℝ -
        ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) t - θ',
          meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
            (projTD φ R γ B α θ₀ (fun n ↦ X n x) t)⟫_ℝ ≤
      ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ) - θ',
          tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ))
            (X t x, X (t + 1) x)⟫_ℝ -
        ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ) - θ',
          meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
            (projTD φ R γ B α θ₀ (fun n ↦ X n x) (t - τ))⟫_ℝ +
        6 * (c + 2 * B) ^ 2 * ∑ i ∈ Ico (t - τ) t, α i := by
    have hd := norm_projTD_sub_projTD_le (φ := φ) (R := R) (γ := γ) (α := α)
      (x := fun n ↦ X n x) hφ hR hγ hθ₀ (Nat.sub_le t τ)
    rw [sum_congr rfl fun i hi ↦ abs_of_nonneg (hα i (mem_Ico.1 hi).2)] at hd
    have h₁ := abs_inner_sub_tdUpdate_sub_inner_sub_tdUpdate_le hφ hR hγ
      (norm_projTD_le (φ := φ) (R := R) (γ := γ) (α := α) (x := fun n ↦ X n x) hθ₀ t)
      (norm_projTD_le (φ := φ) (R := R) (γ := γ) (α := α) (x := fun n ↦ X n x) hθ₀ (t - τ)) hθ'
      (X t x, X (t + 1) x)
    have h₂ := inner_sub_meanTDUpdate_sub_le (ν := ν) (P := P) hφ hR hγ
      (norm_projTD_le (φ := φ) (R := R) (γ := γ) (α := α) (x := fun n ↦ X n x) hθ₀ (t - τ))
      (norm_projTD_le (φ := φ) (R := R) (γ := γ) (α := α) (x := fun n ↦ X n x) hθ₀ t) hθ'
    rw [norm_sub_rev] at h₂
    have hG : 0 ≤ 3 * (c + 2 * B) := by positivity
    nlinarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left hd hG]
  -- Step 3: integrate
  have hFt := integrable_inner_sub_tdUpdate_projTD (α := α) hX hφ hR hγ hθ₀ hθ' t t
  have hHt := integrable_inner_sub_meanTDUpdate_projTD (α := α) hX hφ hR hγ hθ₀ hθ' t
  have hFs := integrable_inner_sub_tdUpdate_projTD (α := α) hX hφ hR hγ hθ₀ hθ' (t - τ) t
  have hHs := integrable_inner_sub_meanTDUpdate_projTD (α := α) hX hφ hR hγ hθ₀ hθ' (t - τ)
  have hint := integral_mono (hFt.sub hHt) ((hFs.sub hHs).add (integrable_const _)) hpt
  simp only [Pi.sub_apply, Pi.add_apply] at hint
  rw [integral_sub hFt hHt, integral_add ?_ (integrable_const _), integral_sub hFs hHs,
    integral_const, probReal_univ, one_smul] at hint
  · linarith
  · exact hFs.sub hHs

end Bias

/-! ### One step in expectation -/

section OneStep

omit [Finite 𝓢] [MeasurableSingletonClass 𝓢] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [IsProbabilityMeasure ν] [IsMarkovKernel P] in
/-- Two parameters in the closed ball of radius `B` are at distance at most `2 B`. -/
private lemma norm_sub_projTD_le (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) (x : ℕ → 𝓢) (t : ℕ) :
    ‖θ' - projTD φ R γ B α θ₀ x t‖ ≤ 2 * B := by
  linarith [norm_sub_le θ' (projTD φ R γ B α θ₀ x t), norm_projTD_le (φ := φ) (R := R) (γ := γ)
    (α := α) (x := x) hθ₀ t]

omit [CompleteSpace E] in
/-- The squared distance `‖θ* - θ t‖²` of an iterate is integrable. -/
private lemma integrable_norm_sub_projTD_sq
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (t : ℕ) : Integrable (fun x ↦ ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2) μ :=
  integrable_comp_path (f := fun x ↦ ‖θ' - projTD φ R γ B α θ₀ x t‖ ^ 2) (C := (2 * B) ^ 2) hX
    (((measurable_projTD t).const_sub θ').norm.pow_const 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projTD_le hθ₀ hθ' x t) 2

omit [CompleteSpace E] in
/-- The squared value error `‖⟪φ, θ* - θ t⟫‖²_ν` of an iterate is integrable. -/
private lemma integrable_integral_sq_inner_sub_projTD
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) (t : ℕ) :
    Integrable (fun x ↦ ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν) μ :=
  integrable_comp_path (f := fun x ↦ ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ x t⟫_ℝ ^ 2 ∂ν)
    (C := (2 * B) ^ 2) hX ((measurable_integral_sq_inner_sub θ').comp (measurable_projTD t))
    fun x ↦ by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (integral_sq_inner_le_norm_sq hφ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projTD_le hθ₀ hθ' x t) 2)

omit [CompleteSpace E] in
/-- If `ω ‖θ‖² ≤ ‖⟪φ, θ⟫‖²_ν` for every `θ`, then
`ω 𝔼 ‖θ* - θ t‖² ≤ 𝔼 ‖⟪φ, θ* - θ t⟫‖²_ν`. -/
private lemma mul_integral_norm_sub_projTD_sq_le
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B) {ω : ℝ} (hω : ∀ θ, ω * ‖θ‖ ^ 2 ≤ ∫ s, ⟪φ s, θ⟫_ℝ ^ 2 ∂ν)
    (t : ℕ) :
    ω * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2 ∂μ ≤
      ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono ((integrable_norm_sub_projTD_sq hX hθ₀ hθ' t).const_mul ω)
    (integrable_integral_sq_inner_sub_projTD hX hφ hθ₀ hθ' t) fun x ↦ hω _

/-- **One step of projected TD(0) with Markovian observations** [BRS18, (27)]: let `ν` be
invariant for `P` and the path of `X` have law `markovChainLaw ν P`. Let `‖φ s‖ ≤ 1`,
`|R o| ≤ c`, `γ ≤ 1`, let the initial parameter `θ₀` lie in the closed ball of radius `B`, and
let `θ*` be a zero of the mean-path TD update in that ball. If the steps up to `t` are
nonnegative, then for every `τ`,
`𝔼 ‖θ* - θ (t + 1)‖² ≤ 𝔼 ‖θ* - θ t‖² - 2 α t (1 - γ) 𝔼 ‖⟪φ, θ* - θ t⟫‖²_ν + α t² G² + 2 α t b t`,
with `G = c + 2 B` and the bias `b t = 2 G² δ(P ^ τ) + 6 G² ∑_{t - τ ≤ i < t} α i`, where `δ` is
the Dobrushin coefficient. -/
theorem integral_norm_sub_projTD_succ_sq_le (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {t : ℕ}
    (hα : ∀ i ≤ t, 0 ≤ α i) (τ : ℕ) :
    ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) (t + 1)‖ ^ 2 ∂μ ≤
      ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2 ∂μ -
        2 * α t * (1 - γ) *
          ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ +
        α t ^ 2 * (c + 2 * B) ^ 2 +
        2 * α t * (2 * (c + 2 * B) ^ 2 * Kernel.dobrushinCoeff (P ^ τ) +
          6 * (c + 2 * B) ^ 2 * ∑ i ∈ Ico (t - τ) t, α i) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  have hneg (a d : E) : ⟪θ' - a, d⟫_ℝ = -⟪a - θ', d⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  -- Step 1: the one-step expansion along each trajectory, with `‖d‖ ≤ G`
  have hpt (x : Ω) : ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) (t + 1)‖ ^ 2 ≤
      ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2 +
        2 * α t * ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) t - θ',
          tdUpdate φ R γ (projTD φ R γ B α θ₀ (fun n ↦ X n x) t) (X t x, X (t + 1) x)⟫_ℝ +
        α t ^ 2 * (c + 2 * B) ^ 2 := by
    have h := norm_sub_projTD_succ_sq_le (φ := φ) (R := R) (γ := γ) (α := α) (θ₀ := θ₀)
      (x := fun n ↦ X n x) hθ' t
    have hd := pow_le_pow_left₀ (norm_nonneg _) (norm_tdUpdate_le_add_two_mul hφ hR hγ
      (norm_projTD_le (φ := φ) (R := R) (γ := γ) (α := α) (x := fun n ↦ X n x) hθ₀ t)
      (X t x, X (t + 1) x)) 2
    rw [hneg] at h
    linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (α t))]
  -- Step 2: the mean-path correlation is at most `-(1 - γ)` times the value error
  have hmean (x : Ω) : ⟪projTD φ R γ B α θ₀ (fun n ↦ X n x) t - θ',
      meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ
        (projTD φ R γ B α θ₀ (fun n ↦ X n x) t)⟫_ℝ ≤
      -((1 - γ) * ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν) := by
    have h := one_sub_mul_integral_sq_le_inner_meanTDUpdate hP hg
      (projTD φ R γ B α θ₀ (fun n ↦ X n x) t)
    rw [hneg] at h
    linarith
  -- Step 3: integrate, and bound the gradient bias
  have hN := integrable_norm_sub_projTD_sq (φ := φ) (R := R) (γ := γ) (α := α) hX hθ₀ hθ' t
  have hF := integrable_inner_sub_tdUpdate_projTD (α := α) hX hφ hR hγ hθ₀ hθ' t t
  have hD := integrable_integral_sq_inner_sub_projTD (R := R) (γ := γ) (α := α) hX hφ hθ₀ hθ' t
  have h1 := integral_mono (integrable_norm_sub_projTD_sq hX hθ₀ hθ' (t + 1))
    ((hN.add (hF.const_mul (2 * α t))).add (integrable_const _)) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add ?_ (integrable_const _), integral_add hN ?_, integral_const_mul,
    integral_const, probReal_univ, one_smul] at h1
  rotate_left
  · exact hF.const_mul _
  · exact hN.add (hF.const_mul _)
  have h2 := integral_inner_sub_tdUpdate_projTD_le hP hX hφ hR hγ hθ₀ hθ'
    (fun i hi ↦ hα i hi.le) τ
  have h3 := integral_mono (integrable_inner_sub_meanTDUpdate_projTD hX hφ hR hγ hθ₀ hθ' t)
    (hD.const_mul (1 - γ)).neg hmean
  simp only [Pi.neg_apply] at h3
  rw [integral_neg, integral_const_mul] at h3
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left (add_le_add_left h3 _) _))
    (hα t le_rfl)]

end OneStep

/-! ### Constant steps -/

section Constant

/-- With a constant step `a ≥ 0` up to time `t` and `δ(P ^ τ) ≤ a`, one step of projected TD(0)
satisfies
`𝔼 ‖θ* - θ (t + 1)‖² ≤ 𝔼 ‖θ* - θ t‖² - 2 a (1 - γ) 𝔼 ‖⟪φ, θ* - θ t⟫‖²_ν + a² G² (5 + 12 τ)`. -/
private lemma integral_norm_sub_projTD_succ_sq_le_of_const (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {t : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hα : ∀ i ≤ t, α i = a) {τ : ℕ} (hδ : Kernel.dobrushinCoeff (P ^ τ) ≤ a) :
    ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) (t + 1)‖ ^ 2 ∂μ ≤
      ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2 ∂μ -
        2 * a * (1 - γ) *
          ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ +
        a ^ 2 * (c + 2 * B) ^ 2 * (5 + 12 * τ) := by
  have h := integral_norm_sub_projTD_succ_sq_le hP hX hφ hR hγ hθ₀ hθ' hg
    (fun i hi ↦ (hα i hi).symm ▸ ha) τ
  have hS : ∑ i ∈ Ico (t - τ) t, α i ≤ τ * a :=
    calc ∑ i ∈ Ico (t - τ) t, α i = ∑ _ ∈ Ico (t - τ) t, a :=
          sum_congr rfl fun i hi ↦ hα i (mem_Ico.1 hi).2.le
      _ = ((t - (t - τ) : ℕ) : ℝ) * a := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ τ * a := by gcongr; omega
  rw [hα t le_rfl] at h
  have hG : 0 ≤ a * (c + 2 * B) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hδ hG, mul_le_mul_of_nonneg_left hS hG]

/-- Summing the steps with a constant step `a ≥ 0` and `δ(P ^ τ) ≤ a`:
`2 a (1 - γ) ∑_{t < T} 𝔼 ‖⟪φ, θ* - θ t⟫‖²_ν ≤ ‖θ* - θ₀‖² - 𝔼 ‖θ* - θ T‖² + T a² G² (5 + 12 τ)`. -/
private lemma mul_sum_integral_integral_sq_inner_sub_projTD_le (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ ≤ 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {T : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hα : ∀ t < T, α t = a) {τ : ℕ} (hδ : Kernel.dobrushinCoeff (P ^ τ) ≤ a) :
    2 * a * (1 - γ) * ∑ t ∈ range T,
        ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ ≤
      ‖θ' - θ₀‖ ^ 2 - ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ +
        T * (a ^ 2 * (c + 2 * B) ^ 2 * (5 + 12 * τ)) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  induction T with
  | zero => simp
  | succ T ih =>
    have h := integral_norm_sub_projTD_succ_sq_le_of_const hP hX hφ hR hγ hθ₀ hθ' hg ha
      (t := T) (fun i hi ↦ hα i (by omega)) hδ
    have ih := ih fun t ht ↦ hα t (by omega)
    rw [sum_range_succ, Nat.cast_succ]
    linarith

/-- **The `1 / √T` rate of projected TD(0) with Markovian observations and averaging**
[BRS18, Theorem 3 (a)]: let `ν` be invariant for `P` and the path of `X` have law
`markovChainLaw ν P`. Let `‖φ s‖ ≤ 1`, `|R o| ≤ c`, `γ < 1`, let the initial parameter `θ₀` lie
in the closed ball of radius `B`, and let `θ*` be a zero of the mean-path TD update in that ball.
For `T ≥ 1`, the constant step `α t = 1 / √T` for `t < T` and every `τ` with
`δ(P ^ τ) ≤ 1 / √T`, the average `θ_avg = T⁻¹ ∑_{t < T} θ t` satisfies
`𝔼 ‖⟪φ, θ* - θ_avg⟫‖²_ν ≤ (‖θ* - θ₀‖² + G² (5 + 12 τ)) / (2 √T (1 - γ))`, with `G = c + 2 B` and
`δ` the Dobrushin coefficient. -/
theorem integral_integral_sq_inner_sub_average_projTD_le (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ < 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {T : ℕ} (hT : 0 < T)
    (hα : ∀ t < T, α t = 1 / √T) {τ : ℕ} (hδ : Kernel.dobrushinCoeff (P ^ τ) ≤ 1 / √T) :
    ∫ x, ∫ s, ⟪φ s, θ' - (T : ℝ)⁻¹ • ∑ t ∈ range T,
        projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ ≤
      (‖θ' - θ₀‖ ^ 2 + (c + 2 * B) ^ 2 * (5 + 12 * τ)) / (2 * √T * (1 - γ)) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hsT : 0 < √T := Real.sqrt_pos.2 hT'
  have hsT2 : √T ^ 2 = T := Real.sq_sqrt hT'.le
  have hsum := mul_sum_integral_integral_sq_inner_sub_projTD_le hP hX hφ hR hγ.le hθ₀ hθ' hg
    (by positivity) hα hδ
  have hJ := integral_integral_sq_inner_sub_smul_sum_le (θ' := θ') (μ := μ) hT fun t _ ↦
    integrable_integral_sq_inner_sub_projTD (R := R) (γ := γ) (α := α) hX hφ hθ₀ hθ' t
  have hxT : 0 ≤ ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have e1 : 2 * (1 / √T) * (1 - γ) * ∑ t ∈ range T,
      ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ =
      2 * (1 - γ) * (∑ t ∈ range T,
        ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ) / √T := by
    ring
  have e2 : (T : ℝ) * ((1 / √T) ^ 2 * (c + 2 * B) ^ 2 * (5 + 12 * τ)) =
      (c + 2 * B) ^ 2 * (5 + 12 * τ) := by
    rw [div_pow, one_pow, hsT2]
    field_simp
  rw [e1, e2, div_le_iff₀ hsT] at hsum
  refine hJ.trans ?_
  rw [inv_mul_le_iff₀ hT', mul_div_assoc', le_div_iff₀ (by positivity)]
  calc _ = √T * (2 * (1 - γ) * ∑ t ∈ range T,
        ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ) := by ring
    _ ≤ √T * ((‖θ' - θ₀‖ ^ 2 - ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ +
        (c + 2 * B) ^ 2 * (5 + 12 * τ)) * √T) := mul_le_mul_of_nonneg_left hsum hsT.le
    _ = T * (‖θ' - θ₀‖ ^ 2 - ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ +
        (c + 2 * B) ^ 2 * (5 + 12 * τ)) := by
      rw [mul_left_comm, Real.mul_self_sqrt hT'.le, mul_comm]
    _ ≤ _ := by gcongr; linarith

/-- **The linear rate of projected TD(0) with Markovian observations and a constant step**
[BRS18, Theorem 3 (b)]: let `ν` be invariant for `P` and the path of `X` have law
`markovChainLaw ν P`. Let `‖φ s‖ ≤ 1`, `|R o| ≤ c`, `γ < 1`, let the initial parameter `θ₀` lie
in the closed ball of radius `B`, and let `θ*` be a zero of the mean-path TD update in that ball.
If moreover `ω ‖θ‖² ≤ ‖⟪φ, θ⟫‖²_ν` for every `θ`, with `ω > 0`, then a constant step
`0 ≤ α t = a` for `t < T` with `2 a (1 - γ) ω ≤ 1`, and every `τ` with `δ(P ^ τ) ≤ a`, give
`𝔼 ‖θ* - θ T‖² ≤ exp (-2 a (1 - γ) ω T) ‖θ* - θ₀‖² + a G² (5 + 12 τ) / (2 (1 - γ) ω)`, with
`G = c + 2 B` and `δ` the Dobrushin coefficient. -/
theorem integral_norm_sub_projTD_sq_le_exp_mul_add (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ < 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {ω : ℝ} (hω₀ : 0 < ω)
    (hω : ∀ θ, ω * ‖θ‖ ^ 2 ≤ ∫ s, ⟪φ s, θ⟫_ℝ ^ 2 ∂ν) {T : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (ha' : 2 * a * (1 - γ) * ω ≤ 1) (hα : ∀ t < T, α t = a) {τ : ℕ}
    (hδ : Kernel.dobrushinCoeff (P ^ τ) ≤ a) :
    ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ ≤
      Real.exp (-(2 * a * (1 - γ) * ω * T)) * ‖θ' - θ₀‖ ^ 2 +
        a * (c + 2 * B) ^ 2 * (5 + 12 * τ) / (2 * (1 - γ) * ω) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.2 inferInstance
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  set q := 1 - 2 * a * (1 - γ) * ω with hq
  set b := a * (c + 2 * B) ^ 2 * (5 + 12 * τ) / (2 * (1 - γ) * ω) with hb
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hb0 : 0 ≤ b := by positivity
  have hqb : q * b + a ^ 2 * (c + 2 * B) ^ 2 * (5 + 12 * τ) = b := by
    rw [hq, hb]
    field_simp
    ring
  -- Step 1: `𝔼 ‖θ* - θ n‖² ≤ q ^ n ‖θ* - θ₀‖² + b`, by induction
  have key : ∀ n ≤ T, ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) n‖ ^ 2 ∂μ ≤
      q ^ n * ‖θ' - θ₀‖ ^ 2 + b := by
    intro n
    induction n with
    | zero => intro; simp [hb0]
    | succ n ih =>
      intro hn
      have h := integral_norm_sub_projTD_succ_sq_le_of_const hP hX hφ hR hγ.le hθ₀ hθ' hg ha
        (t := n) (fun i hi ↦ hα i (by omega)) hδ
      have hD := mul_integral_norm_sub_projTD_sq_le (R := R) (γ := γ) (α := α) hX hφ hθ₀ hθ' hω n
      have hstep : ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) (n + 1)‖ ^ 2 ∂μ ≤
          q * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) n‖ ^ 2 ∂μ +
            a ^ 2 * (c + 2 * B) ^ 2 * (5 + 12 * τ) := by
        rw [hq]
        nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * a * (1 - γ))]
      calc _ ≤ q * (q ^ n * ‖θ' - θ₀‖ ^ 2 + b) + a ^ 2 * (c + 2 * B) ^ 2 * (5 + 12 * τ) :=
            hstep.trans (by gcongr; exact ih (by omega))
        _ = q ^ (n + 1) * ‖θ' - θ₀‖ ^ 2 + b := by linear_combination hqb
  -- Step 2: `q ^ T ≤ exp (-2 a (1 - γ) ω T)`
  have hqT : q ^ T ≤ Real.exp (-(2 * a * (1 - γ) * ω * T)) := by
    calc q ^ T ≤ Real.exp (-(2 * a * (1 - γ) * ω)) ^ T :=
          pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-(2 * a * (1 - γ) * ω))]) T
      _ = Real.exp (-(2 * a * (1 - γ) * ω * T)) := by rw [← Real.exp_natCast_mul]; ring_nf
  exact (key T le_rfl).trans (by gcongr)

end Constant

/-! ### Decaying steps -/

section Decaying

/-- One step of projected TD(0) with the decaying steps `α i = 1 / (ω (i + 1) (1 - γ))` up to
time `t`, scaled by `1 / α t`: if `ω ‖θ‖² ≤ ‖⟪φ, θ⟫‖²_ν` for every `θ`, then
`ω (1 - γ) (t + 1) 𝔼 ‖θ* - θ (t + 1)‖² + (1 - γ) 𝔼 ‖⟪φ, θ* - θ t⟫‖²_ν
  ≤ ω (1 - γ) t 𝔼 ‖θ* - θ t‖² + α t G² + 2 b t`, with the bias `b t` of
`integral_norm_sub_projTD_succ_sq_le`. -/
private lemma mul_integral_norm_sub_projTD_succ_sq_add_le (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ < 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {ω : ℝ} (hω₀ : 0 < ω)
    (hω : ∀ θ, ω * ‖θ‖ ^ 2 ≤ ∫ s, ⟪φ s, θ⟫_ℝ ^ 2 ∂ν) {t : ℕ}
    (hα : ∀ i ≤ t, α i = 1 / (ω * (i + 1) * (1 - γ))) (τ : ℕ) :
    ω * (1 - γ) * (t + 1) * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) (t + 1)‖ ^ 2 ∂μ +
        (1 - γ) * ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ ≤
      ω * (1 - γ) * t * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2 ∂μ +
        α t * (c + 2 * B) ^ 2 + 2 * (2 * (c + 2 * B) ^ 2 * Kernel.dobrushinCoeff (P ^ τ) +
          6 * (c + 2 * B) ^ 2 * ∑ i ∈ Ico (t - τ) t, α i) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have h := integral_norm_sub_projTD_succ_sq_le (α := α) hP hX hφ hR hγ.le hθ₀ hθ' hg
    (fun i hi ↦ by rw [hα i hi]; positivity) τ
  have hD := mul_integral_norm_sub_projTD_sq_le (R := R) (γ := γ) (α := α) hX hφ hθ₀ hθ' hω t
  have hu : 0 < ω * (1 - γ) * (t + 1) := by positivity
  -- `1 / α t = ω (1 - γ) (t + 1)`
  have e : ω * (1 - γ) * (t + 1) * α t = 1 := by rw [hα t le_rfl]; field_simp
  have hmul := mul_le_mul_of_nonneg_left h hu.le
  have hmul' : ω * (1 - γ) * (t + 1) *
        ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) (t + 1)‖ ^ 2 ∂μ ≤
      ω * (1 - γ) * (t + 1) * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2 ∂μ -
        2 * (1 - γ) * ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ +
        α t * (c + 2 * B) ^ 2 + 2 * (2 * (c + 2 * B) ^ 2 * Kernel.dobrushinCoeff (P ^ τ) +
          6 * (c + 2 * B) ^ 2 * ∑ i ∈ Ico (t - τ) t, α i) := by
    refine hmul.trans_eq ?_
    linear_combination (2 * (2 * (c + 2 * B) ^ 2 * Kernel.dobrushinCoeff (P ^ τ) +
        6 * (c + 2 * B) ^ 2 * ∑ i ∈ Ico (t - τ) t, α i) - 2 * (1 - γ) *
        ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ +
      α t * (c + 2 * B) ^ 2) * e
  nlinarith [mul_le_mul_of_nonneg_left hD hγ'.le]

/-- **The telescoped bound of projected TD(0) with Markovian observations and decaying steps**:
under the hypotheses of `integral_norm_sub_projTD_sq_le_log`,
`ω (1 - γ) T 𝔼 ‖θ* - θ T‖² + (1 - γ) ∑_{t < T} 𝔼 ‖⟪φ, θ* - θ t⟫‖²_ν
  ≤ G² (5 + 12 τ) (1 + log T) / (ω (1 - γ))`. -/
private lemma mul_integral_norm_sub_projTD_sq_add_le_log (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ < 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {ω : ℝ} (hω₀ : 0 < ω)
    (hω : ∀ θ, ω * ‖θ‖ ^ 2 ≤ ∫ s, ⟪φ s, θ⟫_ℝ ^ 2 ∂ν) {T : ℕ} (hT : 0 < T)
    (hα : ∀ t < T, α t = 1 / (ω * (t + 1) * (1 - γ))) {τ : ℕ}
    (hδ : Kernel.dobrushinCoeff (P ^ τ) ≤ 1 / (ω * (T + 1) * (1 - γ))) :
    ω * (1 - γ) * T * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ +
        (1 - γ) * ∑ t ∈ range T,
          ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ ≤
      (c + 2 * B) ^ 2 * (5 + 12 * τ) * (1 + Real.log T) / (ω * (1 - γ)) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have hκ : 0 < ω * (1 - γ) := mul_pos hω₀ hγ'
  set G2 := (c + 2 * B) ^ 2 with hG2
  set δ := Kernel.dobrushinCoeff (P ^ τ) with hδdef
  set f : ℕ → ℝ := fun t ↦ 1 / (ω * (t + 1) * (1 - γ)) with hf
  have hf0 (t : ℕ) : 0 ≤ f t := by positivity
  -- Step 1: one step, scaled by `1 / α t`, with the steps written as `f`
  have hstep (t : ℕ) (ht : t < T) :
      ω * (1 - γ) * (t + 1) * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) (t + 1)‖ ^ 2 ∂μ +
          (1 - γ) * ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ ≤
        ω * (1 - γ) * t * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t‖ ^ 2 ∂μ +
          f t * G2 + 2 * (2 * G2 * δ + 6 * G2 * ∑ i ∈ Ico (t - τ) t, f i) := by
    have h := mul_integral_norm_sub_projTD_succ_sq_add_le hP hX hφ hR hγ hθ₀ hθ' hg hω₀ hω
      (t := t) (fun i hi ↦ hα i (hi.trans_lt ht)) τ
    rwa [sum_congr rfl fun i hi ↦ hα i ((mem_Ico.1 hi).2.trans ht), hα t ht] at h
  -- Step 2: telescope
  have htel : ∀ n ≤ T,
      ω * (1 - γ) * n * ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) n‖ ^ 2 ∂μ +
          (1 - γ) * ∑ t ∈ range n,
            ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ ≤
        ∑ t ∈ range n, (f t * G2 + 2 * (2 * G2 * δ + 6 * G2 * ∑ i ∈ Ico (t - τ) t, f i)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep n (by omega)
      have ih := ih (by omega)
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
      linarith
  -- Step 3: bound the sum of the steps and of the biases
  set H := ∑ t ∈ range T, ((t : ℝ) + 1)⁻¹ with hH
  have hfH : ∑ t ∈ range T, f t = H / (ω * (1 - γ)) := by
    rw [hH, sum_div]
    exact sum_congr rfl fun t _ ↦ by rw [hf]; field_simp
  have hH1 : 1 ≤ H := by
    have := single_le_sum (f := fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) (fun t _ ↦ by positivity)
      (mem_range.2 hT)
    simpa using this
  have hHlog : H ≤ 1 + Real.log T := Real.sum_range_inv_add_one_le T
  have hTδ : T * δ ≤ 1 / (ω * (1 - γ)) := by
    have hT1 : (T : ℝ) / (T + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc (T : ℝ) * δ ≤ T * (1 / (ω * (T + 1) * (1 - γ))) := by gcongr
      _ = T / (T + 1) * (1 / (ω * (1 - γ))) := by field_simp
      _ ≤ 1 * (1 / (ω * (1 - γ))) := by gcongr
      _ = 1 / (ω * (1 - γ)) := one_mul _
  have hwin := sum_range_sum_Ico_sub_le_nsmul hf0 T τ
  rw [nsmul_eq_mul] at hwin
  have hsum : ∑ t ∈ range T, (f t * G2 + 2 * (2 * G2 * δ + 6 * G2 * ∑ i ∈ Ico (t - τ) t, f i)) =
      G2 * ∑ t ∈ range T, f t + 4 * G2 * (T * δ) +
        12 * G2 * ∑ t ∈ range T, ∑ i ∈ Ico (t - τ) t, f i := by
    simp only [sum_add_distrib, mul_add, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    rw [← sum_mul]
    ring
  have hG0 : 0 ≤ G2 := sq_nonneg _
  have hκ1 : 0 ≤ 1 / (ω * (1 - γ)) := by positivity
  refine (htel T le_rfl).trans ?_
  rw [hsum, hfH] at *
  rw [hfH] at hwin
  calc _ ≤ G2 * (H / (ω * (1 - γ))) + 4 * G2 * (1 / (ω * (1 - γ))) +
        12 * G2 * (τ * (H / (ω * (1 - γ)))) := by gcongr
    _ = G2 * (H + 4 + 12 * τ * H) / (ω * (1 - γ)) := by field_simp
    _ ≤ G2 * ((5 + 12 * τ) * (1 + Real.log T)) / (ω * (1 - γ)) := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hHlog (by positivity : (0 : ℝ) ≤ 5 + 12 * τ)]
    _ = _ := by ring

/-- **The `log T / T` rate of projected TD(0) with Markovian observations and averaging**
[BRS18, Theorem 3 (c)]: let `ν` be invariant for `P` and the path of `X` have law
`markovChainLaw ν P`. Let `‖φ s‖ ≤ 1`, `|R o| ≤ c`, `γ < 1`, let the initial parameter `θ₀` lie
in the closed ball of radius `B`, and let `θ*` be a zero of the mean-path TD update in that ball.
If moreover `ω ‖θ‖² ≤ ‖⟪φ, θ⟫‖²_ν` for every `θ`, with `ω > 0`, then for `T ≥ 1`, the steps
`α t = 1 / (ω (t + 1) (1 - γ))` for `t < T` and every `τ` with
`δ(P ^ τ) ≤ 1 / (ω (T + 1) (1 - γ))`, the average `θ_avg = T⁻¹ ∑_{t < T} θ t` satisfies
`𝔼 ‖⟪φ, θ* - θ_avg⟫‖²_ν ≤ G² (5 + 12 τ) (1 + log T) / (ω T (1 - γ)²)`, with `G = c + 2 B` and
`δ` the Dobrushin coefficient. -/
theorem integral_integral_sq_inner_sub_average_projTD_le_log (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ < 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {ω : ℝ} (hω₀ : 0 < ω)
    (hω : ∀ θ, ω * ‖θ‖ ^ 2 ≤ ∫ s, ⟪φ s, θ⟫_ℝ ^ 2 ∂ν) {T : ℕ} (hT : 0 < T)
    (hα : ∀ t < T, α t = 1 / (ω * (t + 1) * (1 - γ))) {τ : ℕ}
    (hδ : Kernel.dobrushinCoeff (P ^ τ) ≤ 1 / (ω * (T + 1) * (1 - γ))) :
    ∫ x, ∫ s, ⟪φ s, θ' - (T : ℝ)⁻¹ • ∑ t ∈ range T,
        projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ ≤
      (c + 2 * B) ^ 2 * (5 + 12 * τ) * (1 + Real.log T) / (ω * T * (1 - γ) ^ 2) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h := mul_integral_norm_sub_projTD_sq_add_le_log hP hX hφ hR hγ hθ₀ hθ' hg hω₀ hω hT hα hδ
  have hJ := integral_integral_sq_inner_sub_smul_sum_le (θ' := θ') (μ := μ) hT fun t _ ↦
    integrable_integral_sq_inner_sub_projTD (R := R) (γ := γ) (α := α) hX hφ hθ₀ hθ' t
  have hxT : 0 ≤ ω * (1 - γ) * T *
      ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine hJ.trans ?_
  rw [inv_mul_le_iff₀ hT', mul_div_assoc', le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith [mul_nonneg hxT (by positivity : (0 : ℝ) ≤ ω * (1 - γ))]

/-- **The `log T / T` rate of the last iterate of projected TD(0) with Markovian observations**
[BRS18, Remark 1]: under the hypotheses of
`integral_integral_sq_inner_sub_average_projTD_le_log`,
`𝔼 ‖θ* - θ T‖² ≤ G² (5 + 12 τ) (1 + log T) / (ω² T (1 - γ)²)`. -/
theorem integral_norm_sub_projTD_sq_le_log (hP : P.Invariant ν)
    (hX : HasLaw (fun x n ↦ X n x) (markovChainLaw ν P) μ) (hφ : ∀ s, ‖φ s‖ ≤ 1)
    (hR : ∀ o, |R o| ≤ c) (hγ : γ < 1) (hθ₀ : ‖θ₀‖ ≤ B) (hθ' : ‖θ'‖ ≤ B)
    (hg : meanTDUpdate ν φ P (fun s ↦ ∫ s', R (s, s') ∂(P s)) γ θ' = 0) {ω : ℝ} (hω₀ : 0 < ω)
    (hω : ∀ θ, ω * ‖θ‖ ^ 2 ≤ ∫ s, ⟪φ s, θ⟫_ℝ ^ 2 ∂ν) {T : ℕ} (hT : 0 < T)
    (hα : ∀ t < T, α t = 1 / (ω * (t + 1) * (1 - γ))) {τ : ℕ}
    (hδ : Kernel.dobrushinCoeff (P ^ τ) ≤ 1 / (ω * (T + 1) * (1 - γ))) :
    ∫ x, ‖θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) T‖ ^ 2 ∂μ ≤
      (c + 2 * B) ^ 2 * (5 + 12 * τ) * (1 + Real.log T) / (ω ^ 2 * T * (1 - γ) ^ 2) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h := mul_integral_norm_sub_projTD_sq_add_le_log hP hX hφ hR hγ hθ₀ hθ' hg hω₀ hω hT hα hδ
  have hS : 0 ≤ (1 - γ) * ∑ t ∈ range T,
      ∫ x, ∫ s, ⟪φ s, θ' - projTD φ R γ B α θ₀ (fun n ↦ X n x) t⟫_ℝ ^ 2 ∂ν ∂μ :=
    mul_nonneg hγ'.le (sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith [mul_nonneg hS (by positivity : (0 : ℝ) ≤ ω * (1 - γ))]

end Decaying

end LMLExplore.ReinforcementLearning
