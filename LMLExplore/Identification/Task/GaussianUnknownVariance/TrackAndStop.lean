/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.StudentThreshold
public import LMLExplore.Identification.Task.BestArm.Basic
public import LMLExplore.Identification.TrackAndStop
import LMLExplore.Identification.Task.BestArm.Recommendation
import LMLExplore.Identification.Task.ProductModel
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli
import LMLExplore.Probability.Distributions.ExponentialFamily.Gaussian

/-!
# Track-and-Stop for Gaussian arms with unknown variances

In the model of Gaussian arms with unknown variances (`LMLExplore.Bandits.gaussianMeanVarBandit`),
Track-and-Stop estimates the model by the empirical means and variances of the arms, `empMeanVar`.
It samples by tracking the optimal allocations of the estimated model, with forced exploration, and
stops when the generalized likelihood ratio statistic exceeds a threshold. This file proves that its
sample complexity is asymptotically at most the characteristic time `T*(μ, σ²)` of the model when
the thresholds are asymptotically tight. This is a variant of the part of [JDK23, Theorem 9] about
Track-and-Stop, with a single threshold for the generalized likelihood ratio statistic of the
recommended answer; the second part of that theorem, about a Top Two sampling rule, is not here.

The general reductions of `Identification/TrackAndStop.lean` leave one step to prove: under
sufficient exploration, the estimates are close to the model at every round `t ≥ ε T`, except on
events whose probabilities have a finite sum over `T` [JDK23, Lemma 54]. The empirical variance is
the empirical mean of the squared observations minus the square of the empirical mean, and the
observations of an arm and their squares both have exponential moments near `0`, so that this
follows from the concentration of the empirical means of a statistic of
`Identification/ForcedExploration.lean`. The continuity of `(θ, w) ↦ D(θ, w, ¬i)` on the models of
positive variances is in `Identification/Task/ProductModel.lean`.

**Thresholds.** Thresholds bounded by `log (1 / δ) + o(n)` on all histories are too small in this
model: after few pulls of an arm, its empirical variance may be arbitrarily small and the GLR
statistic arbitrarily large, whatever the model. Asymptotically tight thresholds
(`IsAsymptoticallyTightOn`) are only constrained after `o(log (1 / δ))` rounds, and here only on the
histories in which every arm has at least `√n / 2` pulls. The results below are upper bounds on the
sample complexity for all such thresholds, where the GLR statistic of the recommended answer is
compared to one threshold; [JDK23] allows a different threshold for each alternative arm. They do
not state the `δ`-correctness of the algorithm. The Student thresholds of
`Identification/StudentThreshold.lean` are `δ`-correct but not asymptotically tight [JDK23].

## Main statements

* `exists_tsum_measure_compl_ne_top_forall_mul_le_empMeanVar_mem`: **convergence of the empirical
  means and variances under sufficient exploration** [JDK23, Lemma 54], for every sampling rule that
  explores enough on good events.
  `exists_tsum_measure_compl_ne_top_forall_mul_le_empMeanVar_mem_of_ae_mem_exploredHist` is the case
  of forced exploration, almost surely at least `√n / 2` pulls of every arm after `n` rounds for
  every `n ≥ n₀`.
* `limsup_expectedStoppingTime_cTrackAndStop_empMeanVar_div_log_le`: **sample complexity of
  Track-and-Stop with unknown variances**, for C-tracking and every identification task about the
  model whose alternatives have positive variances:
  `limsup_{δ → 0} 𝔼[τ_δ] / log (1 / δ) ≤ T*(μ, σ²)`.
* `limsup_expectedStoppingTime_trackAndStop_empMeanVar_div_log_le`: the same bound for D-tracking,
  when the target map is continuous at the model.
* `limsup_expectedStoppingTime_cTrackAndStop_baiTask_empMeanVar_div_log_le`: the case of best arm
  identification with a unique best arm, for C-tracking, a variant of the part of
  [JDK23, Theorem 9] about Track-and-Stop with a single threshold for the GLR statistic of the
  recommended answer.

## References

* [JDK23] M. Jourdan, R. Degenne and E. Kaufmann, *Dealing with unknown variances in best-arm
  identification*, ALT 2023, Definition 8, Theorem 9 and Appendix H.1 (Lemma 54); numbering of
  arXiv:2210.00974.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Real

open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α : Type*} [DecidableEq α] {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {θ : α → ℝ × ℝ≥0}

/-! ### Convergence of the empirical means and variances -/

/-- **Convergence of the empirical means and variances under sufficient exploration**
[JDK23, Lemma 54]. In a run of any algorithm on finitely many Gaussian arms of model `θ`, with
nonzero variances, let `ε' ≤ ε` and `ε' ≤ 1`, and suppose that on events `G T` with
`∑ T, P((G T)ᶜ) < ∞` and for all large `T`, every arm has at least `m T` pulls at every round
`t ∈ [ε' T, T]`, with `m T / log T → ∞`. Then for every neighbourhood `U` of `θ` there are events
`E T` with `∑ T, P((E T)ᶜ) < ∞` on which the vector of the empirical means and variances of the arms
is in `U` at every round `t ≥ ε T`. -/
theorem exists_tsum_measure_compl_ne_top_forall_mul_le_empMeanVar_mem [Finite α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit}
    {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {alg : Algorithm Unit α ℝ}
    (h : IsAlgEnvSeq O A R alg (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) P)
    (hθ : ∀ a, (θ a).2 ≠ 0) {ε ε' : ℝ} (hε : ε' ≤ ε) (hε' : ε' ≤ 1) {G : ℕ → Set Ω}
    (hG_sum : ∑' T, P (G T)ᶜ ≠ ∞) {m : ℕ → ℕ}
    (hG : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t ≤ T, ε' * T ≤ t → ∀ a, m T ≤ pullCount A a t ω)
    (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop)
    {U : Set (α → ℝ × ℝ≥0)} (hU : U ∈ 𝓝 θ) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ T : ℕ, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
      empMeanVar t (history O A R t ω) ∈ U := by
  -- the estimate is the image by the continuous map `F` of the empirical means of the observations
  -- and of their squares, whose expectations have the image `θ`
  set F : (α → ℝ) × (α → ℝ) → α → ℝ × ℝ≥0 := fun q a ↦ (q.1 a, (q.2 a - q.1 a ^ 2).toNNReal)
  have hF : Continuous F := by fun_prop
  have h_mean : F (fun a ↦ ∫ x, id x ∂(Bandits.gaussianMeanVarBandit θ a),
      fun a ↦ ∫ x, x ^ 2 ∂(Bandits.gaussianMeanVarBandit θ a)) = θ := by
    ext a : 1
    have h_sq := integral_sub_sq_gaussianReal (μ := (θ a).1) (v := (θ a).2) 0
    simp only [sub_zero] at h_sq
    simp [F, Bandits.gaussianMeanVarBandit_apply, h_sq]
  have h_est (t : ℕ) (ω : Ω) : empMeanVar t (history O A R t ω) =
      F (empMean' t (history O A R t ω), empMean' t (history O A (fun n ω ↦ R n ω ^ 2) t ω)) := by
    ext a : 1
    rw [empMeanVar_apply, empVar'_history_eq_sub_sq]
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.1
    (hF.continuousAt.preimage_mem_nhds (h_mean.symm ▸ hU))
  have h_id (a : α) : (¬ ∃ c, id =ᵐ[Bandits.gaussianMeanVarBandit θ a] fun _ ↦ c) ∧
      0 ∈ interior (integrableExpSet id (Bandits.gaussianMeanVarBandit θ a)) := by
    rw [Bandits.gaussianMeanVarBandit_apply, not_exists]
    exact ⟨not_ae_eq_const_gaussianReal _ (hθ a), by simp⟩
  have h_sq (a : α) : (¬ ∃ c, (fun x ↦ x ^ 2) =ᵐ[Bandits.gaussianMeanVarBandit θ a] fun _ ↦ c) ∧
      0 ∈ interior (integrableExpSet (fun x ↦ x ^ 2) (Bandits.gaussianMeanVarBandit θ a)) := by
    rw [Bandits.gaussianMeanVarBandit_apply, not_exists]
    simpa using And.intro (not_ae_eq_const_sub_sq_gaussianReal 0 (θ a).1 (hθ a))
      (zero_mem_interior_integrableExpSet_sub_sq_gaussianReal 0 (θ a).1 (θ a).2)
  obtain ⟨E₁, hE₁_sum, hE₁⟩ :=
    exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_mem_nhds_integral h
      measurable_id (fun a ↦ not_exists.1 (h_id a).1) (fun a ↦ (h_id a).2) hε hε' hG_sum
      hG hm hV₁
  obtain ⟨E₂, hE₂_sum, hE₂⟩ :=
    exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_mem_nhds_integral h
      (measurable_id.pow_const 2) (fun a ↦ not_exists.1 (h_sq a).1) (fun a ↦ (h_sq a).2) hε hε'
      hG_sum hG hm hV₂
  refine ⟨_, tsum_measure_compl_inter_ne_top hE₁_sum hE₂_sum, fun T ω hω t ht ↦ ?_⟩
  rw [h_est]
  exact hV ⟨hE₁ T ω hω.1 t ht, hE₂ T ω hω.2 t ht⟩

/-- **Convergence of the empirical means and variances under forced exploration of rate `√n / 2`**,
a special case of [JDK23, Lemma 54]. In a run of any algorithm on finitely many Gaussian arms of
model `θ`, with nonzero variances, suppose that almost surely every arm has at least `√n / 2` pulls
after `n` rounds, for every `n ≥ n₀`. Then for every neighbourhood `U` of `θ` and every `ε > 0`
there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, the vector of the
empirical means and variances of the arms is in `U` at every round `t ≥ ε T`. -/
theorem exists_tsum_measure_compl_ne_top_forall_mul_le_empMeanVar_mem_of_ae_mem_exploredHist
    [Finite α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {alg : Algorithm Unit α ℝ}
    (h : IsAlgEnvSeq O A R alg (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) P)
    (hθ : ∀ a, (θ a).2 ≠ 0) {n₀ : ℕ}
    (h_expl : ∀ᵐ ω ∂P, ∀ n ≥ n₀, history O A R n ω ∈ exploredHist α ℝ n) :
    ∀ U ∈ 𝓝 θ, ∀ ε > (0 : ℝ), ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
        empMeanVar t (history O A R t ω) ∈ U := by
  intro U hU ε hε
  obtain ⟨m, hm, G, hG_sum, hG⟩ :=
    exists_tendsto_div_log_forall_le_pullCount_of_ae_mem_exploredHist h_expl (lt_min hε one_pos)
  obtain ⟨E, hE_sum, hE⟩ := exists_tsum_measure_compl_ne_top_forall_mul_le_empMeanVar_mem h hθ
    (min_le_left _ _) (min_le_right _ _) hG_sum
    (hG.mono fun _ hGT ω hω t _ ht ↦ hGT ω hω t ht) hm hU
  exact ⟨E, hE_sum, Eventually.of_forall hE⟩

/-! ### Sample complexity of Track-and-Stop -/

section TrackAndStop

variable [Fintype α] [Nonempty α] {ℐ : Type*} {mℐ : MeasurableSpace ℐ}
  {task : IdentTask α (α → ℝ × ℝ≥0) ℐ ℝ} {i : ℐ} {w : (α → ℝ × ℝ≥0) → α → ℝ}
  {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMeanVar n h)}
  {rec : (α → ℝ × ℝ≥0) → ℐ}
  {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMeanVar n h)}
  {β : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet
    {h | β δ n h < task.glr (task.plugInCost empMeanVar) n h (rec (empMeanVar n h))}}

omit [DecidableEq α] [Nonempty α] in
/-- For Gaussian arms with unknown variances, `(θ', w') ↦ D(θ', w', ¬i)` is continuous at `(θ, v)`
for a model `θ` with nonzero variances, if the alternatives to `i` have nonzero variances. -/
private lemma continuousWithinAt_altCost_of_forall_ne_zero
    (hνt : task.ν = Bandits.gaussianMeanVarBandit) (hθ : ∀ a, (θ a).2 ≠ 0)
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, (θ' a).2 ≠ 0) (v : α → ℝ) :
    ContinuousWithinAt (fun q : (α → ℝ × ℝ≥0) × (α → ℝ) ↦ task.altCost q.1 q.2 i)
      (Set.univ ×ˢ simplex α) (θ, v) := by
  have h_open : IsOpen (Set.univ.pi fun _ : α ↦ {p : ℝ × ℝ≥0 | p.2 ≠ 0}) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ne_fun continuous_snd continuous_const
  exact ((IdentTask.continuousOn_altCost_gaussianMeanVarBandit hνt
    fun θ' hθ' a _ ↦ h_alt θ' hθ' a).continuousAt ((h_open.prod isOpen_univ).mem_nhds
      ⟨fun a _ ↦ hθ a, Set.mem_univ v⟩)).continuousWithinAt

/-- **Sample complexity of Track-and-Stop with unknown variances**, with C-tracking, for a general
identification task and a single threshold for the GLR statistic of the recommended answer. The case
of best arm identification is a variant of the part of [JDK23, Theorem 9] about Track-and-Stop,
which allows one threshold per alternative arm. Consider an identification task about Gaussian arms
with unknown means and variances, and an answer `i` whose alternatives have nonzero variances. Let
`θ` be a model with nonzero variances whose single correct answer is `i`, let the targets `w` be
allocations, and optimal allocations `w(θ') ∈ w*(θ', ¬i)` near `θ`, and let the recommendation be
`i` near `θ`. Then for thresholds that are asymptotically tight on the histories in which every arm
has at least `√n / 2` pulls, Track-and-Stop with C-tracking and the empirical means and variances as
estimator satisfies `limsup_{δ → 0} 𝔼_θ[τ_δ] / log (1 / δ) ≤ T*(θ)`. -/
theorem limsup_expectedStoppingTime_cTrackAndStop_empMeanVar_div_log_le
    (hνt : task.ν = Bandits.gaussianMeanVarBandit) (hθ : ∀ a, (θ a).2 ≠ 0)
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, (θ' a).2 ≠ 0) (hcorrect : task.correct θ = {i})
    (hw_mem : ∀ θ', w θ' ∈ simplex α) (hw_opt : ∀ᶠ θ' in 𝓝 θ, w θ' ∈ task.optAlloc θ' i)
    (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i) (hβ : IsAsymptoticallyTightOn β (exploredHist α ℝ)) :
    limsup (fun δ ↦ expectedStoppingTime
        (task.cTrackAndStop empMeanVar w hw (β δ) rec hrec (hstop δ))
        (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) / ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) ≤ task.charTime θ := by
  have hseq := IT.isAlgEnvSeq_trajMeasure (cTracking (fun n h ↦ w (empMeanVar n h)) hw)
    (Environment.bandit (Bandits.gaussianMeanVarBandit θ))
  have h_expl := CTracking.ae_history_mem_exploredHist
    (fun _ _ ↦ (mem_simplex_iff.1 (hw_mem _)).1) (fun _ _ ↦ (mem_simplex_iff.1 (hw_mem _)).2) hseq
  exact limsup_expectedStoppingTime_div_log_le fun c hc ↦
    task.eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt_of_isAsymptoticallyTightOn
      hseq hcorrect hw_mem hw_opt hrec_eq
      (fun v _ ↦ continuousWithinAt_altCost_of_forall_ne_zero hνt hθ h_alt v)
      (exists_tsum_measure_compl_ne_top_forall_mul_le_empMeanVar_mem_of_ae_mem_exploredHist hseq hθ
        h_expl) hc hβ

/-- **Sample complexity of Track-and-Stop with unknown variances**, with D-tracking. Under the
assumptions of `limsup_expectedStoppingTime_cTrackAndStop_empMeanVar_div_log_le` on the task, the
model, the recommendation and the thresholds, let the target map `w` be continuous at `θ` with
`w(θ)` an optimal allocation `w*(θ, ¬i)`. Then Track-and-Stop with D-tracking and the empirical
means and variances as estimator satisfies `limsup_{δ → 0} 𝔼_θ[τ_δ] / log (1 / δ) ≤ T*(θ)`. -/
theorem limsup_expectedStoppingTime_trackAndStop_empMeanVar_div_log_le
    (hνt : task.ν = Bandits.gaussianMeanVarBandit) (hθ : ∀ a, (θ a).2 ≠ 0)
    (h_alt : ∀ θ' ∈ task.alt i, ∀ a, (θ' a).2 ≠ 0) (hcorrect : task.correct θ = {i})
    (hw_opt : w θ ∈ task.optAlloc θ i) (hw_cont : ContinuousAt w θ)
    (hrec_eq : ∀ᶠ θ' in 𝓝 θ, rec θ' = i) (hβ : IsAsymptoticallyTightOn β (exploredHist α ℝ)) :
    limsup (fun δ ↦ expectedStoppingTime
        (task.trackAndStop empMeanVar w hw (β δ) rec hrec (hstop δ))
        (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) / ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) ≤ task.charTime θ := by
  have hseq := IT.isAlgEnvSeq_trajMeasure (dTracking (fun n h ↦ w (empMeanVar n h)) hw)
    (Environment.bandit (Bandits.gaussianMeanVarBandit θ))
  obtain ⟨hw_mem, hw_eq⟩ := task.mem_optAlloc_iff.1 hw_opt
  refine limsup_expectedStoppingTime_div_log_le fun c hc ↦
    task.eventually_expectedStoppingTime_trackAndStop_le_of_isAsymptoticallyTightOn hseq hw_mem
      hw_cont hrec_eq
      (continuousWithinAt_altCost_of_forall_ne_zero hνt hθ h_alt _).lowerSemicontinuousWithinAt
      (exists_tsum_measure_compl_ne_top_forall_mul_le_empMeanVar_mem_of_ae_mem_exploredHist hseq hθ
        (DTracking.ae_history_mem_exploredHist hseq)) ?_ hβ
  -- at an optimal allocation, `D(θ, w(θ), ¬i)⁻¹ = T*(θ)`
  rwa [hw_eq, ← task.charTime_eq_inv_answerValue hcorrect]

end TrackAndStop

/-! ### Best arm identification -/

section BestArm

variable [Fintype α] [Nonempty α] {S : Set (α → ℝ × ℝ≥0)} {a : α} {w : (α → ℝ × ℝ≥0) → α → ℝ}
  {hw : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ w (empMeanVar n h)}
  {rec : (α → ℝ × ℝ≥0) → α}
  {hrec : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ rec (empMeanVar n h)}
  {β : ℝ → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞}
  {hstop : ∀ δ n, MeasurableSet {h | β δ n h <
    ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).glr
      (((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).plugInCost
        empMeanVar) n h (rec (empMeanVar n h))}}

/-- **Sample complexity of Track-and-Stop on best arm identification with unknown variances**, with
C-tracking: a variant of the part of [JDK23, Theorem 9] about Track-and-Stop, with a single
threshold for the GLR statistic of the recommended answer instead of one per alternative arm. Let
the admissible models be a set `S` of models with nonzero variances, for example all of them, and
let `θ` be an interior point of `S` with a unique arm `a` of largest mean. Let the targets `w` be
allocations, and optimal allocations `w(θ') ∈ w*(θ', ¬a)` near `θ`, and let the recommendation
answer a best arm of every admissible model. Then for thresholds that are asymptotically tight on
the histories in which every arm has at least `√n / 2` pulls, Track-and-Stop with C-tracking and the
empirical means and variances as estimator satisfies
`limsup_{δ → 0} 𝔼_θ[τ_δ] / log (1 / δ) ≤ T*(θ)`. -/
theorem limsup_expectedStoppingTime_cTrackAndStop_baiTask_empMeanVar_div_log_le
    (hS : S ∈ 𝓝 θ) (hS_var : ∀ θ' ∈ S, ∀ b, (θ' b).2 ≠ 0) (ha : ∀ b ≠ a, (θ b).1 < (θ a).1)
    (hw_mem : ∀ θ', w θ' ∈ simplex α)
    (hw_opt : ∀ᶠ θ' in 𝓝 θ, w θ' ∈
      ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).optAlloc θ' a)
    (hrec_correct :
      ∀ θ' ∈ ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).M, rec θ' ∈
        ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).correct θ')
    (hβ : IsAsymptoticallyTightOn β (exploredHist α ℝ)) :
    limsup (fun δ ↦ expectedStoppingTime
        (((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).cTrackAndStop
          empMeanVar w hw (β δ) rec hrec (hstop δ))
        (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) / ENNReal.ofReal (log (1 / δ)))
      (𝓝[>] 0) ≤
      ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).charTime θ := by
  refine limsup_expectedStoppingTime_cTrackAndStop_empMeanVar_div_log_le
    (by rw [IdentTask.ν_restrict, ν_baiTask]) (hS_var θ (mem_of_mem_nhds hS)) (fun θ' hθ' ↦ ?_) ?_
    hw_mem hw_opt (eventually_eq_of_forall_mem_correct_baiTask_restrict _ (by fun_prop) hS
      hrec_correct ha) hβ
  · rw [IdentTask.alt_restrict] at hθ'
    exact hS_var θ' hθ'.2
  · rwa [IdentTask.correct_restrict, correct_baiTask_eq_singleton_iff]

end BestArm

end LMLExplore.Identification
