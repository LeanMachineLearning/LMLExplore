/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.Filtration
public import LMLExplore.Probability.Kernel.CondLaw
public import LMLExplore.SequentialLearning.Environments.SeededBandit
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.ProductMeasure
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FiniteActions

/-!
# The array model is a run of the algorithm

In the array model of a seed rule `R` (`LMLExplore.Bandits.SeedRule`), a run is a function of a
sequence of seeds and of a table of feedbacks, whose rows are read in order: the feedback of the
round in which the action `a` is played for the `m`-th time is the entry `ω.2 m a`. Under
`ProbabilityTheory.arrayLaw ρ ν`, the seeds are independent with law `ρ` and the entries of the
table are independent, those for `a` with law `ν a`. This file proves that, if the rule represents
an algorithm with observations of law `π` (`LMLExplore.Bandits.SeedRule.Represents`), this is a run
of the algorithm against the bandit with seeds `Learning.Environment.seededBandit π ν`. Statements
about the feedbacks of each action, such as the concentration of their empirical means, can then be
proved in this model and transferred to every algorithm–environment sequence, since the law of the
sequence of the rounds is the same (`Learning.IsAlgEnvSeq.map_trajectory`).

LML's array model (`Bandits.ArrayModel`) is the case of an algorithm without observations. LML
proves that it is a run against the bandit without seeds
(`Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure`) for feedbacks in a standard Borel nonempty space.
Here this is a special case of the theorem for seed rules, for feedbacks in any measurable space.

## Main statements

The actions are countably many, with measurable singletons. For the statements about LML's array
model, the last three, they are in a nonempty standard Borel space, which LML's choice of the
actions from uniform variables needs.

* `LMLExplore.Bandits.SeedRule.hasCondDistrib_feedback_seeds_hist_action`: under `arrayLaw ρ ν`, the
  conditional law of the feedback of round `n` given all the seeds, the history and the action of
  round `n` is `ν` of that action.
* `LMLExplore.Bandits.SeedRule.hasCondLaw_feedback_runFiltration`: the same given time `n` of the
  filtration of the run (`LMLExplore.Bandits.SeedRule.runFiltration`).
* `LMLExplore.Bandits.SeedRule.Represents.hasCondDistrib_obs_action`: if `R` represents `alg`, the
  conditional law of the observation and the action of round `n` given the history is
  `π ⊗ₖ alg.policy n`.
* `LMLExplore.Bandits.SeedRule.Represents.isAlgEnvSeq`: if `R` represents `alg`, then under
  `arrayLaw ρ ν` the observations, actions and feedbacks of the array model are a run of `alg`
  against `Learning.Environment.seededBandit π ν`.
* `LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit`: under `ArrayModel.arrayMeasure ν`, the
  actions and rewards of LML's array model are a run of the algorithm against
  `Environment.bandit ν`.
* `Learning.IsAlgEnvSeq.lintegral_pullCount_eq_arrayMeasure`: along every run on `ν`, the expected
  numbers of pulls are those of LML's array model.
* `Learning.IsAlgEnvSeq.map_pullCount_eq_arrayMeasure`: along every run on `ν`, the numbers of pulls
  before a round have the laws of LML's array model.

## Implementation notes

LML obtains the conditional law of the feedback from Mathlib's `condDistrib`, which needs a
standard Borel space of feedbacks. Here it is computed on rectangles instead. On the event `E a m`
that the action `a` is played at round `n` for the `m`-th time, the feedback is `ω.2 m a`. That
event, the seeds, the history and the action of round `n` are unchanged when the entry `ω.2 m a` of
the table is replaced by a constant, which gives a point independent of `ω.2 m a`
(LML's `Bandits.indepFun_snd_apply_prod_streamMeasure_update`). So on `E a m` the feedback is
independent of the seeds, the history and the action, with law `ν a`; the events `E a m` partition
the space.

The theorem for algorithms with seeds is adapted from
`EValuesResearch/ForLMLExplore/Bandits/ArrayModel/Seeded.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open MeasureTheory ProbabilityTheory Learning Function
open scoped ENNReal

/-! ### The conditional law of the feedback -/

namespace LMLExplore.Bandits.SeedRule

variable {𝓤 𝓢 α 𝓨 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓢 : MeasurableSpace 𝓢}
  {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨} [DecidableEq α]

/-- If the action `a` is played at round `n` for the `m`-th time, then this event and the history of
the first `n` rounds are unchanged when the entry `ω.2 m a` of the table is changed. -/
private lemma hist_eq_and_action_eq_and_pullCount_eq (R : SeedRule 𝓤 𝓢 α 𝓨) {n m : ℕ} {a : α}
    {ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓨)} (h_seed : ω.1 = ω'.1)
    (h_table : ∀ i b, ¬ (i = m ∧ b = a) → ω.2 i b = ω'.2 i b)
    (h : R.action n ω = a ∧ pullCount R.action a n ω = m) :
    R.hist ω n = R.hist ω' n ∧ R.action n ω' = a ∧ pullCount R.action a n ω' = m := by
  have h_hist : R.hist ω n = R.hist ω' n := by
    refine R.hist_congr n (fun i _ ↦ congrFun h_seed i) fun i b hi ↦ h_table i b ?_
    rintro ⟨rfl, rfl⟩
    exact hi.ne h.2.symm
  have hd := R.draw_hist n ω
  rw [h_hist, h_seed, draw_hist, Prod.mk.injEq] at hd
  exact ⟨h_hist, hd.2.trans h.1, by rw [pullCount_action_eq, ← h_hist, ← pullCount_action_eq, h.2]⟩

/-- Let `T` change no other entry of a point than the entry `ω.2 m a` of the table. The events of
the seeds, the history and the action of round `n`, on the event that the action `a` is played at
round `n` for the `m`-th time, are invariant by `T`. -/
private lemma preimage_action_eq_and_pullCount_eq_inter (R : SeedRule 𝓤 𝓢 α 𝓨) {n m : ℕ} {a : α}
    {T : (ℕ → 𝓤) × (ℕ → α → 𝓨) → (ℕ → 𝓤) × (ℕ → α → 𝓨)} (h_seed : ∀ ω, (T ω).1 = ω.1)
    (h_table : ∀ ω i b, ¬ (i = m ∧ b = a) → (T ω).2 i b = ω.2 i b)
    (s : Set (((ℕ → 𝓤) × Hist 𝓢 α 𝓨 n) × α)) :
    T ⁻¹' ({ω | R.action n ω = a ∧ pullCount R.action a n ω = m} ∩
        (fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)) ⁻¹' s) =
      {ω | R.action n ω = a ∧ pullCount R.action a n ω = m} ∩
        (fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)) ⁻¹' s := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, h_seed]
  constructor <;> rintro ⟨hω, hs⟩
  · obtain ⟨h1, h2⟩ := R.hist_eq_and_action_eq_and_pullCount_eq (h_seed ω) (h_table ω) hω
    rw [h1, hω.1] at hs
    exact ⟨h2, by rwa [h2.1]⟩
  · obtain ⟨h1, h2⟩ := R.hist_eq_and_action_eq_and_pullCount_eq (h_seed ω).symm
      (fun i b hib ↦ (h_table ω i b hib).symm) hω
    rw [h1, hω.1] at hs
    exact ⟨h2, by rwa [h2.1]⟩

variable [Countable α] [MeasurableSingletonClass α] (R : SeedRule 𝓤 𝓢 α 𝓨) (ρ : Measure 𝓤)
  [IsProbabilityMeasure ρ] (ν : Kernel α 𝓨) [IsMarkovKernel ν]

/-- On the event that the action `a` is played at round `n` for the `m`-th time, the feedback of
round `n` is independent of the seeds, the history and the action of the round, with law `ν a`. -/
private lemma measure_action_eq_and_pullCount_eq_inter (n : ℕ) (a : α) (m : ℕ)
    {s : Set (((ℕ → 𝓤) × Hist 𝓢 α 𝓨 n) × α)} (hs : MeasurableSet s) {t : Set 𝓨}
    (ht : MeasurableSet t) :
    arrayLaw ρ ν ({ω | R.action n ω = a ∧ pullCount R.action a n ω = m} ∩
        ((fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)) ⁻¹' s ∩ R.feedback n ⁻¹' t)) =
      ν a t * arrayLaw ρ ν ({ω | R.action n ω = a ∧ pullCount R.action a n ω = m} ∩
        (fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)) ⁻¹' s) := by
  -- `T` replaces the entry `ω.2 m a` by `x₀`, which gives a point independent of this entry
  obtain ⟨x₀⟩ : Nonempty 𝓨 := (ν a).nonempty_of_neZero
  let T : (ℕ → 𝓤) × (ℕ → α → 𝓨) → (ℕ → 𝓤) × (ℕ → α → 𝓨) :=
    fun ω ↦ (ω.1, fun i b ↦ if i = m ∧ b = a then x₀ else ω.2 i b)
  have hP : arrayLaw ρ ν =
      (Measure.infinitePi fun _ : ℕ ↦ ρ).prod (Bandits.streamMeasure ν) := by
    rw [arrayLaw_def, Bandits.streamMeasure]
  have hind : IndepFun (fun ω ↦ ω.2 m a) T (arrayLaw ρ ν) := by
    rw [hP]
    exact Bandits.indepFun_snd_apply_prod_streamMeasure_update _ ν m a x₀
  have hlaw : HasLaw (fun ω ↦ ω.2 m a) (ν a) (arrayLaw ρ ν) := by
    rw [hP]
    exact Bandits.hasLaw_snd_apply_prod_streamMeasure _ ν m a
  have hT := R.preimage_action_eq_and_pullCount_eq_inter (n := n) (m := m) (a := a) (T := T)
    (fun _ ↦ rfl)
    (fun ω i b hib ↦ by simp only [T, hib, ite_false]) s
  -- on the event, the feedback is the entry `ω.2 m a`
  have h_feedback : {ω | R.action n ω = a ∧ pullCount R.action a n ω = m} ∩
      ((fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)) ⁻¹' s ∩ R.feedback n ⁻¹' t) =
      (fun ω ↦ ω.2 m a) ⁻¹' t ∩ T ⁻¹' ({ω | R.action n ω = a ∧ pullCount R.action a n ω = m} ∩
        (fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)) ⁻¹' s) := by
    rw [hT, Set.inter_comm _ (R.feedback n ⁻¹' t), Set.inter_left_comm]
    ext ω
    refine and_congr_left fun hω ↦ ?_
    rw [Set.mem_preimage, Set.mem_preimage, feedback_eq, hω.1.1, hω.1.2]
  rw [h_feedback, hind.measure_inter_preimage_eq_mul _ _ ht
      ((measurableSet_action_eq_and_pullCount_eq R.measurable_action n a m).inter
        ((by fun_prop : Measurable _) hs)), hT,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable ht, hlaw.map_eq]

/-- **The conditional law of the feedback in the array model, given all the seeds.** Under
`arrayLaw ρ ν`, the conditional law of the feedback of round `n` given the seeds of all rounds, the
history of the first `n` rounds and the action of round `n` is `ν` of that action. -/
theorem hasCondDistrib_feedback_seeds_hist_action (n : ℕ) :
    HasCondDistrib (R.feedback n) (fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)) (ν.prodMkLeft _)
      (arrayLaw ρ ν) := by
  have hΦ : Measurable fun ω : (ℕ → 𝓤) × (ℕ → α → 𝓨) ↦ ((ω.1, R.hist ω n), R.action n ω) := by
    fun_prop
  have hY := R.measurable_feedback n
  refine ⟨(hΦ.prodMk hY).aemeasurable, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  rw [Measure.map_apply (hΦ.prodMk hY) (hs.prod ht), Set.mk_preimage_prod,
    Measure.compProd_apply_prod hs ht, setLIntegral_map hs (Kernel.measurable_coe _ ht) hΦ]
  simp only [Kernel.prodMkLeft_apply]
  -- the events that the action `p.1` is played at round `n` for the `p.2`-th time partition the
  -- space
  rw [measure_eq_tsum_action_eq_and_pullCount_eq R.measurable_action n ((hΦ hs).inter (hY ht)),
    setLIntegral_eq_tsum_action_eq_and_pullCount_eq R.measurable_action n (hΦ hs)]
  refine tsum_congr fun ⟨a, m⟩ ↦ ?_
  rw [R.measure_action_eq_and_pullCount_eq_inter ρ ν n a m hs ht, setLIntegral_congr_fun
      ((measurableSet_action_eq_and_pullCount_eq R.measurable_action n a m).inter (hΦ hs))
      (g := fun _ ↦ ν a t) fun ω hω ↦ by simp only [hω.1.1], setLIntegral_const]

/-- **The conditional law of the feedback given the filtration of the run.** Under
`arrayLaw ρ ν`, the conditional law of the feedback of round `n` given time `n` of the filtration of
the run, the seeds up to round `n` and the history of the first `n` rounds, is `ν` of the action of
round `n`. -/
theorem hasCondLaw_feedback_runFiltration (n : ℕ) :
    HasCondLaw (R.feedback n) (fun ω ↦ ν (R.action n ω)) (R.runFiltration n) (arrayLaw ρ ν) := by
  set Φ : (ℕ → 𝓤) × (ℕ → α → 𝓨) → ((ℕ → 𝓤) × Hist 𝓢 α 𝓨 n) × α :=
    fun ω ↦ ((ω.1, R.hist ω n), R.action n ω)
  have hΦ : Measurable Φ := by fun_prop
  have h := ((R.hasCondDistrib_feedback_seeds_hist_action ρ ν n).id_of_le_comap
    (m := MeasurableSpace.comap Φ inferInstance) hΦ.comap_le (comap_measurable Φ) le_rfl).hasCondLaw
  -- the conditional law given `Φ` is `ν` of the action, the last component of `Φ`
  refine (h.congr_law (ae_of_all _ fun ω ↦ by
    simp only [Kernel.comap_apply, Kernel.prodMkLeft_apply, Φ])).of_le ?_
  rw [runFiltration_eq_comap]
  have h_eq : (fun ω : (ℕ → 𝓤) × (ℕ → α → 𝓨) ↦ (fun i : Fin (n + 1) ↦ ω.1 i, R.hist ω n)) =
      (fun p ↦ (fun i : Fin (n + 1) ↦ p.1.1 i, p.1.2)) ∘ Φ := rfl
  rw [← measurable_iff_comap_le, h_eq]
  exact measurable_comp_comap _ (by fun_prop)

/-! ### The run of a rule that represents an algorithm -/

variable {R ρ} {alg : Algorithm 𝓢 α 𝓨} {π : Measure 𝓢} [IsProbabilityMeasure π]

/-- If the rule `R` represents `alg`, then in the array model the conditional law of the observation
and of the action of round `n` given the history of the first `n` rounds is `π ⊗ₖ alg.policy n`. -/
theorem Represents.hasCondDistrib_obs_action (h : R.Represents ρ alg π) (ν : α → Measure 𝓨)
    [∀ a, IsProbabilityMeasure (ν a)] (n : ℕ) :
    HasCondDistrib (fun ω ↦ (R.obs n ω, R.action n ω)) (R.hist · n)
      (Kernel.const _ π ⊗ₖ alg.policy n) (arrayLaw ρ ν) := by
  simp only [← draw_hist, arrayLaw_def]
  -- the seed of round `n` is independent of the history, a function of the first `n` seeds and of
  -- the table
  have hind := indepFun_fst_apply_of_dependsOn (fun _ : ℕ ↦ ρ)
    (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi ν) (s := Set.Iio n) (i := n) (by simp)
    (R.measurable_hist n) fun t x y hxy ↦ R.hist_congr n hxy fun _ _ _ ↦ rfl
  refine hind.symm.hasCondDistrib_comp_prodMk (R.measurable_hist n).aemeasurable
    ((hasLaw_eval_infinitePi _ n).comp (hasLaw_fst_prod _ _)) (R.measurable_draw n) fun x ↦ ?_
  rw [represents_iff.1 h, Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]

/-- **The array model is a run of the algorithm.** If the rule `R` with seeds of law `ρ` represents
the algorithm `alg` with observations of law `π`, then under `arrayLaw ρ ν` the observations,
actions and feedbacks of the array model are an algorithm–environment sequence for `alg` and the
bandit with seeds `Environment.seededBandit π ν`. In particular the sequence of the rounds has the
law of the rounds of this algorithm in this environment
(`Learning.IsAlgEnvSeq.map_trajectory`). -/
theorem Represents.isAlgEnvSeq (h : R.Represents ρ alg π) (ν : Kernel α 𝓨) [IsMarkovKernel ν] :
    IsAlgEnvSeq R.obs R.action R.feedback alg (Environment.seededBandit π ν) (arrayLaw ρ ν) where
  hasCondDistrib_obs n := by
    rw [← funext fun ω ↦ R.hist_eq_history ω n, obs_seededBandit]
    simpa using (h.hasCondDistrib_obs_action ν n).fst
  hasCondDistrib_action n := by
    simp only [← hist_eq_history]
    exact (h.hasCondDistrib_obs_action ν n).of_compProd
  hasCondDistrib_feedback n := by
    simp only [← hist_eq_history, feedback_seededBandit]
    -- the history, the observation and the action are functions of the seeds, the history and the
    -- action
    have hf : Measurable fun p : ((ℕ → 𝓤) × Hist 𝓢 α 𝓨 n) × α ↦
        ((p.1.2, (R.draw n (p.1.2, p.1.1 n)).1), p.2) := by fun_prop
    have h_eq : ν.prodMkLeft ((ℕ → 𝓤) × Hist 𝓢 α 𝓨 n) =
        (ν.prodMkLeft (Hist 𝓢 α 𝓨 n × 𝓢)).comap _ hf := by
      ext p
      simp [Kernel.comap_apply, Kernel.prodMkLeft_apply]
    have h := R.hasCondDistrib_feedback_seeds_hist_action ρ ν n
    rw [h_eq] at h
    simpa only [comp_def, draw_hist] using h.comp_right

end LMLExplore.Bandits.SeedRule

/-! ### LML's array model -/

open Bandits.ArrayModel

namespace LMLExplore.Bandits.ArrayModel

variable {𝓐 𝓡 : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓡 : MeasurableSpace 𝓡} [DecidableEq 𝓐]
  [Countable 𝓐] [Nonempty 𝓐] [StandardBorelSpace 𝓐] (alg : Algorithm Unit 𝓐 𝓡) (ν : Kernel 𝓐 𝓡)
  [IsMarkovKernel ν]

/-- **LML's array model is a run of the algorithm**, for feedbacks in any measurable space: under
`ArrayModel.arrayMeasure ν`, the actions and rewards of the array model are an
algorithm–environment sequence for `alg` and the stochastic bandit `Environment.bandit ν`. LML's
`Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure` states it for a standard Borel nonempty space of
feedbacks. -/
theorem isAlgEnvSeq_bandit :
    IsAlgEnvSeq (noObs _) (action alg) (reward alg) alg (Environment.bandit ν)
      (arrayMeasure ν) := by
  have h := (_root_.Bandits.ArrayModel.represents_seedRule alg).isAlgEnvSeq ν
  rwa [action_seedRule, feedback_seedRule, Environment.seededBandit_unit,
    ← arrayMeasure_eq_arrayLaw] at h

/-- **Expected numbers of pulls in the array model.** Along every run of `alg` on the bandit `ν`,
the expected number of pulls of `a` before round `n` is the same as in the array model. -/
theorem _root_.Learning.IsAlgEnvSeq.lintegral_pullCount_eq_arrayMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓡} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (a : 𝓐) (n : ℕ) :
    ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P =
      ∫⁻ ω, (pullCount (action alg) a n ω : ℝ≥0∞) ∂arrayMeasure ν := by
  have hA := isAlgEnvSeq_bandit alg ν
  rw [lintegral_pullCount_eq_sum h.measurable_action,
    lintegral_pullCount_eq_sum hA.measurable_action]
  simp_rw [h.measure_action_preimage _ (measurableSet_singleton a),
    hA.measure_action_preimage _ (measurableSet_singleton a)]

variable {alg ν} in
/-- **Law of the numbers of pulls in the array model.** Along every run of `alg` on the bandit `ν`,
the number of pulls of `a` before round `n` has the same law as in the array model. -/
theorem _root_.Learning.IsAlgEnvSeq.map_pullCount_eq_arrayMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓡} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (a : 𝓐) (n : ℕ) :
    P.map (pullCount A a n) = (arrayMeasure ν).map (pullCount (action alg) a n) := by
  have hA := isAlgEnvSeq_bandit alg ν
  have hf : Measurable fun p : ℕ → Round Unit 𝓐 𝓡 ↦
      ∑ i ∈ Finset.range n, if (p i).action = a then 1 else 0 :=
    Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      ((IT.measurable_action i) (measurableSet_singleton a)) measurable_const measurable_const
  rw [pullCount_eq_comp_trajectory (O := O) (R' := Y),
    pullCount_eq_comp_trajectory (O := noObs _) (R' := reward alg),
    ← Measure.map_map hf h.measurable_trajectory, ← Measure.map_map hf hA.measurable_trajectory,
    h.map_trajectory, hA.map_trajectory]

end LMLExplore.Bandits.ArrayModel
