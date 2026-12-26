/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.Filtration
public import LMLExplore.Probability.Kernel.CondLaw
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FiniteActions

/-!
# The array model is a run of the algorithm for observations in any measurable space

LML's array model (`Bandits.ArrayModel`) realizes a run of an algorithm against the stochastic
bandit `Environment.bandit ν` on the space `ProbSpace 𝓐 𝓡` of a sequence of uniform variables and
a table `ω.2 : ℕ → 𝓐 → 𝓡` of observations: the observation of the round in which the source `a`
is chosen for the `m`-th time is the entry `ω.2 m a`, so that the observations of each source are
read in order from one row of an i.i.d. table. Statements about the observations of each source,
such as the concentration of their empirical means, are proved in this model and transferred to
every algorithm–environment sequence through the uniqueness of the law of the run
(`Learning.isAlgEnvSeq_unique`).

LML proves that the array model is such a sequence (`Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure`)
for a standard Borel nonempty space of observations `𝓡`. Here it is proved for observations in any
measurable space, with the same assumptions on the sources: countably many, in a nonempty
standard Borel space (which the uniform randomization of the algorithm needs).

## Main statements

* `LMLExplore.Bandits.ArrayModel.hasCondDistrib_reward_seeds_hist_action`,
  `LMLExplore.Bandits.ArrayModel.hasCondDistrib_reward_hist_action`: under
  `ArrayModel.arrayMeasure ν`, the conditional law of the observation of round `n` given all the
  seeds, the history and the source chosen at round `n`, or given the last two, is `ν` of that
  source.
* `LMLExplore.Bandits.ArrayModel.hasCondLaw_reward_runFiltration`: the same given time `n` of the
  filtration of the run (`Bandits.ArrayModel.runFiltration`).
* `LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit`: under `ArrayModel.arrayMeasure ν`, the
  actions and observations of the array model are a run of the algorithm against
  `Environment.bandit ν`.
* `Learning.IsAlgEnvSeq.lintegral_pullCount_eq_arrayMeasure`: along every run on `ν`, the expected
  numbers of pulls are those of the array model.
* `Learning.IsAlgEnvSeq.map_pullCount_eq_arrayMeasure`: along every run on `ν`, the numbers of pulls
  before a round have the laws of the array model.

## Implementation notes

LML obtains the conditional law of the observation from Mathlib's `condDistrib`, which needs a
standard Borel space of observations. Here it is computed on rectangles instead. On the event
`E a m` that the source `a` is chosen at round `n` for the `m`-th time, the observation is
`ω.2 m a`. That event, the seeds, the history and the source of round `n` are unchanged when the
entry `ω.2 m a` is removed from the table (LML's `ArrayModel.truncRow a m`), which is independent of
`ω.2 m a` (`ArrayModel.indepFun_snd_apply_truncRow`). So on `E a m` the observation is independent
of the seeds, the history and the source, with law `ν a`; the events `E a m` partition the space.
-/

public section

open MeasureTheory ProbabilityTheory Learning Bandits.ArrayModel Function
open scoped ENNReal

namespace LMLExplore.Bandits.ArrayModel

variable {𝓐 𝓡 : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓡 : MeasurableSpace 𝓡} [DecidableEq 𝓐]
  [Countable 𝓐] [Nonempty 𝓐] [StandardBorelSpace 𝓐] (alg : Algorithm Unit 𝓐 𝓡) (ν : Kernel 𝓐 𝓡)
  [IsMarkovKernel ν]

omit [Countable 𝓐] in
/-- Removing the entry `ω.2 m a` from the table changes neither the event that the source `a` is
chosen at round `n` for the `m`-th time, nor, on that event, the seeds, the history and the source
of round `n`. -/
private lemma truncRow_preimage_inter (n : ℕ) (a : 𝓐) (m : ℕ)
    (s : Set (((ℕ → unitInterval) × Hist Unit 𝓐 𝓡 n) × 𝓐)) :
    truncRow a m ⁻¹' ({ω | action alg n ω = a ∧ pullCount (action alg) a n ω = m} ∩
        (fun ω ↦ ((ω.1, hist alg ω n), action alg n ω)) ⁻¹' s) =
      {ω | action alg n ω = a ∧ pullCount (action alg) a n ω = m} ∩
        (fun ω ↦ ((ω.1, hist alg ω n), action alg n ω)) ⁻¹' s := by
  ext ω
  have hω2_ne (i : ℕ) (b : 𝓐) (hb : b ≠ a) : ω.2 i b = (truncRow a m ω).2 i b := by
    simp [truncRow, hb]
  have hω2_eq (i : ℕ) (hi : i < m) : ω.2 i a = (truncRow a m ω).2 i a := by
    simp [truncRow, hi]
  have hE := action_eq_and_pullCount_eq_congr alg a m n (ω := ω) (ω' := truncRow a m ω)
    (fun _ ↦ rfl) hω2_ne fun i hi ↦ hω2_eq i hi
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [← hE]
  refine and_congr_right fun h ↦ ?_
  -- on the event, the rows read before round `n` are those of `truncRow a m ω`
  have h_hist : hist alg ω n = hist alg (truncRow a m ω) n := by
    refine hist_congr alg n (fun _ _ ↦ rfl) fun i b hi ↦ ?_
    rcases eq_or_ne b a with rfl | hb
    · exact hω2_eq i (h.2 ▸ hi)
    · exact hω2_ne i b hb
  have h_seed : (truncRow a m ω).1 = ω.1 := by simp [truncRow]
  rw [← h_hist, (hE.1 h).1, h.1, h_seed]

/-- The seeds of all rounds, the history of the first `n` rounds and the source chosen at round `n`
are a measurable function of the run. -/
private lemma measurable_seeds_hist_action (n : ℕ) :
    Measurable fun ω : ProbSpace 𝓐 𝓡 ↦ ((ω.1, hist alg ω n), action alg n ω) :=
  (measurable_fst.prodMk (measurable_hist alg n)).prodMk (measurable_action alg n)

/-- **The conditional law of the observation in the array model, given all the seeds.** For
observations in any measurable space, under `ArrayModel.arrayMeasure ν`, the conditional law of the
observation of round `n` given the seeds of all rounds, the history of the first `n` rounds and the
source chosen at round `n` is `ν` of that source. -/
theorem hasCondDistrib_reward_seeds_hist_action (n : ℕ) :
    HasCondDistrib (reward alg n) (fun ω ↦ ((ω.1, hist alg ω n), action alg n ω))
      (ν.prodMkLeft _) (arrayMeasure ν) := by
  set P := arrayMeasure ν
  set Φ : ProbSpace 𝓐 𝓡 → ((ℕ → unitInterval) × Hist Unit 𝓐 𝓡 n) × 𝓐 :=
    fun ω ↦ ((ω.1, hist alg ω n), action alg n ω)
  have hΦ : Measurable Φ := measurable_seeds_hist_action alg n
  refine ⟨(hΦ.prodMk (measurable_reward alg n)).aemeasurable,
    Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  rw [Measure.map_apply (hΦ.prodMk (measurable_reward alg n)) (hs.prod ht), Set.mk_preimage_prod,
    Measure.compProd_apply_prod hs ht, setLIntegral_map hs (Kernel.measurable_coe _ ht) hΦ]
  simp only [Kernel.prodMkLeft_apply]
  -- the events `E p` that the source `p.1` is chosen at round `n` for the `p.2`-th time
  -- partition the space
  set E : 𝓐 × ℕ → Set (ProbSpace 𝓐 𝓡) :=
    fun p ↦ {ω | action alg n ω = p.1 ∧ pullCount (action alg) p.1 n ω = p.2}
  have hE (p : 𝓐 × ℕ) : MeasurableSet (E p) :=
    measurableSet_action_eq_and_pullCount_eq (measurable_action alg) n p.1 p.2
  rw [measure_eq_tsum_action_eq_and_pullCount_eq (measurable_action alg) n
      ((hΦ hs).inter (measurable_reward alg n ht)),
    setLIntegral_eq_tsum_action_eq_and_pullCount_eq (measurable_action alg) n (hΦ hs)]
  refine tsum_congr fun ⟨a, m⟩ ↦ ?_
  -- on `E (a, m)`, the observation is the entry `ω.2 m a`, independent of `truncRow a m`
  have h_reward : E (a, m) ∩ (Φ ⁻¹' s ∩ reward alg n ⁻¹' t) =
      (fun ω ↦ ω.2 m a) ⁻¹' t ∩ truncRow a m ⁻¹' (E (a, m) ∩ Φ ⁻¹' s) := by
    have hr (ω : ProbSpace 𝓐 𝓡) (hω : ω ∈ E (a, m)) : reward alg n ω = ω.2 m a := by
      simp only [reward_eq, hω.1, hω.2]
    rw [truncRow_preimage_inter]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hω, hs, ht⟩
      exact ⟨hr ω hω ▸ ht, hω, hs⟩
    · rintro ⟨ht, hω, hs⟩
      exact ⟨hω, hs, (hr ω hω).symm ▸ ht⟩
  rw [h_reward, (indepFun_snd_apply_truncRow ν a m).measure_inter_preimage_eq_mul _ _ ht
      ((hE _).inter (hΦ hs)),
    truncRow_preimage_inter, ← Measure.map_apply (by fun_prop) ht, map_snd_apply_arrayMeasure,
    setLIntegral_congr_fun ((hE _).inter (hΦ hs)) fun ω hω ↦ by simp only [Φ]; rw [hω.1.1],
    setLIntegral_const]

/-- **The conditional law of the observation in the array model**, for observations in any
measurable space: under `ArrayModel.arrayMeasure ν`, the conditional law of the observation of
round `n` given the history of the first `n` rounds and the source chosen at round `n` is `ν` of
that source. LML's `Bandits.ArrayModel.hasCondDistrib_reward'` states it for a standard Borel
nonempty space of observations. -/
theorem hasCondDistrib_reward_hist_action (n : ℕ) :
    HasCondDistrib (reward alg n) (fun ω ↦ (hist alg ω n, action alg n ω))
      (ν.prodMkLeft _) (arrayMeasure ν) := by
  have hf : Measurable (Prod.map Prod.snd id :
      ((ℕ → unitInterval) × Hist Unit 𝓐 𝓡 n) × 𝓐 → Hist Unit 𝓐 𝓡 n × 𝓐) :=
    measurable_snd.prodMap measurable_id
  -- the conditional law given the seeds too does not depend on the seeds
  have h_eq : ν.prodMkLeft ((ℕ → unitInterval) × Hist Unit 𝓐 𝓡 n) =
      (ν.prodMkLeft (Hist Unit 𝓐 𝓡 n)).comap _ hf := by
    ext p
    simp [Kernel.comap_apply, Kernel.prodMkLeft_apply]
  have h := hasCondDistrib_reward_seeds_hist_action alg ν n
  rw [h_eq] at h
  exact h.comp_right

/-- **The conditional law of the observation given the filtration of the run.** Under
`ArrayModel.arrayMeasure ν`, the conditional law of the observation of round `n` given time `n` of
the filtration of the run, the seeds up to round `n` and the history of the first `n` rounds, is
`ν` of the source chosen at round `n`. -/
theorem hasCondLaw_reward_runFiltration (n : ℕ) :
    HasCondLaw (reward alg n) (fun ω ↦ ν (action alg n ω)) (runFiltration alg n)
      (arrayMeasure ν) := by
  set R : ProbSpace 𝓐 𝓡 → ((ℕ → unitInterval) × Hist Unit 𝓐 𝓡 n) × 𝓐 :=
    fun ω ↦ ((ω.1, hist alg ω n), action alg n ω)
  have hR : Measurable R := measurable_seeds_hist_action alg n
  have h := ((hasCondDistrib_reward_seeds_hist_action alg ν n).id_of_le_comap
    (m := MeasurableSpace.comap R inferInstance) hR.comap_le (comap_measurable R) le_rfl).hasCondLaw
  -- the conditional law given `R` is `ν` of the source, the last component of `R`
  refine (h.congr_law (ae_of_all _ fun ω ↦ by
    simp only [Kernel.comap_apply, Kernel.prodMkLeft_apply, R])).of_le ?_
  rw [runFiltration_eq_comap]
  have h_eq : (fun ω : ProbSpace 𝓐 𝓡 ↦ (fun i : Fin (n + 1) ↦ ω.1 i, hist alg ω n)) =
      (fun p ↦ (fun i : Fin (n + 1) ↦ p.1.1 i, p.1.2)) ∘ R := rfl
  rw [← measurable_iff_comap_le, h_eq]
  exact measurable_comp_comap _ (by fun_prop)

/-- **The array model is a run of the algorithm**, for observations in any measurable space: under
`ArrayModel.arrayMeasure ν`, the actions and observations of the array model are an
algorithm–environment sequence for `alg` and the stochastic bandit `Environment.bandit ν`. LML's
`Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure` states it for a standard Borel nonempty space of
observations. -/
theorem isAlgEnvSeq_bandit :
    IsAlgEnvSeq (noObs _) (action alg) (reward alg) alg (Environment.bandit ν)
      (arrayMeasure ν) :=
  isAlgEnvSeq_bandit_of_hasCondDistrib (measurable_action alg) (measurable_reward alg)
    (hasCondDistrib_action alg ν) fun n ↦ by
      simpa only [hist_eq_history] using hasCondDistrib_reward_hist_action alg ν n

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
