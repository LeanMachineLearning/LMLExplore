/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.RunDensity
public import LMLExplore.EValues.BipolarRate.Design.Saturation.Basic
public import LMLExplore.EValues.EProcess.LogBound
public import LMLExplore.SequentialLearning.Environments.SeededBandit
public import LMLExplore.SequentialLearning.LogLikelihoodRatio
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.EValues.BipolarRate.Design.Algorithm
import LMLExplore.EValues.BipolarRate.Design.Saturation.Bound
import LMLExplore.EValues.BipolarRate.Design.Saturation.Round
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.Probability.HasLaw
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FiniteActions

/-!
# The design saturation is a null for every algorithm

An algorithm chooses at each round which of finitely many sources `a : α` to observe, and an
instance `ν` gives the law `ν a` of the observations of each source. Let `S` be a member of the
design saturation of a nonempty set `Λ` of instances (`ProbabilityTheory.designSaturation`): the
e-variables for `Λ` of the tables of all the designs, which observe each source a fixed number of
times, are e-variables for the laws of the tables under `S`. This file proves that the same holds
for the observations of every algorithm, stopped at every stopping time.

The components of `S` may have mass less than `1`, hence there is no run against `S`. Its place is
taken by a change of measure from an instance `κ`. Let `τ` be a stopping time of a run and `G` an
e-variable at `τ` for `Λ`: a variable known at `τ` with `𝔼_ν[G 𝟙{τ < ⊤}] ≤ 1` for every `ν ∈ Λ`.
Then `𝔼_κ[G * L τ 𝟙{τ < ⊤}] ≤ 1`, where `L τ` is the likelihood of `S` with respect to `κ` over the
observations read by the time `τ`, a product of densities.

Two other bounds hold under the instance `κ`.
* If `τ` is almost surely finite under `κ`, then
  `𝔼_κ[log G] ≤ ∑ a, 𝔼_κ[N_a τ] * klIntegral (κ a) (S a)`, with `N_a τ` the number of observations
  of the source `a` by the time `τ`.
* If `κ a ≪ S a` for every source `a`, then the random walk `Learning.sumLLR κ S A Y` of the
  log-likelihood ratios of `κ` against `S` along the run is a log-bound of the e-processes
  (`ProbabilityTheory.IsEProcessLogBound`) for the laws of the run against the instances of `Λ`. It
  bounds all these e-processes and all the sequential tests of these laws, and depends neither on
  the e-process nor on the test.

## Main statements

* `LMLExplore.Bandits.SeedRule.setLIntegral_mul_stoppedValue_runDensity_le_one`: the change of
  measure in the array model of a seed rule, for a nonempty `Λ` and a stopping time that may use the
  seeds.
* `LMLExplore.Bandits.SeedRule.eintegral_log_le_sum_mul_klIntegral`: the bound on the expected
  logarithm in the array model, for a nonempty `Λ` and an almost surely finite stopping time.
* `Learning.IsAlgEnvSeq.setLIntegral_mul_stoppedValue_prod_le_one_seededBandit`,
  `Learning.IsAlgEnvSeq.eintegral_log_le_sum_mul_klIntegral_seededBandit`: the same two bounds for
  every algorithm–environment sequence of a bandit with seeds.
* `Learning.IsAlgEnvSeq.isEProcessLogBound_sumLLR_seededBandit`: along such a sequence, if
  `κ a ≪ S a` for every source `a`, the random walk of the log-likelihood ratios is a log-bound of
  the e-processes for every null that contains laws of the run against all the instances of `Λ`.
  Then, for an e-process `W` for this null,
  `ProbabilityTheory.IsEProcessLogBound.measure_exists_add_log_inv_le_log_le` bounds by `η` the
  probability that `log (W n) ≥ sumLLR κ S A Y n + log (1 / η)` for some `n`, and for a level-`β`
  test, `ProbabilityTheory.IsEProcessLogBound.measure_stoppedValue_le_log_div_le` bounds by `η` the
  probability that it rejects at a time at which the walk is at most `log (η / β)`.
* `Learning.IsAlgEnvSeq.setLIntegral_mul_stoppedValue_prod_le_one`,
  `Learning.IsAlgEnvSeq.eintegral_log_le_sum_mul_klIntegral`,
  `Learning.IsAlgEnvSeq.isEProcessLogBound_sumLLR`: the three statements for every
  algorithm–environment sequence of a bandit without seeds.

## Implementation notes

The change of measure is stated for densities `g a` such that the family of the
`(κ a).withDensity (g a)` is in the design saturation. For a member `S`, the Radon–Nikodym
derivatives `g a = (S a).rnDeriv (κ a)` satisfy this condition, by
`MeasureTheory.Measure.withDensity_rnDeriv_le` and `ProbabilityTheory.isLowerSet_designSaturation`,
without absolute continuity. If `κ a ≪ S a`, they are `κ a`-almost everywhere equal to
`exp (-llr (κ a) (S a))`, which gives the random walk.

The set `Λ` is not empty in the first two bounds. For `Λ = ∅` every variable is an e-variable, and
the design saturation is `{0}`: with `g = 0` the product of the densities over no observation is
`1`, and the change of measure fails for `τ = 0`. In the third statement, `κ a ≪ S a` implies that
`S` is not zero, hence that `Λ` is not empty.

The bound on the expected logarithm follows from the Wald inequality with a design
(`LMLExplore.Bandits.SeedRule.eintegral_log_le_of_forall_designGrowth_le`) and from the bound on the
growth of the designs by the relative entropies to a member of the design saturation
(`ProbabilityTheory.designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation`).

The null of the general runs is given by probability measures `Q`, on the space of the run, under
which the same variables are a run of the same algorithm against the instances of `Λ`. On the space
of the sequences of rounds, `Learning.trajMeasure` gives such measures.

In the array model, the run stopped at `min τ k` with payoff `G 𝟙{τ ≤ k}` is a bounded round of the
table (`LMLExplore.Bandits.SeedRule.stoppedShape`), to which
`ProbabilityTheory.lintegral_mul_tableProd_shape_le_one_of_mem_designSaturation` applies. The
general runs are transferred to the array model of `Learning.Algorithm.seedRule`: a stopping time of
the filtration of a run and the variables known at that time are functions of the sequence of the
rounds (`MeasureTheory.IsStoppingTime.exists_isStoppingTime_eq_comp`), and this sequence has the
same law in the two spaces. The array model draws the actions from uniform variables, which needs a
standard Borel space of sources; a finite space in which singletons are measurable is standard
Borel.

The statements and proofs are adapted from
`EValuesResearch/Results/SingleLetterRate/StoppingTime.lean` in `RemyDegenne/evalues_research`, at
commit `6db2ef6` for the change of measure and at commit `5f516c4` for the bound on the expected
logarithm and the random walk. The source has the array model of LML for an algorithm without seeds.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 6, Proposition 5 and Corollary 6.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning
open scoped ENNReal

/-! ### The array model of a seed rule -/

namespace LMLExplore.Bandits.SeedRule

variable {𝓤 𝓢 α 𝓧 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓢 : MeasurableSpace 𝓢}
  {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧} [Fintype α] [DecidableEq α]
  [MeasurableSingletonClass α] {R : SeedRule 𝓤 𝓢 α 𝓧} {ρ : Measure 𝓤} [IsProbabilityMeasure ρ]
  {τ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → WithTop ℕ} {Y : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞}
  {Λ : Set (Kernel α 𝓧)}

/-- **The design saturation is a null for a run in the array model** [EVR26, Note 58,
Proposition 5]. Let `R` be a seed rule on finitely many sources, with seeds of law `ρ`, `κ` an
instance and `Λ` a nonempty set of instances. Let `g a` be measurable densities such that the family
of the `(κ a).withDensity (g a)` is in the design saturation of `Λ`. Let `τ` be a stopping time of
the filtration of the run and `Y` a variable known at that time which is an e-variable at `τ` for
`Λ`: `𝔼_ν[Y 𝟙{τ < ⊤}] ≤ 1` for every `ν ∈ Λ`. Then the product of `Y` and of the densities over the
observations read by the time `τ` has expectation at most `1` under `κ` on `{τ < ⊤}`. -/
theorem setLIntegral_mul_stoppedValue_runDensity_le_one (κ : Kernel α 𝓧) [IsMarkovKernel κ]
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛne : Λ.Nonempty) {g : α → 𝓧 → ℝ≥0∞}
    (hg : ∀ a, Measurable (g a))
    (hS : (fun a ↦ (κ a).withDensity (g a)) ∈
      designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hτ : IsStoppingTime R.runFiltration τ) (hY : Measurable[hτ.measurableSpace] Y)
    (hYΛ : ∀ ν ∈ Λ, ∫⁻ ω in {ω | τ ω ≠ ⊤}, Y ω ∂arrayLaw ρ ν ≤ 1) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Y ω * stoppedValue (R.runDensity g) τ ω ∂arrayLaw ρ κ ≤ 1 := by
  have hτm : Measurable τ := hτ.measurable'
  have hYm : Measurable Y := hY.mono hτ.measurableSpace_le le_rfl
  have hτle (k : ℕ) : MeasurableSet {ω | τ ω ≤ k} := measurableSet_le hτm measurable_const
  -- let `k` tend to infinity in the bounds on the events `{τ ≤ k}`
  have hlim := tendsto_setLIntegral_inter_le_natCast (μ := arrayLaw ρ κ)
    (fun ω ↦ Y ω * stoppedValue (R.runDensity g) τ ω) MeasurableSet.univ hτm
  simp only [Set.univ_inter] at hlim
  refine le_of_tendsto' hlim fun k ↦ ?_
  -- the run stopped at `min τ k`, with payoff `Y 𝟙{τ ≤ k}`, is a bounded round of the table
  calc ∫⁻ ω in {ω | τ ω ≤ k}, Y ω * stoppedValue (R.runDensity g) τ ω ∂arrayLaw ρ κ
  _ = ∫⁻ ω, {ω | τ ω ≤ k}.indicator Y ω * tableProd g (R.stoppedShape τ k ω).2 ω.2
      ∂arrayLaw ρ κ := by
    rw [← lintegral_indicator (hτle k)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : τ ω ≤ k
    · rw [Set.indicator_of_mem (s := {ω | τ ω ≤ k}) hω,
        Set.indicator_of_mem (s := {ω | τ ω ≤ k}) hω, stoppedShape_def, min_eq_left hω]
      simp only [stoppedValue, runDensity_eq_tableProd]
    · simp [hω]
  _ ≤ 1 := by
    refine lintegral_mul_tableProd_shape_le_one_of_mem_designSaturation ρ (fun a ↦ κ a)
      (Kernel.isProbabilityMeasure_of_mem_image hΛ) (hΛne.image _) hg hS
      (R.measurable_stoppedShape hτm k) (hτ.dependsOnBelow_stoppedShape k)
      (hYm.indicator (hτle k)) (hτ.dependsOnBelow_indicator hY k) (R.stoppedShape_snd_le τ k) ?_
    rintro _ ⟨ν, hν, rfl⟩
    rw [lintegral_indicator (hτle k)]
    exact (lintegral_mono_set fun ω hω ↦ WithTop.ne_top_of_le_natCast hω).trans (hYΛ ν hν)

/-- **The Wald inequality with the design saturation, in the array model** [EVR26, Note 58,
Corollary 6]. Let `R` be a seed rule on finitely many sources, with seeds of law `ρ`, `κ` an
instance, `Λ` a nonempty set of instances and `S` a member of the design saturation of `Λ`. Let `τ`
be a stopping time of the filtration of the run and `Y` a variable known at that time which is an
e-variable at `τ` for `Λ`: `𝔼_ν[Y 𝟙{τ < ⊤}] ≤ 1` for every `ν ∈ Λ`. If `τ` is almost surely finite
under `κ`, then `𝔼_κ[log Y] ≤ ∑ a, 𝔼_κ[N_a τ] * klIntegral (κ a) (S a)`, where `N_a τ` is the number
of observations of the source `a` by the time `τ`.

The products are in `EReal`, with `0 * ⊤ = 0`, and the expectations of the `N_a τ` may be
infinite. -/
theorem eintegral_log_le_sum_mul_klIntegral (κ : Kernel α 𝓧) [IsMarkovKernel κ]
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛne : Λ.Nonempty) {S : α → Measure 𝓧}
    (hS : S ∈ designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hτ : IsStoppingTime R.runFiltration τ) (hY : Measurable[hτ.measurableSpace] Y)
    (hYΛ : ∀ ν ∈ Λ, ∫⁻ ω in {ω | τ ω ≠ ⊤}, Y ω ∂arrayLaw ρ ν ≤ 1)
    (hτκ : ∀ᵐ ω ∂arrayLaw ρ κ, τ ω ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (Y ω) ∂arrayLaw ρ κ ≤
      ∑ a, ((∫⁻ ω, (pullCount R.action a (τ ω).untopA ω : ℝ≥0∞) ∂arrayLaw ρ κ : ℝ≥0∞) : EReal) *
        klIntegral (κ a) (S a) := by
  have hΛ1 : ∀ ν ∈ (fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ, ∀ a, ν a Set.univ ≤ 1 := fun ν hν a ↦
    (Kernel.isProbabilityMeasure_of_mem_image hΛ ν hν a).measure_univ.le
  -- the growth of the designs at the expected numbers of observations by the time `min τ k`
  refine eintegral_log_le_of_forall_designGrowth_le κ hΛ hτ hY hYΛ hτκ fun k ↦
    (designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation _ hΛ1 (hΛne.image _) hS _).trans
      (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_
        (klIntegral_nonneg_of_mem_designSaturation (fun ν hν ↦ hΛ1 ν hν a) hS (κ a)))
  rw [← EReal.coe_nnreal_eq_coe_real]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (ENNReal.coe_toNNReal_le_self.trans
    (lintegral_pullCount_untopA_mono a (.of_forall fun ω ↦ min_le_left _ _) hτκ))

end LMLExplore.Bandits.SeedRule

/-! ### Algorithm–environment sequences -/

namespace Learning

variable {𝓢 α 𝓧 Ω : Type*} {m𝓢 : MeasurableSpace 𝓢} {mα : MeasurableSpace α}
  {m𝓧 : MeasurableSpace 𝓧} {mΩ : MeasurableSpace Ω} [StandardBorelSpace α]
  {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓧} {P : Measure Ω}
  {Λ : Set (Kernel α 𝓧)} {τ : Ω → WithTop ℕ} {G : Ω → ℝ≥0∞}

section Seeds

variable {π : Measure 𝓢} [IsProbabilityMeasure π] {alg : Algorithm 𝓢 α 𝓧} {O : ℕ → Ω → 𝓢}

/-- A stopping time `τ` of a run and a variable `G` known at that time are functions `σ` and `Z` of
the sequence of the rounds of the run. In the array model of the rule `alg.seedRule`, the same
functions of the sequence of the rounds are a stopping time and a variable known at that time. If
`G` is an e-variable at `τ` for `Λ`, so is the latter variable. -/
private lemma IsAlgEnvSeq.exists_eq_comp_trajectory_arrayModel [Countable α]
    [DecidableEq α] [Nonempty α] {env : Environment 𝓢 α 𝓧} (h : IsAlgEnvSeq O A Y alg env P)
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (hτ : IsStoppingTime h.filtrationAction τ) (hG : Measurable[hτ.measurableSpace] G)
    (hGΛ : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∃ Q : Measure Ω,
      IsProbabilityMeasure Q ∧ IsAlgEnvSeq O A Y alg (Environment.seededBandit π ν) Q ∧
        ∫⁻ ω in {ω | τ ω ≠ ⊤}, G ω ∂Q ≤ 1) :
    ∃ (σ : (ℕ → Round 𝓢 α 𝓧) → WithTop ℕ) (Z : (ℕ → Round 𝓢 α 𝓧) → ℝ≥0∞),
      Measurable σ ∧ Measurable Z ∧
      τ = (fun ω ↦ σ (trajectory O A Y ω)) ∧ G = (fun ω ↦ Z (trajectory O A Y ω)) ∧
      ∃ hσ : IsStoppingTime alg.seedRule.runFiltration fun ω ↦
          σ (trajectory alg.seedRule.obs alg.seedRule.action alg.seedRule.feedback ω),
        Measurable[hσ.measurableSpace] (fun ω ↦
          Z (trajectory alg.seedRule.obs alg.seedRule.action alg.seedRule.feedback ω)) ∧
        ∀ ν ∈ Λ, ∫⁻ ω in {ω | σ (trajectory alg.seedRule.obs alg.seedRule.action
            alg.seedRule.feedback ω) ≠ ⊤},
          Z (trajectory alg.seedRule.obs alg.seedRule.action alg.seedRule.feedback ω)
            ∂arrayLaw (π.prod volume) ν ≤ 1 := by
  obtain ⟨σ, hσ, Z, hZ, rfl, rfl⟩ :=
    hτ.exists_isStoppingTime_eq_comp h.filtrationAction_eq_comap_trajectory hG
  have hψ := alg.seedRule.measurable_trajectory_runFiltration
  have hZm : Measurable Z := hZ.mono hσ.measurableSpace_le le_rfl
  refine ⟨σ, Z, hσ.measurable', hZm, rfl, rfl, hσ.comp hψ, hZ.comp (hσ.measurable_comp hψ),
    fun ν hν ↦ ?_⟩
  have := hΛ ν hν
  obtain ⟨Q, hQp, hQ, hle⟩ := hGΛ ν hν
  -- the sequence of the rounds has the same law under `Q` and in the array model
  have hs : MeasurableSet {x | σ x ≠ ⊤} := (measurableSet_singleton ⊤).compl.preimage hσ.measurable'
  have h' := (alg.represents_seedRule π).isAlgEnvSeq ν
  exact ((h'.setLIntegral_comp_trajectory hs hZm).trans
    (hQ.setLIntegral_comp_trajectory hs hZm).symm).trans_le hle

/-- **The design saturation is a null for every algorithm, with seeds** [EVR26, Note 58,
Proposition 5]. Let `alg` be an algorithm on finitely many sources that observes a seed of law `π`
at the start of every round, run against the instance `κ`
(`IsAlgEnvSeq O A Y alg (Environment.seededBandit π κ) P`), and let `Λ` be a nonempty set of
instances. Let `g a` be measurable densities such that the family of the `(κ a).withDensity (g a)`
is in the design saturation of `Λ`. Let `τ` be a stopping time of the filtration
`h.filtrationAction` of the run and `G` a variable known at that time which is an e-variable at `τ`
for `Λ`: for every `ν ∈ Λ`, `𝔼_Q[G 𝟙{τ < ⊤}] ≤ 1` for some probability measure `Q` under which the
same variables are a run of `alg` against `ν`. Then the product of `G` and of the densities
`g (A t) (Y t)` of the observations of the rounds `t < τ` has expectation at most `1` on
`{τ < ⊤}`. -/
theorem IsAlgEnvSeq.setLIntegral_mul_stoppedValue_prod_le_one_seededBandit [Fintype α]
    [IsProbabilityMeasure P] {κ : Kernel α 𝓧} [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A Y alg (Environment.seededBandit π κ) P)
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛne : Λ.Nonempty) {g : α → 𝓧 → ℝ≥0∞}
    (hg : ∀ a, Measurable (g a))
    (hS : (fun a ↦ (κ a).withDensity (g a)) ∈
      designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hτ : IsStoppingTime h.filtrationAction τ) (hG : Measurable[hτ.measurableSpace] G)
    (hGΛ : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∃ Q : Measure Ω,
      IsProbabilityMeasure Q ∧ IsAlgEnvSeq O A Y alg (Environment.seededBandit π ν) Q ∧
        ∫⁻ ω in {ω | τ ω ≠ ⊤}, G ω ∂Q ≤ 1) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, G ω *
      stoppedValue (fun n ω ↦ ∏ t ∈ Finset.range n, g (A t ω) (Y t ω)) τ ω ∂P ≤ 1 := by
  classical
  have : Nonempty α := P.nonempty_of_neZero.map (A 0)
  -- transfer to the array model, where the sequence of the rounds has the same law
  obtain ⟨σ, Z, hσm, hZm, rfl, rfl, hσ, hZ, hZΛ⟩ :=
    h.exists_eq_comp_trajectory_arrayModel hΛ hτ hG hGΛ
  have h' := (alg.represents_seedRule π).isAlgEnvSeq κ
  have hs : MeasurableSet {x | σ x ≠ ⊤} := (measurableSet_singleton ⊤).compl.preimage hσm
  have hgm : Measurable fun p : α × 𝓧 ↦ g p.1 p.2 := measurable_from_prod_countable_right hg
  have hF : Measurable fun x ↦ Z x * stoppedValue
      (fun n x ↦ ∏ t ∈ Finset.range n, g (IT.action t x) (IT.feedback t x)) σ x :=
    hZm.mul (measurable_stoppedValue_of_countable (fun n ↦ Finset.measurable_fun_prod _ fun t _ ↦
      hgm.comp ((IT.measurable_action t).prodMk (IT.measurable_feedback t))) hσm)
  have hle := LMLExplore.Bandits.SeedRule.setLIntegral_mul_stoppedValue_runDensity_le_one κ hΛ hΛne
    hg hS hσ hZ hZΛ
  simp only [stoppedValue, LMLExplore.Bandits.SeedRule.runDensity_def] at hle
  -- by definition, the actions and the feedbacks of a run are those of the sequence of its rounds
  exact ((h.setLIntegral_comp_trajectory hs hF).trans
    (h'.setLIntegral_comp_trajectory hs hF).symm).trans_le hle

/-- **The Wald inequality with the design saturation, with seeds** [EVR26, Note 58, Corollary 6].
Let `alg` be an algorithm on finitely many sources that observes a seed of law `π` at the start of
every round, run against the instance `κ`
(`IsAlgEnvSeq O A Y alg (Environment.seededBandit π κ) P`), and let `Λ` be a nonempty set of
instances and `S` a member of the design saturation of `Λ`. Let `τ` be a stopping time of the
filtration `h.filtrationAction` of the run and `G` a variable known at that time which is an
e-variable at `τ` for `Λ`: for every `ν ∈ Λ`, `𝔼_Q[G 𝟙{τ < ⊤}] ≤ 1` for some probability measure `Q`
under which the same variables are a run of `alg` against `ν`. If `τ` is almost surely finite, then
`𝔼[log G] ≤ ∑ a, 𝔼[N_a τ] * klIntegral (κ a) (S a)`, where `N_a τ` is the number of pulls of the
source `a` before `τ`. The products are in `EReal`, with `0 * ⊤ = 0`. -/
theorem IsAlgEnvSeq.eintegral_log_le_sum_mul_klIntegral_seededBandit [Fintype α] [DecidableEq α]
    [IsProbabilityMeasure P] {κ : Kernel α 𝓧} [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A Y alg (Environment.seededBandit π κ) P)
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛne : Λ.Nonempty) {S : α → Measure 𝓧}
    (hS : S ∈ designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hτ : IsStoppingTime h.filtrationAction τ) (hG : Measurable[hτ.measurableSpace] G)
    (hGΛ : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∃ Q : Measure Ω,
      IsProbabilityMeasure Q ∧ IsAlgEnvSeq O A Y alg (Environment.seededBandit π ν) Q ∧
        ∫⁻ ω in {ω | τ ω ≠ ⊤}, G ω ∂Q ≤ 1)
    (hτP : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (G ω) ∂P ≤
      ∑ a, ((∫⁻ ω, (pullCount A a (τ ω).untopA ω : ℝ≥0∞) ∂P : ℝ≥0∞) : EReal) *
        klIntegral (κ a) (S a) := by
  have : Nonempty α := P.nonempty_of_neZero.map (A 0)
  -- transfer to the array model, where the sequence of the rounds has the same law
  obtain ⟨σ, Z, hσm, hZm, rfl, rfl, hσ, hZ, hZΛ⟩ :=
    h.exists_eq_comp_trajectory_arrayModel hΛ hτ hG hGΛ
  have h' := (alg.represents_seedRule π).isAlgEnvSeq κ
  have hσ_top : Measurable fun x ↦ σ x ≠ ⊤ :=
    measurableSet_setOfPred.1 ((measurableSet_singleton ⊤).compl.preimage hσm)
  have hN (a : α) : Measurable fun x : ℕ → Round 𝓢 α 𝓧 ↦
      (pullCount IT.action a (σ x).untopA x : ℝ≥0∞) :=
    measurable_from_nat.comp
      (LMLExplore.measurable_pullCount_comp IT.measurable_action hσm.untopA a)
  have hle := LMLExplore.Bandits.SeedRule.eintegral_log_le_sum_mul_klIntegral κ hΛ hΛne hS hσ hZ
    hZΛ ((h'.hasLaw_trajectory.ae_iff hσ_top).2 ((h.hasLaw_trajectory.ae_iff hσ_top).1 hτP))
  rw [h.hasLaw_trajectory.eintegral_comp hZm.ennreal_log.aemeasurable,
    ← h'.hasLaw_trajectory.eintegral_comp hZm.ennreal_log.aemeasurable]
  -- by definition, the numbers of pulls of a run are those of the sequence of its rounds
  refine hle.trans_eq (Finset.sum_congr rfl fun a _ ↦ congrArg (fun c : ℝ≥0∞ ↦
    (c : EReal) * klIntegral (κ a) (S a)) ?_)
  exact (h'.hasLaw_trajectory.lintegral_comp (hN a).aemeasurable).trans
    (h.hasLaw_trajectory.lintegral_comp (hN a).aemeasurable).symm

/-- **One random walk bounds all the e-processes and all the tests, with seeds** [EVR26, Note 58,
Corollary 6]. Let `alg` be an algorithm on finitely many sources that observes a seed of law `π` at
the start of every round, run against the instance `κ`
(`IsAlgEnvSeq O A Y alg (Environment.seededBandit π κ) P`). Let `S` be in the design saturation of a
set `Λ` of instances, with `κ a ≪ S a` for every source `a`. Let `𝒬` be a null that contains, for
every `ν ∈ Λ`, a probability measure under which the same variables are a run of `alg` against `ν`.
Then the random walk of the log-likelihood ratios of `κ` against `S` along the run is a log-bound,
under `P`, of the e-processes for `𝒬` and the filtration `h.filtrationAction`. -/
theorem IsAlgEnvSeq.isEProcessLogBound_sumLLR_seededBandit [Fintype α] [IsProbabilityMeasure P]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A Y alg (Environment.seededBandit π κ) P)
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) {S : Kernel α 𝓧}
    (hS : (fun a ↦ S a) ∈ designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hκS : ∀ a, κ a ≪ S a) {𝒬 : Set (Measure Ω)}
    (h𝒬 : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∃ Q ∈ 𝒬,
      IsProbabilityMeasure Q ∧ IsAlgEnvSeq O A Y alg (Environment.seededBandit π ν) Q) :
    IsEProcessLogBound (sumLLR κ S A Y) h.filtrationAction 𝒬 P := by
  refine ⟨h.adapted_sumLLR, fun τ hτ G hG hGτ ↦ ?_⟩
  obtain ⟨a₀⟩ : Nonempty α := P.nonempty_of_neZero.map (A 0)
  have hSfin := (mem_designSaturation_iff.1 hS).1
  -- `S` is not zero, hence `Λ` is not empty
  have hΛne : Λ.Nonempty := by
    refine Set.image_nonempty.1 (nonempty_of_mem_designSaturation_of_ne_zero hS fun h0 ↦ ?_)
    have hκa : κ a₀ ≪ 0 := (hκS a₀).trans (congrFun h0 a₀).absolutelyContinuous
    exact IsProbabilityMeasure.ne_zero (κ a₀) (Measure.absolutelyContinuous_zero_iff.1 hκa)
  -- the densities are the exponentials of the opposites of the log-likelihood ratios
  refine (setLIntegral_congr_fun hτ.measurableSet_eq_top.compl fun ω _ ↦ ?_).trans_le
    (h.setLIntegral_mul_stoppedValue_prod_le_one_seededBandit hΛ hΛne
      (fun a ↦ (measurable_llr (κ a) (S a)).neg.exp.ennreal_ofReal)
      (isLowerSet_designSaturation (fun a ↦ withDensity_exp_neg_llr_le (hκS a)) hS) hτ hGτ
      fun ν _ hν ↦ ?_)
  · simp only [stoppedValue, sumLLR_def, ← Finset.sum_neg_distrib, ENNReal.ofReal_exp_sum,
      Pi.neg_apply]
  · obtain ⟨Q, hQ, hQp, hQν⟩ := h𝒬 ν hν
    exact ⟨Q, hQp, hQν, (setLIntegral_le_lintegral _ _).trans (hG.lintegral_le_one hQ)⟩

end Seeds

variable {alg : Algorithm Unit α 𝓧} {O : ℕ → Ω → Unit}

/-- **The design saturation is a null for every algorithm** [EVR26, Note 58, Proposition 5]. Let
`alg` be an algorithm on finitely many sources, run against the instance `κ`
(`IsAlgEnvSeq O A Y alg (Environment.bandit κ) P`), and let `Λ` be a nonempty set of instances. Let
`g a` be measurable densities such that the family of the `(κ a).withDensity (g a)` is in the design
saturation of `Λ`. Let `τ` be a stopping time of the filtration `h.filtrationAction` of the run and
`G` a variable known at that time which is an e-variable at `τ` for `Λ`: for every `ν ∈ Λ`,
`𝔼_Q[G 𝟙{τ < ⊤}] ≤ 1` for some probability measure `Q` under which the same variables are a run of
`alg` against `ν`. Then the product of `G` and of the densities `g (A t) (Y t)` of the observations
of the rounds `t < τ` has expectation at most `1` on `{τ < ⊤}`. -/
theorem IsAlgEnvSeq.setLIntegral_mul_stoppedValue_prod_le_one [Fintype α] [IsProbabilityMeasure P]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ] (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛne : Λ.Nonempty) {g : α → 𝓧 → ℝ≥0∞}
    (hg : ∀ a, Measurable (g a))
    (hS : (fun a ↦ (κ a).withDensity (g a)) ∈
      designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hτ : IsStoppingTime h.filtrationAction τ) (hG : Measurable[hτ.measurableSpace] G)
    (hGΛ : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∃ Q : Measure Ω,
      IsProbabilityMeasure Q ∧ IsAlgEnvSeq O A Y alg (Environment.bandit ν) Q ∧
        ∫⁻ ω in {ω | τ ω ≠ ⊤}, G ω ∂Q ≤ 1) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, G ω *
      stoppedValue (fun n ω ↦ ∏ t ∈ Finset.range n, g (A t ω) (Y t ω)) τ ω ∂P ≤ 1 := by
  have h' := h
  simp only [← Environment.seededBandit_unit (Measure.dirac ())] at h' hGΛ
  -- the filtration of a run depends only on `O`, `A` and `Y`, not on the environment:
  -- `h.filtrationAction` is `h'.filtrationAction` by definition of `IsAlgEnvSeq.filtrationAction`
  exact h'.setLIntegral_mul_stoppedValue_prod_le_one_seededBandit hΛ hΛne hg hS hτ hG hGΛ

/-- **The Wald inequality with the design saturation** [EVR26, Note 58, Corollary 6]. Let `alg` be
an algorithm on finitely many sources, run against the instance `κ`
(`IsAlgEnvSeq O A Y alg (Environment.bandit κ) P`), and let `Λ` be a nonempty set of instances and
`S` a member of the design saturation of `Λ`. Let `τ` be a stopping time of the filtration
`h.filtrationAction` of the run and `G` a variable known at that time which is an e-variable at `τ`
for `Λ`: for every `ν ∈ Λ`, `𝔼_Q[G 𝟙{τ < ⊤}] ≤ 1` for some probability measure `Q` under which the
same variables are a run of `alg` against `ν`. If `τ` is almost surely finite, then
`𝔼[log G] ≤ ∑ a, 𝔼[N_a τ] * klIntegral (κ a) (S a)`, where `N_a τ` is the number of pulls of the
source `a` before `τ`. The products are in `EReal`, with `0 * ⊤ = 0`. -/
theorem IsAlgEnvSeq.eintegral_log_le_sum_mul_klIntegral [Fintype α] [DecidableEq α]
    [IsProbabilityMeasure P] {κ : Kernel α 𝓧} [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛne : Λ.Nonempty) {S : α → Measure 𝓧}
    (hS : S ∈ designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hτ : IsStoppingTime h.filtrationAction τ) (hG : Measurable[hτ.measurableSpace] G)
    (hGΛ : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∃ Q : Measure Ω,
      IsProbabilityMeasure Q ∧ IsAlgEnvSeq O A Y alg (Environment.bandit ν) Q ∧
        ∫⁻ ω in {ω | τ ω ≠ ⊤}, G ω ∂Q ≤ 1)
    (hτP : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (G ω) ∂P ≤
      ∑ a, ((∫⁻ ω, (pullCount A a (τ ω).untopA ω : ℝ≥0∞) ∂P : ℝ≥0∞) : EReal) *
        klIntegral (κ a) (S a) := by
  have h' := h
  simp only [← Environment.seededBandit_unit (Measure.dirac ())] at h' hGΛ
  -- `h.filtrationAction` is `h'.filtrationAction` by definition, as above
  exact h'.eintegral_log_le_sum_mul_klIntegral_seededBandit hΛ hΛne hS hτ hG hGΛ hτP

/-- **One random walk bounds all the e-processes and all the tests** [EVR26, Note 58, Corollary 6].
Let `alg` be an algorithm on finitely many sources, run against the instance `κ`
(`IsAlgEnvSeq O A Y alg (Environment.bandit κ) P`). Let `S` be in the design saturation of a set `Λ`
of instances, with `κ a ≪ S a` for every source `a`. Let `𝒬` be a null that contains, for every
`ν ∈ Λ`, a probability measure under which the same variables are a run of `alg` against `ν`. Then
the random walk of the log-likelihood ratios of `κ` against `S` along the run is a log-bound, under
`P`, of the e-processes for `𝒬` and the filtration `h.filtrationAction`. -/
theorem IsAlgEnvSeq.isEProcessLogBound_sumLLR [Fintype α] [IsProbabilityMeasure P]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ] (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) {S : Kernel α 𝓧}
    (hS : (fun a ↦ S a) ∈ designSaturation ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ))
    (hκS : ∀ a, κ a ≪ S a) {𝒬 : Set (Measure Ω)}
    (h𝒬 : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∃ Q ∈ 𝒬,
      IsProbabilityMeasure Q ∧ IsAlgEnvSeq O A Y alg (Environment.bandit ν) Q) :
    IsEProcessLogBound (sumLLR κ S A Y) h.filtrationAction 𝒬 P := by
  have h' := h
  simp only [← Environment.seededBandit_unit (Measure.dirac ())] at h' h𝒬
  -- `h.filtrationAction` is `h'.filtrationAction` by definition, as above
  exact h'.isEProcessLogBound_sumLLR_seededBandit hΛ hS hκS h𝒬

end Learning
