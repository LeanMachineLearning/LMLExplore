/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.RunDensity
public import LMLExplore.EValues.BipolarRate.Design.Saturation.Basic
public import LMLExplore.SequentialLearning.Environments.SeededBandit
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Stopping
import LMLExplore.EValues.BipolarRate.Design.Growth
import LMLExplore.EValues.BipolarRate.Design.Saturation.Round
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Probability.Process.StoppedValue
import LMLExplore.SequentialLearning.Algorithm
import TauCeti.Probability.Process.StoppedValue

/-!
# The design saturation is a null for every algorithm

An algorithm chooses at each round which of finitely many sources `a : α` to observe, and an
instance `ν` gives the law `ν a` of the observations of each source. Let `S` be a member of the
design saturation of a set `Λ` of instances (`ProbabilityTheory.designSaturation`): the e-variables
for `Λ` of the tables of all the designs, which observe each source a fixed number of times, are
e-variables for the laws of the tables under `S`. This file proves that the same holds for the
observations of every algorithm, stopped at every stopping time.

The components of `S` may have mass less than `1`, hence there is no run against `S`. Its place is
taken by a change of measure from an instance `κ`. Let `τ` be a stopping time of a run and `G` an
e-variable at `τ` for `Λ`: a variable known at `τ` with `𝔼_ν[G 𝟙{τ < ⊤}] ≤ 1` for every `ν ∈ Λ`.
Then `𝔼_κ[G * L τ 𝟙{τ < ⊤}] ≤ 1`, where `L τ` is the likelihood of `S` with respect to `κ` over the
observations read by the time `τ`, a product of densities.

## Main statements

* `LMLExplore.Bandits.SeedRule.setLIntegral_mul_stoppedValue_runDensity_le_one`: the bound in the
  array model of a seed rule, for a stopping time that may use the seeds.
* `Learning.IsAlgEnvSeq.setLIntegral_mul_stoppedValue_prod_le_one_seededBandit`: the bound for every
  algorithm–environment sequence of a bandit with seeds.
* `Learning.IsAlgEnvSeq.setLIntegral_mul_stoppedValue_prod_le_one`: the bound for every
  algorithm–environment sequence of a bandit without seeds.

## Implementation notes

The statements are about densities `g a` such that the family of the `(κ a).withDensity (g a)` is in
the design saturation. For a member `S`, the Radon–Nikodym derivatives `g a = (S a).rnDeriv (κ a)`
satisfy this condition, by `MeasureTheory.Measure.withDensity_rnDeriv_le` and
`ProbabilityTheory.isLowerSet_designSaturation`, without absolute continuity.

The set `Λ` is not empty. For `Λ = ∅` every variable is an e-variable, and the design saturation is
`{0}`: with `g = 0` the product of the densities over no observation is `1`, and the bound fails for
`τ = 0`.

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
`EValuesResearch/Results/SingleLetterRate/StoppingTime.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, which has the array model of LML for an algorithm without seeds.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 6, Proposition 5.
-/

public section

open MeasureTheory ProbabilityTheory Learning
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
  obtain ⟨s⟩ : Nonempty 𝓢 := π.nonempty_of_neZero
  have : Nonempty α := nonempty_of_isProbabilityMeasure (alg.policyZero s)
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

end Learning
