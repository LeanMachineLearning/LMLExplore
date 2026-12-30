/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Log.TruncLog
public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.Probability.ProductMeasure.Table
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Prod

/-!
# The Wald inequality with a design, for a round on a table of observations

Finitely many sources `a : α` produce observations in `𝓧`, and seeds in `𝓤` drive the
randomization of an algorithm that reads them. A point is a pair `ω = (u, x)` of seeds and of a
table of observations, with the law `ProbabilityTheory.arrayLaw ρ ν` under the instance
`ν : α → Measure 𝓧`. A *round* is a random shape `σ`, the numbers of seeds and of observations of
each source that it reads, and a payoff `V : Ω → ℝ≥0∞`, both determined by the entries read
(`ProbabilityTheory.DependsOnBelow σ σ` and `ProbabilityTheory.DependsOnBelow σ V`): what an
algorithm reads when it chooses adaptively which source to observe and stops, and a function of
what it has read.

The Wald inequality with a design [EVR26, Note 41]: if the payoff has expectation at most `1` under
every instance of `Λ`, then its expected logarithm under `μ`, truncated above at `c`, is at most
`G x`, the growth `designGrowth μ Λ x` of the designs proportional to the vector
`x = 𝔼_μ[(σ ω).2]` of the expected numbers of observations of each source, and so at most
`D* * 𝔼_μ[∑ a, (σ ω).2 a]`, where `D* = designRate μ Λ` is the rate of the designs. Adaptive
sampling does not beat the best fixed design.

The proof bets on `m` rounds restarted on the entries not yet read, within the table of a design
`n`: the bet `ProbabilityTheory.restartBet σ V m n` is `1/2 + 1/2 * ∏ i < m, V_i` when the `m`
rounds read at most `n a` observations of each source `a`, and `1/2` otherwise. It is a function of
the seeds and of the table of `n`, and an e-variable when the payoff is. Integrating out the seeds
of such a function gives a function of the table of `n` alone, with the same expectation and a
larger expected logarithm, by Jensen's inequality.

## Main definitions

* `ProbabilityTheory.restartBet σ V m n`: the bet on `m` restarted rounds within the table of the
  design `n`.

## Main statements

* `ProbabilityTheory.map_arrayLaw_tableOfArray`: the table of the design `n` has the law
  `designLaw ν n` and is independent of the seeds.
* `ProbabilityTheory.lintegral_arrayLaw_eq_lintegral_designLaw`,
  `ProbabilityTheory.eintegral_log_le_eintegral_log_lintegral_arrayOfTable`: a function of the seeds
  and of the first `n a` observations of each source `a` has the expectation, and at most the
  expected logarithm, of its mean over the seeds under the law of the table of the design `n`.
* `ProbabilityTheory.lintegral_mul_comp_tableOfArray_arrayLaw`: the expectation of the product of
  such a function and of a function `w` of the table of the design `n` is the expectation, under the
  law of this table, of the product of its mean over the seeds and of `w`.
* `ProbabilityTheory.isEVar_lintegral_arrayOfTable`: if such a function has expectation at most `1`
  under the instances of `Λ`, this mean is an e-variable for the laws of the table of the design
  `n`.
* `ProbabilityTheory.eintegral_log_le_designValue`: such a function, with expectation at most `1`
  under the instances of `Λ`, has expected logarithm at most the value `designValue μ Λ n` of the
  design `n` under `μ`: the seeds have the same law under every instance, so they do not help.
* `ProbabilityTheory.exists_forall_lintegral_mul_pi_designLaw_eq`: a function `Z` of the seeds and
  of the table of the design `m • r` is replaced by a function `f` of `m` independent tables of the
  design `r`, the same for all the instances, with the same integrals, also against the weights that
  are functions of the `m` tables.
* `ProbabilityTheory.lintegral_restartBet_le_one`: the bet on restarted rounds whose payoff has
  expectation at most `1` has expectation at most `1`.
* `ProbabilityTheory.le_eintegral_log_restartBet`: its expected logarithm is at least
  `m 𝔼_μ[truncLog c V] - log 2 - m C P_μ(the rounds do not fit in the table of n)`, for a payoff
  `V ≥ δ > 0` and `C = max |log δ| |c|`.
* `ProbabilityTheory.mul_sub_le_eintegral_log_restartBet`: it is at least `m 𝔼_μ[truncLog c V]`
  minus a constant that does not depend on `m`, if the round reads at most `K` observations of each
  source and the design `n` is large enough for `m` rounds.
* `ProbabilityTheory.integral_truncLog_le_designGrowth`: the Wald inequality with a design for a
  round that reads at most `K` observations of each source, with payoff at least `δ > 0`, with the
  growth `G` of the designs proportional to the expected numbers of observations.
* `ProbabilityTheory.integral_truncLog_le_designRate_mul`: the same inequality with the rate of
  the designs, `G x ≤ D* * ∑ a, x a`.

## Implementation notes

The proof restarts the round `m` times on the entries not yet read
(`ProbabilityTheory.restartShape`). By Chebyshev's inequality for these independent rounds, they
fit with high probability in the table of the design `⌈m (x + ε 𝟙_{supp x})⌉`
(`ProbabilityTheory.proportionalDesign`), on which the bet `ProbabilityTheory.restartBet` is an
e-variable. Its expected logarithm is at least `m 𝔼_μ[truncLog c V]` up to a constant, which
gives the bound with `G x` (`ProbabilityTheory.le_designGrowth_of_forall_sub_le`); the bound with
`D*` follows from `ProbabilityTheory.designGrowth_le_designRate_mul`. The mean of the bet over the
seeds, a bet on the table of the design, is in `LMLExplore.EValues.BipolarRate.Design.Table.Bet`.

The proofs are adapted from the draft `notes/lean-wip/SeveralArmsRound.lean` of the paper project
`RemyDegenne/evalues_research`, which formalizes [EVR26, Note 41]. The integration of the seeds is
adapted from `EValuesResearch/Results/DesignExpertsIffAux.lean` (commit `cb8238f`) in the same
project, rewritten on the API of LMLExplore, and
`ProbabilityTheory.exists_forall_lintegral_mul_pi_designLaw_eq` from `exists_blockTest_mul` in
`EValuesResearch/Results/SeveralAnswers/Lemmas.lean` (commit `6db2ef6`), part of [EVR26, Note 59,
Lemma 1].

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 41,
  `results/41-several-arms-bipolar-rate.md`, Theorem 1; Note 59,
  `results/59-several-correct-answers.md`, Lemma 1.
-/

public section

open MeasureTheory InformationTheory
open ENNReal (truncLog)
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α 𝓤 𝓧 : Type*} [Fintype α] {m𝓤 : MeasurableSpace 𝓤} {m𝓧 : MeasurableSpace 𝓧}
  {Λ : Set (α → Measure 𝓧)}

/-- Under `arrayLaw ρ ν`, the first `n a` observations of each source `a` have the law of the
table of the design `n`, and they are independent of the seeds. -/
theorem map_arrayLaw_tableOfArray (ρ : Measure 𝓤) [IsProbabilityMeasure ρ] (ν : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (ν a)] (n : α → ℕ) :
    (arrayLaw ρ ν).map (fun ω ↦ (tableOfArray n ω.2, ω.1)) =
      (designLaw ν n).prod (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
  have hπ_eq : (fun ω : (ℕ → 𝓤) × (ℕ → α → 𝓧) ↦ (tableOfArray n ω.2, ω.1)) =
      Prod.map (tableOfArray n) id ∘ Prod.swap := rfl
  rw [hπ_eq, ← Measure.map_map ((measurable_tableOfArray n).prodMap measurable_id)
    measurable_swap, arrayLaw_def, Measure.prod_swap,
    ← Measure.map_prod_map _ _ (measurable_tableOfArray n) measurable_id, map_tableOfArray,
    Measure.map_id, designLaw_def]

/-- **The seeds integrated out.** Under `arrayLaw ρ ν`, the expectation of a measurable function `Z`
of the seeds and of the first `n a` observations of each source `a` is the expectation, under the
law of the table of the design `n`, of its mean over the seeds at that table, completed by `x₀`. -/
theorem lintegral_arrayLaw_eq_lintegral_designLaw (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (ν : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (ν a)] {n : α → ℕ} (x₀ : ℕ → α → 𝓧)
    {Z : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hZ : Measurable Z)
    (hZn : ∀ ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧), ω.1 = ω'.1 →
      (∀ a, ∀ i < n a, ω.2 i a = ω'.2 i a) → Z ω = Z ω') :
    ∫⁻ ω, Z ω ∂arrayLaw ρ ν =
      ∫⁻ y, ∫⁻ u, Z (u, arrayOfTable n x₀ y) ∂Measure.infinitePi (fun _ : ℕ ↦ ρ)
        ∂designLaw ν n := by
  set F : ((Σ a, Fin (n a)) → 𝓧) × (ℕ → 𝓤) → ℝ≥0∞ := fun q ↦ Z (q.2, arrayOfTable n x₀ q.1)
  have hF : Measurable F := hZ.comp (by fun_prop)
  calc ∫⁻ ω, Z ω ∂arrayLaw ρ ν
  _ = ∫⁻ ω, F (tableOfArray n ω.2, ω.1) ∂arrayLaw ρ ν :=
    lintegral_congr fun ω ↦ (apply_arrayOfTable_tableOfArray hZn x₀ ω).symm
  _ = ∫⁻ q, F q ∂(designLaw ν n).prod (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
    rw [← map_arrayLaw_tableOfArray, lintegral_map hF (by fun_prop)]
  _ = _ := lintegral_prod _ hF.aemeasurable

/-- **The seeds integrated out, against a weight on the table.** Under `arrayLaw ρ ν`, let `Z` be a
measurable function of the seeds and of the first `n a` observations of each source `a`, and `w` a
measurable function of the table of these observations. The expectation of the product of `Z` and
`w` is the expectation, under the law of the table of the design `n`, of the product of `w` and of
the mean of `Z` over the seeds at that table, completed by `x₀`. -/
theorem lintegral_mul_comp_tableOfArray_arrayLaw (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (ν : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (ν a)] {n : α → ℕ} (x₀ : ℕ → α → 𝓧)
    {Z : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hZ : Measurable Z)
    (hZn : ∀ ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧), ω.1 = ω'.1 →
      (∀ a, ∀ i < n a, ω.2 i a = ω'.2 i a) → Z ω = Z ω')
    {w : ((Σ a, Fin (n a)) → 𝓧) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ ω, Z ω * w (tableOfArray n ω.2) ∂arrayLaw ρ ν =
      ∫⁻ y, (∫⁻ u, Z (u, arrayOfTable n x₀ y) ∂Measure.infinitePi (fun _ : ℕ ↦ ρ)) * w y
        ∂designLaw ν n := by
  rw [lintegral_arrayLaw_eq_lintegral_designLaw ρ ν x₀ (by fun_prop) fun ω ω' h1 h2 ↦ ?_]
  · refine lintegral_congr fun y ↦ ?_
    simp only [tableOfArray_arrayOfTable]
    exact lintegral_mul_const _ (hZ.comp (by fun_prop))
  · have htable : tableOfArray n ω.2 = tableOfArray n ω'.2 := by
      ext p
      simp only [tableOfArray_apply, h2 p.1 _ p.2.isLt]
    rw [hZn ω ω' h1 h2, htable]

/-- **Jensen's inequality over the seeds.** Under `arrayLaw ρ ν`, the expected logarithm of a
measurable function `Z` of the seeds and of the first `n a` observations of each source `a` is at
most the expected logarithm, under the law of the table of the design `n`, of its mean over the
seeds at that table, completed by `x₀`. -/
theorem eintegral_log_le_eintegral_log_lintegral_arrayOfTable (ρ : Measure 𝓤)
    [IsProbabilityMeasure ρ] (ν : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (ν a)] {n : α → ℕ}
    (x₀ : ℕ → α → 𝓧) {Z : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hZ : Measurable Z)
    (hZn : ∀ ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧), ω.1 = ω'.1 →
      (∀ a, ∀ i < n a, ω.2 i a = ω'.2 i a) → Z ω = Z ω') :
    ∫ᵉ ω, ENNReal.log (Z ω) ∂arrayLaw ρ ν ≤
      ∫ᵉ y, ENNReal.log (∫⁻ u, Z (u, arrayOfTable n x₀ y) ∂Measure.infinitePi (fun _ : ℕ ↦ ρ))
        ∂designLaw ν n := by
  rcases eq_or_ne (∫ᵉ ω, ENNReal.log (Z ω) ∂arrayLaw ρ ν) ⊥ with h_bot | h_bot
  · rw [h_bot]
    exact bot_le
  -- the expectation under `arrayLaw ρ ν` is the expectation over the seeds, then over the table
  set F : ((Σ a, Fin (n a)) → 𝓧) × (ℕ → 𝓤) → EReal := fun q ↦
    ENNReal.log (Z (q.2, arrayOfTable n x₀ q.1))
  have hF : Measurable F := (hZ.comp (by fun_prop)).ennreal_log
  have h_eq : ∫ᵉ ω, ENNReal.log (Z ω) ∂arrayLaw ρ ν =
      ∫ᵉ q, F q ∂(designLaw ν n).prod (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
    rw [← map_arrayLaw_tableOfArray, eintegral_map hF (by fun_prop)]
    exact eintegral_congr fun ω ↦ by simp only [F, apply_arrayOfTable_tableOfArray hZn]
  rw [h_eq] at h_bot ⊢
  rw [eintegral_prod F hF.aemeasurable (eintegrable_of_eintegral_ne_bot h_bot)]
  -- for each table, Jensen's inequality over the seeds
  refine eintegral_mono fun y ↦ ?_
  have hZy : Measurable fun u ↦ Z (u, arrayOfTable n x₀ y) := hZ.comp (by fun_prop)
  simpa only [F, logUtility_apply] using logUtility.eintegral_le_map hZy.aemeasurable

/-- **An e-variable of the table.** Let `Z` be a measurable function of the seeds and of the first
`n a` observations of each source `a`, with expectation at most `1` under the instances of `Λ`. Its
mean over the seeds, as a function of the table of the design `n` completed by `x₀`, is an
e-variable for the laws of this table under the instances of `Λ`. -/
theorem isEVar_lintegral_arrayOfTable (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) {n : α → ℕ} (x₀ : ℕ → α → 𝓧)
    {Z : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hZ : Measurable Z)
    (hZn : ∀ ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧), ω.1 = ω'.1 →
      (∀ a, ∀ i < n a, ω.2 i a = ω'.2 i a) → Z ω = Z ω')
    (h_null : ∀ ν ∈ Λ, ∫⁻ ω, Z ω ∂arrayLaw ρ ν ≤ 1) :
    IsEVar (fun y ↦ ∫⁻ u, Z (u, arrayOfTable n x₀ y) ∂Measure.infinitePi fun _ : ℕ ↦ ρ)
      ((fun ν ↦ designLaw ν n) '' Λ) := by
  refine ⟨hZ.lintegral_prodMk_arrayOfTable _ n x₀, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have := hΛ ν hν
  rw [← lintegral_arrayLaw_eq_lintegral_designLaw ρ ν x₀ hZ hZn]
  exact h_null ν hν

/-- **The seeds do not help.** A function `Z` of the seeds and of the first `n a` observations of
each source `a`, with expectation at most `1` under the instances of `Λ`, has expected logarithm
under `μ` at most the value of the design `n`. -/
theorem eintegral_log_le_designValue (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) {n : α → ℕ}
    {Z : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hZ : Measurable Z)
    (hZn : ∀ ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧), ω.1 = ω'.1 →
      (∀ a, ∀ i < n a, ω.2 i a = ω'.2 i a) → Z ω = Z ω')
    (h_null : ∀ ν ∈ Λ, ∫⁻ ω, Z ω ∂arrayLaw ρ ν ≤ 1) :
    ∫ᵉ ω, ENNReal.log (Z ω) ∂arrayLaw ρ μ ≤ designValue μ Λ n := by
  -- an empty space of tables carries only the zero measure
  rcases isEmpty_or_nonempty (ℕ → α → 𝓧) with hE | ⟨⟨x₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty (arrayLaw ρ μ), eintegral_zero_measure]
    exact designValue_nonneg μ (fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) n
  -- the mean of `Z` over the seeds is an e-variable of the table of `n`
  have hX := isEVar_lintegral_arrayOfTable ρ hΛ x₀ hZ hZn h_null
  rw [designValue_def]
  exact (eintegral_log_le_eintegral_log_lintegral_arrayOfTable ρ μ x₀ hZ hZn).trans
    (hX.eintegral_log_le_maxEPower _)

/-- **The seeds integrated out, on blocks.** Let `Z` be a measurable function of the seeds and of
the first `m * r a` observations of each source `a`. There is a function `f` of `m` tables of the
design `r`, bounded by every bound of `Z`, such that for every instance `ν` of probability measures
and every measurable function `w` of `m` tables, the expectation of `f * w` for `m` independent
tables with law `designLaw ν r` is, under `arrayLaw ρ ν`, the expectation of `Z` times the value of
`w` at the first `m` blocks of `r` in the array. The function `f` does not depend on `ν`. -/
theorem exists_forall_lintegral_mul_pi_designLaw_eq (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (r : α → ℕ) (m : ℕ) {Z : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hZ : Measurable Z)
    (hZr : ∀ ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧), ω.1 = ω'.1 →
      (∀ a, ∀ i < (m • r) a, ω.2 i a = ω'.2 i a) → Z ω = Z ω') :
    ∃ f : (Fin m → (Σ a, Fin (r a)) → 𝓧) → ℝ≥0∞, Measurable f ∧
      (∀ c, (∀ ω, Z ω ≤ c) → ∀ y, f y ≤ c) ∧
      ∀ ν : α → Measure 𝓧, (∀ a, IsProbabilityMeasure (ν a)) →
        ∀ w : (Fin m → (Σ a, Fin (r a)) → 𝓧) → ℝ≥0∞, Measurable w →
          ∫⁻ y, f y * w y ∂Measure.pi (fun _ : Fin m ↦ designLaw ν r) =
            ∫⁻ ω, Z ω * w (initSeg m (blocksOfArray r ω.2)) ∂arrayLaw ρ ν := by
  -- an empty space of tables carries only the zero measure
  rcases isEmpty_or_nonempty (ℕ → α → 𝓧) with hE | ⟨⟨x₀⟩⟩
  · refine ⟨fun _ ↦ 0, measurable_const, fun _ _ _ ↦ zero_le, fun ν hν w _ ↦ ?_⟩
    simp [Measure.eq_zero_of_isEmpty (arrayLaw ρ ν)]
  -- the mean of `Z` over the seeds, as a function of the table of the design `m • r`
  let F : ((Σ a, Fin ((m • r) a)) → 𝓧) → ℝ≥0∞ := fun y ↦
    ∫⁻ u, Z (u, arrayOfTable (m • r) x₀ y) ∂Measure.infinitePi fun _ : ℕ ↦ ρ
  have hF : Measurable F := hZ.lintegral_prodMk_arrayOfTable _ _ _
  refine ⟨fun y ↦ F (designBlockEquiv r m y), hF.comp (MeasurableEquiv.measurable _),
    fun c hc y ↦ (lintegral_mono fun u ↦ hc _).trans_eq (by simp), fun ν hν w hw ↦ ?_⟩
  have hw' : Measurable fun y ↦ w ((designBlockEquiv r m).symm y) :=
    hw.comp (MeasurableEquiv.measurable _)
  calc ∫⁻ y, F (designBlockEquiv r m y) * w y ∂Measure.pi (fun _ : Fin m ↦ designLaw ν r)
  _ = ∫⁻ y, F y * w ((designBlockEquiv r m).symm y) ∂designLaw ν (m • r) := by
    rw [← (measurePreserving_designBlockEquiv ν r m).lintegral_comp
      (f := fun y ↦ F y * w ((designBlockEquiv r m).symm y)) (hF.mul hw')]
    simp only [MeasurableEquiv.symm_apply_apply]
  _ = ∫⁻ ω, Z ω * w ((designBlockEquiv r m).symm (tableOfArray (m • r) ω.2)) ∂arrayLaw ρ ν :=
    (lintegral_mul_comp_tableOfArray_arrayLaw ρ ν x₀ hZ hZr hw').symm
  _ = ∫⁻ ω, Z ω * w (initSeg m (blocksOfArray r ω.2)) ∂arrayLaw ρ ν := by
    simp only [initSeg_blocksOfArray]

/-! ### The bet on restarted rounds -/

section RestartBet

variable {σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ)}
  {V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} {m : ℕ} {n : α → ℕ}

omit [Fintype α] in
/-- The bet on `m` rounds restarted on fresh entries within the table of the design `n`
[EVR26, Note 41]: `1/2 + 1/2 * ∏ i < m, V_i` when the `m` rounds read at most `n a` observations
of each source `a`, and `1/2` otherwise, where `V_i` is the payoff of the round of index `i`. -/
noncomputable def restartBet (σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ))
    (V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞) (m : ℕ) (n : α → ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    ℝ≥0∞ :=
  2⁻¹ + 2⁻¹ * {ω | (restartShape σ m ω).2 ≤ n}.indicator
    (fun ω ↦ ∏ i ∈ Finset.range m, V (restartPoint σ i ω)) ω

omit [Fintype α] in
/-- The definition of the bet on the restarted rounds. -/
lemma restartBet_def (σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ))
    (V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞) (m : ℕ) (n : α → ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    restartBet σ V m n ω = 2⁻¹ + 2⁻¹ * {ω | (restartShape σ m ω).2 ≤ n}.indicator
      (fun ω ↦ ∏ i ∈ Finset.range m, V (restartPoint σ i ω)) ω :=
  (rfl)

omit [Fintype α] in
/-- When the `m` rounds fit in the table of `n`, the bet is `1/2 + 1/2 * ∏ i < m, V_i`. -/
lemma restartBet_of_le {ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)} (h : (restartShape σ m ω).2 ≤ n) :
    restartBet σ V m n ω = 2⁻¹ + 2⁻¹ * ∏ i ∈ Finset.range m, V (restartPoint σ i ω) := by
  rw [restartBet_def, Set.indicator_of_mem (s := {ω | (restartShape σ m ω).2 ≤ n}) h]

omit [Fintype α] in
/-- When the `m` rounds do not fit in the table of `n`, the bet is `1/2`. -/
lemma restartBet_of_not_le {ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)} (h : ¬ (restartShape σ m ω).2 ≤ n) :
    restartBet σ V m n ω = 2⁻¹ := by
  rw [restartBet_def, Set.indicator_of_notMem (s := {ω | (restartShape σ m ω).2 ≤ n}) h,
    mul_zero, add_zero]

omit [Fintype α] in
/-- The bet on the restarted rounds is measurable. -/
@[fun_prop]
lemma measurable_restartBet [Finite α] (hσm : Measurable σ) (hVm : Measurable V) :
    Measurable (restartBet σ V m n) := by
  simp_rw [funext (restartBet_def σ V m n)]
  exact measurable_const.add (measurable_const.mul
    ((Finset.measurable_fun_prod _ fun i _ ↦ hVm.comp (measurable_restartPoint hσm i)).indicator
      (measurableSet_restartShape_snd_le hσm m n)))

omit [Fintype α] in
/-- The bet on the restarted rounds within the table of the design `n` is a function of the seeds
and of the first `n a` observations of each source `a`. -/
lemma restartBet_congr (hσ : DependsOnBelow σ σ) (hV : DependsOnBelow σ V)
    (ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧)) (h1 : ω.1 = ω'.1)
    (h2 : ∀ a, ∀ i < n a, ω.2 i a = ω'.2 i a) :
    restartBet σ V m n ω = restartBet σ V m n ω' := by
  -- the points `ω` and `ω'` agree below the shapes that fit in the table of `n`
  have h := (dependsOnBelow_restartShape hσ m).indicator_eq_of_agreeBelow
    (dependsOnBelow_prod_restartPoint hσ hV m) (C := {r | r.2 ≤ n}) fun r hr ↦
      agreeBelow_iff.2 ⟨fun i _ ↦ congrFun h1 i, fun a i hi ↦ h2 a i (hi.trans_le (hr a))⟩
  simp only [Set.mem_ofPred_eq] at h
  rw [restartBet_def, restartBet_def, h]

omit [Fintype α] in
/-- The bet on the restarted rounds is at least `1 / 2`. -/
lemma inv_two_le_restartBet (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) : 2⁻¹ ≤ restartBet σ V m n ω := by
  rw [restartBet_def]
  exact le_self_add

omit [Fintype α] in
/-- If the payoff is at most `B`, the bet on `m` restarted rounds is at most
`1 / 2 + B ^ m / 2`. -/
lemma restartBet_le {B : ℝ≥0∞} (hVB : ∀ ω, V ω ≤ B) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    restartBet σ V m n ω ≤ 2⁻¹ + 2⁻¹ * B ^ m := by
  rw [restartBet_def]
  gcongr
  refine (Set.indicator_le_self' (fun _ _ ↦ bot_le) ω).trans ?_
  calc ∏ i ∈ Finset.range m, V (restartPoint σ i ω)
  _ ≤ ∏ _i ∈ Finset.range m, B := Finset.prod_le_prod fun i _ ↦ hVB _
  _ = B ^ m := by simp

omit [Fintype α] in
/-- **The bet on the restarted rounds is an e-variable.** If the payoff of a round has expectation
at most `1` under the instance `ν`, so has the bet on the restarted rounds. -/
theorem lintegral_restartBet_le_one [Finite α] (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (ν : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (ν a)] (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) (hV : DependsOnBelow σ V)
    (h_null : ∫⁻ ω, V ω ∂arrayLaw ρ ν ≤ 1) (m : ℕ) (n : α → ℕ) :
    ∫⁻ ω, restartBet σ V m n ω ∂arrayLaw ρ ν ≤ 1 := by
  set fit : Set ((ℕ → 𝓤) × (ℕ → α → 𝓧)) := {ω | (restartShape σ m ω).2 ≤ n}
  set W : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞ := fun ω ↦ ∏ i ∈ Finset.range m, V (restartPoint σ i ω)
  have hWm : Measurable (fit.indicator W) :=
    (Finset.measurable_fun_prod _ fun i _ ↦ hVm.comp (measurable_restartPoint hσm i)).indicator
      (measurableSet_restartShape_snd_le hσm m n)
  simp_rw [restartBet_def]
  calc ∫⁻ ω, 2⁻¹ + 2⁻¹ * fit.indicator W ω ∂arrayLaw ρ ν
  _ = 2⁻¹ + 2⁻¹ * ∫⁻ ω, fit.indicator W ω ∂arrayLaw ρ ν := by
    rw [lintegral_add_left measurable_const, lintegral_const_mul _ hWm, lintegral_const,
      measure_univ, mul_one]
  _ ≤ 2⁻¹ + 2⁻¹ * 1 := by
    gcongr
    exact (lintegral_mono fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) ω).trans
      (lintegral_prod_restartPoint_le_one ρ ν hσm hσ hVm hV h_null m)
  _ = 1 := by rw [mul_one, ENNReal.inv_two_add_inv_two]

omit [Fintype α] in
/-- **The expected logarithm of the bet on the restarted rounds.** Let the payoff of a round be
`V ≥ δ > 0`. Under the instance `μ`, the expected logarithm of the bet on `m` restarted rounds
within the table of the design `n` is at least `m` times the expected truncated logarithm of `V`,
minus `log 2` and `m C` times the probability that the rounds do not fit in the table of `n`, with
`C = max |log δ| |c|`. -/
theorem le_eintegral_log_restartBet [Finite α] (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)] (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hVδ : ∀ ω, ENNReal.ofReal δ ≤ V ω) (c : ℝ) (m : ℕ) (n : α → ℕ) :
    ((m * ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ - Real.log 2 -
        m * max |Real.log δ| |c| *
          (arrayLaw ρ μ).real {ω | ¬ (restartShape σ m ω).2 ≤ n} : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (restartBet σ V m n ω) ∂arrayLaw ρ μ := by
  set C := max |Real.log δ| |c|
  set Ls : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ := fun ω ↦
    ∑ i ∈ Finset.range m, truncLog c (V (restartPoint σ i ω))
  set fit : Set ((ℕ → 𝓤) × (ℕ → α → 𝓧)) := {ω | (restartShape σ m ω).2 ≤ n} with hfit_def
  have hfit : MeasurableSet fit := measurableSet_restartShape_snd_le hσm m n
  -- the sum of the truncated logarithms of the payoffs of the `m` rounds: it is bounded by
  -- `m * C`, and its expectation is `m` times that of one round
  have hTm : Measurable fun ω ↦ truncLog c (V ω) := (ENNReal.measurable_truncLog c).comp hVm
  have hLi (i : ℕ) : Integrable (fun ω ↦ truncLog c (V (restartPoint σ i ω))) (arrayLaw ρ μ) :=
    ENNReal.integrable_truncLog_comp hδ (hVm.comp (measurable_restartPoint hσm i)) fun _ ↦ hVδ _
  have hLsC (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) : ‖Ls ω‖ ≤ m * C := by
    calc ‖Ls ω‖ ≤ ∑ i ∈ Finset.range m, ‖truncLog c (V (restartPoint σ i ω))‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, C :=
      Finset.sum_le_sum fun i _ ↦ ENNReal.abs_truncLog_le hδ (hVδ _)
    _ = m * C := by simp
  have hLsi : Integrable Ls (arrayLaw ρ μ) := integrable_finsetSum _ fun i _ ↦ hLi i
  have hLs_int : ∫ ω, Ls ω ∂arrayLaw ρ μ = m * ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ := by
    rw [integral_finsetSum _ fun i _ ↦ hLi i, Finset.sum_congr rfl fun i _ ↦ by
      rw [← integral_map (measurable_restartPoint hσm i).aemeasurable hTm.aestronglyMeasurable,
        map_restartPoint ρ μ hσm hσ i]]
    simp
  -- a lower bound on the logarithm of the bet
  have hlog (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) : ((-Real.log 2 + fit.indicator Ls ω : ℝ) : EReal) ≤
      ENNReal.log (restartBet σ V m n ω) := by
    rw [← ENNReal.log_ofReal_exp, restartBet_def, ← hfit_def]
    refine ENNReal.log_monotone ?_
    rw [Real.exp_add, Real.exp_neg, Real.exp_log two_pos,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
    by_cases hω : ω ∈ fit
    · simp only [Set.indicator_of_mem hω]
      refine le_trans ?_ le_add_self
      gcongr
      rw [ENNReal.ofReal_exp_sum]
      exact Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_exp_truncLog_le
        (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ) (hVδ _)).ne'
    · simp [Set.indicator_of_notMem hω]
  have hint : Integrable (fun ω ↦ -Real.log 2 + fit.indicator Ls ω) (arrayLaw ρ μ) :=
    (integrable_const _).add (hLsi.indicator hfit)
  -- the expectation of the lower bound
  have h_real : m * ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ - Real.log 2 -
      m * C * (arrayLaw ρ μ).real fitᶜ ≤ ∫ ω, -Real.log 2 + fit.indicator Ls ω ∂arrayLaw ρ μ := by
    have h1 : ∫ ω in fitᶜ, Ls ω ∂arrayLaw ρ μ ≤ m * C * (arrayLaw ρ μ).real fitᶜ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ ↦ hLsC ω))
    have h2 := integral_add_compl hfit hLsi
    rw [integral_add (integrable_const _) (hLsi.indicator hfit), integral_indicator hfit,
      integral_const, probReal_univ, one_smul]
    linarith
  calc ((m * ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ - Real.log 2 -
        m * C * (arrayLaw ρ μ).real fitᶜ : ℝ) : EReal)
  _ ≤ ((∫ ω, -Real.log 2 + fit.indicator Ls ω ∂arrayLaw ρ μ : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 h_real
  _ = ∫ᵉ ω, ((-Real.log 2 + fit.indicator Ls ω : ℝ) : EReal) ∂arrayLaw ρ μ :=
    (eintegral_eq_integral hint).symm
  _ ≤ _ := eintegral_mono hlog

/-- **The expected logarithm of the bet, when the restarted rounds fit in the table.** Let a round
read at most `K` observations of each source, and `x a` of the source `a` in expectation under the
instance `μ`, with a payoff `V ≥ δ > 0`. If the design `n` has `n a ≥ m (x a + ε)` for every source
with `x a ≠ 0`, with `ε > 0`, then the expected logarithm of the bet on `m` restarted rounds within
the table of `n` is at least `m` times the expected truncated logarithm of `V`, minus the constant
`log 2 + max |log δ| |c| * (|α| K² / ε²)`, which does not depend on `m`. -/
theorem mul_sub_le_eintegral_log_restartBet (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)] (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) {K : ℕ} (hσK : ∀ ω a, (σ ω).2 a ≤ K) {δ : ℝ}
    (hδ : 0 < δ) (hVδ : ∀ ω, ENNReal.ofReal δ ≤ V ω) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hn : ∀ a, ∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ ≠ 0 →
      m * (∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ + ε) ≤ n a) :
    ((m * ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ - (Real.log 2 + max |Real.log δ| |c| *
        (Fintype.card α * (K : ℝ) ^ 2 / ε ^ 2)) : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (restartBet σ V m n ω) ∂arrayLaw ρ μ := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_)
    (le_eintegral_log_restartBet ρ μ hσm hσ hVm hδ hVδ c m n)
  set p := (arrayLaw ρ μ).real {ω | ¬ (restartShape σ m ω).2 ≤ n}
  set C := max |Real.log δ| |c|
  have h : m * C * p ≤ C * (Fintype.card α * (K : ℝ) ^ 2 / ε ^ 2) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp only [Nat.cast_zero, zero_mul]
      positivity
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    calc m * C * p
    -- Chebyshev's inequality for the restarted rounds
    _ ≤ m * C * (Fintype.card α * (K : ℝ) ^ 2 / (m * ε ^ 2)) := by
      gcongr
      exact measureReal_not_restartShape_snd_le ρ μ hσm hσ hσK hm hε hn
    _ = C * (Fintype.card α * (K : ℝ) ^ 2 / ε ^ 2) := by field_simp
  linarith

end RestartBet

section Wald

variable {σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ)}
  {V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞}

/-- **The design proportional to the mean numbers of observations.** For `ε > 0`, the design
`⌈m (x + ε 𝟙_{supp x})⌉`, with `x a = 𝔼_μ[(σ ω).2 a]` the mean number of observations of the source
`a` in a round, has value at least `m 𝔼_μ[truncLog c V] - log 2 - C`, with a constant `C` that does
not depend on `m`. -/
private lemma sub_le_designValue_proportionalDesign (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hσm : Measurable σ) (hσ : DependsOnBelow σ σ)
    (hVm : Measurable V) (hV : DependsOnBelow σ V) {K : ℕ} (hσK : ∀ ω a, (σ ω).2 a ≤ K)
    (h_null : ∀ ν ∈ Λ, ∫⁻ ω, V ω ∂arrayLaw ρ ν ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hVδ : ∀ ω, ENNReal.ofReal δ ≤ V ω) (c : ℝ) (m : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ((m * ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ - (Real.log 2 + max |Real.log δ| |c| *
        (Fintype.card α * (K : ℝ) ^ 2 / (ε : ℝ) ^ 2)) : ℝ) : EReal) ≤
      designValue μ Λ (proportionalDesign
        (fun a ↦ (∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ).toNNReal) ε m) := by
  set x : α → ℝ≥0 := fun a ↦ (∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ).toNNReal with hx_def
  have hx (a : α) : (x a : ℝ) = ∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ :=
    Real.coe_toNNReal _ (integral_nonneg fun ω ↦ Nat.cast_nonneg _)
  -- the bet on `m` restarted rounds is an e-variable of the table of the design
  refine (mul_sub_le_eintegral_log_restartBet ρ μ hσm hσ hVm hσK hδ hVδ c (NNReal.coe_pos.2 hε)
    (n := proportionalDesign x ε m) fun a ha ↦ ?_).trans
      (eintegral_log_le_designValue ρ μ hΛ (measurable_restartBet hσm hVm) (restartBet_congr hσ hV)
        fun ν hν ↦
          have := hΛ ν hν
          lintegral_restartBet_le_one ρ ν hσm hσ hVm hV (h_null ν hν) m _)
  have hxa : x a ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hx]
    exact ha
  rw [← hx]
  exact_mod_cast le_proportionalDesign (m := m) hxa

/-- **The Wald inequality with a design, for a bounded round** [DS26, Theorem 6.3]. Let
`σ` be the shape and `V ≥ δ > 0` the payoff of a round, both determined by the seeds and the
observations that the round reads, with at most `K` observations of each source. If the payoff
has expectation at most `1` under every instance of `Λ`, then under the instance `μ` the expected
logarithm of the payoff, truncated above at `c`, is at most the growth `G x` of the designs
proportional to the vector `x` of the expected numbers of observations of each source that the
round reads. -/
theorem integral_truncLog_le_designGrowth (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) (hV : DependsOnBelow σ V) {K : ℕ}
    (hσK : ∀ ω a, (σ ω).2 a ≤ K) (h_null : ∀ ν ∈ Λ, ∫⁻ ω, V ω ∂arrayLaw ρ ν ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (hVδ : ∀ ω, ENNReal.ofReal δ ≤ V ω) (c : ℝ) :
    ((∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ : ℝ) : EReal) ≤
      designGrowth μ Λ fun a ↦ (∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ).toNNReal :=
  le_designGrowth_of_forall_sub_le fun _ hε ↦ ⟨_, fun m _ ↦
    sub_le_designValue_proportionalDesign ρ μ hΛ hσm hσ hVm hV hσK h_null hδ hVδ c m hε⟩

/-- **The Wald inequality with a design, for a bounded round, with the rate of the designs**
[DS26, Theorem 6.3]. Under the hypotheses of
`ProbabilityTheory.integral_truncLog_le_designGrowth`, for a nonempty set `Λ` of instances, the
expected logarithm of the payoff under `μ`, truncated above at `c`, is at most the rate of the
designs times the expected number of observations that the round reads. The product is in
`EReal`, with `⊤ * 0 = 0`. -/
theorem integral_truncLog_le_designRate_mul (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hΛne : Λ.Nonempty)
    (hσm : Measurable σ) (hσ : DependsOnBelow σ σ) (hVm : Measurable V)
    (hV : DependsOnBelow σ V) {K : ℕ} (hσK : ∀ ω a, (σ ω).2 a ≤ K)
    (h_null : ∀ ν ∈ Λ, ∫⁻ ω, V ω ∂arrayLaw ρ ν ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hVδ : ∀ ω, ENNReal.ofReal δ ≤ V ω) (c : ℝ) :
    ((∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ : ℝ) : EReal) ≤
      designRate μ Λ * ((∫ ω, ∑ a, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ : ℝ) : EReal) := by
  have h_sum : ∑ a, ((∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ).toNNReal : ℝ) =
      ∫ ω, ∑ a, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ := by
    rw [integral_finsetSum _ fun a _ ↦ integrable_shape_snd_apply hσm fun ω ↦ hσK ω a]
    exact Finset.sum_congr rfl fun a _ ↦
      Real.coe_toNNReal _ (integral_nonneg fun ω ↦ Nat.cast_nonneg _)
  rw [← h_sum]
  exact (integral_truncLog_le_designGrowth ρ μ hΛ hσm hσ hVm hV hσK h_null hδ hVδ c).trans
    (designGrowth_le_designRate_mul hΛne _)

end Wald

end ProbabilityTheory
