/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.Filtration
public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.SequentialLearning.Environments.SeededBandit
public import Mathlib.Algebra.Order.Floor.Div
import LMLExplore.Algebra.Order.Floor.Div
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Stopping
import LMLExplore.Data.ENat.Basic
import LMLExplore.Data.Fintype.BigOperators
import LMLExplore.EValues.BipolarRate.Design.Round
import LMLExplore.EValues.BipolarRate.SparseScales
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The strong converse with a design, for adaptive sampling

Finitely many sources `a : α` produce observations in `𝓧`, and an algorithm chooses adaptively, with
the help of seeds, which source to observe at each round. For an instance `μ` and a set `Λ` of
instances, let `D* = designRate μ Λ` be the rate of the designs, the largest expected logarithm per
observation of an e-variable of a fixed design. This file proves that no adaptive sampling rule
tests `Λ` faster than at the rate `D*`: if `c > D*`, then a function of the first `n` rounds with
values in `[0, 1]` and mean at most `exp (-c n)` under every instance of `Λ` has a mean under `μ`
that tends to `0` as `n → ∞`, uniformly in the function, in the sampling rule, in the seeds and in
the space of the seeds [EVR26, Note 59, Theorem 3].

The statement has three forms. The first is on the table of observations, for functions determined
by the entries below a random shape with at most `n` observations. The second is for the rules that
choose the actions from the seeds and the past, `LMLExplore.Bandits.SeedRule`. The third is for the
algorithms of LML, which draw the actions with Markov kernels, in the environments where a seed is
observed at each round.

Throughout, the laws of the observations are probability measures, under `μ` and under every
instance of `Λ`, except in two statements on independent tables: the choice of the block size,
`exists_forall_bipolarRate_designLaw_lt`, is for σ-finite measures, and the strong converse on
blocks, `exists_forall_eventually_isTest_lintegral_pi_designLaw_le`, is for instances of `Λ` of
measures of mass at most one. The statements on the table that involve the rate `D*` also assume
that `Λ` is nonempty; those for seed rules and for algorithms do not.

## Main statements

* `ProbabilityTheory.exists_isTest_forall_lintegral_pi_designLaw_eq`: let `V` be a test of a set
  `Λ` of instances, determined, as is the measurable random shape `σ`, by the entries of the table
  below `σ`, and let `C` be a set of shapes with at most `m * r a` observations of each source `a`.
  There is a test on `m` independent tables of the design `r`, at the same level, whose mean is
  under every instance the integral of `V` over `{σ ∈ C}`.
* `ProbabilityTheory.exists_forall_bipolarRate_designLaw_lt`: for σ-finite measures, a nonempty `Λ`
  and `D* < c`, there are a number `q > 0` of observations per block and a rate `s`, larger than the
  bipolar rates of the tables of all the designs with at most `q + |α|` observations, with
  `s * (n ⌈/⌉ q) ≤ c * n` for large `n`.
* `ProbabilityTheory.exists_forall_eventually_isTest_lintegral_pi_designLaw_le`: for a nonempty
  `Λ` and `D* < c`, there is a number `q > 0` such that, for every `ε > 0` and all large `n`, every
  test of level `exp (-c n)` on `n ⌈/⌉ q` independent tables of a design with at most `q + |α|`
  observations has mean at most `ε` under `μ`.
* `ProbabilityTheory.eventually_forall_isTest_lintegral_arrayLaw_le`: **the strong converse with a
  design**, for a nonempty `Λ` and the tests determined by the entries of the table below a random
  shape with at most `n` observations, which is measurable and determined by the same entries.
* `LMLExplore.Bandits.SeedRule.eventually_forall_isTest_lintegral_arrayLaw_le`: the strong converse
  for the tests known after `n` rounds of a seed rule.
* `Learning.eventually_forall_lintegral_hist_seededBandit_le`: the strong converse for the functions
  of the history of `n` rounds of an algorithm.

## Implementation notes

A union bound over the possible numbers of observations of each source would not suffice, since the
means of the tests on independent blocks tend to `0` at no given speed. The numbers of observations
`N : α → ℕ` after `n` rounds are therefore rounded to finitely many classes, whose number does not
depend on `n`: with `m = n ⌈/⌉ q` blocks, the class of `N` is the design `N ⌈/⌉ m`, which satisfies
`N ≤ m • (N ⌈/⌉ m)` and has at most `q + |α|` observations (`Nat.sum_ceilDiv_ceilDiv_le`). The class
in the note is `⌈q N a / n⌉`; with the ceiling division by `m` there is one rounding, which is an
operation of Mathlib. On the event of a class `r`, a function of the run is a function of the seeds
and of the table of the design `m • r`, whose mean over the seeds is a test on `m` independent
tables of `r`. The strong converse for independent observations
(`ProbabilityTheory.eventually_forall_isTest_lintegral_le`) applies to each of the classes.

The statements are for functions with values in `[0, 1]`, the randomized tests
`ProbabilityTheory.IsTest`, and not only for events.

The code is adapted from `EValuesResearch/Results/SeveralAnswers/StrongConverse.lean` and
`EValuesResearch/Results/SeveralAnswers/Lemmas.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 59,
  `results/59-several-correct-answers.md`, Lemma 1 and Theorem 3.
-/

public section

open MeasureTheory Filter Learning
open scoped ENNReal

universe u v

/-! ### The strong converse on a table of observations -/

namespace ProbabilityTheory

variable {α 𝓤 𝓧 : Type*} [Fintype α] {m𝓤 : MeasurableSpace 𝓤} {m𝓧 : MeasurableSpace 𝓧}
  {μ : α → Measure 𝓧} {Λ : Set (α → Measure 𝓧)} {c : ℝ} {ε : ℝ≥0∞}

/-- **The part of an adaptive test on a class of shapes is a test on blocks**, part of
[EVR26, Note 59, Lemma 1]. Let `Λ` be a set of instances of probability measures. Let `V` be a test
of level `p` of `Λ` which is determined, as is the measurable random shape `σ`, by the seeds and the
observations below `σ`. Let `C` be a set of shapes with at most `m * r a` observations of each
source `a`. There is a test of level `p` on `m` independent tables of the design `r`, for the laws
of these tables under the instances of `Λ`, whose mean is under every instance `μ` of probability
measures the integral of `V` over the event `{σ ∈ C}`. -/
theorem exists_isTest_forall_lintegral_pi_designLaw_eq (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    {σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ)} (hσm : Measurable σ) (hσ : DependsOnBelow σ σ)
    {V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hV : DependsOnBelow σ V) {p : ℝ≥0∞}
    (hVt : IsTest V (arrayLaw ρ '' Λ) p) {r : α → ℕ} {m : ℕ} {C : Set (ℕ × (α → ℕ))}
    (hC : ∀ s ∈ C, s.2 ≤ m • r) :
    ∃ φ : (Fin m → (Σ a, Fin (r a)) → 𝓧) → ℝ≥0∞,
      IsTest φ (sampleNull ((fun ν ↦ designLaw ν r) '' Λ) m) p ∧
      ∀ μ : α → Measure 𝓧, (∀ a, IsProbabilityMeasure (μ a)) →
        ∫⁻ y, φ y ∂Measure.pi (fun _ : Fin m ↦ designLaw μ r) =
          ∫⁻ ω in {ω | σ ω ∈ C}, V ω ∂arrayLaw ρ μ := by
  have hCm : MeasurableSet {ω | σ ω ∈ C} := hσm (Set.to_countable C).measurableSet
  -- `V` on the event `{σ ∈ C}` is a function of the seeds and of the table of the design `m • r`
  obtain ⟨φ, hφ, hφ1, hφν⟩ := exists_forall_lintegral_mul_pi_designLaw_eq ρ r m
    (hVt.measurable.indicator hCm) fun ω ω' h1 h2 ↦
      hσ.indicator_eq_of_agreeBelow hV fun s hs ↦ agreeBelow_iff.2
        ⟨fun i _ ↦ congrFun h1 i, fun a i hi ↦ h2 a i (hi.trans_le (hC s hs a))⟩
  have hφμ (μ : α → Measure 𝓧) (hμ : ∀ a, IsProbabilityMeasure (μ a)) :
      ∫⁻ y, φ y ∂Measure.pi (fun _ : Fin m ↦ designLaw μ r) =
        ∫⁻ ω in {ω | σ ω ∈ C}, V ω ∂arrayLaw ρ μ := by
    simpa [lintegral_indicator hCm] using hφν μ hμ 1 measurable_one
  refine ⟨φ, ⟨hφ, hφ1 1 fun ω ↦ (Set.indicator_le_self _ V ω).trans (hVt.le_one ω), ?_⟩, hφμ⟩
  intro P hP
  obtain ⟨_, ⟨ν, hν, rfl⟩, rfl⟩ := mem_sampleNull.1 hP
  exact (hφμ ν (hΛ ν hν)).trans_le
    ((setLIntegral_le_lintegral _ _).trans (hVt.lintegral_le _ ⟨ν, hν, rfl⟩))

/-- **A block size and a rate.** Let the measures of the sources be σ-finite, under `μ` and under
the instances of the nonempty set `Λ`, and let `c` be a real number larger than the rate of the
designs. There are a number `q > 0` and a rate `s` such that the tables of every design with at most
`q + |α|` observations have a bipolar rate smaller than `s`, and `s * (n ⌈/⌉ q) ≤ c * n` for all
large `n`. -/
theorem exists_forall_bipolarRate_designLaw_lt [∀ a, SigmaFinite (μ a)] (hΛ0 : Λ.Nonempty)
    (hΛ : ∀ ν ∈ Λ, ∀ a, SigmaFinite (ν a)) (hc : designRate μ Λ < c) :
    ∃ (q : ℕ) (s : ℝ), 0 < q ∧
      (∀ r : α → ℕ, ∑ a, r a ≤ q + Fintype.card α →
        bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) < s) ∧
      ∀ᶠ n : ℕ in atTop, s * (n ⌈/⌉ q : ℕ) ≤ c * n := by
  -- the rate of the designs is a real number `D ≥ 0`
  have h0 := designRate_nonneg μ Λ
  have hD := EReal.coe_toReal (hc.trans (EReal.coe_lt_top _)).ne
    (ne_bot_of_le_ne_bot EReal.zero_ne_bot h0)
  set D := (designRate μ Λ).toReal
  rw [← hD] at h0 hc
  have hD0 : 0 ≤ D := EReal.coe_nonneg.1 h0
  obtain ⟨q, s, hq, hs, hlevel⟩ := LMLExplore.exists_add_mul_lt_and_eventually_mul_ceilDiv_le hD0
    (EReal.coe_lt_coe_iff.1 hc) (Fintype.card α)
  refine ⟨q, s, hq, fun r hr ↦ ?_, hlevel⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [bipolarRate_designLaw_zero μ hΛ0]
    exact_mod_cast (by positivity : 0 ≤ (q + Fintype.card α) * D).trans_lt hs
  refine (bipolarRate_designLaw_le μ hΛ hr0).trans_lt ?_
  rw [← hD, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  refine (mul_le_mul_of_nonneg_right ?_ hD0).trans_lt hs
  exact_mod_cast hr

/-- **The strong converse on blocks, uniform over the designs of bounded size.** Let `μ` be an
instance of probability measures, let `Λ` be a nonempty set of instances of measures of mass at most
one, and let `c` be a real number larger than the rate of the designs. There is a number `q > 0`
such that for every `ε > 0` and all large `n`, every test of level `exp (-c n)` on `n ⌈/⌉ q`
independent tables of a design with at most `q + |α|` observations, for the laws of the tables under
the instances of `Λ`, has mean at most `ε` under `μ`. -/
theorem exists_forall_eventually_isTest_lintegral_pi_designLaw_le
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ0 : Λ.Nonempty)
    (hΛ : ∀ ν ∈ Λ, ∀ a, ν a Set.univ ≤ 1) (hc : designRate μ Λ < c) :
    ∃ q : ℕ, 0 < q ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ r : α → ℕ, ∑ a, r a ≤ q + Fintype.card α →
        ∀ φ : (Fin (n ⌈/⌉ q) → (Σ a, Fin (r a)) → 𝓧) → ℝ≥0∞,
          IsTest φ (sampleNull ((fun ν ↦ designLaw ν r) '' Λ) (n ⌈/⌉ q))
            (ENNReal.ofReal (Real.exp (-(c * n)))) →
          ∫⁻ y, φ y ∂Measure.pi (fun _ : Fin (n ⌈/⌉ q) ↦ designLaw μ r) ≤ ε := by
  obtain ⟨q, s, hq, hs, hlevel⟩ := exists_forall_bipolarRate_designLaw_lt hΛ0
    (fun ν hν a ↦
      have : IsFiniteMeasure (ν a) := ⟨(hΛ ν hν a).trans_lt ENNReal.one_lt_top⟩
      inferInstance) hc
  refine ⟨q, hq, fun ε hε ↦ ?_⟩
  have h : ∀ᶠ n : ℕ in atTop, ∀ r ∈ {r : α → ℕ | ∑ a, r a ≤ q + Fintype.card α},
      ∀ φ : (Fin (n ⌈/⌉ q) → (Σ a, Fin (r a)) → 𝓧) → ℝ≥0∞,
        IsTest φ (sampleNull ((fun ν ↦ designLaw ν r) '' Λ) (n ⌈/⌉ q))
          (ENNReal.ofReal (Real.exp (-(s * (n ⌈/⌉ q : ℕ))))) →
        ∫⁻ y, φ y ∂Measure.pi (fun _ : Fin (n ⌈/⌉ q) ↦ designLaw μ r) ≤ ε := by
    -- there are finitely many such designs
    refine (eventually_all_finite (Fintype.finite_setOf_sum_le _)).2 fun r hr ↦
      (Nat.tendsto_ceilDiv_atTop hq).eventually
        (eventually_forall_isTest_lintegral_le (designLaw μ r) ?_ (hs r hr) hε)
    rintro _ ⟨ν, hν, rfl⟩
    exact designLaw_univ_le_one (hΛ ν hν) r
  filter_upwards [h, hlevel] with n hn hle r hr φ hφ
  exact hn r hr φ (hφ.mono_level (by gcongr))

/-- **The strong converse with a design, on a table of observations** [EVR26, Note 59, Theorem 3].
Let `μ` be an instance of probability measures, let `Λ` be a nonempty set of instances of
probability measures, let `c` be a real number larger than the rate `designRate μ Λ` of the designs,
and let `ε > 0`. For all large `n`, the following holds for every space `𝓤` of seeds and every law
`ρ` of the seeds. Let `σ` be a measurable random shape, with at most `n` observations, and `V` a
test of level `exp (-c n)` of the instances of `Λ`, both determined by the seeds and the
observations below `σ`. Then `V` has mean at most `ε` under `μ`. -/
theorem eventually_forall_isTest_lintegral_arrayLaw_le [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ0 : Λ.Nonempty) (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (hc : designRate μ Λ < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (𝓤 : Type u) [MeasurableSpace 𝓤] (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
      (σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ)) (V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞),
      Measurable σ → DependsOnBelow σ σ → (∀ ω, ∑ a, (σ ω).2 a ≤ n) → DependsOnBelow σ V →
      IsTest V (arrayLaw ρ '' Λ) (ENNReal.ofReal (Real.exp (-(c * n)))) →
        ∫⁻ ω, V ω ∂arrayLaw ρ μ ≤ ε := by
  obtain ⟨q, hq, hblocks⟩ := exists_forall_eventually_isTest_lintegral_pi_designLaw_le hΛ0
    (fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) hc
  -- the finite set `T` of the classes of designs
  set T : Finset (α → ℕ) := (Fintype.finite_setOf_sum_le (q + Fintype.card α)).toFinset
  have hT {r : α → ℕ} : r ∈ T ↔ ∑ a, r a ≤ q + Fintype.card α := by simp [T]
  have hT0 : (T.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, hT.2 (by simp)⟩).ne'
  filter_upwards [hblocks (ε / T.card) (ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)),
    (Nat.tendsto_ceilDiv_atTop hq).eventually_gt_atTop 0] with n hn hm 𝓤 _ ρ _ σ V hσm hσ hσn hV hVt
  set m := n ⌈/⌉ q
  calc ∫⁻ ω, V ω ∂arrayLaw ρ μ
  _ = ∑ r ∈ T, ∫⁻ ω in (fun ω ↦ (σ ω).2 ⌈/⌉ m) ⁻¹' {r}, V ω ∂arrayLaw ρ μ := by
    have hTω (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) : (σ ω).2 ⌈/⌉ m ∈ T :=
      hT.2 (Nat.sum_ceilDiv_ceilDiv_le hq (hσn ω))
    rw [sum_setLIntegral_preimage_singleton T fun r _ ↦
        hσm (Set.to_countable {s | s.2 ⌈/⌉ m = r}).measurableSet,
      Set.preimage_eq_univ_iff.2 (Set.range_subset_iff.2 hTω), setLIntegral_univ]
  _ ≤ ∑ r ∈ T, ε / T.card := by
    -- the part of a class `r` is the mean of a test on `m` independent tables of `r`
    refine Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨φ, hφ, hφμ⟩ := exists_isTest_forall_lintegral_pi_designLaw_eq ρ hΛ hσm hσ hV hVt
      (r := r) (m := m) (C := {s | s.2 ⌈/⌉ m = r}) fun s hs ↦ hs ▸ le_smul_ceilDiv hm
    exact (hφμ μ inferInstance).symm.trans_le (hn r (hT.1 hr) φ hφ)
  _ = ε := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_div_cancel hT0 (ENNReal.natCast_ne_top _)]

end ProbabilityTheory

open ProbabilityTheory

/-! ### The strong converse for seed rules and for algorithms -/

namespace LMLExplore.Bandits.SeedRule

variable {α 𝓧 : Type*} [Fintype α] [DecidableEq α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {m𝓧 : MeasurableSpace 𝓧} {μ : α → Measure 𝓧}
  {Λ : Set (α → Measure 𝓧)} {c : ℝ} {ε : ℝ≥0∞}

/-- **The strong converse with a design, for seed rules** [EVR26, Note 59, Theorem 3]. Let `μ` be an
instance of probability measures, let `Λ` be a set of instances of probability measures, let `c` be
a real number larger than the rate `designRate μ Λ` of the designs, and let `ε > 0`. For all large
`n`, for every space `𝓤` of seeds, every law `ρ` of the seeds, every space `𝓢` of observations and
every seed rule `R`, a test `V` of level `exp (-c n)` of the instances of `Λ` which is known after
`n` rounds of `R`, that is, measurable with respect to `R.runFiltration n`, has mean at most `ε`
under `μ`. -/
theorem eventually_forall_isTest_lintegral_arrayLaw_le [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hc : designRate μ Λ < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (𝓤 : Type u) (𝓢 : Type v) [MeasurableSpace 𝓤] [MeasurableSpace 𝓢]
      (ρ : Measure 𝓤) [IsProbabilityMeasure ρ] (R : SeedRule 𝓤 𝓢 α 𝓧)
      (V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞), Measurable[R.runFiltration n] V →
      IsTest V (arrayLaw ρ '' Λ) (ENNReal.ofReal (Real.exp (-(c * n)))) →
        ∫⁻ ω, V ω ∂arrayLaw ρ μ ≤ ε := by
  rcases isEmpty_or_nonempty α with hE | _
  · -- a seed rule chooses an action
    refine .of_forall fun n 𝓤 𝓢 _ _ ρ _ R ↦ ?_
    obtain ⟨u⟩ : Nonempty 𝓤 := ρ.nonempty_of_neZero
    exact (hE.false (R.draw 0 (default, u)).2).elim
  have hΛ0 := nonempty_of_designRate_ne_top (hc.trans (EReal.coe_lt_top _)).ne
  filter_upwards [ProbabilityTheory.eventually_forall_isTest_lintegral_arrayLaw_le.{u} hΛ0 hΛ hc hε]
    with n hn 𝓤 𝓢 _ _ ρ _ R V hV hVt
  -- the shape of the first `n` rounds
  have hτ := isStoppingTime_const R.runFiltration n
  refine hn 𝓤 ρ (R.stoppedShape (fun _ ↦ n) n) V (R.measurable_stoppedShape measurable_const n)
    (hτ.dependsOnBelow_stoppedShape n) (fun ω ↦ ?_) ?_ hVt
  · rw [R.sum_stoppedShape_snd, min_self, WithTop.untopA_natCast]
  · simpa using hτ.dependsOnBelow_indicator (by rwa [IsStoppingTime.measurableSpace_const]) n

end LMLExplore.Bandits.SeedRule

namespace Learning

variable {α 𝓧 : Type*} [Fintype α] {mα : MeasurableSpace α} [StandardBorelSpace α]
  {m𝓧 : MeasurableSpace 𝓧} {κ : Kernel α 𝓧} {Λ : Set (Kernel α 𝓧)} {c : ℝ} {ε : ℝ≥0∞}

/-- **The strong converse with a design, for algorithms** [EVR26, Note 59, Theorem 3]. Let the
Markov kernel `κ` be the instance, let `Λ` be a set of Markov kernels, let `c` be a real number
larger than the rate `designRate κ Λ` of the designs, and let `ε > 0`. For all large `n`, for every
space `𝓢` of seeds, every law `π` of the seeds, every algorithm `alg` and every measurable function
`f` of the history of `n` rounds with values in `[0, 1]`, if the mean of `f` is at most `exp (-c n)`
under every instance of `Λ`, then it is at most `ε` under `κ`. The means are for the canonical
trajectory of the algorithm in the environment `Environment.seededBandit π ν`, which draws a seed
with law `π` before each action. -/
theorem eventually_forall_lintegral_hist_seededBandit_le [IsMarkovKernel κ]
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (hc : designRate (fun a ↦ κ a) ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ) < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (𝓢 : Type v) [MeasurableSpace 𝓢] (π : Measure 𝓢)
      [IsProbabilityMeasure π] (alg : Algorithm 𝓢 α 𝓧) (f : Hist 𝓢 α 𝓧 n → ℝ≥0∞),
      Measurable f → (∀ h, f h ≤ 1) →
      (∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ →
        ∫⁻ ω, f (IT.hist n ω) ∂trajMeasure alg (Environment.seededBandit π ν) ≤
          ENNReal.ofReal (Real.exp (-(c * n)))) →
      ∫⁻ ω, f (IT.hist n ω) ∂trajMeasure alg (Environment.seededBandit π κ) ≤ ε := by
  classical
  filter_upwards [LMLExplore.Bandits.SeedRule.eventually_forall_isTest_lintegral_arrayLaw_le.{v, v}
    (Kernel.isProbabilityMeasure_of_mem_image hΛ) hc hε] with n hn 𝓢 _ π _ alg f hf hf1 hfΛ
  obtain ⟨s⟩ : Nonempty 𝓢 := π.nonempty_of_neZero
  have : Nonempty α := nonempty_of_isProbabilityMeasure (alg.policyZero s)
  set R := alg.seedRule
  -- the history has the same law in the array model
  have hlaw (ν : Kernel α 𝓧) [IsMarkovKernel ν] :
      ∫⁻ ω, f (IT.hist n ω) ∂trajMeasure alg (Environment.seededBandit π ν) =
        ∫⁻ ω, f (R.hist ω n) ∂arrayLaw (π.prod volume) ν := by
    have h := (alg.represents_seedRule π).isAlgEnvSeq ν
    rw [← lintegral_map hf (IT.measurable_hist n), ← h.map_history n,
      lintegral_map hf (h.measurable_history n)]
    simp only [← LMLExplore.Bandits.SeedRule.hist_eq_history, R]
  rw [hlaw κ]
  refine hn _ _ (π.prod volume) R (fun ω ↦ f (R.hist ω n))
    (hf.comp (R.measurable_hist_runFiltration le_rfl)) ⟨by fun_prop, fun _ ↦ hf1 _, ?_⟩
  rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
  have := hΛ ν hν
  exact (hlaw ν).symm.trans_le (hfΛ ν hν)

end Learning
