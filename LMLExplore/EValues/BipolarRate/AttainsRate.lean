/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Data.EReal.Basic
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.BipolarRate.AlmostSure
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.FamilyBet
import LMLExplore.EValues.BipolarRate.OffsetBlockBet
import LMLExplore.EValues.BipolarRate.StoppingTime
import LMLExplore.EValues.BipolarRate.TimeMixture
import LMLExplore.EValues.EProcess.LevelStoppingTime
import LMLExplore.EValues.EVariable
import LMLExplore.EValues.Null.PrefixBet
import LMLExplore.EValues.TestBet
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.DominatedConvergence
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.Process.LevelCrossing
import LMLExplore.Probability.ProductMeasure.Blocks
import LMLExplore.Topology.Instances.EReal.Lemmas
import Mathlib.Algebra.Order.Floor.Semifield
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner

/-!
# The classes of alternatives on which one e-process attains the bipolar rate

Let `S₁` be a set of probability measures on a measurable space `𝓧` (the null) and `𝒬` a set of
measures on `𝓧` (a class of alternatives). The observations are the coordinates of `ℕ → 𝓧`, with
the i.i.d. laws `Measure.infinitePi fun _ ↦ Q` and the filtration `Filtration.piLT`, whose time
`n` has seen `n` observations. A process `E` *attains the rate* on `𝒬` if `(1/n) log (E n)` tends
to the bipolar rate `bipolarRate Q S₁` almost surely under the i.i.d. law of every probability
measure `Q ∈ 𝒬` (`ProbabilityTheory.AttainsBipolarRate`). No e-process for the i.i.d. null grows
faster at any alternative (`ProbabilityTheory.IsEProcess.ae_limsup_log_div_le_bipolarRate`).

On any measurable space, these classes are characterized by countable families of block bets
[DS26, Proposition 5.2], by the growth of one e-process in expectation [Ram26, Theorem 3.23], or
by events of finitely many observations, as in condition (i) of [Ram26, Theorem 3.23]. The
following are equivalent:

1. some e-process for the i.i.d. null, in the filtration `Filtration.piLT`, attains the rate on
   `𝒬`;
2. some `n`-sample e-variables `M n`, `n ≥ 1`, evaluated at the first `n` observations, have
   `bipolarRate Q S₁ ≤ liminf (1/n) log (M n)` almost surely under the i.i.d. law of every
   probability measure `Q ∈ 𝒬`;
3. countably many bounded measurable functions `g i` of blocks of `len i ≥ 1` observations, with
   `exp (g i)` an e-variable for the `len i`-sample null, have
   `⨆ i, (∫ g i ∂Q ^ len i) / len i = bipolarRate Q S₁` for every probability measure `Q ∈ 𝒬`;
4. some e-process for the i.i.d. null, at least `1/2` and finite everywhere, attains the rate on
   `𝒬` and has `(1/n) 𝔼[log (E n)]` tending to `bipolarRate Q S₁` under the i.i.d. law of every
   probability measure `Q ∈ 𝒬`;
5. some e-process for the i.i.d. null has `bipolarRate Q S₁ ≤ liminf (1/n) 𝔼[log (E n)]` under
   the i.i.d. law of every probability measure `Q ∈ 𝒬`;
6. countably many measurable events `A i` of `len i ≥ 1` observations, of probability at most
   `a i` under the `len i`-fold product of every member of `S₁`, have
   `⨆ i, klBer (max (Q ^ len i (A i)) (a i)) (a i) / len i = bipolarRate Q S₁` for every
   probability measure `Q ∈ 𝒬`, condition (i) of [Ram26, Theorem 3.23].

The value at time `n` of an e-process is an `n`-sample e-variable, which gives `1 → 2`. From `2`
to `3`, the bets `log (1/2 + min (M n) (exp (n ^ 2)) / 2)` of `n` observations are bounded and the
logarithms of e-variables, and Fatou's lemma turns the almost sure growth of `M n` into the growth
of their means. From `3` to `1`, a family with only `bipolarRate Q S₁ ≤ ⨆ i, …` (the other
inequality holds for every such family, `ProbabilityTheory.integral_div_le_bipolarRate`) gives one
e-process for the i.i.d. null, nondecreasing in time, whose supremum over time is an e-variable for
the i.i.d. null, and which grows at the rate of every probability measure `Q ∈ 𝒬`, almost surely
and in expectation. The domination by an s-finite measure in
`ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_bipolarRate`, which is derived from this
construction, serves only to build such a family
(`ProbabilityTheory.exists_iSup_integral_div_eq_bipolarRate`). Every countable class is one on which
the rate is attained, with no countable generation and no dominating measure.

From `3` to `4`, the cash-hedged mixture of the offset block bets `exp (g i)`
(`ProbabilityTheory.expBlockMixture`, [Ram26, Lemma 3.22]) is at least `1/2`, finite everywhere,
and grows at the rate almost surely and in expectation. From `5` to `3`, the truncated logarithms
of the mixtures `(1 + E n) / 2` are bounded block bets whose means reach the growth of `E` in
expectation (`ProbabilityTheory.IsEProcess.exists_liminf_eintegral_log_div_le_iSup_integral_div`).

The tests that threshold the e-process built from a family are at the rate too [EVR26, Notes 13
and 55]. The first time `τ α` at which it reaches `α⁻¹` is a sequential test of level `α`, and for
every probability measure `Q ∈ 𝒬`, under the i.i.d. law of `Q`, `τ α / log (1/α)` tends to
`1 / bipolarRate Q S₁` as `α → 0`, almost surely and in expectation: no sequential test of level
`α` makes fewer than `log (1/α) / bipolarRate Q S₁` observations in expectation
(`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`), so these tests are
first-order optimal at every alternative of the class at once.

Since `bipolarRate Q S₁ ≤ klInf Q S₁` (`ProbabilityTheory.bipolarRate_le_klInf`) and no e-process
for the i.i.d. null grows faster than the bipolar rate, one e-process has `(1/n) log (E n)` tending
to the smallest relative entropy `klInf Q S₁` from `Q` to the null at every probability measure
`Q ∈ 𝒬` exactly when the two rates agree on `𝒬` and the bipolar rate is attained on `𝒬` [Ram26,
Corollary 3.26]; such an e-process can then be chosen with `(1/n) 𝔼[log (E n)] → klInf Q S₁` too.

## Main definitions

* `ProbabilityTheory.AttainsBipolarRate E S₁ 𝒬`: the process `E` attains the bipolar rate of the
  null `S₁` on the class `𝒬`; `ProbabilityTheory.attainsBipolarRate_iff` unfolds it, and
  `ProbabilityTheory.AttainsBipolarRate.mono` passes it to smaller classes.

## Main statements

* `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup`: one nondecreasing
  e-process for the i.i.d. null grows at the bipolar rate, almost surely and in expectation, at
  every alternative of a class on which a countable family of block bets determines the rate.
* `ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup`: the tests of that
  e-process have `τ α / log (1/α) → 1 / bipolarRate Q S₁`, almost surely and in expectation, at
  every alternative `Q` of the class.
* `ProbabilityTheory.klBer_max_div_le_bipolarRate`: under a null of measures of mass at most `1`,
  a measurable event `A` of `m` observations has
  `klBer (max (Q ^ m (A)) a) a / m ≤ bipolarRate Q S₁` for every probability measure `Q` and every
  level `a` bounding its probability under the null [Ram26, (3.8)].
* `ProbabilityTheory.exists_attainsBipolarRate_tfae`: the six equivalent conditions; the last
  three are conditions (iii), (iv) and (i) of [Ram26, Theorem 3.23].
* `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_countable`: one e-process attains the
  rate on every countable class, the time mixture of the numeraires against a prior with an atom
  at each of its probability measures
  (`ProbabilityTheory.ae_tendsto_log_timeMixture_numeraire_sum_dirac_div_bipolarRate`).
* `ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_klInf_tfae`: one e-process for the
  i.i.d. null has `(1/n) log (E n) → klInf Q S₁` almost surely at every alternative of `𝒬`, or
  almost surely and in expectation, exactly when `bipolarRate Q S₁ = klInf Q S₁` on `𝒬` and some
  e-process attains the bipolar rate on `𝒬` [Ram26, Corollary 3.26].

## Implementation notes

The e-process built from a family is the time mixture `ProbabilityTheory.timeMixture` of the bets
of `n` observations of the family (`ProbabilityTheory.familyBet`, in
`LMLExplore.EValues.BipolarRate.FamilyBet`): at `n` observations, the mixture over `i`, with
weights `2⁻¹ ^ (i + 1)`, of the products of `exp (g i)` over the `n / len i` complete blocks of
`len i` observations. These bets are `n`-sample e-variables, as products of e-variables over
disjoint blocks (`ProbabilityTheory.isEVar_seqBlockProd`), and by the strong law of large numbers
along the blocks (`ProbabilityTheory.strong_law_ae_seqBlock_nat_div`) they grow almost surely at
least at the rate `(∫ g i ∂Q ^ len i) / len i` of each member. The time mixture keeps their growth
(`ProbabilityTheory.ae_tendsto_log_timeMixture_div_bipolarRate`), which gives `3 → 2 → 1` with one
construction. The members of no observation (`len i = 0`) are allowed in the construction, with
the value `0` (division by zero); their bets are constants.

The event form `6` uses the one-sided binary relative entropy `klBer (max q a) a`, which is the
binary relative entropy `kl(q, a)` when `a ≤ q` and `0` otherwise. From `6` to `3`, each event
gives countably many binary bets whose means approach it
(`ProbabilityTheory.exists_isEVar_klBer_max_le_iSup_integral`), and no event exceeds the rate
(`ProbabilityTheory.klBer_max_div_le_bipolarRate`). From `1` to `6`, the events
`{exp (n r) ≤ E n}`, `r ∈ ℚ`, have probability at most `exp (-n r)` under the null and tend to be
sure under `Q` for `r` below the rate, and `kl(q, a) ≥ q log (1 / a) - log 2`. [Ram26] states `6`
with the worst-case null probabilities of the events as their levels; here the levels are any
bounds on these probabilities. This part is adapted from
`Ramdas2026Complete/Ram2026/BoundedBet.lean` and `Ramdas2026Complete/Ram2026/Theorem3_23.lean` in
the paper project `RemyDegenne/Ramdas2026Complete` (commit `14042ee`), rewritten on the API of
LMLExplore.

The tests of `ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup`
threshold the same time mixture. Their limits take each bound from a general result, except the
last one: for `0 < c < bipolarRate Q S₁`, some member `g i` has `c * len i < ∫ g i ∂Q ^ len i`;
truncated from above at a level where its mean loses little
(`MeasureTheory.Integrable.tendsto_integral_min`), it gives a random walk on the blocks with
increments bounded above, which the time mixture follows up to `δ` per block and a constant, and
Wald's bound on first passage times (`ProbabilityTheory.lintegral_hittingAfter_sum_seqBlock_le`)
gives `limsup 𝔼[τ α] / log (1/α) ≤ 1 / c`. The truncation lets the members of the family be
integrable at the alternatives rather than bounded. The proof follows the proof of the tests for
the dominated alternatives in `EValuesResearch/Results/UniversalTests.lean` (commit `83205cb`) in
the paper project, with the time mixture in place of the mixture over the numbers of blocks there;
the tests for the dominated alternatives,
`ProbabilityTheory.exists_isEProcess_tendsto_hittingAfter_div_log`, are its case of the class of
the probability measures dominated by an s-finite measure.

The limits in time are in `EReal`. The class `𝒬` is a set of measures; the conditions bear on its
probability measures only. The statements, and the proof of `2 → 3`, are adapted from
`EValuesResearch/Results/UndominatedClasses.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore; there the e-process from a
family is the mixture of block bets of `EValuesResearch/Results/UniversalTests.lean`, and here it
is the time mixture.

[Ram26, Corollary 3.26] states the last condition of
`ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_klInf_tfae` with a countable family of
bets recovering the rate, which `ProbabilityTheory.exists_attainsBipolarRate_tfae` shows
equivalent to attaining the bipolar rate.
`ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_klInf_tfae` and its proof are adapted from
`Ramdas2026Complete/Ram2026/Corollary3_26.lean` (commit `14042ee`) in the paper project
`RemyDegenne/Ramdas2026Complete`, rewritten on the API of this file. Conditions `4` and `5` of
`ProbabilityTheory.exists_attainsBipolarRate_tfae` and the steps `3 → 4` and `5 → 3` are adapted
from `theorem_3_23` and `lemma_3_22` of `Ramdas2026Complete/Ram2026/Theorem3_23.lean` and
`Ramdas2026Complete/Ram2026/Lemma3_22.lean` (commit `9770e47`) in the same project, with the
bounded bets in the logarithmic form of condition `3`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 13, *One e-process at the bipolar rate for every dominated
  alternative*, and Note 55, *Classes that are not dominated: attaining the rate and `D*` with one
  procedure*, Proposition 1.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter LMLExplore
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- **Attaining the bipolar rate on a class** [DS26, Definition 5.1]. The process `E`,
indexed by the time `n` and the sequence `ω` of observations, attains the bipolar rate of the null
`S₁` on the class `𝒬` if, for every probability measure `Q ∈ 𝒬`, almost surely under the i.i.d.
law of `Q`, `(1/n) log (E n ω)` tends to `bipolarRate Q S₁`. The notes ask it of e-processes for
the i.i.d. null in the filtration `Filtration.piLT` of the observations; that condition is stated
separately. -/
structure AttainsBipolarRate (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (S₁ 𝒬 : Set (Measure 𝓧)) : Prop where
  /-- Under the i.i.d. law of every probability measure `Q ∈ 𝒬`, `(1/n) log (E n)` tends to the
  bipolar rate `bipolarRate Q S₁` almost surely. -/
  ae_tendsto (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hQ : Q ∈ 𝒬) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop (𝓝 (bipolarRate Q S₁))

section AttainsBipolarRate

variable {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} {𝒬 𝒬' : Set (Measure 𝓧)}

/-- A process attains the bipolar rate on a class if and only if, for every probability measure
`Q` of the class, `(1/n) log (E n)` tends to `bipolarRate Q S₁` almost surely under the i.i.d. law
of `Q`. -/
theorem attainsBipolarRate_iff : AttainsBipolarRate E S₁ 𝒬 ↔
    ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
        Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop (𝓝 (bipolarRate Q S₁)) :=
  ⟨fun h ↦ h.ae_tendsto, fun h ↦ ⟨h⟩⟩

/-- A process that attains the bipolar rate on a class attains it on every smaller class. -/
theorem AttainsBipolarRate.mono (h : AttainsBipolarRate E S₁ 𝒬) (h𝒬 : 𝒬' ⊆ 𝒬) :
    AttainsBipolarRate E S₁ 𝒬' :=
  ⟨fun Q _ hQ ↦ h.ae_tendsto Q (h𝒬 hQ)⟩

end AttainsBipolarRate

/-! ### The growth in expectation of the bets of a family of block bets -/

variable {len : ℕ → ℕ} {g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ}

/-- **Growth in expectation of the time mixture of the bets of the family.** Under the i.i.d. law
of `Q`, `(1/n)` times the expected logarithm of the time mixture of the bets of the family at time
`n` has `liminf` at least the normalized mean `(∫ g i ∂Q ^ len i) / len i` of each member of the
family. At time `n ≠ 0` the time mixture is at least `coverWeight n` times the bet of `n`
observations, whose logarithm is at least the sum of `g i` over the `n / len i` blocks minus a
constant. -/
private lemma le_liminf_eintegral_log_timeMixture_familyBet (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (i : ℕ)
    (hint : Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q)) :
    (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (timeMixture (familyBet len g) n ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop := by
  set m := len i
  set μ := ∫ x, g i x ∂Measure.pi (fun _ : Fin m ↦ Q)
  have hbint (j : ℕ) : Integrable (fun ω ↦ g i (seqBlock m j ω))
      (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    (measurePreserving_seqBlock (fun _ ↦ Q) m j).integrable_comp_of_integrable hint
  set r : ℕ → ℝ := fun n ↦
    Real.log (coverWeight n) + (((n / m : ℕ) : ℝ) * μ - (i + 1) * Real.log 2)
  -- the expected logarithm at time `n ≠ 0` is at least `r n`
  have hle (n : ℕ) (hn : n ≠ 0) : (r n : EReal) ≤
      ∫ᵉ ω, ENNReal.log (timeMixture (familyBet len g) n ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
    have hpt (ω : ℕ → 𝓧) : ((Real.log (coverWeight n) +
        (∑ j ∈ Finset.range (n / m), g i (seqBlock m j ω) - (i + 1) * Real.log 2) : ℝ) : EReal) ≤
          ENNReal.log (timeMixture (familyBet len g) n ω) := by
      have hcw : Real.log (coverWeight n) = -Real.log ((n : ℝ) * (n + 1)) := by
        rw [coverWeight_def, one_div, Real.log_inv]
      rw [hcw, neg_add_eq_sub, EReal.coe_sub]
      exact EReal.sub_le_of_le_add
        ((le_log_familyBet i n ω).trans (log_le_log_timeMixture_add _ hn ω))
    have hsum : Integrable (fun ω ↦ ∑ j ∈ Finset.range (n / m), g i (seqBlock m j ω))
        (Measure.infinitePi fun _ : ℕ ↦ Q) := integrable_finsetSum _ fun j _ ↦ hbint j
    have hsub : Integrable
        (fun ω ↦ ∑ j ∈ Finset.range (n / m), g i (seqBlock m j ω) - (i + 1) * Real.log 2)
        (Measure.infinitePi fun _ : ℕ ↦ Q) := hsum.sub (integrable_const _)
    have hadd : Integrable (fun ω ↦ Real.log (coverWeight n) +
        (∑ j ∈ Finset.range (n / m), g i (seqBlock m j ω) - (i + 1) * Real.log 2))
        (Measure.infinitePi fun _ : ℕ ↦ Q) := (integrable_const _).add hsub
    calc (r n : EReal)
    _ = ∫ᵉ ω, ((Real.log (coverWeight n) +
        (∑ j ∈ Finset.range (n / m), g i (seqBlock m j ω) - (i + 1) * Real.log 2) : ℝ) : EReal)
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
      rw [eintegral_eq_integral hadd,
        integral_add (integrable_const _) hsub,
        integral_sub hsum (integrable_const _), integral_finsetSum _ fun j _ ↦ hbint j]
      simp only [integral_comp_seqBlock (fun _ ↦ Q) m _ hint.aestronglyMeasurable,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const, probReal_univ,
        one_smul, r, μ]
    _ ≤ _ := eintegral_mono hpt
  -- `r n / n` tends to `μ / m`
  have hlim : Tendsto (fun n : ℕ ↦ r n / n) atTop (𝓝 (μ / m)) := by
    have h := tendsto_log_coverWeight_div_atTop.add
      (((LMLExplore.tendsto_nat_div_div_atTop (m := m)).mul_const μ).sub
        (tendsto_const_div_atTop_nhds_zero_nat ((i + 1) * Real.log 2)))
    rw [zero_add, sub_zero, ← div_eq_inv_mul] at h
    refine h.congr fun n ↦ ?_
    simp only [r, add_div, sub_div, div_mul_eq_mul_div]
  exact EReal.le_liminf_div_natCast_of_le hlim ((eventually_ne_atTop 0).mono hle)

/-- **Growth of the time mixture of the bets of the family, almost surely.** If the members of the
family are integrable under the products of `Q` and the supremum of their normalized means is at
least the bipolar rate of `Q`, then almost surely under the i.i.d. law of `Q`, `(1/n) log` of the
time mixture tends to the bipolar rate: the time mixture keeps the growth of the bets
(`ProbabilityTheory.ae_tendsto_log_timeMixture_div_bipolarRate`). -/
private lemma ae_tendsto_log_timeMixture_familyBet_div (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hge : ∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i)))
    (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hgi : ∀ i, Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q))
    (hsup : bipolarRate Q S₁ ≤
      ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ENNReal.log (timeMixture (familyBet len g) n ω) / (n : EReal)) atTop
        (𝓝 (bipolarRate Q S₁)) := by
  refine ae_tendsto_log_timeMixture_div_bipolarRate Q hS₁ (isEVar_familyBet hS₁ hge) ?_
  filter_upwards [ae_all_iff.2 fun i ↦ ae_le_liminf_log_familyBet Q i (hgi i)] with ω hω
  exact hsup.trans (iSup_le hω)

/-! ### One e-process from a family of block bets -/

/-- **One e-process at the bipolar rate from a family of block bets** [DS26, Proposition 5.2, last
sentence; Theorem 5.7]. Let `S₁` be a null of probability measures on any measurable space, and
`g i` functions of blocks of `len i` observations, with `exp (g i)` an e-variable for the
`len i`-sample null, such that for every probability measure `Q` of a class `𝒬`, each `g i` is
integrable under `Q ^ len i` and `bipolarRate Q S₁ ≤ ⨆ i, (∫ g i ∂Q ^ len i) / len i`. There is one
e-process `E` for the i.i.d. null, in the filtration `Filtration.piLT` of the observations and
nondecreasing in time, such that:

* its supremum `⨆ n, E n` over time is an e-variable for the i.i.d. null;
* `E` attains the bipolar rate on `𝒬`: for every probability measure `Q ∈ 𝒬`, under the i.i.d.
  law of `Q`, `(1/n) log (E n)` tends to `bipolarRate Q S₁` almost surely;
* and so does `(1/n) 𝔼[log (E n)]`, for every probability measure `Q ∈ 𝒬`.

The other inequality, `(∫ g i ∂Q ^ len i) / len i ≤ bipolarRate Q S₁`, holds for every member with
`len i ≥ 1` (`ProbabilityTheory.integral_div_le_bipolarRate`). Bounded measurable members, as in
`ProbabilityTheory.exists_attainsBipolarRate_tfae`, are integrable. A member of no observation has
the value `0` here (division by zero). -/
theorem exists_isEProcess_attainsBipolarRate_of_le_iSup
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {𝒬 : Set (Measure 𝓧)}
    (hge : ∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i)))
    (hgi : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∀ i, Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q))
    (hsup : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      bipolarRate Q S₁ ≤
        ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal)) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧ Monotone E ∧
      IsEVar (fun ω ↦ ⨆ n, E n ω) (iidNull S₁) ∧ AttainsBipolarRate E S₁ 𝒬 ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        Tendsto (fun n : ℕ ↦
            (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal))
          atTop (𝓝 (bipolarRate Q S₁)) := by
  have hG := isEVar_familyBet hS₁ hge
  have hE := isEProcess_timeMixture hG
  refine ⟨timeMixture (familyBet len g), hE, monotone_timeMixture _, isEVar_iSup_timeMixture hG,
    ⟨fun Q _ hQ ↦ ae_tendsto_log_timeMixture_familyBet_div hS₁ hge Q (hgi Q hQ) (hsup Q hQ)⟩,
    fun Q _ hQ ↦ ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le ((hsup Q hQ).trans (iSup_le fun i ↦
    le_liminf_eintegral_log_timeMixture_familyBet Q i (hgi Q hQ i)))
    (hE.limsup_eintegral_log_div_le_bipolarRate Q hS₁)

/-! ### The tests at the rate -/

/-- At `n = k * m` observations, `k ≥ 1` blocks of `m ≥ 1` observations, the logarithm
`log (n (n + 1))` of the inverse of the weight of the time mixture is at most
`δ k + 2 log m + 2 δ + 2 log (2 / δ)`, for every `δ > 0`. -/
private lemma log_natCast_mul_add_one_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : 1 ≤ k) :
    Real.log (((k * m : ℕ) : ℝ) * ((k * m : ℕ) + 1)) ≤
      δ * k + (2 * Real.log m + (2 * δ + 2 * Real.log (2 / δ))) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm : (0 : ℝ) < k * m := by positivity
  push_cast
  -- both factors `k m` and `k m + 1` are at most `(k + 1) m`
  have h1 : Real.log (k * m) ≤ Real.log (k + 1) + Real.log m := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log hkm (by nlinarith)
  have h2 : Real.log (k * m + 1) ≤ Real.log (k + 1) + Real.log m := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  -- `log (k + 1) ≤ δ (k + 1) / 2 - 1 + log (2 / δ)`, from `log x ≤ x - 1`
  have h3 : Real.log (k + 1) ≤ δ * (k + 1) / 2 - 1 + Real.log (2 / δ) := by
    have hB : Real.log (k + 1) = Real.log (δ * (k + 1) / 2) + Real.log (2 / δ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [hB]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < δ * (k + 1) / 2)]
  rw [Real.log_mul hkm.ne' (by positivity)]
  linarith

/-- **The pathwise bound on the time of the tests.** Let `g i` be a member of the family on
`len i ≥ 1` observations, `δ > 0`, `v` a function of `len i` observations with `v ≤ g i - δ`, and
`L ≥ 0` with `log (1/α) ≤ L`. The first time at which the time mixture of the bets of the family
reaches `α⁻¹` is at most `len i` times the first time at which the sum of the values of `v` over
the blocks of `len i` observations reaches `L + A`, for the constant
`A = (i + 1) log 2 + 2 log (len i) + 2 δ + 2 log (2 / δ)`. -/
private lemma toENNReal_hittingAfter_timeMixture_familyBet_le {i : ℕ} (hlen : 1 ≤ len i) {δ : ℝ}
    (hδ : 0 < δ) {v : (Fin (len i) → 𝓧) → ℝ} (hv : ∀ x, v x ≤ g i x - δ) {α : ℝ≥0∞} {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ENNReal.log α⁻¹ ≤ L) (ω : ℕ → 𝓧) :
    ENat.toENNReal (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω) ≤
      len i * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock (len i) j ω))
        (Set.Ici (L + ((i + 1) * Real.log 2 +
          (2 * Real.log (len i) + (2 * δ + 2 * Real.log (2 / δ)))))) 0 ω) := by
  set A := (i + 1) * Real.log 2 + (2 * Real.log (len i) + (2 * δ + 2 * Real.log (2 / δ)))
  -- `A > 0`, as `log (2 / δ) ≥ 1 - δ / 2`
  have hA : 0 < A := by
    have h1 : 0 < ((i : ℝ) + 1) * Real.log 2 := by positivity
    have h2 : 0 ≤ Real.log (len i) := Real.log_nonneg (by exact_mod_cast hlen)
    have h3 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 2 / δ)
    rw [inv_div] at h3
    linarith
  refine toENNReal_hittingAfter_le_mul_of_forall_mem (Nat.one_le_iff_ne_zero.1 hlen)
    fun k hmem ↦ ?_
  rw [Set.mem_Ici] at hmem
  -- the walk starts at `0 < L + A`, so it reaches `L + A` after at least one block
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Finset.range_zero, Finset.sum_empty] at hmem
      linarith
    · exact hk0
  have hsum : L + A + δ * k ≤ ∑ j ∈ Finset.range k, g i (seqBlock (len i) j ω) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) ↦ hv (seqBlock (len i) j ω)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  -- after `k` blocks of `len i` observations, the time mixture has reached `α⁻¹`
  refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
  rw [Set.mem_Ici, ← ENNReal.log_le_log_iff]
  refine hL.trans (le_trans ?_ (EReal.sub_le_of_le_add ((le_log_familyBet i (k * len i) ω).trans
    (log_le_log_timeMixture_add _ (Nat.mul_pos hk1 hlen).ne' ω))))
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff, Nat.mul_div_cancel k hlen]
  linarith [log_natCast_mul_add_one_le hlen hδ hk1]

/-- **The expected time of the tests, from one member of the family.** Let `g i` be a measurable
member of the family on `len i ≥ 1` observations, integrable under `Q₁ ^ len i`, with
`c * len i < ∫ g i ∂Q₁ ^ len i` for some `c > 0`. Under the i.i.d. law of `Q₁`, the first time
`τ α` at which the time mixture of the bets of the family reaches `α⁻¹` satisfies
`limsup_{α → 0} 𝔼[τ α] / log (1/α) ≤ 1 / c`. -/
private lemma limsup_lintegral_hittingAfter_timeMixture_familyBet_div_log_le (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] {i : ℕ} (hlen : 1 ≤ len i) (hg : Measurable (g i))
    (hint : Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q₁)) {c : ℝ} (hc : 0 < c)
    (hci : c * len i < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q₁)) :
    limsup (fun α ↦ (∫⁻ ω, ENat.toENNReal
        (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)) / (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) ≤
      ENNReal.ofReal c⁻¹ := by
  set m := len i
  set μ := ∫ x, g i x ∂Measure.pi (fun _ : Fin m ↦ Q₁)
  set δ := (μ - c * m) / 3 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  -- Step 1: `g i`, truncated from above at a level `C` where its mean loses less than `δ`, minus
  -- `δ`, gives increments `v ≤ C` of mean at least `a = μ - 2 δ > c * m` on the blocks
  obtain ⟨C, hC⟩ :=
    (hint.tendsto_integral_min.eventually (lt_mem_nhds (sub_lt_self μ hδ0))).exists
  set v : (Fin m → 𝓧) → ℝ := fun x ↦ min (g i x) C - δ
  set a := μ - 2 * δ with ha
  have hca : c * m < a := by
    rw [ha, hδ]
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hlen
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) hca
  set A := (i + 1) * Real.log 2 + (2 * Real.log m + (2 * δ + 2 * Real.log (2 / δ)))
  have hmin : Integrable (fun x ↦ min (g i x) C) (Measure.pi fun _ : Fin m ↦ Q₁) :=
    hint.inf (integrable_const _)
  have hva : a ≤ ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁ := by
    simp only [v]
    rw [integral_sub hmin (integrable_const δ), integral_const, probReal_univ, one_smul]
    linarith
  have hvC (x : Fin m → 𝓧) : v x ≤ C := by
    have := min_le_right (g i x) C
    simp only [v]
    linarith
  have hvg (x : Fin m → 𝓧) : v x ≤ g i x - δ := by
    have := min_le_left (g i x) C
    simp only [v]
    linarith
  -- Step 2: for `α ∈ (0, 1)`, `𝔼[τ α] ≤ m (A + C) / a + log (1/α) / c`, from the pathwise bound
  -- and Wald's bound on first passage times for the walk of the values of `v` on the blocks
  refine ENNReal.limsup_div_toENNReal_log_inv_le (K := ENNReal.ofReal (m * (A + C) / a))
    ENNReal.ofReal_ne_top fun α hα0 hα1 ↦ ?_
  set L := (ENNReal.log α⁻¹).toReal
  have hlogtop : ENNReal.log α⁻¹ ≠ ⊤ := by simpa using hα0.ne'
  have hLL : (ENNReal.log α⁻¹).toENNReal = ENNReal.ofReal L := EReal.toENNReal_of_ne_top hlogtop
  have hL0 : 0 ≤ L := EReal.toReal_nonneg
    (ENNReal.zero_lt_log_iff.2 (ENNReal.one_lt_inv.2 hα1)).le
  have hwald := lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q₁)
    ((hg.min measurable_const).sub_const δ) hvC ha0 (fun _ ↦ hva) (L + A)
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  _ ≤ ∫⁻ ω, m * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock m j ω))
        (Set.Ici (L + A)) 0 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) :=
    lintegral_mono (toENNReal_hittingAfter_timeMixture_familyBet_le hlen hδ0 hvg hL0
      (EReal.le_coe_toReal hlogtop))
  _ = m * ∫⁻ ω, ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock m j ω))
        (Set.Ici (L + A)) 0 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) :=
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)
  _ ≤ m * ENNReal.ofReal ((L + A + C) / a) := by gcongr
  _ = ENNReal.ofReal (m * (A + C) / a + L * (m / a)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  _ ≤ ENNReal.ofReal (m * (A + C) / a) + ENNReal.ofReal (L * (m / a)) := ENNReal.ofReal_add_le
  _ ≤ ENNReal.ofReal (m * (A + C) / a) + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal c⁻¹ := by
    rw [hLL, ← ENNReal.ofReal_mul hL0]
    gcongr
    rw [div_le_iff₀ ha0, inv_mul_eq_div, le_div_iff₀ hc]
    linarith

/-- **One test for every alternative of a class** [DS26, Proposition 5.2, last sentence]. Let `S₁`
be a null of probability measures on any measurable space, and `g i` functions of blocks of `len i`
observations, with `exp (g i)` an e-variable for the `len i`-sample null, such that for every
probability measure `Q` of a class `𝒬`, each `g i` is integrable under `Q ^ len i` and
`bipolarRate Q S₁ ≤ ⨆ i, (∫ g i ∂Q ^ len i) / len i`. There is one e-process `E` for the i.i.d.
null, in the filtration `Filtration.piLT` of the observations and nondecreasing in time, whose tests
are at the rate of every alternative of `𝒬`: for every probability measure `Q ∈ 𝒬`, under the i.i.d.
law of `Q`, the first time `τ α = hittingAfter E (Set.Ici α⁻¹) 0` at which `E` reaches `α⁻¹` has
`τ α / log (1/α)` tending to `1 / bipolarRate Q S₁` as `α → 0`, almost surely and in expectation.
The limits are in `ℝ≥0∞`, with `1 / 0 = ∞` and `1 / ∞ = 0`, so they hold also where the bipolar rate
is `0` or `∞`.

As the hitting times of an e-process, the `τ α` are sequential tests of level `α`
(`ProbabilityTheory.IsEProcess.isLevelStoppingTime_hittingAfter`), and no sequential test of level
`α` makes fewer than `log (1/α) / bipolarRate Q S₁` observations in expectation
(`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`): these tests are first-order
optimal at every alternative of `𝒬` at once. -/
theorem exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {𝒬 : Set (Measure 𝓧)}
    (hge : ∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i)))
    (hgi : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∀ i, Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q))
    (hsup : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      bipolarRate Q S₁ ≤
        ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal)) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧ Monotone E ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
          Tendsto (fun α : ℝ≥0∞ ↦ ENat.toENNReal (hittingAfter E (Set.Ici α⁻¹) 0 ω) /
              (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
            (𝓝 (bipolarRate Q S₁).toENNReal⁻¹)) ∧
        Tendsto (fun α : ℝ≥0∞ ↦
            (∫⁻ ω, ENat.toENNReal (hittingAfter E (Set.Ici α⁻¹) 0 ω)
              ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (ENNReal.log α⁻¹).toENNReal)
          (𝓝[>] 0) (𝓝 (bipolarRate Q S₁).toENNReal⁻¹) := by
  -- `g i` is measurable, as the logarithm of the e-variable `exp (g i)`
  have hgm (i : ℕ) : Measurable (g i) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp] using
      Real.measurable_log.comp (ENNReal.measurable_toReal.comp (hge i).measurable)
  -- the e-process is the time mixture of the bets of the family
  have hE := isEProcess_timeMixture (isEVar_familyBet hS₁ hge)
  refine ⟨timeMixture (familyBet len g), hE, monotone_timeMixture _, fun Q _ hQ ↦ ⟨?_, ?_⟩⟩
  · -- Step 1: almost surely, from below for every family of nested tests, from above by the
    -- growth of the time mixture
    have hlow := ae_inv_toENNReal_bipolarRate_le_liminf_div_log Q hS₁
      (τ := fun α ↦ hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0) zero_lt_one
      (fun α _ ↦ hE.isLevelStoppingTime_hittingAfter α)
      (fun ω α _ β _ hαβ ↦ hittingAfter_apply_anti _ 0 ω
        (Set.Ici_subset_Ici.2 (ENNReal.inv_le_inv.2 hαβ)))
    filter_upwards [hlow, ae_tendsto_log_timeMixture_familyBet_div hS₁ hge Q (hgi Q hQ)
      (hsup Q hQ)] with ω hωl hωg
    exact tendsto_of_le_liminf_of_limsup_le hωl
      (limsup_toENNReal_hittingAfter_div_log_le hωg.liminf_eq.ge)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · -- Step 2: in expectation, from below, for every family of tests of level `α`
    exact inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log Q hS₁ zero_lt_one
      fun α _ ↦ hE.isLevelStoppingTime_hittingAfter α
  · -- Step 3: in expectation, from above, for every rate `c` below the bipolar rate, by one
    -- member of the family
    refine EReal.le_inv_toENNReal_iff.2 fun c hc hcd ↦ ?_
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 (hcd.trans_le (hsup Q hQ))
    rw [EReal.coe_lt_coe_iff] at hi
    -- a member of no observation has the value `0 < c`
    have hlen : 1 ≤ len i := by
      by_contra h
      have h0 : (len i : ℝ) = 0 := by exact_mod_cast Nat.lt_one_iff.1 (not_le.1 h)
      rw [h0, div_zero] at hi
      linarith
    rw [lt_div_iff₀ (by exact_mod_cast hlen)] at hi
    exact limsup_lintegral_hittingAfter_timeMixture_familyBet_div_log_le Q hlen (hgm i)
      (hgi Q hQ i) hc hi

/-! ### From `n`-sample e-variables to bounded block bets

The bet of `n = i + 1` observations is `log (1/2 + min (M n) (exp (n ^ 2)) / 2)`, bounded and the
logarithm of an e-variable, and Fatou's lemma turns the almost sure growth of `M n` into the growth
of the means of these bets. -/

/-- The average of `M (i + 1)`, truncated at `exp ((i + 1) ^ 2)`, and of the constant `1`, with
values in `[1/2, exp ((i + 1) ^ 2)]`. -/
private noncomputable def truncMix (M : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (i : ℕ)
    (x : Fin (i + 1) → 𝓧) : ℝ≥0∞ :=
  2⁻¹ * min (M (i + 1) x) (ENNReal.ofReal (Real.exp (((i : ℝ) + 1) ^ 2))) + 2⁻¹

/-- The bounded bet of `i + 1` observations made from `M (i + 1)`, the logarithm of
`truncMix M i`. -/
private noncomputable def truncBet (M : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (i : ℕ)
    (x : Fin (i + 1) → 𝓧) : ℝ :=
  Real.log (truncMix M i x).toReal

variable {M : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞}

/-- The truncated mixture is at most `exp ((i + 1) ^ 2)`. -/
private lemma truncMix_le (i : ℕ) (x : Fin (i + 1) → 𝓧) :
    truncMix M i x ≤ ENNReal.ofReal (Real.exp (((i : ℝ) + 1) ^ 2)) := by
  set c := ENNReal.ofReal (Real.exp (((i : ℝ) + 1) ^ 2))
  have hc : 1 ≤ c := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  calc truncMix M i x ≤ 2⁻¹ * c + 2⁻¹ * c := by
        rw [truncMix]
        gcongr
        · exact min_le_right _ _
        · exact le_mul_of_one_le_right zero_le hc
  _ = c := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- The truncated mixture is finite. -/
private lemma truncMix_ne_top (i : ℕ) (x : Fin (i + 1) → 𝓧) : truncMix M i x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (truncMix_le i x)

/-- The truncated mixture is at least `1/2`. -/
private lemma two_inv_le_truncMix (i : ℕ) (x : Fin (i + 1) → 𝓧) : 2⁻¹ ≤ truncMix M i x :=
  le_add_self

/-- The exponential of the truncated bet is the truncated mixture. -/
private lemma ofReal_exp_truncBet (i : ℕ) (x : Fin (i + 1) → 𝓧) :
    ENNReal.ofReal (Real.exp (truncBet M i x)) = truncMix M i x := by
  have hpos : 0 < (truncMix M i x).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (by norm_num) (two_inv_le_truncMix i x)).ne'
      (truncMix_ne_top i x)
  rw [truncBet, Real.exp_log hpos, ENNReal.ofReal_toReal (truncMix_ne_top i x)]

/-- The truncated bet lies in `[-log 2, (i + 1) ^ 2]`. -/
private lemma neg_log_two_le_truncBet_and_le (i : ℕ) (x : Fin (i + 1) → 𝓧) :
    -Real.log 2 ≤ truncBet M i x ∧ truncBet M i x ≤ ((i : ℝ) + 1) ^ 2 := by
  have hlow : (2⁻¹ : ℝ) ≤ (truncMix M i x).toReal := by
    simpa using ENNReal.toReal_mono (truncMix_ne_top i x) (two_inv_le_truncMix (M := M) i x)
  have hup : (truncMix M i x).toReal ≤ Real.exp (((i : ℝ) + 1) ^ 2) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (truncMix_le (M := M) i x)
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  constructor
  · calc -Real.log 2 = Real.log 2⁻¹ := (Real.log_inv 2).symm
    _ ≤ truncBet M i x := Real.log_le_log (by norm_num) hlow
  · calc truncBet M i x ≤ Real.log (Real.exp (((i : ℝ) + 1) ^ 2)) :=
        Real.log_le_log (by linarith) hup
    _ = ((i : ℝ) + 1) ^ 2 := Real.log_exp _

/-- The truncated bet is bounded. -/
private lemma abs_truncBet_le (i : ℕ) (x : Fin (i + 1) → 𝓧) :
    |truncBet M i x| ≤ Real.log 2 + ((i : ℝ) + 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := neg_log_two_le_truncBet_and_le (M := M) i x
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith

/-- The truncated bet of a measurable function is measurable. -/
private lemma measurable_truncBet {i : ℕ} (hM : Measurable (M (i + 1))) :
    Measurable (truncBet M i) :=
  Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    ((measurable_const.mul (hM.min measurable_const)).add measurable_const))

/-- The exponential of the truncated bet of an e-variable of `i + 1` observations is an
e-variable: the mixture of the e-variable `min (M (i + 1)) (exp ((i + 1) ^ 2))` with the
constant `1` (`ProbabilityTheory.IsEVar.ofReal_one_sub_mul_add_ofReal`). -/
private lemma isEVar_truncBet (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) {i : ℕ}
    (hM : IsEVar (M (i + 1)) (sampleNull S₁ (i + 1))) :
    IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (truncBet M i x))) (sampleNull S₁ (i + 1)) := by
  have h := (hM.mono (hM.measurable.min measurable_const) fun x ↦
    min_le_left _ (ENNReal.ofReal (Real.exp (((i : ℝ) + 1) ^ 2)))).ofReal_one_sub_mul_add_ofReal
    (measure_univ_le_one_of_mem_sampleNull hS₁ (i + 1))
    (ε := 2⁻¹) (by norm_num) (by norm_num)
  have h2 : ENNReal.ofReal 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  convert h using 2 with x
  rw [ofReal_exp_truncBet, truncMix, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, h2]

/-- Where `M (i + 1)` is above `exp ((i + 1) t)`, with `t ≤ i + 1`, the truncated bet is at least
`(i + 1) t - log 2`. -/
private lemma mul_sub_log_two_le_truncBet {i : ℕ} {x : Fin (i + 1) → 𝓧} {t : ℝ}
    (ht : t ≤ (i : ℝ) + 1) (hM : ENNReal.ofReal (Real.exp (((i : ℝ) + 1) * t)) < M (i + 1) x) :
    ((i : ℝ) + 1) * t - Real.log 2 ≤ truncBet M i x := by
  have hmin : ENNReal.ofReal (Real.exp (((i : ℝ) + 1) * t)) ≤
      min (M (i + 1) x) (ENNReal.ofReal (Real.exp (((i : ℝ) + 1) ^ 2))) :=
    le_min hM.le (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [sq]; gcongr)))
  have hle : ENNReal.ofReal (Real.exp (((i : ℝ) + 1) * t) / 2) ≤ truncMix M i x := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
    calc 2⁻¹ * ENNReal.ofReal (Real.exp (((i : ℝ) + 1) * t))
    _ ≤ 2⁻¹ * min (M (i + 1) x) (ENNReal.ofReal (Real.exp (((i : ℝ) + 1) ^ 2))) := by gcongr
    _ ≤ truncMix M i x := le_self_add
  have hle' : Real.exp (((i : ℝ) + 1) * t) / 2 ≤ (truncMix M i x).toReal := by
    have := ENNReal.toReal_mono (truncMix_ne_top i x) hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc ((i : ℝ) + 1) * t - Real.log 2 = Real.log (Real.exp (((i : ℝ) + 1) * t) / 2) := by
        rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
  _ ≤ truncBet M i x := Real.log_le_log (by positivity) hle'

/-- The truncated bet of the first `i + 1` observations, per observation, is at least `-log 2`. -/
private lemma neg_log_two_le_truncBet_initSeg_div (i : ℕ) (ω : ℕ → 𝓧) :
    -Real.log 2 ≤ truncBet M i (initSeg (i + 1) ω) / ((i + 1 : ℕ) : ℝ) := by
  have h1 := (neg_log_two_le_truncBet_and_le (M := M) i (initSeg (i + 1) ω)).1
  have hn : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 i
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The truncated bet of the first `i + 1` observations is integrable under the i.i.d. law. -/
private lemma integrable_truncBet_initSeg (Q : Measure 𝓧) [IsProbabilityMeasure Q] {i : ℕ}
    (hM : Measurable (M (i + 1))) :
    Integrable (fun ω ↦ truncBet M i (initSeg (i + 1) ω)) (Measure.infinitePi fun _ : ℕ ↦ Q) :=
  integrable_of_abs_le ((measurable_truncBet hM).comp (measurable_initSeg _))
    (fun ω ↦ abs_truncBet_le (M := M) i (initSeg (i + 1) ω)) _

/-- The mean of the truncated bet of the first `i + 1` observations under the i.i.d. law of `Q` is
its mean under `Q ^ (i + 1)`. -/
private lemma integral_truncBet_initSeg (Q : Measure 𝓧) [IsProbabilityMeasure Q] {i : ℕ}
    (hM : Measurable (M (i + 1))) :
    ∫ ω, truncBet M i (initSeg (i + 1) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      ∫ x, truncBet M i x ∂Measure.pi (fun _ : Fin (i + 1) ↦ Q) := by
  have hmp := measurePreserving_initSeg Q (i + 1)
  rw [← integral_map (measurable_initSeg _).aemeasurable
    (hmp.map_eq ▸ (measurable_truncBet hM).aestronglyMeasurable), hmp.map_eq]

/-- Where `(1/n) log (M n)` at the first `n` observations has `liminf` above `t'`, the truncated
bets of the first `i + 1` observations, per observation, are eventually at least every `t < t'`. -/
private lemma eventually_le_truncBet_initSeg_div {ω : ℕ → 𝓧} {t t' : ℝ} (htt' : t < t')
    (hω : (t' : EReal) <
      liminf (fun n : ℕ ↦ ENNReal.log (M n (initSeg n ω)) / (n : EReal)) atTop) :
    ∀ᶠ i in atTop, t ≤ truncBet M i (initSeg (i + 1) ω) / ((i + 1 : ℕ) : ℝ) := by
  have h1 := (tendsto_add_atTop_nat 1).eventually (eventually_lt_of_lt_liminf hω)
  filter_upwards [h1, eventually_ge_atTop ⌈t'⌉₊,
    eventually_ge_atTop ⌈Real.log 2 / (t' - t)⌉₊] with i hi hit hilog
  rw [EReal.coe_lt_div_natCast_iff (Nat.succ_pos i), ← ENNReal.log_ofReal_exp,
    ENNReal.log_lt_log_iff] at hi
  have hit' : t' ≤ (i : ℝ) + 1 := by
    have := (Nat.le_ceil t').trans (Nat.cast_le.2 hit)
    linarith
  have hb := mul_sub_log_two_le_truncBet (M := M) (x := initSeg (i + 1) ω) hit'
    (by rwa [Nat.cast_succ] at hi)
  have hn : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hlog : Real.log 2 / (t' - t) ≤ (i : ℝ) + 1 := by
    have := (Nat.le_ceil (Real.log 2 / (t' - t))).trans (Nat.cast_le.2 hilog)
    linarith
  have hlog' : Real.log 2 ≤ (t' - t) * ((i : ℝ) + 1) := by
    rwa [div_le_iff₀ (by linarith), mul_comm] at hlog
  rw [Nat.cast_succ, le_div_iff₀ hn]
  nlinarith

/-- **Fatou's lemma for the truncated bets.** If `bipolarRate Q S₁` is at most the `liminf` of
`(1/n) log (M n)` at the first `n` observations, almost surely under the i.i.d. law of `Q`, then
it is at most the supremum of the means `(∫ truncBet M i ∂Q ^ (i + 1)) / (i + 1)`. -/
private lemma bipolarRate_le_iSup_integral_truncBet_div (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hM : ∀ n ≠ 0, Measurable (M n))
    (hlim : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), bipolarRate Q S₁ ≤
      liminf (fun n : ℕ ↦ ENNReal.log (M n (initSeg n ω)) / (n : EReal)) atTop) :
    bipolarRate Q S₁ ≤ ⨆ i, (((∫ x, truncBet M i x ∂Measure.pi (fun _ : Fin (i + 1) ↦ Q)) /
      ((i + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
  obtain ⟨t', htt', ht'⟩ := EReal.lt_iff_exists_real_btwn.1 ht
  rw [EReal.coe_lt_coe_iff] at htt'
  have h := le_iSup_integral_of_ae_eventually_le (c := Real.log 2)
    (f := fun i ω ↦ truncBet M i (initSeg (i + 1) ω) / ((i + 1 : ℕ) : ℝ))
    (fun i ↦ (integrable_truncBet_initSeg Q (hM _ i.succ_ne_zero)).div_const _)
    (fun i ↦ ae_of_all _ (neg_log_two_le_truncBet_initSeg_div i))
    (hlim.mono fun ω hω ↦ eventually_le_truncBet_initSeg_div htt' (ht'.trans_le hω))
  have hint (i : ℕ) := integral_truncBet_initSeg Q (hM _ i.succ_ne_zero)
  simpa only [integral_div, hint] using h

/-! ### Events of `n` observations

A measurable event `A` of `n` observations, of probability at most `p` under the `n`-fold products
of the members of the null, gives the binary bets of
`ProbabilityTheory.exists_isEVar_klBer_max_le_iSup_integral`, whose means under `Q ^ n` approach
the one-sided binary relative entropy `klBer (max (Q ^ n (A)) p) p`. Conversely, the events
`{exp (n r) ≤ E n}`, `r ∈ ℚ`, of a process growing at the bipolar rate recover the rate through
these divergences [Ram26, proof of Theorem 3.23, (iii) ⇒ (i)]. -/

/-- **The rate of an event** [Ram26, (3.8)]. Let `A` be a measurable event of `m` observations
with probability at most `p` under the `m`-fold product of every member of a null `S₁` of measures
of mass at most one. Under every probability measure `Q`, the one-sided binary relative entropy
`klBer (max (Q ^ m (A)) p) p`, divided by `m`, is at most the bipolar rate. -/
theorem klBer_max_div_le_bipolarRate (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) {m : ℕ}
    {A : Set (Fin m → 𝓧)} (hA : MeasurableSet A) {p : ℝ}
    (hAp : ∀ P ∈ S₁, Measure.pi (fun _ : Fin m ↦ P) A ≤ ENNReal.ofReal p)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    (klBer (max ((Measure.pi fun _ : Fin m ↦ Q).real A) p) p : EReal) / m ≤ bipolarRate Q S₁ := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- with no observation, the quotient is `0`
    rw [Nat.cast_zero, EReal.div_zero]
    exact bipolarRate_nonneg Q hS₁
  refine (EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' m) ?_).trans
    (maxLogGrowth_div_le_bipolarRate Q S₁ hm)
  rw [maxLogGrowth_def]
  exact klBer_max_le_maxEPower (measure_univ_le_one_of_mem_sampleNull hS₁ m) hA
    (forall_mem_sampleNull.2 hAp) _

/-- **The events of a process at the rate** [Ram26, proof of Theorem 3.23, (iii) ⇒ (i)]. Let
`G n` be measurable functions of `n` observations such that, almost surely under the i.i.d. law of
`Q`, `bipolarRate Q S₁` is at most the `liminf` of `(1/n) log (G n)` at the first `n`
observations. The events `{exp (n r) ≤ G n}` of `n = k + 1` observations, with the levels
`exp (-n r)`, for `k ∈ ℕ` and `r ∈ ℚ`, have one-sided binary relative entropies, divided by `n`,
whose supremum is at least `bipolarRate Q S₁`. -/
private lemma bipolarRate_le_iSup_klBer_max_div (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞} (hG : ∀ n, Measurable (G n))
    (hlim : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), bipolarRate Q S₁ ≤
      liminf (fun n : ℕ ↦ ENNReal.log (G n (initSeg n ω)) / (n : EReal)) atTop) :
    bipolarRate Q S₁ ≤ ⨆ t : ℕ × ℚ, (klBer (max ((Measure.pi fun _ : Fin (t.1 + 1) ↦ Q).real
      {x | (ENNReal.ofReal (Real.exp (-(((t.1 + 1 : ℕ) : ℝ) * t.2))))⁻¹ ≤ G (t.1 + 1) x})
      (Real.exp (-(((t.1 + 1 : ℕ) : ℝ) * t.2)))) (Real.exp (-(((t.1 + 1 : ℕ) : ℝ) * t.2))) :
      EReal) / ((t.1 + 1 : ℕ) : EReal) := by
  refine le_of_forall_lt fun z hz ↦ ?_
  rcases lt_or_ge z 0 with hz0 | hz0
  · -- every term is nonnegative
    exact hz0.trans_le ((EReal.div_nonneg (EReal.coe_ennreal_nonneg _) (Nat.cast_nonneg' _)).trans
      (le_iSup_of_le (0, 0) le_rfl))
  -- Step 1: rationals `z < r₁ < r < bipolarRate Q S₁`, so that `0 < r₁ < r`
  obtain ⟨r₁, hzr₁, hr₁⟩ := EReal.lt_iff_exists_rat_btwn.1 hz
  obtain ⟨r, hr₁r, hr⟩ := EReal.lt_iff_exists_rat_btwn.1 hr₁
  rw [EReal.coe_lt_coe_iff] at hr₁r
  have hr₁0 : (0 : ℝ) < r₁ := EReal.coe_pos.1 (hz0.trans_lt hzr₁)
  have hr0 : (0 : ℝ) < r := hr₁0.trans hr₁r
  -- Step 2: the events `C n = {exp (n r) ≤ G n}` have `Q`-probabilities tending to `1`
  set C : (n : ℕ) → Set (Fin n → 𝓧) :=
    fun n ↦ {x | (ENNReal.ofReal (Real.exp (-((n : ℝ) * r))))⁻¹ ≤ G n x}
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_le measurable_const (hG n)
  have hq : Tendsto (fun n ↦ Measure.pi (fun _ : Fin n ↦ Q) (C n)) atTop (𝓝 1) := by
    refine tendsto_measure_pi_one_of_ae_eventually_mem Q hC (hlim.mono fun ω hω ↦ ?_)
    filter_upwards [eventually_lt_of_lt_liminf (hr.trans_le hω), eventually_gt_atTop 0]
      with n hn hn0
    -- `r < log (G n) / n` gives `exp (n r) ≤ G n`
    rw [EReal.coe_lt_div_natCast_iff hn0, ← ENNReal.log_ofReal_exp] at hn
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
    exact ENNReal.log_le_log_iff.1 hn.le
  have hq' : Tendsto (fun k : ℕ ↦ (Measure.pi fun _ : Fin (k + 1) ↦ Q).real (C (k + 1))) atTop
      (𝓝 1) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hq.comp (tendsto_add_atTop_nat 1))
  -- Step 3: the levels `exp (-(k + 1) r)` tend to `0`, and so does `log 2 / (k + 1)`
  have ha : Tendsto (fun k : ℕ ↦ Real.exp (-(((k + 1 : ℕ) : ℝ) * r))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hr0))
  have hlog : Tendsto (fun k : ℕ ↦ Real.log 2 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  -- Step 4: a block length `k + 1` with level below the probability of the event and
  -- `r₁ < q r - log 2 / (k + 1)`, for the probability `q` of the event
  obtain ⟨k, hak, hk⟩ := (((ha.eventually (gt_mem_nhds one_half_pos)).and
    (hq'.eventually (lt_mem_nhds one_half_lt_one))).mono fun k hk ↦ hk.1.trans hk.2).and
    (((hq'.mul_const (r : ℝ)).sub hlog).eventually (lt_mem_nhds
      (by rw [one_mul, sub_zero]; exact hr₁r : (r₁ : ℝ) < 1 * r - 0))) |>.exists
  set q := (Measure.pi fun _ : Fin (k + 1) ↦ Q).real (C (k + 1))
  set a := Real.exp (-(((k + 1 : ℕ) : ℝ) * r))
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hqI : q ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have haI : a ∈ Set.Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by
    simpa using mul_pos hk1 hr0)⟩
  have hfin := klBer_ne_top (p := q) haI
  -- Step 5: `kl(q, a) ≥ q (k + 1) r - log 2 > (k + 1) r₁`
  have hkl := mul_neg_log_le_klBerReal_add_log_two hqI haI
  rw [Real.log_exp, neg_neg] at hkl
  have hmul : ((k + 1 : ℕ) : ℝ) * (q * r - Real.log 2 / ((k + 1 : ℕ) : ℝ)) =
      q * (((k + 1 : ℕ) : ℝ) * r) - Real.log 2 := by
    field_simp
  have hk' := mul_lt_mul_of_pos_left hk hk1
  rw [hmul] at hk'
  -- the term at `(k, r)` is `klBer (max q a) a / (k + 1)`, by the definitions of `C`, `q` and `a`
  refine hzr₁.trans (lt_of_lt_of_le ?_ (le_iSup_of_le (k, r) le_rfl))
  rw [max_eq_left hak.le, EReal.coe_lt_div_natCast_iff (Nat.succ_pos k),
    coe_klBer_eq_klBerReal hqI (Set.Ioo_subset_Icc_self haI) hfin, EReal.coe_lt_coe_iff]
  linarith

/-! ### The classes on which the rate is attained -/

/-- **The classes on which one e-process attains the rate** [DS26, Proposition 5.2]. Let
`S₁` be a null of probability measures on any measurable space and `𝒬` a class of alternatives.
The following are equivalent:

1. some e-process for the i.i.d. null, in the filtration `Filtration.piLT` of the observations,
   attains the bipolar rate on `𝒬` (`ProbabilityTheory.AttainsBipolarRate`);
2. there are `n`-sample e-variables `M n`, `n ≥ 1`, such that for every probability measure
   `Q ∈ 𝒬`, almost surely under the i.i.d. law of `Q`, `bipolarRate Q S₁` is at most the `liminf`
   of `(1/n) log (M n (X₁, …, Xₙ))`;
3. there are bounded measurable functions `g i` of blocks of `len i ≥ 1` observations, with
   `exp (g i)` an e-variable for the `len i`-sample null, such that
   `⨆ i, (∫ g i ∂Q ^ len i) / len i = bipolarRate Q S₁` for every probability measure `Q ∈ 𝒬`;
4. some e-process for the i.i.d. null, in the filtration `Filtration.piLT`, with values at least
   `1/2` and finite everywhere, attains the bipolar rate on `𝒬`, and `(1/n) 𝔼[log (E n)]` tends
   to `bipolarRate Q S₁` under the i.i.d. law of every probability measure `Q ∈ 𝒬`
   ([Ram26, Theorem 3.23 (iii)]);
5. some e-process for the i.i.d. null, in the filtration `Filtration.piLT`, has `bipolarRate Q S₁`
   at most the `liminf` of `(1/n) 𝔼[log (E n)]` under the i.i.d. law of every probability measure
   `Q ∈ 𝒬` ([Ram26, Theorem 3.23 (iv)]);
6. there are measurable events `A i` of `len i ≥ 1` observations, of probability at most `a i`
   under the `len i`-fold product of every member of `S₁`, such that
   `⨆ i, klBer (max (Q ^ len i (A i)) (a i)) (a i) / len i = bipolarRate Q S₁` for every
   probability measure `Q ∈ 𝒬`, with the one-sided binary relative entropy `klBer (max q a) a`,
   which is `kl(q, a)` for `a ≤ q` and `0` otherwise: condition (i) of [Ram26, Theorem 3.23], whose
   levels are the worst-case null probabilities of the events.
-/
theorem exists_attainsBipolarRate_tfae (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (𝒬 : Set (Measure 𝓧)) :
    List.TFAE [
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
          AttainsBipolarRate E S₁ 𝒬,
      ∃ M : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞, (∀ n ≠ 0, IsEVar (M n) (sampleNull S₁ n)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
            bipolarRate Q S₁ ≤
              liminf (fun n : ℕ ↦ ENNReal.log (M n (initSeg n ω)) / (n : EReal)) atTop,
      ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
        (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
        (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) =
            bipolarRate Q S₁,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
          (∀ n ω, 2⁻¹ ≤ E n ω) ∧ (∀ n ω, E n ω ≠ ∞) ∧ AttainsBipolarRate E S₁ 𝒬 ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
            Tendsto (fun n : ℕ ↦
                (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal))
              atTop (𝓝 (bipolarRate Q S₁)),
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
            bipolarRate Q S₁ ≤ liminf (fun n : ℕ ↦
              (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal))
                atTop,
      ∃ (len : ℕ → ℕ) (A : (i : ℕ) → Set (Fin (len i) → 𝓧)) (a : ℕ → ℝ), (∀ i, 1 ≤ len i) ∧
        (∀ i, MeasurableSet (A i)) ∧
        (∀ i, ∀ P ∈ S₁, Measure.pi (fun _ : Fin (len i) ↦ P) (A i) ≤ ENNReal.ofReal (a i)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ⨆ i, (klBer (max ((Measure.pi fun _ : Fin (len i) ↦ Q).real (A i)) (a i)) (a i) :
            EReal) / (len i : EReal) = bipolarRate Q S₁] := by
  have hS₁' : ∀ P ∈ S₁, P Set.univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  tfae_have 1 → 2 := by
    rintro ⟨E, hE, hatt⟩
    choose G hG hEG using fun n ↦ exists_isEVar_eq_comp_initSeg hS₁ (hE.adapted n) (hE.isEVar n)
    refine ⟨G, fun n _ ↦ hG n, fun Q _ hQ ↦ ?_⟩
    filter_upwards [hatt.ae_tendsto Q hQ] with ω hω
    have h : (fun n : ℕ ↦ ENNReal.log (G n (initSeg n ω)) / (n : EReal)) =
        fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal) := by
      funext n
      rw [congrFun (hEG n) ω, Function.comp_apply]
    rw [h, hω.liminf_eq]
  tfae_have 2 → 3 := by
    rintro ⟨M, hM, hlim⟩
    have hMm (i : ℕ) : Measurable (M (i + 1)) := (hM _ i.succ_ne_zero).measurable
    refine ⟨fun i ↦ i + 1, truncBet M, fun i ↦ Nat.le_add_left 1 i,
      fun i ↦ measurable_truncBet (hMm i), fun i ↦ ⟨_, abs_truncBet_le i⟩,
      fun i ↦ isEVar_truncBet hS₁' (hM _ i.succ_ne_zero), fun Q _ hQ ↦
        le_antisymm (iSup_le fun i ↦ ?_)
          (bipolarRate_le_iSup_integral_truncBet_div Q (fun n hn ↦ (hM n hn).measurable)
            (hlim Q hQ))⟩
    exact integral_div_le_bipolarRate i.succ_ne_zero
      (integrable_of_abs_le (measurable_truncBet (hMm i)) (abs_truncBet_le i) _)
      (isEVar_truncBet hS₁' (hM _ i.succ_ne_zero))
  tfae_have 3 → 1 := by
    rintro ⟨len, g, -, hgm, hgb, hge, hsup⟩
    choose C hC using hgb
    obtain ⟨E, hE, -, -, hatt, -⟩ := exists_isEProcess_attainsBipolarRate_of_le_iSup (𝒬 := 𝒬) hS₁
      hge (fun Q _ _ i ↦ integrable_of_abs_le (hgm i) (hC i) _)
      fun Q _ hQ ↦ (hsup Q hQ).ge
    exact ⟨E, hE, hatt⟩
  tfae_have 3 → 4 := by
    rintro ⟨len, g, hlen, hgm, hgb, hge, hsup⟩
    -- the cash-hedged mixture of the offset block bets `exp (g i)`, with `|g i| ≤ B i`, `B i ≥ 1`
    choose C hC using hgb
    have hlen0 (i : ℕ) : len i ≠ 0 := Nat.one_le_iff_ne_zero.1 (hlen i)
    have hB (i : ℕ) (x : Fin (len i) → 𝓧) : |g i x| ≤ max 1 (C i) :=
      (hC i x).trans (le_max_right _ _)
    have hB1 (i : ℕ) : 1 ≤ max 1 (C i) := le_max_left _ _
    have hE := isEProcess_expBlockMixture hS₁ hlen0 hge fun i ↦ zero_le_one.trans (hB1 i)
    -- its rate `max 0 (⨆ i, (∫ g i ∂Q ^ len i) / len i)` is the bipolar rate on `𝒬`
    have hrate (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hQ : Q ∈ 𝒬) :
        max 0 (⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) :
          EReal)) = bipolarRate Q S₁ := by
      rw [hsup Q hQ, max_eq_right (bipolarRate_nonneg Q hS₁')]
    refine ⟨_, hE, fun n ω ↦ ?_,
      expBlockMixture_ne_top hlen0 (fun i x ↦ (le_abs_self _).trans (hB i x)) hB1,
      ⟨fun Q _ hQ ↦ ?_⟩, fun Q _ hQ ↦ tendsto_of_le_liminf_of_limsup_le ?_
        (hE.limsup_eintegral_log_div_le_bipolarRate Q hS₁)⟩
    · rw [expBlockMixture_def]
      exact inv_two_le_cashBlockMixture n ω
    · rw [← hrate Q hQ]
      exact ae_tendsto_log_expBlockMixture Q hlen0 hgm hB hB1
    · rw [← hrate Q hQ]
      exact le_liminf_eintegral_log_expBlockMixture_of_forall Q hlen0
        fun i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hB i) _
  tfae_have 4 → 1 := fun ⟨E, hE, _, _, hatt, _⟩ ↦ ⟨E, hE, hatt⟩
  tfae_have 4 → 5 := fun ⟨E, hE, _, _, _, hexp⟩ ↦ ⟨E, hE, fun Q _ hQ ↦ (hexp Q hQ).liminf_eq.ge⟩
  tfae_have 5 → 3 := by
    rintro ⟨E, hE, hgrow⟩
    obtain ⟨len, g, hlen, hgm, hgb, hge, hle⟩ :=
      hE.exists_liminf_eintegral_log_div_le_iSup_integral_div hS₁
    refine ⟨len, g, hlen, hgm, hgb, hge, fun Q _ hQ ↦
      le_antisymm (iSup_le fun i ↦ ?_) ((hgrow Q hQ).trans (hle Q))⟩
    obtain ⟨C, hC⟩ := hgb i
    exact integral_div_le_bipolarRate (Nat.one_le_iff_ne_zero.1 (hlen i))
      (LMLExplore.integrable_of_abs_le (hgm i) hC _) (hge i)
  tfae_have 1 → 6 := by
    -- the events `{exp (n r) ≤ E n}`, `r ∈ ℚ`, of `n ≥ 1` observations
    rintro ⟨E, hE, hatt⟩
    choose G hG hEG using fun n ↦ exists_isEVar_eq_comp_initSeg hS₁ (hE.adapted n) (hE.isEVar n)
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℚ)
    let a (i : ℕ) : ℝ := Real.exp (-((((e i).1 + 1 : ℕ) : ℝ) * (e i).2))
    let A (i : ℕ) : Set (Fin ((e i).1 + 1) → 𝓧) :=
      {x | (ENNReal.ofReal (a i))⁻¹ ≤ G ((e i).1 + 1) x}
    have hA (i : ℕ) : MeasurableSet (A i) := measurableSet_le measurable_const (hG _).measurable
    have hAa (i : ℕ) : ∀ P ∈ S₁,
        Measure.pi (fun _ : Fin ((e i).1 + 1) ↦ P) (A i) ≤ ENNReal.ofReal (a i) :=
      fun P hP ↦ (hG _).measure_inv_le_le (pi_mem_sampleNull hP) _
    refine ⟨fun i ↦ (e i).1 + 1, A, a, fun i ↦ Nat.le_add_left 1 _, hA, hAa, fun Q _ hQ ↦ ?_⟩
    refine le_antisymm (iSup_le fun i ↦ klBer_max_div_le_bipolarRate hS₁' (hA i) (hAa i) Q)
      ((bipolarRate_le_iSup_klBer_max_div Q (fun n ↦ (hG n).measurable) ?_).trans_eq
        (he.iSup_comp _).symm)
    filter_upwards [hatt.ae_tendsto Q hQ] with ω hω
    simp_rw [← Function.comp_apply (f := G _), ← hEG]
    exact hω.liminf_eq.ge
  tfae_have 6 → 3 := by
    -- the binary bets of the events
    rintro ⟨len, A, a, hlen, hA, hAa, hsup⟩
    choose g hgm hgb hge hg using fun i ↦ exists_isEVar_klBer_max_le_iSup_integral
      (measure_univ_le_one_of_mem_sampleNull hS₁' (len i)) (hA i) (forall_mem_sampleNull.2 (hAa i))
    refine ⟨fun j ↦ len j.unpair.1, fun j ↦ g j.unpair.1 j.unpair.2, fun j ↦ hlen _,
      fun j ↦ hgm _ _, fun j ↦ hgb _ _, fun j ↦ hge _ _, fun Q _ hQ ↦ le_antisymm ?_ ?_⟩
    · refine iSup_le fun j ↦ integral_div_le_bipolarRate (Nat.one_le_iff_ne_zero.1 (hlen _)) ?_
        (hge _ _)
      obtain ⟨C, hC⟩ := hgb j.unpair.1 j.unpair.2
      exact integrable_of_abs_le (hgm _ _) hC _
    · rw [← hsup Q hQ, Nat.surjective_unpair.iSup_comp fun t : ℕ × ℕ ↦
        (((∫ x, g t.1 t.2 x ∂Measure.pi (fun _ : Fin (len t.1) ↦ Q)) / len t.1 : ℝ) : EReal)]
      refine iSup_le fun i ↦ ((EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _)
        (hg i (Measure.pi fun _ ↦ Q))).trans_eq (EReal.iSup_div_natCast (hlen i) _)).trans
        (iSup_le fun k ↦ le_iSup_of_le (i, k) ?_)
      simp [EReal.coe_div]
  tfae_finish

/-! ### Countable classes -/

/-- **One e-process attains the rate on every countable class** [EVR26, Note 55, Section 1]. For a
null `S₁` of probability measures on any measurable space and a countable class `𝒬`, some
e-process for the i.i.d. null, in the filtration `Filtration.piLT` of the observations, attains
the bipolar rate on `𝒬`. -/
theorem exists_isEProcess_attainsBipolarRate_of_countable
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {𝒬 : Set (Measure 𝓧)} (h𝒬 : 𝒬.Countable) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
        AttainsBipolarRate E S₁ 𝒬 := by
  rcases Set.eq_empty_or_nonempty {Q ∈ 𝒬 | IsProbabilityMeasure Q} with h | h
  · -- no probability measure in `𝒬`: any e-process will do
    refine ⟨timeMixture fun _ _ ↦ 0, isEProcess_timeMixture fun _ ↦ isEVar_zero,
      ⟨fun Q hQ h𝒬Q ↦ ?_⟩⟩
    exact (Set.eq_empty_iff_forall_notMem.1 h Q ⟨h𝒬Q, hQ⟩).elim
  -- the time mixture of the numeraires against the prior `∑ j, 2⁻¹ ^ (j + 1) δ_{f j}`, for an
  -- enumeration `f` of the probability measures of `𝒬`
  obtain ⟨f, hf⟩ := (h𝒬.mono (Set.sep_subset _ _)).exists_eq_range h
  have hfP (j : ℕ) : IsProbabilityMeasure (f j) := by
    have hj : f j ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q} := hf ▸ Set.mem_range_self j
    exact hj.2
  set ν : Measure (Measure 𝓧) := Measure.sum fun i : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (i + 1) • .dirac (f i)
  refine ⟨timeMixture fun n ↦ numeraire (ν.bind fun Q' ↦ Measure.pi fun _ : Fin n ↦ Q')
      (sampleNull S₁ n), isEProcess_timeMixture fun n ↦ isEVar_numeraire _
    (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hS₁ P hP).measure_univ.le) n),
    ⟨fun Q hQ h𝒬Q ↦ ?_⟩⟩
  obtain ⟨j, rfl⟩ : Q ∈ Set.range f := hf ▸ ⟨h𝒬Q, hQ⟩
  exact ae_tendsto_log_timeMixture_numeraire_sum_dirac_div_bipolarRate hS₁ f j

/-! ### Attaining the smallest relative entropy to the null -/

/-- **One e-process attains the smallest relative entropy to the null** [Ram26, Corollary 3.26].
For a null `S₁` of probability measures on any measurable space and a class `𝒬` of measures, the
following are equivalent:

1. some e-process for the i.i.d. null, in the filtration `Filtration.piLT` of the observations,
   has `(1/n) log (E n)` tending to `klInf Q S₁` almost surely under the i.i.d. law of every
   probability measure `Q ∈ 𝒬`;
2. some such e-process has `(1/n) log (E n)` tending to `klInf Q S₁` almost surely and
   `(1/n) 𝔼[log (E n)]` tending to `klInf Q S₁`, under the i.i.d. law of every probability
   measure `Q ∈ 𝒬`;
3. `bipolarRate Q S₁ = klInf Q S₁` for every probability measure `Q ∈ 𝒬`, and some e-process for
   the i.i.d. null, in the filtration `Filtration.piLT`, attains the bipolar rate on `𝒬`.

[Ram26, Corollary 3.26] is `2 ↔ 3`, with the attainment of the bipolar rate in the form of a
countable family of bets recovering the rate, one of the equivalent conditions of
`ProbabilityTheory.exists_attainsBipolarRate_tfae`. -/
theorem exists_isEProcess_ae_tendsto_log_div_klInf_tfae (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (𝒬 : Set (Measure 𝓧)) :
    List.TFAE [
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
            Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop (𝓝 (klInf Q S₁)),
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
            Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop (𝓝 (klInf Q S₁))) ∧
          Tendsto (fun n : ℕ ↦
              (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal))
            atTop (𝓝 (klInf Q S₁)),
      (∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → bipolarRate Q S₁ = klInf Q S₁) ∧
        ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
          IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
            AttainsBipolarRate E S₁ 𝒬] := by
  tfae_have 2 → 1 := fun ⟨E, hE, h⟩ ↦ ⟨E, hE, fun Q _ hQ ↦ (h Q hQ).1⟩
  tfae_have 1 → 3 := by
    rintro ⟨E, hE, h⟩
    -- the e-process grows at most at the bipolar rate, so `klInf Q S₁ ≤ bipolarRate Q S₁`
    have hrate (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hQ : Q ∈ 𝒬) :
        bipolarRate Q S₁ = klInf Q S₁ := by
      refine le_antisymm (bipolarRate_le_klInf Q hS₁) ?_
      obtain ⟨ω, hω, hle⟩ := ((h Q hQ).and (hE.ae_limsup_log_div_le_bipolarRate Q hS₁)).exists
      exact hω.limsup_eq.ge.trans hle
    refine ⟨hrate, E, hE, ⟨fun Q _ hQ ↦ ?_⟩⟩
    rw [hrate Q hQ]
    exact h Q hQ
  tfae_have 3 → 2 := by
    rintro ⟨hrate, hatt⟩
    -- a family of block bets at the rate, and the e-process at the rate in both senses built from
    -- it
    obtain ⟨len, g, -, hgm, hgb, hge, hsup⟩ :=
      ((exists_attainsBipolarRate_tfae hS₁ 𝒬).out 1 3).1 hatt
    choose C hC using hgb
    obtain ⟨E, hE, -, -, hatt', hexp⟩ := exists_isEProcess_attainsBipolarRate_of_le_iSup hS₁ hge
      (fun Q _ _ i ↦ LMLExplore.integrable_of_abs_le (hgm i) (hC i) _) fun Q _ hQ ↦ (hsup Q hQ).ge
    refine ⟨E, hE, fun Q _ hQ ↦ ?_⟩
    rw [← hrate Q hQ]
    exact ⟨hatt'.ae_tendsto Q hQ, hexp Q hQ⟩
  tfae_finish

end ProbabilityTheory
