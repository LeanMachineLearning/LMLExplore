/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.BipolarRate.AlmostSure
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.TimeMixture
import LMLExplore.EValues.EVariable
import LMLExplore.EValues.Null.PrefixBet
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.ProductMeasure.Blocks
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
[EVR26, Note 55, Proposition 1]. The following are equivalent:

1. some e-process for the i.i.d. null, in the filtration `Filtration.piLT`, attains the rate on
   `𝒬`;
2. some `n`-sample e-variables `M n`, `n ≥ 1`, evaluated at the first `n` observations, have
   `bipolarRate Q S₁ ≤ liminf (1/n) log (M n)` almost surely under the i.i.d. law of every
   probability measure `Q ∈ 𝒬`;
3. countably many bounded measurable functions `g i` of blocks of `len i ≥ 1` observations, with
   `exp (g i)` an e-variable for the `len i`-sample null, have
   `⨆ i, (∫ g i ∂Q ^ len i) / len i = bipolarRate Q S₁` for every probability measure `Q ∈ 𝒬`.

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

## Main definitions

* `ProbabilityTheory.AttainsBipolarRate E S₁ 𝒬`: the process `E` attains the bipolar rate of the
  null `S₁` on the class `𝒬`.

## Main statements

* `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup`: one nondecreasing
  e-process for the i.i.d. null grows at the bipolar rate, almost surely and in expectation, at
  every alternative of a class on which a countable family of block bets determines the rate.
* `ProbabilityTheory.exists_attainsBipolarRate_tfae`: the three equivalent conditions.
* `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_countable`: one e-process attains the
  rate on every countable class, the time mixture of the numeraires against a prior with an atom
  at each of its probability measures
  (`ProbabilityTheory.ae_tendsto_log_timeMixture_numeraire_sum_dirac_div_bipolarRate`).

## Implementation notes

The e-process built from a family is the time mixture `ProbabilityTheory.timeMixture` of the bets
of `n` observations of the family: at `n` observations, the mixture over `i`, with weights
`2⁻¹ ^ (i + 1)`, of the products of `exp (g i)` over the `n / len i` complete blocks of `len i`
observations. These bets are `n`-sample e-variables, as products of e-variables over disjoint
blocks (`ProbabilityTheory.isEVar_seqBlockProd`), and by the strong law of large numbers along the
blocks (`ProbabilityTheory.strong_law_ae_seqBlock_nat_div`) they grow almost surely at least at the
rate `(∫ g i ∂Q ^ len i) / len i` of each member. The time mixture keeps their growth
(`ProbabilityTheory.ae_tendsto_log_timeMixture_div_bipolarRate`), which gives `3 → 2 → 1` with one
construction. The members of no observation (`len i = 0`) are allowed in the construction, with
the value `0` (division by zero); their bets are constants.

The limits in time are in `EReal`. The class `𝒬` is a set of measures; the conditions bear on its
probability measures only. The statements, and the proof of `2 → 3`, are adapted from
`EValuesResearch/Results/UndominatedClasses.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore; there the e-process from a
family is the mixture of block bets of `EValuesResearch/Results/UniversalTests.lean`, and here it
is the time mixture.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 13, *One e-process at the bipolar rate for every dominated
  alternative*, and Note 55, *Classes that are not dominated: attaining the rate and `D*` with one
  procedure*, Proposition 1.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- **Attaining the bipolar rate on a class** [EVR26, Note 55, Section 1]. The process `E`,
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

/-! ### The bets of `n` observations of a family of block bets -/

/-- The bet of `n` observations of the family `g` of functions of blocks of `len i` observations:
the mixture, with the weights `2⁻¹ ^ (i + 1)`, of the products of `exp (g i)` over the `n / len i`
complete blocks of `len i` consecutive observations among the `n`, the block `j` being the
observations `j * len i + l`, `l < len i` (`finProdFinEquiv`). -/
private noncomputable def familyBet (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ) (n : ℕ)
    (x : Fin n → 𝓧) : ℝ≥0∞ :=
  ∑' i, 2⁻¹ ^ (i + 1) * ∏ j : Fin (n / len i), ENNReal.ofReal (Real.exp (g i fun l ↦
    x (Fin.castLE (Nat.div_mul_le_self n (len i)) (finProdFinEquiv (j, l)))))

variable {len : ℕ → ℕ} {g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ}

/-- At the first `n` observations of a sequence, the bet of the family is the mixture of the
products of `exp (g i)` over the first `n / len i` blocks of `len i` observations. -/
private lemma familyBet_initSeg (n : ℕ) (ω : ℕ → 𝓧) :
    familyBet len g n (initSeg n ω) = ∑' i, 2⁻¹ ^ (i + 1) *
      seqBlockProd (len i) (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (n / len i) ω := by
  refine tsum_congr fun i ↦ ?_
  rw [seqBlockProd_def, ← Fin.prod_univ_eq_prod_range]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 3
  funext l
  rw [initSeg_apply, seqBlock_apply, Fin.val_castLE, finProdFinEquiv_apply_val, add_comm,
    mul_comm]

/-- The bet of the family is measurable if each `exp (g i)` is. -/
private lemma measurable_familyBet
    (hg : ∀ i, Measurable fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (n : ℕ) :
    Measurable (familyBet len g n) :=
  Measurable.tsum fun i ↦ (Finset.measurable_prod _ fun _ _ ↦
    (hg i).comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)).const_mul _

/-- **The bets of the family are e-variables.** For every `n`, the bet of `n` observations of the
family is an e-variable for the `n`-sample null: at the first `n` observations, it is a mixture of
products of e-variables over disjoint blocks, an e-variable for the i.i.d. null
(`ProbabilityTheory.isEVar_seqBlockProd`). -/
private lemma isEVar_familyBet (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hge : ∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i)))
    (n : ℕ) :
    IsEVar (familyBet len g n) (sampleNull S₁ n) := by
  rw [← mapNull_initSeg_iidNull hS₁ n, isEVar_mapNull_iff (measurable_initSeg n)
    (measurable_familyBet (fun i ↦ (hge i).measurable) n)]
  convert isEVar_tsum_mul (fun i ↦ isEVar_seqBlockProd (hge i) (n / len i))
    (w := fun i ↦ (2⁻¹ : ℝ≥0∞) ^ (i + 1)) ENNReal.tsum_geometric_two_add_one.le using 1
  funext ω
  exact familyBet_initSeg n ω

/-- At the first `n` observations, the bet of the family is at least the exponential of the sum of
`g i` over the first `n / len i` blocks of `len i` observations minus `(i + 1) log 2`, the
logarithm of its weight. -/
private lemma ofReal_exp_sum_sub_le_familyBet (i n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range (n / len i), g i (seqBlock (len i) j ω) -
      (i + 1) * Real.log 2)) ≤ familyBet len g n (initSeg n ω) := by
  rw [familyBet_initSeg]
  refine le_of_eq_of_le ?_ (le_tsum (fun i ↦ (2⁻¹ : ℝ≥0∞) ^ (i + 1) *
    seqBlockProd (len i) (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (n / len i) ω) i)
  rw [seqBlockProd_def, Real.exp_sub, Real.exp_sum,
    ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le, div_eq_mul_inv, mul_comm]
  congr 1
  have h : ((i : ℝ) + 1) * Real.log 2 = Real.log (2 ^ (i + 1)) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [h, Real.exp_log (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.inv_pow]

/-- At the first `n` observations, the logarithm of the bet of the family is at least the sum of
`g i` over the first `n / len i` blocks of `len i` observations minus `(i + 1) log 2`. -/
private lemma le_log_familyBet (i n : ℕ) (ω : ℕ → 𝓧) :
    ((∑ j ∈ Finset.range (n / len i), g i (seqBlock (len i) j ω) - (i + 1) * Real.log 2 : ℝ) :
      EReal) ≤ ENNReal.log (familyBet len g n (initSeg n ω)) := by
  rw [← ENNReal.log_ofReal_exp]
  exact ENNReal.log_le_log (ofReal_exp_sum_sub_le_familyBet i n ω)

/-! ### The growth of the bets of the family -/

/-- **Growth of the bets of the family, almost surely.** Almost surely under the i.i.d. law of
`Q`, `(1/n)` times the logarithm of the bet of the family at the first `n` observations has
`liminf` at least the normalized mean `(∫ g i ∂Q ^ len i) / len i` of each member of the family,
by the strong law of large numbers along the blocks. -/
private lemma ae_le_liminf_log_familyBet (Q : Measure 𝓧) [IsProbabilityMeasure Q] (i : ℕ)
    (hint : Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ ENNReal.log (familyBet len g n (initSeg n ω)) / (n : EReal))
          atTop := by
  filter_upwards [strong_law_ae_seqBlock_nat_div Q hint] with ω hω
  set r : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.range (n / len i), g i (seqBlock (len i) j ω) - (i + 1) * Real.log 2
  have hlim : Tendsto (fun n : ℕ ↦ r n / n) atTop
      (𝓝 ((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i)) := by
    have h := hω.sub (tendsto_const_div_atTop_nhds_zero_nat ((i + 1) * Real.log 2))
    rw [sub_zero, smul_eq_mul, ← div_eq_inv_mul] at h
    refine h.congr fun n ↦ ?_
    simp only [r, smul_eq_mul, div_eq_inv_mul, mul_sub]
  calc (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal)
  _ = liminf (fun n : ℕ ↦ ((r n / n : ℝ) : EReal)) atTop :=
        ((continuous_coe_real_ereal.tendsto _).comp hlim).liminf_eq.symm
  _ ≤ liminf (fun n : ℕ ↦ ENNReal.log (familyBet len g n (initSeg n ω)) / (n : EReal)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n ↦ by
      rw [EReal.coe_div, EReal.coe_natCast]
      exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) (le_log_familyBet i n ω))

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
  calc ((μ / m : ℝ) : EReal)
  _ = liminf (fun n : ℕ ↦ ((r n / n : ℝ) : EReal)) atTop :=
        ((continuous_coe_real_ereal.tendsto _).comp hlim).liminf_eq.symm
  _ ≤ _ := liminf_le_liminf ((eventually_ne_atTop 0).mono fun n hn ↦ by
      rw [EReal.coe_div, EReal.coe_natCast]
      exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) (hle n hn))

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

/-- **One e-process at the bipolar rate from a family of block bets** [EVR26, Note 55,
Proposition 1, last sentence; Note 13]. Let `S₁` be a null of probability measures on any
measurable space, and `g i` functions of blocks of `len i` observations, with `exp (g i)` an
e-variable for the `len i`-sample null, such that for every probability measure `Q` of a class
`𝒬`, each `g i` is integrable under `Q ^ len i` and
`bipolarRate Q S₁ ≤ ⨆ i, (∫ g i ∂Q ^ len i) / len i`. There is one e-process `E` for the i.i.d.
null, in the filtration `Filtration.piLT` of the observations and nondecreasing in time, such
that:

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
private lemma isEVar_truncBet (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {i : ℕ}
    (hM : IsEVar (M (i + 1)) (sampleNull S₁ (i + 1))) :
    IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (truncBet M i x))) (sampleNull S₁ (i + 1)) := by
  have h := (hM.mono (hM.measurable.min measurable_const) fun x ↦
    min_le_left _ (ENNReal.ofReal (Real.exp (((i : ℝ) + 1) ^ 2)))).ofReal_one_sub_mul_add_ofReal
    (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hS₁ P hP).measure_univ.le) (i + 1))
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

/-- **Fatou's lemma for functions bounded below.** If real functions `f i`, bounded below by a
common constant, are almost surely eventually at least `t`, then the supremum of their integrals
under a probability measure is at least `t`. -/
private lemma le_iSup_integral_of_ae_eventually_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {c t : ℝ}
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i) μ) (hfc : ∀ i ω, -c ≤ f i ω)
    (hev : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, t ≤ f i ω) :
    (t : EReal) ≤ ⨆ i, ((∫ ω, f i ω ∂μ : ℝ) : EReal) := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hs
  rcases lt_or_ge s (-c) with hsc | hsc
  · -- below the lower bound, every integral is above `s`
    refine (EReal.coe_le_coe_iff.2 (hsc.le.trans ?_)).trans
      (le_iSup (fun i ↦ ((∫ ω, f i ω ∂μ : ℝ) : EReal)) 0)
    calc -c = ∫ _, -c ∂μ := by simp
    _ ≤ ∫ ω, f 0 ω ∂μ := integral_mono (integrable_const _) (hfi 0) (hfc 0)
  -- Fatou's lemma for the nonnegative functions `f i + c`
  set u : ℕ → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (f i ω + c)
  have hu_int (i : ℕ) : ∫⁻ ω, u i ω ∂μ = ENNReal.ofReal (∫ ω, f i ω ∂μ + c) := by
    have h := ofReal_integral_eq_lintegral_ofReal (μ := μ) (f := fun ω ↦ f i ω + c)
      ((hfi i).add (integrable_const _))
      (ae_of_all _ fun ω ↦ show 0 ≤ f i ω + c by linarith [hfc i ω])
    rw [← h, integral_add (hfi i) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hlow : ENNReal.ofReal (t + c) ≤ ∫⁻ ω, liminf (fun i ↦ u i ω) atTop ∂μ :=
    calc ENNReal.ofReal (t + c) = ∫⁻ _, ENNReal.ofReal (t + c) ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, liminf (fun i ↦ u i ω) atTop ∂μ :=
      lintegral_mono_ae (hev.mono fun ω hω ↦ le_liminf_of_le (by isBoundedDefault)
        (hω.mono fun i hi ↦ ENNReal.ofReal_le_ofReal (by linarith)))
  have hlt : ENNReal.ofReal (s + c) < liminf (fun i ↦ ∫⁻ ω, u i ω ∂μ) atTop :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le
      (hlow.trans (lintegral_liminf_le fun i ↦ ENNReal.measurable_ofReal.comp
        ((hfm i).add_const c)))
  obtain ⟨i, hi⟩ := (eventually_lt_of_lt_liminf hlt).exists
  rw [hu_int i, ENNReal.ofReal_lt_ofReal_iff'] at hi
  exact (EReal.coe_le_coe_iff.2 (by linarith [hi.1])).trans
    (le_iSup (fun i ↦ ((∫ ω, f i ω ∂μ : ℝ) : EReal)) i)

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
  .of_bound ((measurable_truncBet hM).comp (measurable_initSeg _)).aestronglyMeasurable
    (Real.log 2 + ((i : ℝ) + 1) ^ 2) (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_truncBet_le (M := M) i (initSeg (i + 1) ω))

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
    (fun i ↦ ((measurable_truncBet (hM _ i.succ_ne_zero)).comp (measurable_initSeg _)).div_const _)
    (fun i ↦ (integrable_truncBet_initSeg Q (hM _ i.succ_ne_zero)).div_const _)
    neg_log_two_le_truncBet_initSeg_div
    (hlim.mono fun ω hω ↦ eventually_le_truncBet_initSeg_div htt' (ht'.trans_le hω))
  have hint (i : ℕ) := integral_truncBet_initSeg Q (hM _ i.succ_ne_zero)
  simpa only [integral_div, hint] using h

/-! ### The classes on which the rate is attained -/

/-- **The classes on which one e-process attains the rate** [EVR26, Note 55, Proposition 1]. Let
`S₁` be a null of probability measures on any measurable space and `𝒬` a class of alternatives.
The following are equivalent:

1. some e-process for the i.i.d. null, in the filtration `Filtration.piLT` of the observations,
   attains the bipolar rate on `𝒬` (`ProbabilityTheory.AttainsBipolarRate`);
2. there are `n`-sample e-variables `M n`, `n ≥ 1`, such that for every probability measure
   `Q ∈ 𝒬`, almost surely under the i.i.d. law of `Q`, `bipolarRate Q S₁` is at most the `liminf`
   of `(1/n) log (M n (X₁, …, Xₙ))`;
3. there are bounded measurable functions `g i` of blocks of `len i ≥ 1` observations, with
   `exp (g i)` an e-variable for the `len i`-sample null, such that
   `⨆ i, (∫ g i ∂Q ^ len i) / len i = bipolarRate Q S₁` for every probability measure `Q ∈ 𝒬`.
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
            bipolarRate Q S₁] := by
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
      fun i ↦ isEVar_truncBet hS₁ (hM _ i.succ_ne_zero), fun Q _ hQ ↦
        le_antisymm (iSup_le fun i ↦ ?_)
          (bipolarRate_le_iSup_integral_truncBet_div Q (fun n hn ↦ (hM n hn).measurable)
            (hlim Q hQ))⟩
    exact integral_div_le_bipolarRate i.succ_ne_zero
      (.of_bound (measurable_truncBet (hMm i)).aestronglyMeasurable _
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_truncBet_le i x))
      (isEVar_truncBet hS₁ (hM _ i.succ_ne_zero))
  tfae_have 3 → 1 := by
    rintro ⟨len, g, -, hgm, hgb, hge, hsup⟩
    choose C hC using hgb
    obtain ⟨E, hE, -, -, hatt, -⟩ := exists_isEProcess_attainsBipolarRate_of_le_iSup (𝒬 := 𝒬) hS₁
      hge (fun Q _ _ i ↦ .of_bound (hgm i).aestronglyMeasurable (C i)
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC i x))
      fun Q _ hQ ↦ (hsup Q hQ).ge
    exact ⟨E, hE, hatt⟩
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

end ProbabilityTheory
