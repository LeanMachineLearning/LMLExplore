/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.CondEVariable
public import LMLExplore.Probability.Martingale.Basic
public import LMLExplore.Probability.Process.Adapted
public import LMLExplore.Probability.Process.Stopping
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Measure.WithDensity.Trim

/-!
# Test supermartingales and wealth processes

A test supermartingale for a set of measures `S` is an `ℝ≥0∞`-valued process that is a
supermartingale under every `P ∈ S` and starts with expectation at most `1` [RW, Definition 7.3;
ShSVV11]. Values are in `ℝ≥0∞`, the supermartingale property is stated with set integrals and no
integrability condition is imposed beyond that of the initial value, so that products of
e-variables taking infinite values and nonintegrable bets are covered. Test supermartingales are
the processes against which e-processes are defined and through which Ville's inequality bounds
the probability that a sequential test ever rejects.

The main construction is the wealth of a gambler who reinvests at every round: an initial wealth
`M₀` with expectation at most `1` (an e-variable, for a null of probability measures) times the
product of the factors `F k`, each a conditional e-variable given the past `ℱ k`
(`ProbabilityTheory.IsCondEVar`). Conversely, every test supermartingale is almost surely such a
wealth process. It contains the products of sequential e-variables
[RW, Proposition 7.20; GdHK24, Proposition 2], the exponential `exp (∑ k < n, Z k)` of bets
`exp (Z k)` (the set-integral form of the exponential supermartingale of [HRMS20, §2.1], with no
regularity of the conditional laws), the wealth of portfolios `∑ i, w k i * E k i` of conditional
e-variables with predictable weights [WSJ26], and betting `∏ k, (1 - c k + c k * E k)` with
predictable bets `c k ≤ 1` [RW, Definition 7.21; WSR24].

Test supermartingales are closed under the operations a statistician performs on running
evidence: stopping at a stopping time, sampling at monotone deterministic times, taking the minimum
of two of them, mixing a measurable family over a probability measure for a null of s-finite
measures (Tonelli in `ℝ≥0∞`, with no integrability hypothesis), and optional continuation, in which
the evidence `A τ` gathered up to a stopping time `τ` is multiplied by a new supermartingale `B`
that equals `1` up to time `τ` [RW, Proposition 7.9].

## Main definitions

* `ProbabilityTheory.IsENNSupermartingale M ℱ S`: `M : ℕ → Ω → ℝ≥0∞` is adapted and
  `∫⁻ ω in s, M (n + 1) ω ∂P ≤ ∫⁻ ω in s, M n ω ∂P` for every `P ∈ S`, `n` and
  `ℱ n`-measurable `s`.
* `ProbabilityTheory.IsTestSupermartingale M ℱ S`: moreover `∫⁻ M 0 ∂P ≤ 1` for every `P ∈ S`.
* `ProbabilityTheory.IsTestMartingale M ℱ S`: the same, with equalities of the set integrals.

## Main statements

* `MeasureTheory.Supermartingale.isENNSupermartingale_ofReal`,
  `MeasureTheory.Supermartingale.isTestSupermartingale_ofReal`,
  `ProbabilityTheory.IsTestSupermartingale.supermartingale_toReal`,
  `ProbabilityTheory.IsTestMartingale.martingale_toReal`: the bridges with Mathlib's real
  supermartingales and martingales.
* `ProbabilityTheory.IsTestSupermartingale.ae_lt_top`: a test supermartingale is almost surely
  finite. `ProbabilityTheory.IsENNSupermartingale.ae_lt_top_of_lt_top`: under a measure that is
  σ-finite on the filtration, an `ℝ≥0∞`-valued supermartingale stays finite once it is finite.
* `ProbabilityTheory.IsTestSupermartingale.shift`,
  `ProbabilityTheory.isTestSupermartingale_shift_iff`: for filtrations with `𝒢 0 = ⊥` and
  `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and `Filtration.piLE`, and a null of probability
  measures, a process `M` with `M 0 = 1` is a test supermartingale for `𝒢` exactly when its shift
  `fun n ↦ M (n + 1)` is one for `ℱ`.
* `ProbabilityTheory.isTestSupermartingale_mul_prod`, `ProbabilityTheory.isTestMartingale_mul_prod`:
  wealth processes `M₀ * ∏ k < n, F k` of conditional e-variables; without a bound on the initial
  expectation, `ProbabilityTheory.isENNSupermartingale_mul_prod`.
* `ProbabilityTheory.isENNSupermartingale_exp_sum`,
  `ProbabilityTheory.supermartingale_exp_sum_of_isCondEVar`: the exponential `exp (∑ k < n, Z k)`
  of bets `exp (Z k)` that are conditional e-variables is an `ℝ≥0∞`-valued supermartingale, and a
  real one under a finite measure.
* `ProbabilityTheory.isTestSupermartingale_portfolio`,
  `ProbabilityTheory.isTestSupermartingale_prod`,
  `ProbabilityTheory.isTestSupermartingale_betting_condEVar` and their martingale versions:
  portfolios, products of sequential e-variables and betting.
* `ProbabilityTheory.isTestSupermartingale_prod_filter`: products of the sequential e-variables of
  a set of rounds, with no assumption on the other rounds.
* `ProbabilityTheory.IsENNSupermartingale.isCondEVar_div`,
  `ProbabilityTheory.IsTestSupermartingale.ae_eq_mul_prod_div`: conversely, every test
  supermartingale is almost surely the wealth `M 0 * ∏ k < n, M (k + 1) / M k` of its successive
  ratios, which are conditional e-variables [WSR24, Proposition 3].
* `ProbabilityTheory.IsTestSupermartingale.exists_isTestMartingale_ge`: a test supermartingale for
  `P` is below a test martingale for `P` with the same initial value, the martingale part of its
  Doob decomposition.
* `ProbabilityTheory.IsTestSupermartingale.stoppedProcess_mul`,
  `ProbabilityTheory.IsTestMartingale.stoppedProcess_mul`: optional continuation
  [RW, Proposition 7.9].
* `ProbabilityTheory.IsTestSupermartingale.stoppedProcess`,
  `ProbabilityTheory.IsTestMartingale.stoppedProcess`: stopped test (super)martingales, the case
  `B = 1` of optional continuation.
* `ProbabilityTheory.IsTestSupermartingale.comp`: a test supermartingale sampled at monotone
  times, for the sampled filtration.
* `ProbabilityTheory.IsTestSupermartingale.inf`: the minimum of two test supermartingales.
* `ProbabilityTheory.IsENNSupermartingale.iInf_affine`: the minimum of finitely many affine forms
  of `ℝ≥0∞`-valued supermartingales, with coefficients that are `ℱ n`-measurable at time `n`.
* `ProbabilityTheory.isTestSupermartingale_lintegral`,
  `ProbabilityTheory.isTestMartingale_lintegral`: mixtures over a probability measure, for a null
  of s-finite measures.
* `ProbabilityTheory.isTestSupermartingale_tsum_mul`,
  `ProbabilityTheory.isTestMartingale_tsum_mul`: combinations of countably many test
  (super)martingales with weights of sum at most one, for every null.
* `ProbabilityTheory.exists_isTestSupermartingale_forall_mul_le`,
  `ProbabilityTheory.exists_isTestMartingale_forall_mul_le`: some test (super)martingale is at least
  a positive multiple of each member of a countable family.

## Implementation notes

The combinations of countably many test (super)martingales are adapted from
`EValuesResearch/ForLMLExplore/EValues/TestSupermartingale/CountableMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There
`ProbabilityTheory.exists_isTestSupermartingale_forall_mul_le` and
`ProbabilityTheory.exists_isTestMartingale_forall_mul_le` assume that the measures of the null are
s-finite.

## References

* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614.
* [ShSVV11] G. Shafer, A. Shen, N. Vereshchagin and V. Vovk, *Test martingales, Bayes factors and
  p-values*, Statist. Sci. 26 (2011), arXiv:0912.4269.
* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801.
* [WSR24] I. Waudby-Smith and A. Ramdas, *Estimating means of bounded random variables by
  betting*, J. R. Stat. Soc. Ser. B 86 (2024), arXiv:2010.09686.
* [WSJ26] I. Waudby-Smith, R. Sandoval and M. I. Jordan, *Instance-log-optimality of
  portfolio-based e-processes and their sequential hypothesis tests*, arXiv:2504.02818.
* [HRMS20] S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform Chernoff bounds via
  nonnegative supermartingales*, Probability Surveys 17 (2020), 257–317.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values
  atlas and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026;
  written and refereed by AI agents.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S T : Set (Measure Ω)}
  {P : Measure Ω} {M M' : ℕ → Ω → ℝ≥0∞}

/-- `M : ℕ → Ω → ℝ≥0∞` is a supermartingale for the filtration `ℱ` under every member of `S`:
it is adapted and `∫⁻ ω in s, M (n + 1) ω ∂P ≤ ∫⁻ ω in s, M n ω ∂P` for every `P ∈ S`, every `n`
and every `ℱ n`-measurable `s`. No integrability is assumed. -/
structure IsENNSupermartingale (M : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (S : Set (Measure Ω)) : Prop where
  adapted : Adapted ℱ M
  setLIntegral_succ_le : ∀ P ∈ S, ∀ n s, MeasurableSet[ℱ n] s →
    ∫⁻ ω in s, M (n + 1) ω ∂P ≤ ∫⁻ ω in s, M n ω ∂P

/-- `M : ℕ → Ω → ℝ≥0∞` is a test supermartingale for the filtration `ℱ` and the null `S`: a
supermartingale under every member of `S` with `∫⁻ M 0 ∂P ≤ 1` for every `P ∈ S`
[RW, Definition 7.3]. -/
structure IsTestSupermartingale (M : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (S : Set (Measure Ω)) : Prop extends IsENNSupermartingale M ℱ S where
  lintegral_zero_le : ∀ P ∈ S, ∫⁻ ω, M 0 ω ∂P ≤ 1

/-- `M : ℕ → Ω → ℝ≥0∞` is a test martingale for the filtration `ℱ` and the null `S`: it is
adapted, `∫⁻ M 0 ∂P ≤ 1` and `∫⁻ ω in s, M (n + 1) ω ∂P = ∫⁻ ω in s, M n ω ∂P` for every
`P ∈ S`, every `n` and every `ℱ n`-measurable `s` [RW, Definition 7.3]. -/
structure IsTestMartingale (M : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (S : Set (Measure Ω)) : Prop where
  adapted : Adapted ℱ M
  lintegral_zero_le : ∀ P ∈ S, ∫⁻ ω, M 0 ω ∂P ≤ 1
  setLIntegral_succ_eq : ∀ P ∈ S, ∀ n s, MeasurableSet[ℱ n] s →
    ∫⁻ ω in s, M (n + 1) ω ∂P = ∫⁻ ω in s, M n ω ∂P

/-! ### Supermartingales in `ℝ≥0∞` -/

namespace IsENNSupermartingale

/-- Each value of an `ℝ≥0∞`-valued supermartingale is measurable. -/
theorem measurable (hM : IsENNSupermartingale M ℱ S) (n : ℕ) : Measurable (M n) :=
  (hM.adapted n).mono (ℱ.le n) le_rfl

/-- A supermartingale under every member of `T` is one under every member of a subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hM : IsENNSupermartingale M ℱ T) :
    IsENNSupermartingale M ℱ S :=
  ⟨hM.adapted, fun P hP ↦ hM.setLIntegral_succ_le P (hST hP)⟩

/-- A constant multiple of an `ℝ≥0∞`-valued supermartingale is a supermartingale. -/
theorem const_mul (hM : IsENNSupermartingale M ℱ S) (c : ℝ≥0∞) :
    IsENNSupermartingale (fun n ω ↦ c * M n ω) ℱ S :=
  ⟨fun n ↦ (hM.adapted n).const_mul c, fun P hP n s hs ↦ by
    rw [lintegral_const_mul c (hM.measurable (n + 1)), lintegral_const_mul c (hM.measurable n)]
    exact mul_le_mul_right (hM.setLIntegral_succ_le P hP n s hs) c⟩

/-- An adapted process quasi-surely equal at every time to a supermartingale is
a supermartingale. -/
theorem congr (hM : IsENNSupermartingale M ℱ S) (hM' : Adapted ℱ M')
    (h : ∀ n, M n =ᶠ[quasiSure S] M' n) : IsENNSupermartingale M' ℱ S :=
  ⟨hM', fun P hP n s hs ↦ by
    rw [← lintegral_congr_ae (ae_restrict_of_ae (ae_of_eventually_quasiSure (h (n + 1)) hP)),
      ← lintegral_congr_ae (ae_restrict_of_ae (ae_of_eventually_quasiSure (h n) hP))]
    exact hM.setLIntegral_succ_le P hP n s hs⟩

/-- A supermartingale under `P`, with the value `∞` before time `m`, is a supermartingale under
the restriction of `P` to an `ℱ m`-measurable set. -/
theorem ite_top_restrict (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S) {m : ℕ} {s : Set Ω}
    (hs : MeasurableSet[ℱ m] s) :
    IsENNSupermartingale (fun n ω ↦ if n < m then ∞ else M n ω) ℱ {P.restrict s} := by
  refine ⟨fun n ↦ ?_, fun Q hQ n t ht ↦ ?_⟩
  · by_cases hn : n < m
    · simp [hn]
    · simpa [hn] using hM.adapted n
  rw [Set.mem_singleton_iff.1 hQ]
  by_cases hn : n < m
  · exact lintegral_mono fun ω ↦ by simp [hn]
  · have hn1 : ¬n + 1 < m := by omega
    simp only [hn, hn1, ↓reduceIte]
    rw [Measure.restrict_restrict (ℱ.le n t ht)]
    exact hM.setLIntegral_succ_le P hP n _ (ht.inter (ℱ.mono (not_lt.1 hn) _ hs))

/-- A supermartingale under `P` is a supermartingale under the restriction of `P` to an
`ℱ 0`-measurable set. -/
theorem restrict (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S) {s : Set Ω}
    (hs : MeasurableSet[ℱ 0] s) : IsENNSupermartingale M ℱ {P.restrict s} := by
  simpa using hM.ite_top_restrict hP hs

/-- A supermartingale under a nonzero finite multiple `c • P` of a measure `P` is a
supermartingale under `P`. -/
theorem of_smul_measure {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hM : IsENNSupermartingale M ℱ {c • P}) : IsENNSupermartingale M ℱ {P} := by
  refine ⟨hM.adapted, fun Q hQ n s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hQ]
  have := hM.setLIntegral_succ_le _ rfl n s hs
  simp only [Measure.restrict_smul, lintegral_smul_measure] at this
  exact (ENNReal.mul_le_mul_iff_right hc hc').1 this

/-- The set integrals of an `ℝ≥0∞`-valued supermartingale over an `ℱ i`-measurable set do not
increase after time `i`. -/
theorem setLIntegral_le (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S) {i j : ℕ} (hij : i ≤ j)
    {s : Set Ω} (hs : MeasurableSet[ℱ i] s) :
    ∫⁻ ω in s, M j ω ∂P ≤ ∫⁻ ω in s, M i ω ∂P := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (hM.setLIntegral_succ_le P hP j s (ℱ.mono hij s hs)).trans ih

/-- The expectations of an `ℝ≥0∞`-valued supermartingale do not increase. -/
theorem lintegral_le (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S) {i j : ℕ} (hij : i ≤ j) :
    ∫⁻ ω, M j ω ∂P ≤ ∫⁻ ω, M i ω ∂P := by
  simpa using hM.setLIntegral_le hP hij MeasurableSet.univ

/-- An `ℝ≥0∞`-valued supermartingale sampled at monotone times `τ n` is a supermartingale for the
filtration sampled at the same times. -/
theorem comp (hM : IsENNSupermartingale M ℱ S) {τ : ℕ → ℕ} (hτ : Monotone τ) :
    IsENNSupermartingale (fun n ↦ M (τ n)) (ℱ.comp hτ) S :=
  ⟨hM.adapted.comp hτ, fun _ hP n _ hs ↦
    hM.setLIntegral_le hP (hτ n.le_succ) ((Filtration.measurableSet_comp_iff _ _ _).1 hs)⟩

/-- An `ℝ≥0∞`-valued supermartingale with finite initial expectation is almost surely finite at
every time. -/
theorem ae_lt_top (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S)
    (h0 : ∫⁻ ω, M 0 ω ∂P ≠ ∞) : ∀ᵐ ω ∂P, ∀ n, M n ω < ∞ :=
  ae_all_iff.2 fun n ↦
    MeasureTheory.ae_lt_top (hM.measurable n) ((hM.lintegral_le hP n.zero_le).trans_lt h0.lt_top).ne

/-- An `ℝ≥0∞`-valued supermartingale almost surely stays at `0` once it reaches it. -/
theorem ae_eq_zero_of_eq_zero (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S) :
    ∀ᵐ ω ∂P, ∀ m, M m ω = 0 → ∀ n ≥ m, M n ω = 0 := by
  have h (m n : ℕ) : ∀ᵐ ω ∂P, M m ω = 0 → m ≤ n → M n ω = 0 := by
    by_cases hmn : m ≤ n
    · have hs : MeasurableSet[ℱ m] {ω | M m ω = 0} := hM.adapted m (measurableSet_singleton 0)
      have h : ∫⁻ ω in {ω | M m ω = 0}, M n ω ∂P = 0 := by
        refine le_antisymm ((hM.setLIntegral_le hP hmn hs).trans_eq ?_) bot_le
        exact (setLIntegral_eq_zero_iff (ℱ.le m _ hs) (hM.measurable m)).2
          (ae_of_all _ fun _ hω ↦ hω)
      filter_upwards [(setLIntegral_eq_zero_iff (ℱ.le m _ hs) (hM.measurable n)).1 h]
        with ω hω h0 _ using hω h0
    · exact ae_of_all _ fun ω _ hn ↦ absurd hn hmn
  filter_upwards [ae_all_iff.2 fun m ↦ ae_all_iff.2 (h m)] with ω hω m h0 n hn
    using hω m n h0 hn

/-- An `ℝ≥0∞`-valued supermartingale under a measure that is σ-finite on the filtration stays finite
once it is finite, almost surely. Its initial expectation may be infinite. -/
theorem ae_lt_top_of_lt_top (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S)
    [SigmaFiniteFiltration P ℱ] :
    ∀ᵐ ω ∂P, ∀ m, M m ω < ∞ → ∀ n ≥ m, M n ω < ∞ := by
  -- the integral of `M n` is finite on a set of `ℱ m` of finite measure on which `M m ≤ k`
  have h (m n j k : ℕ) : ∀ᵐ ω ∂P, m ≤ n →
      ω ∈ spanningSets (P.trim (ℱ.le m)) j ∩ {ω | M m ω ≤ k} → M n ω < ∞ := by
    by_cases hmn : m ≤ n
    swap
    · exact ae_of_all _ fun _ h ↦ absurd h hmn
    set s := spanningSets (P.trim (ℱ.le m)) j ∩ {ω | M m ω ≤ k}
    have hs : MeasurableSet[ℱ m] s :=
      (measurableSet_spanningSets _ j).inter (hM.adapted m measurableSet_Iic)
    have hPs : P s < ∞ := by
      rw [← trim_measurableSet_eq (ℱ.le m) hs]
      exact (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top _ j)
    have hint : ∫⁻ ω in s, M n ω ∂P < ∞ := calc
      _ ≤ ∫⁻ ω in s, M m ω ∂P := hM.setLIntegral_le hP hmn hs
      _ ≤ ∫⁻ _ in s, k ∂P := setLIntegral_mono measurable_const fun ω hω ↦ by simpa using hω.2
      _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) hPs
    filter_upwards [(ae_restrict_iff' (ℱ.le m _ hs)).1
      (MeasureTheory.ae_lt_top (hM.measurable n) hint.ne)] with ω hω _ using hω
  simp_rw [← ae_all_iff] at h
  filter_upwards [h] with ω hω m hm n hn
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hm.ne
  obtain ⟨j, hj⟩ : ∃ j, ω ∈ spanningSets (P.trim (ℱ.le m)) j := by
    simp [← mem_iUnion, iUnion_spanningSets]
  exact hω m n j k hn ⟨hj, hk.le⟩

/-- An `ℝ≥0∞`-valued supermartingale with finite initial expectation under a finite measure has
real values forming a real supermartingale. -/
theorem supermartingale_toReal (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S)
    [IsFiniteMeasure P] (h0 : ∫⁻ ω, M 0 ω ∂P ≠ ∞) :
    Supermartingale (fun n ω ↦ (M n ω).toReal) ℱ P := by
  have hofReal (n : ℕ) : (fun ω ↦ ENNReal.ofReal (M n ω).toReal) =ᵐ[P] M n := by
    filter_upwards [hM.ae_lt_top hP h0] with ω hω using ENNReal.ofReal_toReal (hω n).ne
  refine LMLExplore.supermartingale_of_setLIntegral_succ_le (fun n ↦ (hM.adapted n).ennreal_toReal)
    (fun n ↦ ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (integrable_toReal_of_lintegral_ne_top (hM.measurable 0).aemeasurable h0) fun n s hs ↦ ?_
  rw [lintegral_congr_ae (ae_restrict_of_ae (hofReal (n + 1))),
    lintegral_congr_ae (ae_restrict_of_ae (hofReal n))]
  exact hM.setLIntegral_succ_le P hP n s hs

end IsENNSupermartingale

/-! ### Test supermartingales and test martingales -/

namespace IsTestSupermartingale

/-- Each value of a test supermartingale is measurable. -/
theorem measurable (hM : IsTestSupermartingale M ℱ S) (n : ℕ) : Measurable (M n) :=
  hM.toIsENNSupermartingale.measurable n

/-- A test supermartingale for `T` is one for every subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hM : IsTestSupermartingale M ℱ T) :
    IsTestSupermartingale M ℱ S :=
  ⟨hM.toIsENNSupermartingale.anti_set hST, fun P hP ↦ hM.lintegral_zero_le P (hST hP)⟩

/-- An adapted process quasi-surely equal at every time to a test supermartingale is
a test supermartingale. -/
theorem congr (hM : IsTestSupermartingale M ℱ S) (hM' : Adapted ℱ M')
    (h : ∀ n, M n =ᶠ[quasiSure S] M' n) : IsTestSupermartingale M' ℱ S :=
  ⟨hM.toIsENNSupermartingale.congr hM' h, fun P hP ↦
    (lintegral_congr_ae (ae_of_eventually_quasiSure (h 0) hP)).symm.trans_le
      (hM.lintegral_zero_le P hP)⟩

/-- A test supermartingale has finite initial expectation under every member of the null. -/
theorem lintegral_zero_ne_top (hM : IsTestSupermartingale M ℱ S) (hP : P ∈ S) :
    ∫⁻ ω, M 0 ω ∂P ≠ ∞ :=
  ((hM.lintegral_zero_le P hP).trans_lt ENNReal.one_lt_top).ne

/-- Every value of a test supermartingale has expectation at most `1`. -/
theorem lintegral_le_one (hM : IsTestSupermartingale M ℱ S) (hP : P ∈ S) (n : ℕ) :
    ∫⁻ ω, M n ω ∂P ≤ 1 :=
  (hM.lintegral_le hP n.zero_le).trans (hM.lintegral_zero_le P hP)

/-- A test supermartingale sampled at monotone times `τ n` is a test supermartingale for the
filtration sampled at the same times. -/
theorem comp (hM : IsTestSupermartingale M ℱ S) {τ : ℕ → ℕ} (hτ : Monotone τ) :
    IsTestSupermartingale (fun n ↦ M (τ n)) (ℱ.comp hτ) S :=
  ⟨hM.toIsENNSupermartingale.comp hτ, fun _ hP ↦ hM.lintegral_le_one hP (τ 0)⟩

/-- Every value of a test supermartingale is an e-variable. -/
theorem isEVar (hM : IsTestSupermartingale M ℱ S) (n : ℕ) : IsEVar (M n) S :=
  ⟨hM.measurable n, fun _ hP ↦ hM.lintegral_le_one hP n⟩

/-- A test supermartingale is almost surely finite at every time. -/
theorem ae_lt_top (hM : IsTestSupermartingale M ℱ S) (hP : P ∈ S) :
    ∀ᵐ ω ∂P, ∀ n, M n ω < ∞ :=
  hM.toIsENNSupermartingale.ae_lt_top hP
    (hM.lintegral_zero_ne_top hP)

/-- The real values of a test supermartingale form a real supermartingale under every finite
member of the null. -/
theorem supermartingale_toReal (hM : IsTestSupermartingale M ℱ S) (hP : P ∈ S)
    [IsFiniteMeasure P] : Supermartingale (fun n ω ↦ (M n ω).toReal) ℱ P :=
  hM.toIsENNSupermartingale.supermartingale_toReal hP
    (hM.lintegral_zero_ne_top hP)

end IsTestSupermartingale

namespace IsTestMartingale

/-- Each value of a test martingale is measurable. -/
theorem measurable (hM : IsTestMartingale M ℱ S) (n : ℕ) : Measurable (M n) :=
  (hM.adapted n).mono (ℱ.le n) le_rfl

/-- A test martingale is a test supermartingale. -/
theorem isTestSupermartingale (hM : IsTestMartingale M ℱ S) : IsTestSupermartingale M ℱ S :=
  ⟨⟨hM.adapted, fun P hP n s hs ↦ (hM.setLIntegral_succ_eq P hP n s hs).le⟩,
    hM.lintegral_zero_le⟩

/-- A test martingale for `T` is one for every subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hM : IsTestMartingale M ℱ T) : IsTestMartingale M ℱ S :=
  ⟨hM.adapted, fun P hP ↦ hM.lintegral_zero_le P (hST hP),
    fun P hP ↦ hM.setLIntegral_succ_eq P (hST hP)⟩

/-- An adapted process quasi-surely equal at every time to a test martingale is
a test martingale. -/
theorem congr (hM : IsTestMartingale M ℱ S) (hM' : Adapted ℱ M')
    (h : ∀ n, M n =ᶠ[quasiSure S] M' n) : IsTestMartingale M' ℱ S :=
  ⟨hM', fun P hP ↦ (lintegral_congr_ae (ae_of_eventually_quasiSure (h 0) hP)).symm.trans_le
      (hM.lintegral_zero_le P hP),
    fun P hP n s hs ↦ by
      rw [← lintegral_congr_ae (ae_restrict_of_ae (ae_of_eventually_quasiSure (h (n + 1)) hP)),
        ← lintegral_congr_ae (ae_restrict_of_ae (ae_of_eventually_quasiSure (h n) hP))]
      exact hM.setLIntegral_succ_eq P hP n s hs⟩

/-- The set integrals of a test martingale over an `ℱ i`-measurable set are constant after
time `i`. -/
theorem setLIntegral_eq (hM : IsTestMartingale M ℱ S) (hP : P ∈ S) {i j : ℕ} (hij : i ≤ j)
    {s : Set Ω} (hs : MeasurableSet[ℱ i] s) :
    ∫⁻ ω in s, M j ω ∂P = ∫⁻ ω in s, M i ω ∂P := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact (hM.setLIntegral_succ_eq P hP j s (ℱ.mono hij s hs)).trans ih

/-- The expectations of a test martingale are constant. -/
theorem lintegral_eq (hM : IsTestMartingale M ℱ S) (hP : P ∈ S) (i j : ℕ) :
    ∫⁻ ω, M j ω ∂P = ∫⁻ ω, M i ω ∂P := by
  have h (n : ℕ) : ∫⁻ ω, M n ω ∂P = ∫⁻ ω, M 0 ω ∂P := by
    simpa using hM.setLIntegral_eq hP n.zero_le MeasurableSet.univ
  rw [h j, h i]

/-- The real values of a test martingale form a real martingale under every finite member of the
null. -/
theorem martingale_toReal (hM : IsTestMartingale M ℱ S) (hP : P ∈ S) [IsFiniteMeasure P] :
    Martingale (fun n ω ↦ (M n ω).toReal) ℱ P := by
  have hfin (n : ℕ) : ∫⁻ ω, M n ω ∂P ≠ ∞ := by
    rw [hM.lintegral_eq hP 0 n]
    exact hM.isTestSupermartingale.lintegral_zero_ne_top hP
  have hlt := hM.isTestSupermartingale.ae_lt_top hP
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (hM.adapted n).ennreal_toReal.stronglyMeasurable)
    (fun n ↦ integrable_toReal_of_lintegral_ne_top (hM.measurable n).aemeasurable (hfin n))
    fun n s hs ↦ ?_
  rw [integral_toReal (hM.measurable n).aemeasurable.restrict
      (ae_restrict_of_ae (hlt.mono fun ω hω ↦ hω n)),
    integral_toReal (hM.measurable (n + 1)).aemeasurable.restrict
      (ae_restrict_of_ae (hlt.mono fun ω hω ↦ hω (n + 1))),
    hM.setLIntegral_succ_eq P hP n s hs]

end IsTestMartingale

/-- The constant process `1` is a test martingale for every null of measures of mass at most
one. -/
theorem isTestMartingale_one (hS : ∀ P ∈ S, P univ ≤ 1) :
    IsTestMartingale 1 ℱ S :=
  ⟨fun _ ↦ measurable_const, fun P hP ↦ by simpa using hS P hP, fun _ _ _ _ _ ↦ rfl⟩

/-- An almost surely nonnegative real supermartingale is, through `ENNReal.ofReal`, an
`ℝ≥0∞`-valued supermartingale under `P`. -/
theorem _root_.MeasureTheory.Supermartingale.isENNSupermartingale_ofReal
    [SigmaFiniteFiltration P ℱ] {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_nonneg : ∀ n, 0 ≤ᵐ[P] M n) :
    IsENNSupermartingale (fun n ω ↦ ENNReal.ofReal (M n ω)) ℱ {P} := by
  refine ⟨fun n ↦ (hM.stronglyAdapted n).measurable.ennreal_ofReal, ?_⟩
  rintro P' rfl n s hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hM.integrable (n + 1)).restrict
      (ae_restrict_of_ae (hM_nonneg (n + 1))),
    ← ofReal_integral_eq_lintegral_ofReal (hM.integrable n).restrict
      (ae_restrict_of_ae (hM_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (hM.setIntegral_le n.le_succ hs)

/-- A real nonnegative supermartingale with initial expectation at most `1` is, through
`ENNReal.ofReal`, a test supermartingale for the null `{P}`. -/
theorem _root_.MeasureTheory.Supermartingale.isTestSupermartingale_ofReal
    [SigmaFiniteFiltration P ℱ] {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_nonneg : ∀ n, 0 ≤ᵐ[P] M n) (h0 : ∫ ω, M 0 ω ∂P ≤ 1) :
    IsTestSupermartingale (fun n ω ↦ ENNReal.ofReal (M n ω)) ℱ {P} := by
  refine ⟨hM.isENNSupermartingale_ofReal hM_nonneg, ?_⟩
  rintro P' rfl
  rw [← ofReal_integral_eq_lintegral_ofReal (hM.integrable 0) (hM_nonneg 0)]
  exact ENNReal.ofReal_le_one.2 h0

/-! ### Shifting time by one

Two filtrations with `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and `Filtration.piLE`
(`Filtration.piLT_add_one`), carry the same information one step apart. A process `M` for `𝒢`
corresponds to its shift `fun n ↦ M (n + 1)` for `ℱ`; conversely, when `𝒢 0` is trivial and the
null consists of probability measures, a test supermartingale for `ℱ` becomes one for `𝒢` by
starting it at `1`. -/

section Shift

variable {𝒢 : Filtration ℕ mΩ}

/-- The shift `fun n ↦ M (n + 1)` of an `ℝ≥0∞`-valued supermartingale for `𝒢` is one for any
filtration `ℱ` with `𝒢 (n + 1) = ℱ n`. -/
theorem IsENNSupermartingale.shift (hM : IsENNSupermartingale M 𝒢 S)
    (h : ∀ n, 𝒢 (n + 1) = ℱ n) : IsENNSupermartingale (fun n ↦ M (n + 1)) ℱ S where
  adapted := hM.adapted.shift h
  setLIntegral_succ_le P hP n s hs := hM.setLIntegral_succ_le P hP (n + 1) s ((h n).symm ▸ hs)

/-- The shift `fun n ↦ M (n + 1)` of a test supermartingale for `𝒢` is one for any filtration
`ℱ` with `𝒢 (n + 1) = ℱ n`. -/
theorem IsTestSupermartingale.shift (hM : IsTestSupermartingale M 𝒢 S)
    (h : ∀ n, 𝒢 (n + 1) = ℱ n) : IsTestSupermartingale (fun n ↦ M (n + 1)) ℱ S where
  toIsENNSupermartingale := hM.toIsENNSupermartingale.shift h
  lintegral_zero_le _ hP := hM.lintegral_le_one hP 1

/-- For filtrations with `𝒢 0 = ⊥` and `𝒢 (n + 1) = ℱ n`, such as `Filtration.piLT` and
`Filtration.piLE`, and a null of probability measures, a process `M` that starts at `1` is a test
supermartingale for `𝒢` exactly when its shift `fun n ↦ M (n + 1)` is one for `ℱ`. -/
theorem isTestSupermartingale_shift_iff (h₀ : 𝒢 0 = ⊥) (h : ∀ n, 𝒢 (n + 1) = ℱ n)
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hM₀ : M 0 = 1) :
    IsTestSupermartingale (fun n ↦ M (n + 1)) ℱ S ↔ IsTestSupermartingale M 𝒢 S := by
  refine ⟨fun hM ↦ ⟨⟨?_, fun P hP n s hs ↦ ?_⟩, fun P hP ↦ ?_⟩, fun hM ↦ hM.shift h⟩
  · exact (adapted_shift_iff h (hM₀ ▸ measurable_const)).1 hM.adapted
  · have := hS P hP
    rcases n with _ | n
    · -- an event known at time `0` is empty or everything
      rw [h₀, MeasurableSpace.measurableSet_bot_iff] at hs
      rcases hs with rfl | rfl
      · simp
      · simpa [hM₀] using hM.lintegral_zero_le P hP
    · exact hM.setLIntegral_succ_le P hP n s (h n ▸ hs)
  · have := hS P hP
    simp [hM₀]

end Shift

/-! ### Wealth processes -/

/-- **Wealth of a reinvesting gambler, without normalization.** For an `ℱ 0`-measurable initial
wealth `M₀` and factors `F k` that are `ℱ (k + 1)`-measurable conditional e-variables given `ℱ k`,
the wealth `M₀ * ∏ k < n, F k` is an `ℝ≥0∞`-valued supermartingale under every member of `S`. -/
theorem isENNSupermartingale_mul_prod {M₀ : Ω → ℝ≥0∞} (hM₀ : Measurable[ℱ 0] M₀)
    {F : ℕ → Ω → ℝ≥0∞} (hF_meas : ∀ k, Measurable[ℱ (k + 1)] (F k))
    (hF : ∀ k, IsCondEVar (F k) (ℱ k) S) :
    IsENNSupermartingale (fun n ω ↦ M₀ ω * ∏ k ∈ range n, F k ω) ℱ S := by
  refine ⟨adapted_mul_prod_range hM₀ hF_meas, fun P hP n s hs ↦ ?_⟩
  simp_rw [prod_range_succ, ← mul_assoc]
  exact (hF n).setLIntegral_mul_le (ℱ.le n) hP (adapted_mul_prod_range hM₀ hF_meas n) hs

/-- **Wealth of a reinvesting gambler.** For an `ℱ 0`-measurable initial wealth `M₀` with
expectation at most `1` under every member of `S`, and factors `F k` that are
`ℱ (k + 1)`-measurable conditional e-variables given `ℱ k`, the wealth
`M₀ * ∏ k < n, F k` is a test supermartingale. -/
theorem isTestSupermartingale_mul_prod {M₀ : Ω → ℝ≥0∞} (hM₀ : Measurable[ℱ 0] M₀)
    (hM₀_le : ∀ P ∈ S, ∫⁻ ω, M₀ ω ∂P ≤ 1) {F : ℕ → Ω → ℝ≥0∞}
    (hF_meas : ∀ k, Measurable[ℱ (k + 1)] (F k)) (hF : ∀ k, IsCondEVar (F k) (ℱ k) S) :
    IsTestSupermartingale (fun n ω ↦ M₀ ω * ∏ k ∈ range n, F k ω) ℱ S :=
  ⟨isENNSupermartingale_mul_prod hM₀ hF_meas hF, by simpa using hM₀_le⟩

/-- **Wealth of a reinvesting gambler, exact case.** For an `ℱ 0`-measurable initial wealth `M₀`
with expectation at most `1` under every member of `S`, and factors `F k` that are
`ℱ (k + 1)`-measurable exact conditional e-variables given `ℱ k`, the wealth
`M₀ * ∏ k < n, F k` is a test martingale. -/
theorem isTestMartingale_mul_prod {M₀ : Ω → ℝ≥0∞} (hM₀ : Measurable[ℱ 0] M₀)
    (hM₀_le : ∀ P ∈ S, ∫⁻ ω, M₀ ω ∂P ≤ 1) {F : ℕ → Ω → ℝ≥0∞}
    (hF_meas : ∀ k, Measurable[ℱ (k + 1)] (F k)) (hF : ∀ k, IsExactCondEVar (F k) (ℱ k) S) :
    IsTestMartingale (fun n ω ↦ M₀ ω * ∏ k ∈ range n, F k ω) ℱ S := by
  refine ⟨adapted_mul_prod_range hM₀ hF_meas, by simpa using hM₀_le, fun P hP n s hs ↦ ?_⟩
  simp_rw [prod_range_succ, ← mul_assoc]
  exact (hF n).setLIntegral_mul_eq (ℱ.le n) hP (adapted_mul_prod_range hM₀ hF_meas n) hs

/-- **Exponential supermartingale of conditional bets.** On any measurable space, let each `Z n` be
`ℱ (n + 1)`-measurable. If, under every member of `S`, each bet `exp (Z n)` is a conditional
e-variable given `ℱ n`, then `n ↦ exp (∑ k < n, Z k)` is an `ℝ≥0∞`-valued supermartingale under
every member of `S`. -/
theorem isENNSupermartingale_exp_sum {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Measurable[ℱ (n + 1)] (Z n))
    (h : ∀ n, IsCondEVar (fun ω ↦ ENNReal.ofReal (Real.exp (Z n ω))) (ℱ n) S) :
    IsENNSupermartingale (fun n ω ↦ ENNReal.ofReal (Real.exp (∑ k ∈ range n, Z k ω))) ℱ S := by
  -- the process is the product of the bets of the rounds before `n`
  have h_eq : (fun n ω ↦ ENNReal.ofReal (Real.exp (∑ k ∈ range n, Z k ω))) =
      fun n ω ↦ 1 * ∏ k ∈ range n, ENNReal.ofReal (Real.exp (Z k ω)) := by
    ext n ω
    rw [one_mul, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
  rw [h_eq]
  exact isENNSupermartingale_mul_prod measurable_const (fun n ↦ (hZ n).exp.ennreal_ofReal) h

/-- **Exponential supermartingale of conditional bets, real form.** Let each `Z n` be
`ℱ (n + 1)`-measurable. If, under the finite measure `P`, each bet `exp (Z n)` is a conditional
e-variable given `ℱ n`, then `n ↦ exp (∑ k < n, Z k)` is a supermartingale. -/
theorem supermartingale_exp_sum_of_isCondEVar [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, Measurable[ℱ (n + 1)] (Z n))
    (h : ∀ n, IsCondEVar (fun ω ↦ ENNReal.ofReal (Real.exp (Z n ω))) (ℱ n) {P}) :
    Supermartingale (fun n ω ↦ Real.exp (∑ k ∈ range n, Z k ω)) ℱ P := by
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    (isENNSupermartingale_exp_sum hZ h).supermartingale_toReal (mem_singleton P) (by simp)

/-- **Wealth of portfolios** [WSJ26]. For conditional e-variables `E k i` given `ℱ k` that are
`ℱ (k + 1)`-measurable, and `ℱ k`-measurable portfolios `w k` with `∑ i, w k ω i ≤ 1`, the wealth
`M₀ * ∏ k < n, ∑ i, w k ω i * E k i ω` is a test supermartingale for every `ℱ 0`-measurable
initial wealth `M₀` with expectation at most `1`. -/
theorem isTestSupermartingale_portfolio [Fintype ι] {M₀ : Ω → ℝ≥0∞}
    (hM₀ : Measurable[ℱ 0] M₀) (hM₀_le : ∀ P ∈ S, ∫⁻ ω, M₀ ω ∂P ≤ 1)
    {E : ℕ → ι → Ω → ℝ≥0∞} (hE_meas : ∀ k i, Measurable[ℱ (k + 1)] (E k i))
    (hE : ∀ k i, IsCondEVar (E k i) (ℱ k) S) {w : ℕ → Ω → ι → ℝ≥0∞}
    (hw : ∀ k i, Measurable[ℱ k] (fun ω ↦ w k ω i)) (hw_sum : ∀ k ω, ∑ i, w k ω i ≤ 1) :
    IsTestSupermartingale (fun n ω ↦ M₀ ω * ∏ k ∈ range n, ∑ i, w k ω i * E k i ω) ℱ S :=
  isTestSupermartingale_mul_prod hM₀ hM₀_le
    (fun k ↦ Finset.measurable_fun_sum _ fun i _ ↦
      ((hw k i).mono (ℱ.mono k.le_succ) le_rfl).mul (hE_meas k i))
    fun k ↦ isCondEVar_sum_mul (ℱ.le k) (hE k) (hw k) (hw_sum k)

/-- **Wealth of portfolios, exact case** [WSJ26]. For exact conditional e-variables `E k i` given
`ℱ k` that are `ℱ (k + 1)`-measurable, and `ℱ k`-measurable portfolios `w k` with
`∑ i, w k ω i = 1`, the wealth `M₀ * ∏ k < n, ∑ i, w k ω i * E k i ω` is a test martingale for
every `ℱ 0`-measurable initial wealth `M₀` with expectation at most `1`. -/
theorem isTestMartingale_portfolio [Fintype ι] {M₀ : Ω → ℝ≥0∞}
    (hM₀ : Measurable[ℱ 0] M₀) (hM₀_le : ∀ P ∈ S, ∫⁻ ω, M₀ ω ∂P ≤ 1)
    {E : ℕ → ι → Ω → ℝ≥0∞} (hE_meas : ∀ k i, Measurable[ℱ (k + 1)] (E k i))
    (hE : ∀ k i, IsExactCondEVar (E k i) (ℱ k) S) {w : ℕ → Ω → ι → ℝ≥0∞}
    (hw : ∀ k i, Measurable[ℱ k] (fun ω ↦ w k ω i)) (hw_sum : ∀ k ω, ∑ i, w k ω i = 1) :
    IsTestMartingale (fun n ω ↦ M₀ ω * ∏ k ∈ range n, ∑ i, w k ω i * E k i ω) ℱ S :=
  isTestMartingale_mul_prod hM₀ hM₀_le
    (fun k ↦ Finset.measurable_fun_sum _ fun i _ ↦
      ((hw k i).mono (ℱ.mono k.le_succ) le_rfl).mul (hE_meas k i))
    fun k ↦ isExactCondEVar_sum_mul (ℱ.le k) (hE k) (hw k) (hw_sum k)

/-- **Products of sequential e-variables** [RW, Proposition 7.20; GdHK24, Proposition 2]. For
conditional e-variables `E k` given `ℱ k` that are `ℱ (k + 1)`-measurable, `∏ k < n, E k` is a
test supermartingale for every null of measures of mass at most one. -/
theorem isTestSupermartingale_prod (hS : ∀ P ∈ S, P univ ≤ 1)
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ k, Measurable[ℱ (k + 1)] (E k))
    (hE : ∀ k, IsCondEVar (E k) (ℱ k) S) :
    IsTestSupermartingale (fun n ω ↦ ∏ k ∈ range n, E k ω) ℱ S := by
  simpa using isTestSupermartingale_portfolio (ℱ := ℱ) (ι := Unit) (M₀ := 1) (w := fun _ _ _ ↦ 1)
    measurable_const (fun P hP ↦ by simpa using hS P hP) (fun k _ ↦ hE_meas k)
    (fun k _ ↦ hE k) (fun _ _ ↦ measurable_const) (fun _ _ ↦ by simp)

/-- **Products of the sequential e-variables of a set of rounds.** If `E k` is an
`ℱ (k + 1)`-measurable conditional e-variable given `ℱ k` for every round `k` that satisfies `p`,
the product of the `E k` over the rounds `k < n` that satisfy `p` is a test supermartingale for
every null of measures of mass at most one. Nothing is assumed on the other rounds. -/
theorem isTestSupermartingale_prod_filter (hS : ∀ P ∈ S, P univ ≤ 1) {p : ℕ → Prop}
    [DecidablePred p] {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ k, p k → Measurable[ℱ (k + 1)] (E k))
    (hE : ∀ k, p k → IsCondEVar (E k) (ℱ k) S) :
    IsTestSupermartingale (fun n ω ↦ ∏ k ∈ range n with p k, E k ω) ℱ S := by
  have h := isTestSupermartingale_prod (ℱ := ℱ) (E := fun k ↦ if p k then E k else 1) hS
    (fun k ↦ by split_ifs with hk; exacts [hE_meas k hk, measurable_const])
    (fun k ↦ by split_ifs with hk; exacts [hE k hk, isCondEVar_one])
  simpa only [prod_filter, ite_apply, Pi.one_apply] using h

/-- **Products of sequential e-variables, exact case.** For exact conditional e-variables `E k`
given `ℱ k` that are `ℱ (k + 1)`-measurable, `∏ k < n, E k` is a test martingale for every null
of measures of mass at most one. -/
theorem isTestMartingale_prod (hS : ∀ P ∈ S, P univ ≤ 1)
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ k, Measurable[ℱ (k + 1)] (E k))
    (hE : ∀ k, IsExactCondEVar (E k) (ℱ k) S) :
    IsTestMartingale (fun n ω ↦ ∏ k ∈ range n, E k ω) ℱ S := by
  simpa using isTestMartingale_portfolio (ℱ := ℱ) (ι := Unit) (M₀ := 1) (w := fun _ _ _ ↦ 1)
    measurable_const (fun P hP ↦ by simpa using hS P hP) (fun k _ ↦ hE_meas k)
    (fun k _ ↦ hE k) (fun _ _ ↦ measurable_const) (fun _ _ ↦ by simp)

/-- **Betting** [RW, Definition 7.21; WSR24]. For conditional e-variables `E k` given `ℱ k` that
are `ℱ (k + 1)`-measurable, and `ℱ k`-measurable bets `c k ≤ 1`, the wealth
`∏ k < n, (1 - c k + c k * E k)` is a test supermartingale for every null of measures of mass at
most one. -/
theorem isTestSupermartingale_betting_condEVar (hS : ∀ P ∈ S, P univ ≤ 1)
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ k, Measurable[ℱ (k + 1)] (E k))
    (hE : ∀ k, IsCondEVar (E k) (ℱ k) S) {c : ℕ → Ω → ℝ≥0∞}
    (hc : ∀ k, Measurable[ℱ k] (c k)) (hc_le : ∀ k ω, c k ω ≤ 1) :
    IsTestSupermartingale (fun n ω ↦ ∏ k ∈ range n, (1 - c k ω + c k ω * E k ω)) ℱ S := by
  have := isTestSupermartingale_portfolio (ℱ := ℱ) (M₀ := 1) (w := fun k ω ↦ ![1 - c k ω, c k ω])
    (E := fun k ↦ ![1, E k]) measurable_const (fun P hP ↦ by simpa using hS P hP)
    (fun k i ↦ by fin_cases i <;> simp [measurable_one, hE_meas k])
    (fun k i ↦ by fin_cases i <;> simp [hE k])
    (fun k i ↦ by fin_cases i <;> simp [(hc k).const_sub, hc k])
    (fun k ω ↦ by simp [tsub_add_cancel_of_le (hc_le k ω)])
  simpa [Fin.sum_univ_two] using this

/-- **Betting, exact case.** For exact conditional e-variables `E k` given `ℱ k` that are
`ℱ (k + 1)`-measurable, and `ℱ k`-measurable bets `c k ≤ 1`, the wealth
`∏ k < n, (1 - c k + c k * E k)` is a test martingale for every null of measures of mass at most
one. -/
theorem isTestMartingale_betting_condEVar (hS : ∀ P ∈ S, P univ ≤ 1)
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ k, Measurable[ℱ (k + 1)] (E k))
    (hE : ∀ k, IsExactCondEVar (E k) (ℱ k) S) {c : ℕ → Ω → ℝ≥0∞}
    (hc : ∀ k, Measurable[ℱ k] (c k)) (hc_le : ∀ k ω, c k ω ≤ 1) :
    IsTestMartingale (fun n ω ↦ ∏ k ∈ range n, (1 - c k ω + c k ω * E k ω)) ℱ S := by
  have := isTestMartingale_portfolio (ℱ := ℱ) (M₀ := 1) (w := fun k ω ↦ ![1 - c k ω, c k ω])
    (E := fun k ↦ ![1, E k]) measurable_const (fun P hP ↦ by simpa using hS P hP)
    (fun k i ↦ by fin_cases i <;> simp [measurable_one, hE_meas k])
    (fun k i ↦ by fin_cases i <;> simp [hE k])
    (fun k i ↦ by fin_cases i <;> simp [(hc k).const_sub, hc k])
    (fun k ω ↦ by simp [tsub_add_cancel_of_le (hc_le k ω)])
  simpa [Fin.sum_univ_two] using this

/-! ### Test supermartingales as wealth processes -/

/-- The successive ratios `M (k + 1) / M k` of an `ℝ≥0∞`-valued supermartingale, with
`0 / 0 = 0` and `x / ∞ = 0`, are conditional e-variables given `ℱ k`. -/
theorem IsENNSupermartingale.isCondEVar_div (hM : IsENNSupermartingale M ℱ S) (k : ℕ) :
    IsCondEVar (fun ω ↦ M (k + 1) ω / M k ω) (ℱ k) S := by
  refine ⟨(hM.measurable (k + 1)).div (hM.measurable k), fun P hP s hs ↦ ?_⟩
  -- pull the `ℱ k`-measurable factor `𝟙_s / M k` out of the supermartingale inequality
  have hY : Measurable[ℱ k] (s.indicator fun ω ↦ (M k ω)⁻¹) := (hM.adapted k).inv.indicator hs
  calc ∫⁻ ω in s, M (k + 1) ω / M k ω ∂P
      = ∫⁻ ω, s.indicator (fun ω ↦ (M k ω)⁻¹) ω * M (k + 1) ω ∂P := by
        rw [← lintegral_indicator (ℱ.le k s hs)]
        congr 1 with ω
        by_cases hω : ω ∈ s <;> simp [hω, div_eq_mul_inv, mul_comm]
    _ ≤ ∫⁻ ω, s.indicator (fun ω ↦ (M k ω)⁻¹) ω * M k ω ∂P :=
        lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (ℱ.le k)
          (hM.measurable (k + 1)).aemeasurable (hM.measurable k).aemeasurable hY
          (hM.setLIntegral_succ_le P hP k)
    _ ≤ ∫⁻ ω, s.indicator 1 ω ∂P := lintegral_mono fun ω ↦ by
        by_cases hω : ω ∈ s <;> simp [hω, ENNReal.inv_mul_le_one]
    _ = P s := lintegral_indicator_one (ℱ.le k s hs)

/-- **`ℝ≥0∞`-valued supermartingales are wealth processes** [WSR24, Proposition 3]. An
`ℝ≥0∞`-valued supermartingale with finite initial expectation under `P` is `P`-almost surely its
initial value times the product of its successive ratios `M (k + 1) / M k`, with `0 / 0 = 0`;
these ratios are conditional e-variables (`IsENNSupermartingale.isCondEVar_div`). -/
theorem IsENNSupermartingale.ae_eq_mul_prod_div (hM : IsENNSupermartingale M ℱ S) (hP : P ∈ S)
    (h0 : ∫⁻ ω, M 0 ω ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ n, M n ω = M 0 ω * ∏ k ∈ range n, M (k + 1) ω / M k ω := by
  filter_upwards [hM.ae_eq_zero_of_eq_zero hP, hM.ae_lt_top hP h0] with ω hz hfin n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    rcases eq_or_ne (M n ω) 0 with h | h
    · simp [h, hz n h (n + 1) n.le_succ]
    · exact (ENNReal.mul_div_cancel h (hfin n).ne).symm

/-- **Test supermartingales are wealth processes** [WSR24, Proposition 3]. A test supermartingale
is almost surely, under every member of the null, its initial value times the product of its
successive ratios `M (k + 1) / M k`, with `0 / 0 = 0`, which are conditional e-variables. -/
theorem IsTestSupermartingale.ae_eq_mul_prod_div (hM : IsTestSupermartingale M ℱ S)
    (hP : P ∈ S) :
    ∀ᵐ ω ∂P, ∀ n, M n ω = M 0 ω * ∏ k ∈ range n, M (k + 1) ω / M k ω :=
  hM.toIsENNSupermartingale.ae_eq_mul_prod_div hP
    (hM.lintegral_zero_ne_top hP)

/-! ### Domination by a test martingale -/

/-- **Test supermartingales are dominated by test martingales.** For a member `P` of the null on
which the filtration is σ-finite, a test supermartingale `M` is below the test martingale for `P`
obtained by adding back its predictable decreases,
`M n + ∑ k < n, (M k - P⁻[M (k + 1)|ℱ k])`, which has the same initial value. This is the
martingale part of the Doob decomposition of `M`, computed in `ℝ≥0∞` with no integrability. -/
theorem IsTestSupermartingale.exists_isTestMartingale_ge [SigmaFiniteFiltration P ℱ]
    (hM : IsTestSupermartingale M ℱ S) (hP : P ∈ S) :
    ∃ M' : ℕ → Ω → ℝ≥0∞, IsTestMartingale M' ℱ {P} ∧ M' 0 = M 0 ∧ M ≤ M' := by
  -- the predictable decrease of round `k`, known at time `k`
  set D : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ M k ω - P⁻[M (k + 1)|ℱ k] ω with hD_def
  have hD (k : ℕ) : Measurable[ℱ k] (D k) := (hM.adapted k).sub (measurable_condLExp _ _ _)
  have hA (n : ℕ) : Measurable[ℱ n] fun ω ↦ ∑ k ∈ range n, D k ω :=
    Finset.measurable_sum _ fun k hk ↦ (hD k).mono (ℱ.mono (mem_range.1 hk).le) le_rfl
  refine ⟨fun n ω ↦ M n ω + ∑ k ∈ range n, D k ω,
    ⟨fun n ↦ (hM.adapted n).add (hA n), ?_, ?_⟩, by simp, fun n ω ↦ le_self_add⟩
  · intro Q hQ
    rw [mem_singleton_iff.1 hQ]
    simpa using hM.lintegral_zero_le P hP
  · intro Q hQ n s hs
    rw [mem_singleton_iff.1 hQ]
    -- the conditional expectation of `M (n + 1)` given `ℱ n` is below `M n`
    have hC : P⁻[M (n + 1)|ℱ n] ≤ᵐ[P] M n :=
      (condLExp_ae_le_iff_forall_setLIntegral_le (ℱ.le n) (hM.adapted n)).2
        (hM.setLIntegral_succ_le P hP n)
    have hA' : Measurable fun ω ↦ ∑ k ∈ range (n + 1), D k ω :=
      (hA (n + 1)).mono (ℱ.le (n + 1)) le_rfl
    rw [lintegral_add_right _ hA', ← setLIntegral_condLExp (ℱ.le n) P (M (n + 1)) hs,
      ← lintegral_add_right _ hA']
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hC] with ω hω
    have h : P⁻[M (n + 1)|ℱ n] ω + D n ω = M n ω := add_tsub_cancel_of_le hω
    rw [sum_range_succ, ← h]
    ring

/-! ### Pulling a known factor out of a supermartingale step -/

/-- A factor `Y` and a set `s` that are `ℱ n`-measurable can be pulled out of a step of an
`ℝ≥0∞`-valued supermartingale: `∫⁻ ω in s, Y ω * M (n + 1) ω ∂P ≤ ∫⁻ ω in s, Y ω * M n ω ∂P`. -/
theorem IsENNSupermartingale.setLIntegral_mul_succ_le (hM : IsENNSupermartingale M ℱ S)
    (hP : P ∈ S) {n : ℕ} {Y : Ω → ℝ≥0∞} (hY : Measurable[ℱ n] Y) {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, Y ω * M (n + 1) ω ∂P ≤ ∫⁻ ω in s, Y ω * M n ω ∂P :=
  setLIntegral_mul_le_setLIntegral_mul_of_forall_setLIntegral_le (ℱ.le n)
    (hM.measurable (n + 1)).aemeasurable (hM.measurable n).aemeasurable
    (hM.setLIntegral_succ_le P hP n) hY hs

/-! ### Minima -/

/-- The minimum of two `ℝ≥0∞`-valued supermartingales is a supermartingale. -/
theorem IsENNSupermartingale.inf (hM : IsENNSupermartingale M ℱ S)
    (hN : IsENNSupermartingale N ℱ S) : IsENNSupermartingale (M ⊓ N) ℱ S := by
  refine ⟨fun n ↦ (hM.adapted n).min (hN.adapted n), fun P hP n s hs ↦ ?_⟩
  -- split `s` according to which of `M n` and `N n` is the minimum, an `ℱ n`-measurable event
  have hT : MeasurableSet[ℱ n] {ω | M n ω ≤ N n ω} :=
    measurableSet_le (hM.adapted n) (hN.adapted n)
  rw [← lintegral_inter_add_sdiff _ s (ℱ.le n _ hT),
    ← lintegral_inter_add_sdiff _ s (ℱ.le n _ hT)]
  gcongr ?_ + ?_
  · calc ∫⁻ ω in s ∩ {ω | M n ω ≤ N n ω}, (M ⊓ N) (n + 1) ω ∂P
        ≤ ∫⁻ ω in s ∩ {ω | M n ω ≤ N n ω}, M (n + 1) ω ∂P :=
          lintegral_mono fun _ ↦ inf_le_left
      _ ≤ ∫⁻ ω in s ∩ {ω | M n ω ≤ N n ω}, M n ω ∂P :=
          hM.setLIntegral_succ_le P hP n _ (hs.inter hT)
      _ = ∫⁻ ω in s ∩ {ω | M n ω ≤ N n ω}, (M ⊓ N) n ω ∂P :=
          setLIntegral_congr_fun ((ℱ.le n _ hs).inter (ℱ.le n _ hT))
            fun _ hω ↦ (inf_eq_left.2 hω.2).symm
  · calc ∫⁻ ω in s \ {ω | M n ω ≤ N n ω}, (M ⊓ N) (n + 1) ω ∂P
        ≤ ∫⁻ ω in s \ {ω | M n ω ≤ N n ω}, N (n + 1) ω ∂P :=
          lintegral_mono fun _ ↦ inf_le_right
      _ ≤ ∫⁻ ω in s \ {ω | M n ω ≤ N n ω}, N n ω ∂P :=
          hN.setLIntegral_succ_le P hP n _ (hs.diff hT)
      _ = ∫⁻ ω in s \ {ω | M n ω ≤ N n ω}, (M ⊓ N) n ω ∂P :=
          setLIntegral_congr_fun ((ℱ.le n _ hs).diff (ℱ.le n _ hT))
            fun _ hω ↦ (inf_eq_right.2 (not_le.1 hω.2).le).symm

/-- The minimum of a test supermartingale and an `ℝ≥0∞`-valued supermartingale, in particular of
two test supermartingales, is a test supermartingale. -/
theorem IsTestSupermartingale.inf (hM : IsTestSupermartingale M ℱ S)
    (hN : IsENNSupermartingale N ℱ S) : IsTestSupermartingale (M ⊓ N) ℱ S :=
  ⟨hM.toIsENNSupermartingale.inf hN, fun P hP ↦
    (lintegral_mono fun _ ↦ inf_le_left).trans (hM.lintegral_zero_le P hP)⟩

/-- The minimum over finitely many `j` of the affine forms `∑ i, a n j i * X i n + a₀ n j` of
`ℝ≥0∞`-valued supermartingales `X i`, with `ℱ n`-measurable coefficients, is a supermartingale as
soon as each form of time `n`, evaluated at time `n + 1`, dominates the minimum at time `n + 1`.
The coefficients may change with time, which `IsENNSupermartingale.inf` does not allow. -/
theorem IsENNSupermartingale.iInf_affine {J : Type*} [Fintype ι] [Finite J] [Nonempty J]
    {X : ι → ℕ → Ω → ℝ≥0∞} (hX : ∀ i, IsENNSupermartingale (X i) ℱ S)
    {a : ℕ → J → ι → Ω → ℝ≥0∞} {a₀ : ℕ → J → Ω → ℝ≥0∞}
    (ha : ∀ n j i, Measurable[ℱ n] (a n j i)) (ha₀ : ∀ n j, Measurable[ℱ n] (a₀ n j))
    (hY : ∀ n j ω, ⨅ j', (∑ i, a (n + 1) j' i ω * X i (n + 1) ω + a₀ (n + 1) j' ω) ≤
      ∑ i, a n j i ω * X i (n + 1) ω + a₀ n j ω) :
    IsENNSupermartingale (fun n ω ↦ ⨅ j, (∑ i, a n j i ω * X i n ω + a₀ n j ω)) ℱ S := by
  have := Fintype.ofFinite J
  set Y : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨅ j, (∑ i, a n j i ω * X i n ω + a₀ n j ω)
  have hℓ (n : ℕ) (j : J) : Measurable[ℱ n] fun ω ↦ ∑ i, a n j i ω * X i n ω + a₀ n j ω :=
    (Finset.measurable_sum _ fun i _ ↦ (ha n j i).mul ((hX i).adapted n)).add (ha₀ n j)
  have hYm (n : ℕ) : Measurable[ℱ n] (Y n) := Measurable.iInf (hℓ n)
  refine ⟨hYm, fun P hP n s hs ↦ ?_⟩
  -- the form `j` attains the minimum at time `n` on `T j`
  set T : J → Set Ω := fun j ↦ {ω | Y n ω = ∑ i, a n j i ω * X i n ω + a₀ n j ω}
  have hT (j : J) : MeasurableSet[ℱ n] (T j) := measurableSet_eq_fun (hYm n) (hℓ n j)
  have hloc (j : J) (t : Set Ω) (ht : MeasurableSet[ℱ n] t) (htT : t ⊆ T j) :
      ∫⁻ ω in t, Y (n + 1) ω ∂P ≤ ∫⁻ ω in t, Y n ω ∂P := by
    have hint (m : ℕ) : ∫⁻ ω in t, (∑ i, a n j i ω * X i m ω + a₀ n j ω) ∂P =
        ∑ i, ∫⁻ ω in t, a n j i ω * X i m ω ∂P + ∫⁻ ω in t, a₀ n j ω ∂P := by
      rw [lintegral_add_right _ ((ha₀ n j).mono (ℱ.le n) le_rfl), lintegral_finsetSum]
      exact fun i _ ↦ ((ha n j i).mono (ℱ.le n) le_rfl).mul ((hX i).measurable m)
    calc ∫⁻ ω in t, Y (n + 1) ω ∂P
        ≤ ∫⁻ ω in t, (∑ i, a n j i ω * X i (n + 1) ω + a₀ n j ω) ∂P :=
          lintegral_mono fun ω ↦ hY n j ω
      _ ≤ ∫⁻ ω in t, (∑ i, a n j i ω * X i n ω + a₀ n j ω) ∂P := by
          rw [hint, hint]
          exact add_le_add (Finset.sum_le_sum fun i _ ↦
            (hX i).setLIntegral_mul_succ_le hP (ha n j i) ht) le_rfl
      _ = ∫⁻ ω in t, Y n ω ∂P :=
          setLIntegral_congr_fun (ℱ.le n t ht) fun ω hω ↦ (htT hω).symm
  -- glue the inequalities over the finitely many sets `T j`, which cover `Ω`
  have hglue (F : Finset J) : ∀ t, MeasurableSet[ℱ n] t → t ⊆ ⋃ j ∈ F, T j →
      ∫⁻ ω in t, Y (n + 1) ω ∂P ≤ ∫⁻ ω in t, Y n ω ∂P := by
    classical
    induction F using Finset.induction_on with
    | empty =>
      intro t _ htF
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at htF
      simp [htF]
    | insert j F _ ih =>
      intro t ht htF
      rw [← lintegral_inter_add_sdiff _ t (ℱ.le n _ (hT j)),
        ← lintegral_inter_add_sdiff (fun ω ↦ Y n ω) t (ℱ.le n _ (hT j))]
      refine add_le_add (hloc j _ (ht.inter (hT j)) Set.inter_subset_right)
        (ih _ (ht.diff (hT j)) fun ω hω ↦ ?_)
      have h := htF hω.1
      simp only [Finset.set_biUnion_insert, Set.mem_union] at h
      exact h.resolve_left hω.2
  refine hglue Finset.univ s hs fun ω _ ↦ ?_
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ ∑ i, a n j i ω * X i n ω + a₀ n j ω)
  exact Set.mem_biUnion (Finset.mem_univ j) (show ω ∈ T j by simp [T, Y, hj])

/-! ### Optional continuation and stopped processes -/

/-- The step of `stoppedProcess A τ * B` from time `n` to time `n + 1`, split at the
`ℱ n`-measurable event `{τ ≤ n}`: on it, `A` is already stopped; off it, `B` is still `1`. -/
private lemma setLIntegral_stoppedProcess_mul_eq {A B : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (hB : ∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ τ ω → B n ω = 1) {n j : ℕ}
    (hnj : n ≤ j) (hjn : j ≤ n + 1) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, (stoppedProcess A τ * B) j ω ∂P =
      ∫⁻ ω in s ∩ {ω | τ ω ≤ n}, stoppedProcess A τ n ω * B j ω ∂P +
        ∫⁻ ω in s \ {ω | τ ω ≤ n}, A j ω ∂P := by
  have hT := ℱ.le n _ (hτ.measurableSet_le n)
  rw [← lintegral_inter_add_sdiff _ s hT]
  congr 1
  · refine setLIntegral_congr_fun ((ℱ.le n _ hs).inter hT) fun ω hω ↦ ?_
    have hτn : τ ω ≤ n := hω.2
    simp only [Pi.mul_apply]
    rw [stoppedProcess_eq_of_ge (i := n) hτn,
      stoppedProcess_eq_of_ge (i := j) (hτn.trans (WithTop.coe_le_coe.2 hnj))]
  · refine setLIntegral_congr_fun ((ℱ.le n _ hs).diff hT) fun ω hω ↦ ?_
    have hjτ : (j : WithTop ℕ) ≤ τ ω := by
      have hnτ : (n : WithTop ℕ) < τ ω := not_le.1 hω.2
      cases h : τ ω with
      | top => exact le_top
      | coe k =>
        rw [h] at hnτ
        exact WithTop.coe_le_coe.2 (hjn.trans (WithTop.coe_lt_coe.1 hnτ))
    simp only [Pi.mul_apply]
    rw [stoppedProcess_eq_of_le (i := j) hjτ, hB j ω hjτ, mul_one]

/-- **Optional continuation of `ℝ≥0∞`-valued supermartingales** [RW, Proposition 7.9]. For
supermartingales `A` and `B` and a stopping time `τ` such that `B n = 1` whenever `n ≤ τ`, the
process `stoppedProcess A τ * B`, equal to `A` up to `τ` and to `A τ * B` after it, is a
supermartingale. -/
theorem IsENNSupermartingale.stoppedProcess_mul {A B : ℕ → Ω → ℝ≥0∞}
    (hA : IsENNSupermartingale A ℱ S) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hB : IsENNSupermartingale B ℱ S) (hB1 : ∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ τ ω → B n ω = 1) :
    IsENNSupermartingale (stoppedProcess A τ * B) ℱ S := by
  have hAτ := (hA.adapted.stronglyAdapted.stoppedProcess_of_discrete hτ).adapted
  refine ⟨hAτ.mul hB.adapted, fun P hP n s hs ↦ ?_⟩
  rw [setLIntegral_stoppedProcess_mul_eq hτ hB1 n.le_succ le_rfl hs,
    setLIntegral_stoppedProcess_mul_eq hτ hB1 le_rfl n.le_succ hs]
  exact add_le_add (hB.setLIntegral_mul_succ_le hP (hAτ n) (hs.inter (hτ.measurableSet_le n)))
    (hA.setLIntegral_succ_le P hP n _ (hs.diff (hτ.measurableSet_le n)))

/-- **Optional continuation of test supermartingales** [RW, Proposition 7.9]. For a test
supermartingale `A`, a stopping time `τ` and an `ℝ≥0∞`-valued supermartingale `B` such that
`B n = 1` whenever `n ≤ τ`, the process `stoppedProcess A τ * B`, which continues the evidence
`A τ` gathered up to `τ` with the new experiment `B`, is a test supermartingale. -/
theorem IsTestSupermartingale.stoppedProcess_mul {A B : ℕ → Ω → ℝ≥0∞}
    (hA : IsTestSupermartingale A ℱ S) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hB : IsENNSupermartingale B ℱ S) (hB1 : ∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ τ ω → B n ω = 1) :
    IsTestSupermartingale (stoppedProcess A τ * B) ℱ S :=
  ⟨hA.toIsENNSupermartingale.stoppedProcess_mul hτ hB hB1, fun P hP ↦ by
    simpa [stoppedProcess_eq_of_le, hB1 0 _ (by simp)] using hA.lintegral_zero_le P hP⟩

/-- **Optional continuation of test martingales** [RW, Proposition 7.9]. For a test martingale
`A`, a stopping time `τ` and an adapted `ℝ≥0∞`-valued process `B` whose set integrals over
`ℱ n`-measurable sets agree at times `n` and `n + 1` under every member of the null, such that
`B n = 1` whenever `n ≤ τ`, the process `stoppedProcess A τ * B` is a test martingale. -/
theorem IsTestMartingale.stoppedProcess_mul {A B : ℕ → Ω → ℝ≥0∞}
    (hA : IsTestMartingale A ℱ S) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hBa : Adapted ℱ B) (hB : ∀ P ∈ S, ∀ n s, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, B (n + 1) ω ∂P = ∫⁻ ω in s, B n ω ∂P)
    (hB1 : ∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ τ ω → B n ω = 1) :
    IsTestMartingale (stoppedProcess A τ * B) ℱ S := by
  have hAτ := (hA.adapted.stronglyAdapted.stoppedProcess_of_discrete hτ).adapted
  refine ⟨hAτ.mul hBa, fun P hP ↦ ?_, fun P hP n s hs ↦ ?_⟩
  · simpa [stoppedProcess_eq_of_le, hB1 0 _ (by simp)] using hA.lintegral_zero_le P hP
  rw [setLIntegral_stoppedProcess_mul_eq hτ hB1 n.le_succ le_rfl hs,
    setLIntegral_stoppedProcess_mul_eq hτ hB1 le_rfl n.le_succ hs]
  congr 1
  · exact setLIntegral_mul_eq_setLIntegral_mul_of_forall_setLIntegral_eq (ℱ.le n)
      ((hBa (n + 1)).mono (ℱ.le (n + 1)) le_rfl).aemeasurable
      ((hBa n).mono (ℱ.le n) le_rfl).aemeasurable (hB P hP n) (hAτ n)
      (hs.inter (hτ.measurableSet_le n))
  · exact hA.setLIntegral_succ_eq P hP n _ (hs.diff (hτ.measurableSet_le n))

/-- An `ℝ≥0∞`-valued supermartingale stopped at a stopping time is a supermartingale. -/
theorem IsENNSupermartingale.stoppedProcess (hM : IsENNSupermartingale M ℱ S)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsENNSupermartingale (stoppedProcess M τ) ℱ S := by
  simpa using hM.stoppedProcess_mul hτ (B := 1)
    ⟨fun _ ↦ measurable_const, fun _ _ _ _ _ ↦ le_rfl⟩ fun _ _ _ ↦ rfl

/-- A test supermartingale stopped at a stopping time is a test supermartingale. -/
theorem IsTestSupermartingale.stoppedProcess (hM : IsTestSupermartingale M ℱ S)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsTestSupermartingale (stoppedProcess M τ) ℱ S :=
  ⟨hM.toIsENNSupermartingale.stoppedProcess hτ, fun P hP ↦ by
    simpa [stoppedProcess_eq_of_le] using hM.lintegral_zero_le P hP⟩

/-- A test martingale stopped at a stopping time is a test martingale. -/
theorem IsTestMartingale.stoppedProcess (hM : IsTestMartingale M ℱ S) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) : IsTestMartingale (stoppedProcess M τ) ℱ S := by
  simpa using hM.stoppedProcess_mul hτ (B := 1) (fun _ ↦ measurable_const)
    (fun _ _ _ _ _ ↦ rfl) fun _ _ _ ↦ rfl

/-! ### Mixtures -/

section Mixture

variable {Θ : Type*} {mΘ : MeasurableSpace Θ} {π : Measure Θ} {M : Θ → ℕ → Ω → ℝ≥0∞}

/-- Integrals of a mixture over a set and over the mixing measure can be swapped. -/
private lemma setLIntegral_lintegral_swap [SFinite π] (hP : SFinite P)
    (hM_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] fun p : Θ × Ω ↦ M p.1 n p.2) (n : ℕ) (s : Set Ω) :
    ∫⁻ ω in s, ∫⁻ θ, M θ n ω ∂π ∂P = ∫⁻ θ, ∫⁻ ω in s, M θ n ω ∂P ∂π :=
  lintegral_lintegral_swap
    (((hM_meas n).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le n)) le_rfl).comp
      measurable_swap).aemeasurable

/-- A mixture over a probability measure of processes whose initial values have expectation at
most `1` has initial value with expectation at most `1`. -/
private lemma lintegral_lintegral_le_one [IsProbabilityMeasure π] (hP : SFinite P)
    (hM_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] fun p : Θ × Ω ↦ M p.1 n p.2)
    (hM : ∀ θ, ∫⁻ ω, M θ 0 ω ∂P ≤ 1) : ∫⁻ ω, ∫⁻ θ, M θ 0 ω ∂π ∂P ≤ 1 := by
  calc ∫⁻ ω, ∫⁻ θ, M θ 0 ω ∂π ∂P = ∫⁻ θ, ∫⁻ ω, M θ 0 ω ∂P ∂π := by
        simpa using setLIntegral_lintegral_swap (π := π) hP hM_meas 0 univ
    _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono hM
    _ = 1 := by simp

/-- **Mixtures of `ℝ≥0∞`-valued supermartingales.** For an s-finite measure `π` and a family
`M θ` of supermartingales, jointly measurable in `(θ, ω)` for `ℱ n` at every time `n`, the
mixture `∫⁻ θ, M θ n ω ∂π` is a supermartingale for every null `S` of s-finite measures. No
integrability is needed. -/
theorem isENNSupermartingale_lintegral [SFinite π] (hS : ∀ P ∈ S, SFinite P)
    (hM_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] fun p : Θ × Ω ↦ M p.1 n p.2)
    (hM : ∀ θ, IsENNSupermartingale (M θ) ℱ S) :
    IsENNSupermartingale (fun n ω ↦ ∫⁻ θ, M θ n ω ∂π) ℱ S := by
  refine ⟨adapted_lintegral hM_meas, fun P hP n s hs ↦ ?_⟩
  rw [setLIntegral_lintegral_swap (hS P hP) hM_meas, setLIntegral_lintegral_swap (hS P hP) hM_meas]
  exact lintegral_mono fun θ ↦ (hM θ).setLIntegral_succ_le P hP n s hs

/-- **Mixtures of test supermartingales.** For a probability measure `π` and a family `M θ` of
test supermartingales, jointly measurable in `(θ, ω)` for `ℱ n` at every time `n`, the mixture
`∫⁻ θ, M θ n ω ∂π` is a test supermartingale for every null of s-finite measures. -/
theorem isTestSupermartingale_lintegral [IsProbabilityMeasure π] (hS : ∀ P ∈ S, SFinite P)
    (hM_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] fun p : Θ × Ω ↦ M p.1 n p.2)
    (hM : ∀ θ, IsTestSupermartingale (M θ) ℱ S) :
    IsTestSupermartingale (fun n ω ↦ ∫⁻ θ, M θ n ω ∂π) ℱ S :=
  ⟨isENNSupermartingale_lintegral hS hM_meas fun θ ↦ (hM θ).toIsENNSupermartingale,
    fun P hP ↦ lintegral_lintegral_le_one (hS P hP) hM_meas fun θ ↦ (hM θ).lintegral_zero_le P hP⟩

/-- **Mixtures of test martingales.** For a probability measure `π` and a family `M θ` of test
martingales, jointly measurable in `(θ, ω)` for `ℱ n` at every time `n`, the mixture
`∫⁻ θ, M θ n ω ∂π` is a test martingale for every null of s-finite measures. -/
theorem isTestMartingale_lintegral [IsProbabilityMeasure π] (hS : ∀ P ∈ S, SFinite P)
    (hM_meas : ∀ n, Measurable[mΘ.prod (ℱ n)] fun p : Θ × Ω ↦ M p.1 n p.2)
    (hM : ∀ θ, IsTestMartingale (M θ) ℱ S) :
    IsTestMartingale (fun n ω ↦ ∫⁻ θ, M θ n ω ∂π) ℱ S := by
  refine ⟨adapted_lintegral hM_meas, fun P hP ↦ ?_, fun P hP n s hs ↦ ?_⟩
  · exact lintegral_lintegral_le_one (hS P hP) hM_meas fun θ ↦ (hM θ).lintegral_zero_le P hP
  rw [setLIntegral_lintegral_swap (hS P hP) hM_meas, setLIntegral_lintegral_swap (hS P hP) hM_meas]
  exact lintegral_congr fun θ ↦ (hM θ).setLIntegral_succ_eq P hP n s hs

end Mixture

section CountableMixture

variable [Countable ι] {c : ι → ℝ≥0∞} {M : ι → ℕ → Ω → ℝ≥0∞}

/-- **Countable sums of `ℝ≥0∞`-valued supermartingales** are supermartingales. Unlike for
`isENNSupermartingale_lintegral`, nothing is assumed on the measures of the null. -/
theorem isENNSupermartingale_tsum (hM : ∀ i, IsENNSupermartingale (M i) ℱ S) :
    IsENNSupermartingale (fun n ω ↦ ∑' i, M i n ω) ℱ S := by
  -- `Measurable.tsum` takes the σ-algebra as an anonymous instance, so `ℱ n` is installed as one
  refine ⟨fun n ↦ letI := ℱ n; Measurable.tsum fun i ↦ (hM i).adapted n,
    fun P hP n s hs ↦ ?_⟩
  rw [lintegral_tsum fun i ↦ ((hM i).measurable _).aemeasurable,
    lintegral_tsum fun i ↦ ((hM i).measurable _).aemeasurable]
  exact tsum_le_tsum fun i ↦ (hM i).setLIntegral_succ_le P hP n s hs

/-- **Countable mixtures of test supermartingales.** A combination of countably many test
supermartingales with weights of sum at most one is a test supermartingale
[EVR26, e-values atlas]. -/
theorem isTestSupermartingale_tsum_mul (hc : ∑' i, c i ≤ 1)
    (hM : ∀ i, IsTestSupermartingale (M i) ℱ S) :
    IsTestSupermartingale (fun n ω ↦ ∑' i, c i * M i n ω) ℱ S :=
  ⟨isENNSupermartingale_tsum fun i ↦ (hM i).toIsENNSupermartingale.const_mul (c i), fun P hP ↦
    lintegral_tsum_mul_le (fun i ↦ ((hM i).measurable 0).aemeasurable)
      (fun i ↦ (hM i).lintegral_zero_le P hP) hc⟩

/-- **Countable mixtures of test martingales.** A combination of countably many test martingales
with weights of sum at most one is a test martingale [EVR26, e-values atlas]. -/
theorem isTestMartingale_tsum_mul (hc : ∑' i, c i ≤ 1) (hM : ∀ i, IsTestMartingale (M i) ℱ S) :
    IsTestMartingale (fun n ω ↦ ∑' i, c i * M i n ω) ℱ S := by
  -- `Measurable.tsum` takes the σ-algebra as an anonymous instance, so `ℱ n` is installed as one
  refine ⟨fun n ↦ letI := ℱ n; Measurable.tsum fun i ↦ ((hM i).adapted n).const_mul (c i),
    fun P hP ↦ lintegral_tsum_mul_le (fun i ↦ ((hM i).measurable 0).aemeasurable)
      (fun i ↦ (hM i).lintegral_zero_le P hP) hc, fun P hP n s hs ↦ ?_⟩
  rw [lintegral_tsum_const_mul c fun i ↦ ((hM i).measurable _).aemeasurable,
    lintegral_tsum_const_mul c fun i ↦ ((hM i).measurable _).aemeasurable]
  exact tsum_congr fun i ↦ by rw [(hM i).setLIntegral_succ_eq P hP n s hs]

variable (M) in
/-- For countably many test supermartingales, some test supermartingale is at least a positive
multiple of each of them [EVR26, e-values atlas]. -/
theorem exists_isTestSupermartingale_forall_mul_le (hM : ∀ i, IsTestSupermartingale (M i) ℱ S) :
    ∃ M' : ℕ → Ω → ℝ≥0∞, IsTestSupermartingale M' ℱ S ∧
      ∀ i, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ n ω, c * M i n ω ≤ M' n ω := by
  obtain ⟨c, hc0, hc⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ι
  exact ⟨_, isTestSupermartingale_tsum_mul hc.le hM, fun i ↦ ⟨c i, (hc0 i).ne', fun n ω ↦
    le_tsum (fun i ↦ c i * M i n ω) i⟩⟩

variable (M) in
/-- For countably many test martingales, some test martingale is at least a positive multiple of
each of them [EVR26, e-values atlas]. -/
theorem exists_isTestMartingale_forall_mul_le (hM : ∀ i, IsTestMartingale (M i) ℱ S) :
    ∃ M' : ℕ → Ω → ℝ≥0∞, IsTestMartingale M' ℱ S ∧
      ∀ i, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ n ω, c * M i n ω ≤ M' n ω := by
  obtain ⟨c, hc0, hc⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ι
  exact ⟨_, isTestMartingale_tsum_mul hc.le hM, fun i ↦ ⟨c i, (hc0 i).ne', fun n ω ↦
    le_tsum (fun i ↦ c i * M i n ω) i⟩⟩

end CountableMixture

end ProbabilityTheory
