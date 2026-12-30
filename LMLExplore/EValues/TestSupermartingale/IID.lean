/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.ProductMeasure.Blocks
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.EValues.EProcess.SequentialTest
import LMLExplore.Probability.Moments.SubGaussian.Bounded
import LMLExplore.Probability.ProductMeasure

/-!
# Products of i.i.d. copies of an e-variable

Let `e` be an e-variable for a null `S` of probability measures on `𝓧`. Evaluated along a
sequence `ω : ℕ → 𝓧`, the products `∏ i < n, e (ω i)` of copies of `e` form a test
supermartingale, hence an e-process, for the i.i.d. null `{P ^ ℕ | P ∈ S}` and the filtration
`Filtration.piLT`, whose time `n` has seen the `n` observations `ω 0, …, ω (n - 1)`. This is the
i.i.d. instance of the products of e-variables for the sequential null
(`ProbabilityTheory.IsEVar.isTestSupermartingale_prod_sequentialNull`): under `P ^ ℕ`, the
observation `ω n` has law `P` given the first `n` observations, so the i.i.d. null is contained in
the sequential null of the constant one-step null `S`
(`ProbabilityTheory.iidNull_subset_sequentialNull`). More generally, an e-process on sequences
for the laws under which, for some `P ∈ S`, every observation has law `P` given the strict past is
an e-process for the i.i.d. null (`ProbabilityTheory.IsEProcess.iidNull`).

The blocks of `m` observations of an i.i.d. sequence are i.i.d., of law the `m`-fold product
(`MeasureTheory.measurePreserving_seqBlock_infinitePi`). Applied to them, Ville's inequality for
these e-processes bounds the probability that the product `seqBlockProd m V k` of a function `V`
of `m` observations over the first `k` blocks ever reaches a level `c` by `c⁻¹`, when `V` has
expectation at most `1` under the `m`-fold product of `P`.

On a countable alphabet, let the increment of round `k` be `D (u k ω) (ω k)`, with `u` adapted to
`Filtration.piLT`, so that the function `D (u k ω)` is chosen from the past, bounded, and of
nonnegative mean under `P`. Under the i.i.d. law of `P`, the products over `k < n` of
`exp (-s D (u k ω) (ω k) - s ^ 2 L ^ 2 / 2)` are test supermartingales by Hoeffding's lemma
(`LMLExplore.lintegral_ofReal_exp_neg_mul_sub_le_one`), so they are almost surely bounded by
Ville's inequality, and the sums of the increments are eventually at least `-ε n` for every
`ε > 0`, almost surely.

## Main statements

* `ProbabilityTheory.IsEVar.isTestSupermartingale_prod_piLT`: the products of copies of an
  e-variable form a test supermartingale for the i.i.d. null.
* `ProbabilityTheory.IsEVar.isEProcess_prod_piLT`: they form an e-process for the i.i.d. null.
* `ProbabilityTheory.isEProcess_iidNull_iff`: the e-processes for the i.i.d. null of a set `S` of
  measures are the adapted e-processes for the i.i.d. law of every probability measure of `S`.
* `ProbabilityTheory.IsEProcess.iidNull`: on sequences, an e-process for the laws under which, for
  some `P ∈ S`, the conditional law of every observation given the strict past is `P`, is an
  e-process for the i.i.d. laws of the members of `S`.
* `ProbabilityTheory.iUnion_sequentialNull_subset_iUnion_sequentialNull_seqBlock`: if, for some
  `P ∈ S`, the conditional law of every observation `X n` given `ℱ n` is `P`, then the conditional
  law of the `j`-th block of `m` observations given `ℱ (j * m)` is the `m`-fold product of `P`, for
  every `j`.
* `ProbabilityTheory.measure_exists_le_seqBlockProd_le`: Ville's inequality for products over
  blocks.
* `ProbabilityTheory.ae_forall_eventually_neg_mul_le_sum_of_abs_le`: predictable bounded
  increments of nonnegative mean have sums eventually at least `-ε n`, almost surely.

## Implementation notes

The statement of `ProbabilityTheory.measure_exists_le_seqBlockProd_le` is adapted from
`EValuesResearch/Results/NumeraireAux.lean` (commit `dd4072f`) in the paper project
`RemyDegenne/evalues_research`, where it is proved by optional stopping for the product stopped
when it reaches `c`; here it is Ville's inequality for the e-process
`ProbabilityTheory.IsEVar.isEProcess_prod_piLT` along the blocks.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S : Set (Measure 𝓧)} {e : 𝓧 → ℝ≥0∞}

/-- **Products of copies of an e-variable form a test supermartingale.** If `e` is an e-variable
for a null `S` of probability measures, the products `∏ i < n, e (ω i)` form a test
supermartingale for the i.i.d. null `{P ^ ℕ | P ∈ S}` and `Filtration.piLT`. -/
theorem IsEVar.isTestSupermartingale_prod_piLT (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (he : IsEVar e S) :
    IsTestSupermartingale (fun n ω ↦ ∏ i : Fin n, e (ω i))
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S) := by
  have h := (he.isTestSupermartingale_prod_sequentialNull (X := fun k (ω : ℕ → 𝓧) ↦ ω k)
    fun k ↦ Filtration.measurable_piLT_apply k.lt_succ_self).anti_set
    (iidNull_subset_sequentialNull hS)
  convert h using 3 with n ω
  exact Fin.prod_univ_eq_prod_range (fun i ↦ e (ω i)) n

/-- **Products of copies of an e-variable form an e-process.** If `e` is an e-variable for a null
`S` of probability measures, the products `∏ i < n, e (ω i)` form an e-process for the i.i.d.
null `{P ^ ℕ | P ∈ S}` and `Filtration.piLT`. -/
theorem IsEVar.isEProcess_prod_piLT (hS : ∀ P ∈ S, IsProbabilityMeasure P) (he : IsEVar e S) :
    IsEProcess (fun n ω ↦ ∏ i : Fin n, e (ω i))
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S) :=
  (he.isTestSupermartingale_prod_piLT hS).isEProcess

/-- The e-processes for the i.i.d. null of a set `S` of measures are the adapted processes that are
e-processes for the i.i.d. law of every probability measure of `S`: the i.i.d. law of any other
measure is `0`. -/
theorem isEProcess_iidNull_iff {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} {ℱ : Filtration ℕ MeasurableSpace.pi} :
    IsEProcess E ℱ (iidNull S) ↔ Adapted ℱ E ∧ ∀ P ∈ S, IsProbabilityMeasure P →
      IsEProcess E ℱ {Measure.infinitePi fun _ : ℕ ↦ P} := by
  refine ⟨fun h ↦ ⟨h.adapted, fun P hP _ ↦
    h.anti_set (Set.singleton_subset_iff.2 (infinitePi_mem_iidNull hP))⟩, fun ⟨hE, h⟩ ↦
    isEProcess_iff_forall_singleton.2 ⟨hE, forall_mem_iidNull.2 fun P hP ↦ ?_⟩⟩
  by_cases hPp : IsProbabilityMeasure P
  · exact h P hP hPp
  · rw [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ P) (i := 0) hPp]
    exact .of_lintegral_le_one hE fun τ _ N _ μ hμ ↦ by simp [Set.mem_singleton_iff.1 hμ]

/-- **From the sequential nulls to the i.i.d. null.** Let `E` be an e-process for the probability
measures on `ℕ → 𝓧` under which, for some `P ∈ S`, the conditional law of every observation given
the strict past is `P`. Then `E` is an e-process for the i.i.d. laws of the members of `S`, for
every set `S` of measures: the i.i.d. law of a measure that is not a probability measure is `0`. -/
theorem IsEProcess.iidNull {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsEProcess E Filtration.piLT
      (⋃ P ∈ S, sequentialNull (fun _ _ ↦ {P}) (fun k ω ↦ ω k) Filtration.piLT)) :
    IsEProcess E Filtration.piLT (iidNull S) :=
  isEProcess_iidNull_iff.2 ⟨hE.adapted, fun P hP _ ↦
    hE.anti_set (Set.singleton_subset_iff.2 (Set.mem_iUnion₂.2
      ⟨P, hP, infinitePi_mem_sequentialNull fun _ ↦ .of_forall fun _ ↦ rfl⟩))⟩

/-- **From the observations to the blocks.** Consider the probability measures under which, for some
`P ∈ S`, the conditional law of every observation `X n` given `ℱ n` is `P`. Under each of them, for
some member `R` of `sampleNull S m`, the `m`-fold product of `P`, the conditional law of the `j`-th
block of `m` observations given `ℱ (j * m)` is `R`, for every `j`. -/
theorem iUnion_sequentialNull_subset_iUnion_sequentialNull_seqBlock {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓧} (S : Set (Measure 𝓧))
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (m : ℕ) :
    ⋃ P ∈ S, sequentialNull (fun _ _ ↦ {P}) X ℱ ⊆
      ⋃ R ∈ sampleNull S m, sequentialNull (fun _ _ ↦ {R})
        (fun j ω ↦ seqBlock m j fun n ↦ X n ω) (ℱ.comp (mul_left_mono (a := m))) := by
  refine Set.iUnion₂_subset fun P hP μ hμ ↦ Set.mem_iUnion₂.2 ⟨_, pi_mem_sampleNull hP, ?_⟩
  have h := ((mem_sequentialNull_singleton_iff hX).1 hμ).seqBlock_of_const m
  exact (mem_sequentialNull_singleton_iff h.measurable).2 h

/-- **Ville's inequality for products over blocks.** If a function `V` of `m` observations has
expectation at most `1` under the `m`-fold product of `P`, then under the i.i.d. law of `P` the
product of `V` over the first `k` blocks of `m` observations reaches `c` for some `k` with
probability at most `c⁻¹`. -/
theorem measure_exists_le_seqBlockProd_le (P : Measure 𝓧) [IsProbabilityMeasure P] {m : ℕ}
    {V : (Fin m → 𝓧) → ℝ≥0∞} (hV : Measurable V)
    (hVP : ∫⁻ x, V x ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 1) (c : ℝ≥0∞) :
    Measure.infinitePi (fun _ : ℕ ↦ P) {ω | ∃ k, c ≤ seqBlockProd m V k ω} ≤ c⁻¹ := by
  -- the products of copies of `V` along the sequence of the blocks
  have hE := (show IsEVar V {Measure.pi fun _ : Fin m ↦ P} from
    ⟨hV, fun _ h ↦ h ▸ hVP⟩).isEProcess_prod_piLT (fun _ h ↦ h ▸ inferInstance)
  have hblocks := measurePreserving_seqBlock_infinitePi (fun _ ↦ P) m
  have hset : {ω | ∃ k, c ≤ seqBlockProd m V k ω} = (fun ω j ↦ seqBlock m j ω) ⁻¹'
      {y | ∃ n, c ≤ ∏ i : Fin n, V (y i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      Fin.prod_univ_eq_prod_range (fun i ↦ V (seqBlock m i ω)), ← seqBlockProd_def]
  have hmeas : MeasurableSet {y : ℕ → Fin m → 𝓧 | ∃ n, c ≤ ∏ i : Fin n, V (y i)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const
      (Finset.measurable_prod _ fun i _ ↦ hV.comp (measurable_pi_apply _))
  rw [hset, hblocks.measure_preimage hmeas.nullMeasurableSet]
  exact hE.measure_exists_le_le (infinitePi_mem_iidNull rfl) c

/-- **A sum is bounded below by a bounded exponential product.** For `s > 0`, if the product over
`k < n` of `exp (-s x k - s² L² / 2)` is less than `N`, then the sum of the `x k` over `k < n` is
at least `-log N / s - n s L²`. -/
private lemma neg_log_div_sub_le_sum_of_prod_lt {s L : ℝ} (hs : 0 < s) {x : ℕ → ℝ} {n N : ℕ}
    (h : ∏ k ∈ Finset.range n, ENNReal.ofReal (Real.exp (-s * x k - s ^ 2 * L ^ 2 / 2)) < N) :
    -(Real.log N) / s - n * (s * L ^ 2) ≤ ∑ k ∈ Finset.range n, x k := by
  rw [← ENNReal.ofReal_exp_sum] at h
  have hN0 : (0 : ℝ) < N := by
    have h0 : (0 : ℝ≥0∞) < N := lt_of_le_of_lt zero_le h
    exact_mod_cast h0
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff hN0] at h
  have h' := (Real.lt_log_iff_exp_lt hN0).2 h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at h'
  have : -(Real.log N) / s ≤ ∑ k ∈ Finset.range n, x k + n * (s * L ^ 2) := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (mul_nonneg (sq_nonneg s) (sq_nonneg L))]
  linarith

/-- **Predictable bounded increments of nonnegative mean have sums eventually at least `-ε n`.**
On a countable alphabet with measurable singletons, let `u` be a process adapted to
`Filtration.piLT`, and `D` a function bounded by `L` such that the increment `D (u k ω)` of round
`k`, chosen from the past, has a nonnegative mean under `P` for every `k` and `ω`. Then, under the
i.i.d. law of `P`, almost surely, for every `ε > 0`, the sums `∑ k < n, D (u k ω) (ω k)` are
eventually at least `-ε n`. The exponential products `∏ k < n, exp (-s D (u k ω) (ω k) - s² L² / 2)`
are test supermartingales by Hoeffding's lemma, hence almost surely bounded by Ville's
inequality. -/
theorem ae_forall_eventually_neg_mul_le_sum_of_abs_le [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure 𝓧)
    [IsProbabilityMeasure P] {u : ℕ → (ℕ → 𝓧) → β}
    (hu : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) u) {D : β → 𝓧 → ℝ} {L : ℝ}
    (hDL : ∀ b x, |D b x| ≤ L) (hmean : ∀ k ω, 0 ≤ ∫ x, D (u k ω) x ∂P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, -ε * n ≤ ∑ k ∈ Finset.range n, D (u k ω) (ω k) := by
  -- a bound at least `1`
  obtain ⟨L, hL1, hDL⟩ : ∃ L' : ℝ, 1 ≤ L' ∧ ∀ b x, |D b x| ≤ L' :=
    ⟨max L 1, le_max_right _ _, fun b x ↦ (hDL b x).trans (le_max_left _ _)⟩
  -- the exponential test supermartingales, for `s m = 1 / ((m + 1) L)`
  set sm : ℕ → ℝ := fun m ↦ 1 / ((m + 1) * L) with hsm
  have hsm0 (m : ℕ) : 0 < sm m := by
    simp only [hsm]
    positivity
  set g : ℕ → ℕ → (ℕ → 𝓧) → 𝓧 → ℝ≥0∞ := fun m k ω y ↦
    ENNReal.ofReal (Real.exp (-sm m * D (u k ω) y - sm m ^ 2 * L ^ 2 / 2)) with hg
  have hW (m : ℕ) : IsTestSupermartingale (fun n ω ↦ ∏ k ∈ Finset.range n, g m k ω (ω k))
      Filtration.piLT {Measure.infinitePi fun _ : ℕ ↦ P} := by
    -- given the past, the factor is an e-variable by Hoeffding's lemma
    refine (isTestSupermartingale_prod_sequentialNull (S₁ := fun _ _ ↦ {P}) (r := g m)
      (fun k ↦ Filtration.measurable_piLT_apply k.lt_succ_self)
      (hu.measurable_uncurry_comp_piLT_of_countable fun b y ↦
        ENNReal.ofReal (Real.exp (-sm m * D b y - sm m ^ 2 * L ^ 2 / 2))) fun k ω ↦
        ⟨measurable_of_countable _, fun ν hν ↦ ?_⟩).anti_set (Set.singleton_subset_iff.2
          (infinitePi_mem_sequentialNull fun _ ↦ .of_forall fun _ ↦ rfl))
    rw [Set.mem_singleton_iff.1 hν]
    exact LMLExplore.lintegral_ofReal_exp_neg_mul_sub_le_one
      (measurable_of_countable _).aemeasurable (.of_forall fun y ↦ abs_le.1 (hDL _ y))
      (hmean k ω) (hsm0 m).le
  -- Ville's inequality: almost surely, each of them is bounded
  have hbdd : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P), ∀ m, ∃ N : ℕ, ∀ n,
      ∏ k ∈ Finset.range n, g m k ω (ω k) < N :=
    ae_all_iff.2 fun m ↦ IsEProcess.ae_exists_forall_lt_natCast
      (hW m).isEProcess (Set.mem_singleton _)
  filter_upwards [hbdd] with ω hb ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * L / ε)
  obtain ⟨N, hN⟩ := hb m
  set s := sm m with hs
  have hs0 := hsm0 m
  have hsL2 : s * L ^ 2 ≤ ε / 2 := by
    have hm1 : 2 * L < ε * (m + 1) := by
      have := (div_lt_iff₀ hε).1 hm
      nlinarith
    have : s * L ^ 2 = L / (m + 1) := by
      simp only [hs, hsm]
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  -- the sum, from the bound on the exponential process
  have hlower (n : ℕ) : -(Real.log N) / s - n * (s * L ^ 2) ≤
      ∑ k ∈ Finset.range n, D (u k ω) (ω k) :=
    neg_log_div_sub_le_sum_of_prod_lt hs0 (by simpa only [hg, ← hs] using hN n)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 2 * (Real.log N / s) / ε ≤ n₀ := exists_nat_ge _
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hn' : 2 * (Real.log N / s) ≤ ε * n :=
    (div_le_iff₀' hε).1 (hn₀.trans (by exact_mod_cast hn))
  have hnL := mul_le_mul_of_nonneg_left hsL2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h1 := hlower n
  have hneg : -(Real.log N) / s = -(Real.log N / s) := by ring
  nlinarith

end ProbabilityTheory
