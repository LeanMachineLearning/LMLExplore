/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Basic
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.ProductMeasure.Blocks
public import LMLExplore.Probability.ProductMeasure.Restart

/-!
# Bets on the first observations of an i.i.d. sequence

The observations are the coordinates of `ℕ → 𝓧`, and the null is the i.i.d. null `iidNull S₁` of a
set `S₁` of laws on `𝓧`. A bet on the first `n` observations is an e-variable `f` for `iidNull S₁`
that is a function of the first `n` coordinates, `Measurable[Filtration.piLT n] f`: its expectation
is at most `1` under the i.i.d. law of every member of the null. The wealth of a gambler who bets on
blocks of observations [RR26, Definitions 2.3–2.5] is built from such bets by a few operations,
which this file shows produce bets again:

* **skipping** the first `n` observations: `g ∘ (shift 𝓧)^[n]`, a bet read on the observations
  after the first `n`, whose law under an i.i.d. law is that of `g`;
* **concatenation** with a shifted continuation: `f ω * g ((shift 𝓧)^[n] ω)`, a bet `f` on the
  first `n` observations followed by a bet `g` on the next ones, whose expectations multiply since
  the two are independent under an i.i.d. law;
* **mixtures** `∑ i, w i * f i`, countable or finite, with weights of sum at most `1`
  (`ProbabilityTheory.isEVar_tsum_mul`, `ProbabilityTheory.isEVar_finsetSum_mul`, for any null);
* **weighted shift-prefix mixtures** `shiftPrefixMixture w M n`, summing over shifts `s < n` the
  weight `w s` times the bet `M (n - s)` read after skipping the first `s` observations; when the
  underlying bets `M` are adapted to `Filtration.piLT`, the mixture is a function of the first
  `n` observations;
* **skipping or betting**: a mixture of a skip and of finitely many bets on the first observations,
  each followed by a bet on the next ones;
* **parsing into blocks**: the product `seqBlockProd m V k` of a bet `V` on `m` observations over
  the first `k` consecutive blocks of `m` observations;
* **restart at a stopping time**: a round of duration `σ`, a stopping time, and payoff `V`, known
  at time `σ`, restarted on the fresh observations each time it ends; the product
  `restartPayoff σ V j` of the payoffs of the first `j` rounds, on the event that they end within
  the first `N` observations; and, for a payoff `c ρ ^ σ`, the average of these products over
  `j ≤ N`, which pays at least `(N + 1)⁻¹ c ^ (restartCount σ N) ρ ^ N`.

A bet read on the observations after the first `t` is moreover a conditional e-variable given the
first `t` observations, which an i.i.d. law makes independent of the next ones. The products of
bets read on consecutive blocks of observations are therefore a test supermartingale for the
filtration `Filtration.piLT` of the observations sampled at the starts of the blocks.

Two more operations produce e-processes, for any filtration and any null. **Holding** a bet from
the time it is known on, alone or in a countable mixture, turns bets into e-processes
(`ProbabilityTheory.isEProcess_indicator_le`, `ProbabilityTheory.isEProcess_tsum_ite_le_mul`).
**Lifting** turns the wealth of a gambler who bets on blocks, an e-process for the filtration at
the ends of the blocks, into an e-process for the filtration of the observations
(`ProbabilityTheory.IsEProcess.extend`).

Each operation also keeps track of the observations the bet has seen, as measurability at a time of
the filtration `Filtration.piLT` of the observations: `MeasureTheory.measurable_piLT_shift_iterate`
for a bet read after the first observations, `MeasureTheory.measurable_piLT_seqBlockProd` for the
products over blocks. A sequence of bets, the `n`-th on the first `n` observations, is a process
adapted to that filtration. For a measurable function, being measurable at time `n` is the same as
depending on the first `n` coordinates only (`Filtration.measurable_piLT_of_dependsOn`,
`Measurable.dependsOn_of_piLT`), which is how the payoffs of the restarted rounds are described
(`ProbabilityTheory.DependsOnBefore.dependsOn_indicator_le`).

## Main definitions

* `shiftPrefixMixture w M n`: the weighted shift-prefix mixture, summing over `s ∈ Finset.range n`
  the weight `w s` times the bet `M (n - s)` read after shifting `s` observations.

## Main statements

* `shiftPrefixMixture_apply`: the defining finite-sum equality for `shiftPrefixMixture`.
* `adapted_shiftPrefixMixture`: if `M` is adapted to the first-observation filtration, then
  `shiftPrefixMixture w M` is adapted to it.
* `isEVar_shiftPrefixMixture`: at time `n`, only the bets `M (n - s)` for shifts `s < n` must be
  e-variables for the i.i.d. null, and the sum of the included weights `w s` is at most `1`; then
  `shiftPrefixMixture w M n` is an e-variable for the i.i.d. null.
* `mul_le_shiftPrefixMixture`: an individual included weighted summand is bounded by
  `shiftPrefixMixture w M n`.
* `ProbabilityTheory.IsEVar.comp_shift_iterate`: a bet read after the first `n` observations is a
  bet.
* `ProbabilityTheory.IsEVar.mul_comp_shift_iterate`: the concatenation of a bet on the first `n`
  observations with a bet on the next ones is a bet.
* `ProbabilityTheory.isEVar_mul_comp_shift_iterate_add_mul_sum`: the mixture of a skip and of
  concatenations of bets is a bet.
* `ProbabilityTheory.IsEVar.isCondEVar_comp_shift_iterate`: a bet read after the first `t`
  observations is a conditional e-variable given the first `t` observations.
* `ProbabilityTheory.isTestSupermartingale_prod_comp_shift_iterate`: the products of bets on
  consecutive blocks of observations form a test supermartingale.
* `ProbabilityTheory.isEVar_seqBlockProd`: the product over blocks of a bet on `m` observations,
  for the null `sampleNull S₁ m` of `m`-samples, is a bet for the i.i.d. null.
* `ProbabilityTheory.isEVar_indicator_restartPayoff`: the payoff of the first `j` restarted rounds,
  on the event that they end within the first `N` observations, is a bet.
* `ProbabilityTheory.isEVar_restartCount`: for rounds that each pay an e-variable `c ρ ^ σ`, the
  bet `(n + 1)⁻¹ c ^ N_n ρ ^ n` on the number `N_n` of rounds completed within the first `n`
  observations.

## Implementation notes

The restart theorem `ProbabilityTheory.isEVar_indicator_restartPayoff` is adapted from
`EValuesResearch/Results/BipolarRateAux.lean` (commit `dd4072f`) in the paper project
`RemyDegenne/evalues_research`, where it is used to prove the Wald inequality at the bipolar rate
of [EVR26, Note 01]. The bet on the completed rounds `ProbabilityTheory.isEVar_restartCount` is
adapted from `Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `625030a`: restarting an alarm time capped at a constant
gives such rounds, and this bet is a form of the bet of the proof of Theorem 4.8 of [Ram26].

## References

* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1,
  Definitions 2.3–2.5.
* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 01,
  `results/01-bipolar-rate.md`.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory
open TauCeti.Probability (shift measurable_shift_iterate)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {f g : (ℕ → 𝓧) → ℝ≥0∞}

/-- **Skipping observations.** An e-variable for the i.i.d. null, read on the observations after
the first `n`, is an e-variable for the i.i.d. null, which is invariant under the shift
(`ProbabilityTheory.mapNull_shift_iterate_iidNull`). -/
theorem IsEVar.comp_shift_iterate (hg : IsEVar g (iidNull S₁)) (n : ℕ) :
    IsEVar (fun ω ↦ g ((shift 𝓧)^[n] ω)) (iidNull S₁) :=
  (isEVar_mapNull_iff (measurable_shift_iterate n) hg.measurable).1
    (by rwa [mapNull_shift_iterate_iidNull])

/-- **Weighted shift-prefix mixture.** With weights `w` indexed by the skipped prefix, a family
`M` of bets, and time `n`, the mixture `shiftPrefixMixture w M n` sums, over `s ∈ Finset.range n`,
`w s` times the bet `M (n - s)` read after shifting `s` observations. -/
noncomputable def shiftPrefixMixture (w : ℕ → ℝ≥0∞) (M : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ∑ s ∈ Finset.range n, w s * M (n - s) ((shift 𝓧)^[s] ω)

/-- The defining equality for the weighted shift-prefix mixture, for arbitrary weights `w`,
a family `M` of bets, time `n`, and observation sequence `ω`. -/
@[simp]
theorem shiftPrefixMixture_apply (w : ℕ → ℝ≥0∞) (M : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) :
    shiftPrefixMixture w M n ω = ∑ s ∈ Finset.range n, w s * M (n - s) ((shift 𝓧)^[s] ω) :=
  (rfl)
/-- A single summand of the weighted shift-prefix mixture is at most the mixture itself,
for any shift `s < n`, arbitrary weights `w`, family of bets `M`, and observation
sequence `ω`. -/
theorem mul_le_shiftPrefixMixture {w : ℕ → ℝ≥0∞} {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    {n s : ℕ} (hs : s < n) (ω : ℕ → 𝓧) :
    w s * M (n - s) ((shift 𝓧)^[s] ω) ≤ shiftPrefixMixture w M n ω := by
  rw [shiftPrefixMixture_apply]
  exact Finset.single_le_sum
    (f := fun i ↦ w i * M (n - i) ((shift 𝓧)^[i] ω))
    (fun _ _ ↦ bot_le) (Finset.mem_range.2 hs)

/-- The weighted shift-prefix mixture is adapted to the first-observation filtration
whenever the underlying bets are adapted. -/
theorem adapted_shiftPrefixMixture {w : ℕ → ℝ≥0∞} {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hM : Adapted Filtration.piLT M) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (shiftPrefixMixture w M) := fun n ↦ by
  refine Finset.measurable_sum _ fun s hs ↦ ((hM (n - s)).comp ?_).const_mul _
  exact measurable_piLT_shift_iterate (Nat.add_sub_cancel' (Finset.mem_range.1 hs).le).le

/-- The shift-prefix mixture of e-variables for the i.i.d. null is an e-variable for it, when
the weights in the finite sum total at most one and each bet used in the sum, `M (n - s)` for
`s < n`, is an e-variable for the i.i.d. null: a mixture of bets read after skipping
observations. -/
theorem isEVar_shiftPrefixMixture {w : ℕ → ℝ≥0∞} {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (n : ℕ) (hM : ∀ s < n, IsEVar (M (n - s)) (iidNull S₁))
    (hw : ∑ s ∈ Finset.range n, w s ≤ 1) :
    IsEVar (shiftPrefixMixture w M n) (iidNull S₁) := by
  unfold shiftPrefixMixture
  exact isEVar_finsetSum_mul _ (fun s hs ↦ (hM s (Finset.mem_range.1 hs)).comp_shift_iterate s) hw

/-- **A bet on fresh observations is a conditional e-variable.** An e-variable for the i.i.d. null,
read on the observations after the first `t`, is a conditional e-variable for the i.i.d. null given
the first `t` observations, time `t` of the filtration `Filtration.piLT`. -/
theorem IsEVar.isCondEVar_comp_shift_iterate (hg : IsEVar g (iidNull S₁)) (t : ℕ) :
    IsCondEVar (fun ω ↦ g ((shift 𝓧)^[t] ω)) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) t)
      (iidNull S₁) := by
  refine (hg.comp_shift_iterate t).isCondEVar_of_indep (Filtration.le _ t)
    (forall_mem_iidNull.2 fun P _ ↦ ?_)
  by_cases hP : IsProbabilityMeasure P
  · -- under an i.i.d. law, the observations after the first `t` are independent of the first `t`
    rw [Filtration.piLT_eq_comap_initSeg, ← IndepFun_iff_Indep]
    exact (indepFun_initSeg_shift_iterate P t).symm.comp hg.measurable measurable_id
  · rw [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ P) (i := 0) hP]
    exact (Indep_iff _ _ _).2 fun _ _ _ _ ↦ by simp

/-- **Concatenation of bets.** For an e-variable `f` for the i.i.d. null that is a function of the
first `n` observations and an e-variable `g` for the i.i.d. null, the bet `f` on the first `n`
observations followed by the bet `g` on the next ones, `ω ↦ f ω * g ((shift 𝓧)^[n] ω)`, is an
e-variable for the i.i.d. null. If `g` is a function of the first `m` observations, the
concatenation is a function of the first `n + m` (`MeasureTheory.measurable_piLT_shift_iterate`).
-/
theorem IsEVar.mul_comp_shift_iterate {n : ℕ} (hf : IsEVar f (iidNull S₁))
    (hfn : Measurable[Filtration.piLT n] f) (hg : IsEVar g (iidNull S₁)) :
    IsEVar (fun ω ↦ f ω * g ((shift 𝓧)^[n] ω)) (iidNull S₁) :=
  ⟨hf.measurable.mul (hg.measurable.comp (measurable_shift_iterate n)), fun _ hμ ↦
    ((hg.isCondEVar_comp_shift_iterate n).lintegral_mul_le (Filtration.le _ n) hμ hfn).trans
      (hf.lintegral_le_one hμ)⟩

/-- **Skipping or betting.** With weight `a`, skip the first `n` observations and continue with the
bet `W`; with weight `b`, choose `i ∈ I` with weight `w i`, of sum at most `1`, bet `G i` on the
first `ℓ i` observations and continue with the bet `V i` on the next ones. If `a + b = 1`, this
mixture of e-variables for the i.i.d. null is an e-variable for the i.i.d. null. -/
theorem isEVar_mul_comp_shift_iterate_add_mul_sum {ι : Type*} {I : Finset ι} {a b : ℝ≥0∞}
    (hab : a + b = 1) {w : ι → ℝ≥0∞} (hw : ∑ i ∈ I, w i ≤ 1) {W : (ℕ → 𝓧) → ℝ≥0∞}
    (hW : IsEVar W (iidNull S₁)) {G V : ι → (ℕ → 𝓧) → ℝ≥0∞} {ℓ : ι → ℕ}
    (hG : ∀ i ∈ I, IsEVar (G i) (iidNull S₁))
    (hGℓ : ∀ i ∈ I, Measurable[Filtration.piLT (ℓ i)] (G i))
    (hV : ∀ i ∈ I, IsEVar (V i) (iidNull S₁)) (n : ℕ) :
    IsEVar (fun ω ↦ a * W ((shift 𝓧)^[n] ω) +
      b * ∑ i ∈ I, w i * (G i ω * V i ((shift 𝓧)^[ℓ i] ω))) (iidNull S₁) :=
  convex_isEVar (iidNull S₁) (hW.comp_shift_iterate n)
    (isEVar_finsetSum_mul I (fun i hi ↦ (hG i hi).mul_comp_shift_iterate (hGℓ i hi) (hV i hi)) hw)
    zero_le zero_le hab

/-- **Bets on consecutive blocks.** Let `g j` be an e-variable for the i.i.d. null that is a
function of the first `ℓ j` observations, and read it on the block of `ℓ j` observations after the
first `t j`, with `t j + ℓ j ≤ t (j + 1)`. The products over `j < k` of these bets form a test
supermartingale for the i.i.d. null and the filtration of the observations sampled at the times
`t k`. -/
theorem isTestSupermartingale_prod_comp_shift_iterate {t ℓ : ℕ → ℕ}
    (hℓ : ∀ j, t j + ℓ j ≤ t (j + 1)) {g : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hg : ∀ j, IsEVar (g j) (iidNull S₁)) (hgℓ : ∀ j, Measurable[Filtration.piLT (ℓ j)] (g j)) :
    IsTestSupermartingale (fun k ω ↦ ∏ j ∈ Finset.range k, g j ((shift 𝓧)^[t j] ω))
      ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp
        (monotone_nat_of_le_succ fun j ↦ (Nat.le_add_right _ _).trans (hℓ j)))
      (iidNull S₁) := by
  refine isTestSupermartingale_prod (measure_univ_le_one_of_mem_iidNull S₁) (fun j ↦ ?_)
    fun j ↦ ?_
  · -- the block `j` ends by the time `t (j + 1)`
    rw [Filtration.measurable_comp_iff]
    exact (hgℓ j).comp (measurable_piLT_shift_iterate (hℓ j))
  · rw [Filtration.comp_apply]
    exact (hg j).isCondEVar_comp_shift_iterate (t j)

/-- **Parsing into blocks.** For an e-variable `V` of `m` observations for the null
`sampleNull S₁ m` of `m`-samples, its product `seqBlockProd m V k` over the first `k` consecutive
blocks of `m` observations is an e-variable for the i.i.d. null, a function of the first `k * m`
observations (`MeasureTheory.measurable_piLT_seqBlockProd`). -/
theorem isEVar_seqBlockProd {m : ℕ} {V : (Fin m → 𝓧) → ℝ≥0∞}
    (hV : IsEVar V (sampleNull S₁ m)) (k : ℕ) :
    IsEVar (seqBlockProd m V k) (iidNull S₁) :=
  isEVar_iidNull_iff.2 ⟨measurable_seqBlockProd hV.measurable k, fun P hP _ ↦ by
    rw [lintegral_seqBlockProd_const P hV.measurable]
    exact pow_le_one₀ (by positivity) (hV.lintegral_le_one (pi_mem_sampleNull hP))⟩

/-- The payoff of `j + 1` rounds within `N` observations: that of the first `j` rounds, within
`N` observations, times that of the next round within the observations left. -/
private lemma indicator_restartTime_succ_le {σ : (ℕ → 𝓧) → ℕ} {V : (ℕ → 𝓧) → ℝ≥0∞} (j N : ℕ)
    (ω : ℕ → 𝓧) :
    {ω | restartTime σ (j + 1) ω ≤ N}.indicator (restartPayoff σ V (j + 1)) ω =
      {ω | restartTime σ j ω ≤ N}.indicator (fun ω ↦ restartPayoff σ V j ω *
        {x | σ x ≤ N - restartTime σ j ω}.indicator V ((shift 𝓧)^[restartTime σ j ω] ω)) ω := by
  simp only [Set.indicator, Set.mem_ofPred_eq, restartTime_succ, restartPayoff_succ]
  by_cases h1 : restartTime σ j ω ≤ N
  · by_cases h2 : σ ((shift 𝓧)^[restartTime σ j ω] ω) ≤ N - restartTime σ j ω
    · simp [h1, h2, show restartTime σ j ω + σ ((shift 𝓧)^[restartTime σ j ω] ω) ≤ N by omega]
    · simp [h1, h2, show ¬ restartTime σ j ω + σ ((shift 𝓧)^[restartTime σ j ω] ω) ≤ N by omega]
  · simp [h1, show ¬ restartTime σ j ω + σ ((shift 𝓧)^[restartTime σ j ω] ω) ≤ N by omega]

/-- **Restart at a stopping time.** Let a round have a duration `σ`, a stopping time counted in
observations, and a payoff `V` known at time `σ`, such that the payoff on each event `{σ ≤ n}` is
an e-variable for the i.i.d. null. Restart the round on the fresh observations each time it ends.
Then the product `restartPayoff σ V j` of the payoffs of the first `j` rounds, on the event that
they end within the first `N` observations, is an e-variable for the i.i.d. null. It is a function
of the first `N` observations (`ProbabilityTheory.DependsOnBefore.dependsOn_indicator_le`, with
`ProbabilityTheory.dependsOnBefore_restartTime` and
`ProbabilityTheory.dependsOnBefore_restartPayoff`). -/
theorem isEVar_indicator_restartPayoff {σ : (ℕ → 𝓧) → ℕ} {V : (ℕ → 𝓧) → ℝ≥0∞}
    (hσ : DependsOnBefore σ σ) (hV : DependsOnBefore σ V) (hσm : Measurable σ)
    (hVσ : ∀ n : ℕ, IsEVar ({ω | σ ω ≤ n}.indicator V) (iidNull S₁)) (j N : ℕ) :
    IsEVar ({ω | restartTime σ j ω ≤ N}.indicator (restartPayoff σ V j)) (iidNull S₁) := by
  -- the payoff is the supremum of its restrictions to the events `{σ ≤ n}`
  have hVm : Measurable V := by
    convert Measurable.iSup fun n : ℕ ↦ (hVσ n).measurable with ω
    refine le_antisymm (le_iSup_of_le (σ ω) ?_) (iSup_le fun n ↦ Set.indicator_le_self _ _ ω)
    rw [Set.indicator_of_mem (s := {ω' | σ ω' ≤ σ ω}) (le_refl (σ ω))]
  refine isEVar_iidNull_iff.2 ⟨(measurable_restartPayoff hσm hVm j).indicator
    (measurable_restartTime hσm j measurableSet_Iic), fun P hP _ ↦ ?_⟩
  set μ := Measure.infinitePi (fun _ : ℕ ↦ P)
  induction j generalizing N with
  | zero =>
    calc ∫⁻ ω, {ω | restartTime σ 0 ω ≤ N}.indicator (restartPayoff σ V 0) ω ∂μ
    _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun ω ↦
      (Set.indicator_le_self _ _ ω).trans_eq (restartPayoff_zero σ V ω)
    _ = 1 := by simp
  | succ j ih =>
    have hT := dependsOnBefore_restartTime hσ j
    have hTm := measurable_restartTime hσm j
    have hf := dependsOnBefore_restartPayoff hσ hV j
    have hfm := measurable_restartPayoff hσm hVm j
    simp_rw [indicator_restartTime_succ_le]
    refine (hT.lintegral_indicator_mul_comp_shift_iterate_le_mul hTm hf hfm
      (g := fun t ↦ {ω | σ ω ≤ N - t}.indicator V) (fun t ↦ (hVσ (N - t)).measurable) P
      fun t _ ↦ (hVσ (N - t)).lintegral_le_one (infinitePi_mem_iidNull hP)).trans ?_
    exact (mul_one _).trans_le (ih N)

/-- **The bet on the completed rounds.** Let every round, of duration a stopping time `σ ≥ 1`,
pay `c ρ ^ σ`, an e-variable for the i.i.d. null, with `ρ ≤ 1`. Then
`(n + 1)⁻¹ c ^ N_n ρ ^ n`, with `N_n = restartCount σ n` the number of rounds completed within the
first `n` observations, is an e-variable for the i.i.d. null. It is a function of the first `n`
observations (`ProbabilityTheory.dependsOn_restartCount`). -/
theorem isEVar_restartCount {σ : (ℕ → 𝓧) → ℕ} (hσ : DependsOnBefore σ σ) (hσm : Measurable σ)
    (hσ1 : ∀ ω, 1 ≤ σ ω) {c ρ : ℝ≥0∞} (hρ : ρ ≤ 1)
    (hV : IsEVar (fun ω ↦ c * ρ ^ σ ω) (iidNull S₁)) (n : ℕ) :
    IsEVar (fun ω ↦ (n + 1 : ℝ≥0∞)⁻¹ * (c ^ restartCount σ n ω * ρ ^ n)) (iidNull S₁) := by
  -- the average over `k ≤ n` of the payoffs of the first `k` rounds when they end by time `n`
  have hmix := isEVar_finsetSum_mul (Finset.range (n + 1)) (w := fun _ ↦ (n + 1 : ℝ≥0∞)⁻¹)
    (fun k _ ↦ isEVar_indicator_restartPayoff hσ
      (dependsOnBefore_iff.2 fun _ _ _ h hu ↦ by simp only [dependsOnBefore_iff.1 hσ h hu]) hσm
      (fun t ↦ hV.mono_ae (hV.measurable.indicator (hσm measurableSet_Iic))
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_le_self _ _ ω)) k n)
    (by simp [ENNReal.mul_inv_cancel])
  refine hmix.mono_ae ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact ((measurable_from_nat (f := fun t : ℕ ↦ c ^ t)).comp
      (measurable_restartCount hσm n)).mul_const _ |>.const_mul _
  -- it is at least its term at the rounds completed by time `n`
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (restartCount_le (σ := σ) n ω))))
  rw [Set.indicator_of_mem (restartTime_restartCount_le hσ1 n ω), restartPayoff_const_mul_pow]
  exact mul_le_mul_right (mul_le_mul_right
    (pow_le_pow_of_le_one zero_le hρ (restartTime_restartCount_le hσ1 n ω)) _) _

end ProbabilityTheory
