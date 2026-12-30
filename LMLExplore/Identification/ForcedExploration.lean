/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.ExpFamily.Deviation
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import LMLExplore.MeasureTheory.OuterMeasure.BorelCantelli
import LMLExplore.Topology.Order.Basic

/-!
# Concentration of the empirical means under sufficient exploration

A sampling rule *explores sufficiently* if every arm is pulled a growing number of times: the
D-tracking rule of Track-and-Stop guarantees `√t - K / 2 - 1 < N_a(t)` at every round, whatever the
observations (`LMLExplore.Identification.sqrt_sub_sub_one_lt_pullCount`), while other sampling
rules, such as Top Two rules, explore only on events of high probability. On an event `G` on which
every arm has `m` pulls after `t₀` rounds, the empirical means `μ̂_a(t)` of all the arms stay in
given neighbourhoods `(l a, u a)` of the means `μ a` at every round `t ≥ t₀`, except on a part of
`G` of probability exponentially small in `m`. This is [GK16, Lemma 19], the concentration step of
the asymptotic optimality of Track-and-Stop: on the events `E_T` that the empirical means are close
to `μ` from round `h(T)` on, the empirical optimal allocations are close to `w*(μ)`, and the
events `E_T` fail with probabilities that sum to a finite value, as the generic reduction
`LMLExplore.Identification.IdentTask.eventually_expectedStoppingTime_glrt_le` requires. The
exploration is an event rather than a property of every run, so that the statements apply to rules
that explore only with high probability; forced exploration is the case `G = Set.univ`.

The empirical means are those of a statistic `g` of the observations; for real rewards, `g = id`
gives the empirical means of the rewards, and `g = (· ^ 2)` those of their squares, from which
empirical variances are computed. The statistic of an observation of each arm `a` is dominated on
`Set.univ` by the member of mean `μ a` of an exponential family `(ρ a, T a)` with divergence `d_a`
(for instance its law is that member). For one arm, the probability that, at some round, it has at
least `m` pulls and an empirical mean outside `(l a, u a)` is bounded by the Cramér–Chernoff bound
and a union bound over the numbers of pulls `s ≥ m` in LML's i.i.d. reward stream
(`LMLExplore.measure_exists_le_pullCount_and_empMean_notMem_Ioo_le`). On `G`, a union bound over
the arms gives the bound
`∑ a, (exp (-m d_a(u a, μ a)) / (1 - exp (-d_a(u a, μ a))) + exp (-m d_a(l a, μ a)) / (1 - …))`.
The bound holds at all rounds `t ≥ t₀` at once, with no upper horizon, which improves on the
`B T exp (-C T^(1/8))` of [GK16, Lemma 19].

## Main definitions

* `LMLExplore.Identification.exploredHist α 𝓨 n`: the histories of `n` rounds in which every arm
  has at least `√n / 2` pulls.

## Main statements

* `LMLExplore.Identification.measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_le`: the
  probability that some arm `a` has, at some round, at least `m` pulls and an empirical mean outside
  `(l a, u a)` is at most the sum over the arms of the one-arm bounds, with no assumption of
  exploration. `tsum_measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_ne_top` sums these
  probabilities over `T`, for `m T` pulls with `m T / log T → ∞`.
* `LMLExplore.Identification.measure_exists_ge_empMean_notMem_Ioo_le`: [GK16, Lemma 19] for any
  algorithm and any event `G` on which, almost surely, every arm has at least `m` pulls after `t₀`
  rounds: the probability of `G` and of the empirical mean of some arm `a` leaving `(l a, u a)` at
  some round `t ≥ t₀` is at most the sum over the arms of the one-arm bounds
  `exp (-m d(u, μ)) / (1 - exp (-d(u, μ))) + exp (-m d(l, μ)) / (1 - exp (-d(l, μ)))`.
* `LMLExplore.Identification.measure_exists_mem_Icc_empMean_notMem_Ioo_le`: the same bound, with
  `m = m' t₀`, for an event `G` on which every arm has at least `m' t` pulls at every round
  `t ∈ [t₀, t₁]` and a deviation of an empirical mean in that window.
* `LMLExplore.Identification.tsum_measure_exists_ge_empMean_notMem_Ioo_ne_top`: if on events `G T`
  every arm has at least `m T` pulls after `t₀ T` rounds, with `m T / log T → ∞`, the probabilities
  of `G T` and of an empirical mean leaving its neighbourhood at some round `t ≥ t₀ T` have a
  finite sum over `T`.
* `exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem_of_le_pullCount`: if moreover the
  events `G T` fail with probabilities of finite sum, then, for every neighbourhood of `μ`, so do
  events on which the vector of empirical means is in the neighbourhood at every round `t ≥ t₀ T`.
  `exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem` is the step from the boxes
  `∏ (l a, u a)` to the neighbourhoods.
* `exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem`: the same conclusion at every round
  `t ≥ ε T`, if for some `ε' ≤ min ε 1` and all large `T` every arm has at least `m T` pulls at the
  rounds `t ∈ [ε' T, T]` on the events `G T`.
  `exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_mem_nhds_integral`
  applies to every nondegenerate statistic with exponential moments near `0`.
* `exists_tendsto_div_log_forall_le_pullCount_of_ae_mem_exploredHist`: sampling rules with forced
  exploration, almost surely at least `√n / 2` pulls of every arm after `n` rounds for every
  `n ≥ n₀`, satisfy this assumption of exploration, for every `ε' > 0`.
  `exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_ae_mem_exploredHist` is the
  resulting convergence of the empirical means, for all large `T`.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Lemma 19 and the proof of Theorem 14.
* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, proof of Theorem 11.
-/

public section

open MeasureTheory ProbabilityTheory Finset Learning Bandits Real Filter

open scoped ENNReal Topology

namespace LMLExplore.Identification

variable {α 𝓧 𝓨 Ω : Type*} {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}
  {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] {ν : Kernel α 𝓨} [IsMarkovKernel ν] {O : ℕ → Ω → Unit}
  {A : ℕ → Ω → α} {R : ℕ → Ω → 𝓨} {g : 𝓨 → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {alg : Algorithm Unit α 𝓨}

/-! ### Histories with sufficient exploration -/

/-- The histories of `n` rounds in which every arm has at least `√n / 2` pulls, the exploration that
D-tracking and C-tracking guarantee for all large `n`. -/
def exploredHist (α 𝓨 : Type*) [DecidableEq α] (n : ℕ) : Set (Hist Unit α 𝓨 n) :=
  {h | ∀ a, √(n : ℝ) / 2 ≤ pullCount' n h a}

omit mα [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Countable α] [MeasurableSingletonClass α] in
@[simp]
lemma mem_exploredHist_iff {n : ℕ} {h : Hist Unit α 𝓨 n} :
    h ∈ exploredHist α 𝓨 n ↔ ∀ a, √(n : ℝ) / 2 ≤ pullCount' n h a := Iff.rfl

omit mα mΩ [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Countable α]
  [MeasurableSingletonClass α] in
/-- The history of the first `n` rounds of a run explores sufficiently iff every arm has at least
`√n / 2` pulls after `n` rounds. -/
lemma history_mem_exploredHist_iff {n : ℕ} {ω : Ω} :
    history O A R n ω ∈ exploredHist α 𝓨 n ↔ ∀ a, √(n : ℝ) / 2 ≤ pullCount A a n ω := by
  simp only [mem_exploredHist_iff, ← pullCount_eq_pullCount' (O := O) (R' := R)]

/-! ### All the arms under sufficient exploration -/

variable [Fintype α] {ρ : α → Measure 𝓧} {T : α → 𝓧 → ℝ} {μ l u : α → ℝ}

/-- **Concentration of the empirical means of the arms with many pulls.** In a run of any algorithm
against the stochastic bandit `Environment.bandit ν`, let the statistic `g` of an observation of
each arm `a` be dominated on `Set.univ` by the member of mean `μ a` of the exponential family of
`ρ a` and `T a`, with divergence `d_a`, and let `l a < μ a < u a` be means of the family. The
probability that some arm `a` has, at some round, at least `m` pulls and an empirical mean of `g`
outside `(l a, u a)` is at most
`∑ a, (exp (-m d_a(u a, μ a)) / (1 - exp (-d_a(u a, μ a))) +
  exp (-m d_a(l a, μ a)) / (1 - exp (-d_a(l a, μ a))))`. -/
theorem measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) (hl : ∀ a, l a ∈ (ρ a).expFamilyMeans (T a))
    (hu : ∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) (hlμ : ∀ a, l a < μ a) (hμu : ∀ a, μ a < u a)
    (m : ℕ) :
    P {ω | ∃ a, ∃ t, m ≤ pullCount A a t ω ∧
        empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)} ≤
      ENNReal.ofReal (∑ a, (exp (-(m * (ρ a).expFamilyDiv (T a) (u a) (μ a))) /
          (1 - exp (-(ρ a).expFamilyDiv (T a) (u a) (μ a))) +
        exp (-(m * (ρ a).expFamilyDiv (T a) (l a) (μ a))) /
          (1 - exp (-(ρ a).expFamilyDiv (T a) (l a) (μ a))))) := by
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ add_nonneg
    (exp_neg_mul_div_one_sub_exp_neg_nonneg (Measure.expFamilyDiv_nonneg (hu a) (hμ a)) _)
    (exp_neg_mul_div_one_sub_exp_neg_nonneg (Measure.expFamilyDiv_nonneg (hl a) (hμ a)) _)]
  exact Finset.sum_le_sum fun a _ ↦ measure_exists_le_pullCount_and_empMean_notMem_Ioo_le h hg
    (hν a) (hμ a) (hl a) (hu a) (hlμ a) (hμu a) m

/-- **Concentration of the empirical means under sufficient exploration** [GK16, Lemma 19]. In a run
of any algorithm against the stochastic bandit `Environment.bandit ν`, let the statistic `g` of an
observation of each arm `a` be dominated on `Set.univ` by the member of mean `μ a` of the
exponential family of `ρ a` and `T a`, with divergence `d_a`, and let `l a < μ a < u a` be means of
the family. If almost surely on an event `G` every arm has at least `m` pulls after `t₀` rounds,
then the probability of `G` and of the empirical mean of `g` for some arm `a` being outside
`(l a, u a)` at some round `t ≥ t₀` is at most
`∑ a, (exp (-m d_a(u a, μ a)) / (1 - exp (-d_a(u a, μ a))) +
  exp (-m d_a(l a, μ a)) / (1 - exp (-d_a(l a, μ a))))`. The event `G` need not be measurable. -/
theorem measure_exists_ge_empMean_notMem_Ioo_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) (hl : ∀ a, l a ∈ (ρ a).expFamilyMeans (T a))
    (hu : ∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) (hlμ : ∀ a, l a < μ a) (hμu : ∀ a, μ a < u a)
    {G : Set Ω} {t₀ m : ℕ} (h_forced : ∀ᵐ ω ∂P, ω ∈ G → ∀ a, m ≤ pullCount A a t₀ ω) :
    P (G ∩ {ω | ∃ t ≥ t₀, ∃ a, empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)}) ≤
      ENNReal.ofReal (∑ a, (exp (-(m * (ρ a).expFamilyDiv (T a) (u a) (μ a))) /
          (1 - exp (-(ρ a).expFamilyDiv (T a) (u a) (μ a))) +
        exp (-(m * (ρ a).expFamilyDiv (T a) (l a) (μ a))) /
          (1 - exp (-(ρ a).expFamilyDiv (T a) (l a) (μ a))))) := by
  -- On `G`, from round `t₀` on, every arm has at least `m` pulls.
  refine (measure_mono_ae ?_).trans
    (measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_le h hg hν hμ hl hu hlμ hμu m)
  exact h_forced.mono fun ω hω ⟨hG, t, ht, a, ha⟩ ↦
    ⟨a, t, (hω hG a).trans (pullCount_mono a ht ω), ha⟩

/-- **Concentration of the empirical means under exploration in a window** [GK16, Lemma 19]. Under
the assumptions of `measure_exists_ge_empMean_notMem_Ioo_le` on the statistic `g`, if almost surely
on an event `G` every arm has at least `m t` pulls at every round `t ∈ [t₀, t₁]`, then the
probability of `G` and of the empirical mean of `g` for some arm `a` being outside `(l a, u a)` at
some round `t ∈ [t₀, t₁]` is at most the bound of `measure_exists_ge_empMean_notMem_Ioo_le` for
`m t₀` pulls. Since the pull counts are nondecreasing, only the first round of the window enters the
bound. -/
theorem measure_exists_mem_Icc_empMean_notMem_Ioo_le
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) (hl : ∀ a, l a ∈ (ρ a).expFamilyMeans (T a))
    (hu : ∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) (hlμ : ∀ a, l a < μ a) (hμu : ∀ a, μ a < u a)
    {G : Set Ω} {m : ℕ → ℕ} {t₀ t₁ : ℕ}
    (h_forced : ∀ᵐ ω ∂P, ω ∈ G → ∀ t ∈ Set.Icc t₀ t₁, ∀ a, m t ≤ pullCount A a t ω) :
    P (G ∩ {ω | ∃ t ∈ Set.Icc t₀ t₁, ∃ a,
        empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)}) ≤
      ENNReal.ofReal (∑ a, (exp (-(m t₀ * (ρ a).expFamilyDiv (T a) (u a) (μ a))) /
          (1 - exp (-(ρ a).expFamilyDiv (T a) (u a) (μ a))) +
        exp (-(m t₀ * (ρ a).expFamilyDiv (T a) (l a) (μ a))) /
          (1 - exp (-(ρ a).expFamilyDiv (T a) (l a) (μ a))))) := by
  -- A deviation in the window is a deviation after round `t₀`, and the window is then nonempty,
  -- so that every arm has `m t₀` pulls at round `t₀`.
  set E := {ω | ∃ t ∈ Set.Icc t₀ t₁, ∃ a,
    empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)}
  calc P (G ∩ E)
  _ ≤ P ((G ∩ E) ∩
      {ω | ∃ t ≥ t₀, ∃ a, empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)}) :=
    measure_mono fun ω hω ↦ ⟨hω, by obtain ⟨t, ht, a, ha⟩ := hω.2; exact ⟨t, ht.1, a, ha⟩⟩
  _ ≤ _ := by
    refine measure_exists_ge_empMean_notMem_Ioo_le h hg hν hμ hl hu hlμ hμu (m := m t₀)
      (h_forced.mono fun ω hω hE ↦ ?_)
    obtain ⟨hG, t, ht, _⟩ := hE
    exact hω hG t₀ ⟨le_rfl, ht.1.trans ht.2⟩

omit [Fintype α] in
/-- **Summability of the failure probabilities of the arms with many pulls.** Under the assumptions
of `measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_le` on the statistic `g`, if
`m T / log T → ∞`, then the probabilities that some arm `a` has, at some round, at least `m T` pulls
and an empirical mean of `g` outside `(l a, u a)` have a finite sum over `T`. -/
theorem tsum_measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_ne_top [Finite α]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) (hl : ∀ a, l a ∈ (ρ a).expFamilyMeans (T a))
    (hu : ∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) (hlμ : ∀ a, l a < μ a) (hμu : ∀ a, μ a < u a)
    {m : ℕ → ℕ} (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop) :
    ∑' T, P {ω | ∃ a, ∃ t, m T ≤ pullCount A a t ω ∧
      empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)} ≠ ∞ := by
  have := Fintype.ofFinite α
  have hdu (a : α) := Measure.expFamilyDiv_pos (hu a) (hμ a) (hμu a).ne'
  have hdl (a : α) := Measure.expFamilyDiv_pos (hl a) (hμ a) (hlμ a).ne
  -- The bound for `m T` pulls is summable in `T`, since `m T` grows faster than `log T`.
  have h_sum {d : ℝ} (hd : 0 < d) : Summable fun T ↦ exp (-(m T * d)) :=
    summable_exp_neg_of_tendsto_div_log <| (hm.atTop_mul_const hd).congr fun T ↦
      div_mul_eq_mul_div _ _ _
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun T ↦
    measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_le h hg hν hμ hl hu hlμ hμu (m T))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun T ↦ sum_nonneg fun a _ ↦ add_nonneg
      (exp_neg_mul_div_one_sub_exp_neg_nonneg (hdu a).le _)
      (exp_neg_mul_div_one_sub_exp_neg_nonneg (hdl a).le _))
    (summable_sum fun a _ ↦ ((h_sum (hdu a)).div_const _).add ((h_sum (hdl a)).div_const _))]
  exact ENNReal.ofReal_ne_top

omit [Fintype α] in
/-- **Summability of the failure probabilities under sufficient exploration**, the form of
[GK16, Lemma 19] used in the proof of [GK16, Theorem 14]. Under the assumptions of
`measure_exists_ge_empMean_notMem_Ioo_le` on the statistic `g`, if almost surely on events `G T`
every arm has at least `m T` pulls after `t₀ T` rounds, with `m T / log T → ∞`, then the
probabilities of `G T` and of the empirical mean of `g` for some arm `a` being outside `(l a, u a)`
at some round `t ≥ t₀ T` have a finite sum over `T`. -/
theorem tsum_measure_exists_ge_empMean_notMem_Ioo_ne_top [Finite α]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) (hl : ∀ a, l a ∈ (ρ a).expFamilyMeans (T a))
    (hu : ∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) (hlμ : ∀ a, l a < μ a) (hμu : ∀ a, μ a < u a)
    {G : ℕ → Set Ω} {t₀ m : ℕ → ℕ}
    (h_forced : ∀ T, ∀ᵐ ω ∂P, ω ∈ G T → ∀ a, m T ≤ pullCount A a (t₀ T) ω)
    (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop) :
    ∑' T, P (G T ∩ {ω | ∃ t ≥ t₀ T, ∃ a,
      empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)}) ≠ ∞ := by
  refine ne_top_of_le_ne_top (tsum_measure_exists_exists_le_pullCount_and_empMean_notMem_Ioo_ne_top
    h hg hν hμ hl hu hlμ hμu hm) (tsum_le_tsum fun T ↦ measure_mono_ae ?_)
  exact (h_forced T).mono fun ω hω ⟨hG, t, ht, a, ha⟩ ↦
    ⟨a, t, (hω hG a).trans (pullCount_mono a ht ω), ha⟩

omit [Countable α] [MeasurableSingletonClass α] [IsProbabilityMeasure P] [Fintype α] in
/-- The argument over the rounds shared by the analyses of Track-and-Stop with D-tracking and with
C-tracking [GK16, proof of Theorem 14], and of Sticky Track-and-Stop [DK19, proof of
Theorem 11]. Let `μ` be a vector of means of the nondegenerate exponential families `(ρ a, T a)`,
and let the sampling rule explore enough: for all vectors of means `l < μ < u` of the families, the
probabilities that the empirical mean of some arm `a` is outside `(l a, u a)` at some round
`t ≥ t₀ T` have a finite sum over `T` (forced exploration, [GK16, Lemma 19]). Then for every
neighbourhood `W` of `μ` and every property `G` of the runs that holds almost surely, there are
events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which `G` holds and the empirical means are in `W` at
every round `k ≥ t₀ T`. -/
lemma exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem [Finite α] {R : ℕ → Ω → ℝ}
    {t₀ : ℕ → ℕ} (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c)
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (h_forced : ∀ l u : α → ℝ, (∀ a, l a ∈ (ρ a).expFamilyMeans (T a)) →
      (∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) → (∀ a, l a < μ a) → (∀ a, μ a < u a) →
        ∑' T, P {ω | ∃ t ≥ t₀ T, ∃ a, empMean A R a t ω ∉ Set.Ioo (l a) (u a)} ≠ ∞)
    {G : Ω → Prop} (hG : ∀ᵐ ω ∂P, G ω) {W : Set (α → ℝ)} (hW : W ∈ 𝓝 μ) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ T, ∀ ω ∈ E T, G ω ∧ ∀ k ≥ t₀ T, empMean' k (history O A R k ω) ∈ W := by
  -- A box `∏ [l a, u a]` around `μ` of vectors of means of the families, inside `W`.
  have hW' : W ∩ {μ' | ∀ a, μ' a ∈ (ρ a).expFamilyMeans (T a)} ∈ 𝓝 μ :=
    inter_mem hW (Measure.setOf_forall_mem_expFamilyMeans_mem_nhds hT hμ)
  obtain ⟨l, u, hlμ, hμu, h_box⟩ := exists_pi_Icc_subset_of_mem_nhds hW'
  have hlu : l ≤ u := fun a ↦ ((hlμ a).trans (hμu a)).le
  -- The good events: `G` holds and the empirical means stay in the box from round `t₀ T` on.
  refine ⟨fun T ↦ {ω | G ω ∧ ∀ t ≥ t₀ T, ∀ a, empMean A R a t ω ∈ Set.Ioo (l a) (u a)}, ?_, ?_⟩
  · refine ne_top_of_le_ne_top (h_forced l u (h_box (Set.left_mem_Icc.2 hlu)).2
      (h_box (Set.right_mem_Icc.2 hlu)).2 hlμ hμu) (tsum_le_tsum fun T ↦ measure_mono_ae ?_)
    filter_upwards [hG] with ω hGω hωE
    by_contra h_mem
    push Not at h_mem
    exact hωE ⟨hGω, h_mem⟩
  · rintro T ω ⟨hGω, hω⟩
    refine ⟨hGω, fun k hk ↦ (h_box ⟨fun b ↦ ?_, fun b ↦ ?_⟩).1⟩ <;> rw [← empMean_eq_empMean']
    exacts [(hω k hk b).1.le, (hω k hk b).2.le]

omit [Fintype α] in
/-- **Convergence of the empirical means under sufficient exploration on good events**
[GK16, Lemma 19]. In a run of any algorithm against the stochastic bandit `Environment.bandit ν`,
let the statistic `g` of an observation of each arm `a` be dominated on `Set.univ` by the member of
mean `μ a` of the nondegenerate exponential family `(ρ a, T a)`. If on events `G T` with
`∑ T, P((G T)ᶜ) < ∞` every arm has at least `m T` pulls after `t₀ T` rounds, with `m T / log T → ∞`,
then for every neighbourhood `W` of `μ` there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which
the empirical means of `g` are in `W` at every round `k ≥ t₀ T`. -/
theorem exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem_of_le_pullCount [Finite α]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    {G : ℕ → Set Ω} (hG_sum : ∑' T, P (G T)ᶜ ≠ ∞) {t₀ m : ℕ → ℕ}
    (hG : ∀ T, ∀ ω ∈ G T, ∀ a, m T ≤ pullCount A a (t₀ T) ω)
    (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop)
    {W : Set (α → ℝ)} (hW : W ∈ 𝓝 μ) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ T, ∀ ω ∈ E T, ∀ k ≥ t₀ T, empMean' k (history O A (fun n ω ↦ g (R n ω)) k ω) ∈ W := by
  have h_forced (l u : α → ℝ) (hl : ∀ a, l a ∈ (ρ a).expFamilyMeans (T a))
      (hu : ∀ a, u a ∈ (ρ a).expFamilyMeans (T a)) (hlμ : ∀ a, l a < μ a) (hμu : ∀ a, μ a < u a) :
      ∑' T, P {ω | ∃ t ≥ t₀ T, ∃ a,
        empMean A (fun n ω ↦ g (R n ω)) a t ω ∉ Set.Ioo (l a) (u a)} ≠ ∞ := by
    refine ne_top_of_le_ne_top (tsum_measure_union_ne_top hG_sum
      (tsum_measure_exists_ge_empMean_notMem_Ioo_ne_top h hg hν hμ hl hu hlμ hμu
        (fun T ↦ ae_of_all _ (hG T)) hm)) (tsum_le_tsum fun T ↦ measure_mono fun ω hω ↦ ?_)
    by_cases hωG : ω ∈ G T
    exacts [Or.inr ⟨hωG, hω⟩, Or.inl hωG]
  obtain ⟨E, hE_sum, hE⟩ := exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem (P := P)
    (O := O) hT hμ h_forced (ae_of_all P fun _ ↦ trivial) hW
  exact ⟨E, hE_sum, fun T ω hω ↦ (hE T ω hω).2⟩

omit [Fintype α] in
/-- **Convergence of the empirical means under sufficient exploration from every linear round.**
Under the assumptions of `exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem_of_le_pullCount`
on the statistic `g`, let `ε' ≤ ε` and `ε' ≤ 1`, and suppose that on events `G T` with
`∑ T, P((G T)ᶜ) < ∞` and for all large `T`, every arm has at least `m T` pulls at every round
`t ∈ [ε' T, T]`, with `m T / log T → ∞`. Then for every neighbourhood `W` of `μ` there are events
`E T` with `∑ T, P((E T)ᶜ) < ∞` on which the empirical means of `g` are in `W` at every round
`t ≥ ε T`. -/
theorem exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem [Finite α]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    {ε ε' : ℝ} (hε : ε' ≤ ε) (hε' : ε' ≤ 1) {G : ℕ → Set Ω} (hG_sum : ∑' T, P (G T)ᶜ ≠ ∞)
    {m : ℕ → ℕ} (hG : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t ≤ T, ε' * T ≤ t →
      ∀ a, m T ≤ pullCount A a t ω)
    (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop)
    {W : Set (α → ℝ)} (hW : W ∈ 𝓝 μ) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ T : ℕ, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
      empMean' t (history O A (fun n ω ↦ g (R n ω)) t ω) ∈ W := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hG
  -- use the exploration at the round `⌈ε' * T⌉₊ ≤ T`; before the horizon `T₀`, ask for no pull
  set m' : ℕ → ℕ := fun T ↦ if T₀ ≤ T then m T else 0
  have hG' (T : ℕ) (ω : Ω) (hω : ω ∈ G T) (a : α) : m' T ≤ pullCount A a ⌈ε' * T⌉₊ ω := by
    by_cases hT : T₀ ≤ T
    · simpa only [m', ite_eq_left hT] using hT₀ T hT ω hω _ (Nat.ceil_le.2
        (mul_le_of_le_one_left T.cast_nonneg hε')) (Nat.le_ceil _) a
    · simp only [m', ite_eq_right hT, Nat.zero_le]
  have hm' : Tendsto (fun T : ℕ ↦ (m' T : ℝ) / log T) atTop atTop := by
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    simp only [m', ite_eq_left hT]
  obtain ⟨E, hE_sum, hE⟩ := exists_tsum_measure_compl_ne_top_forall_ge_empMean'_mem_of_le_pullCount
    h hg hT hμ hν hG_sum hG' hm' hW
  refine ⟨E, hE_sum, fun T ω hω t ht ↦ hE T ω hω t (Nat.ceil_le.2 ?_)⟩
  exact le_trans (by gcongr) ht

omit [Fintype α] [StandardBorelSpace 𝓨] [Countable α] [IsProbabilityMeasure P] mα m𝓧
  [MeasurableSpace 𝓨] [MeasurableSingletonClass α] in
/-- **Forced exploration is sufficient exploration.** If almost surely every arm has at least
`√n / 2` pulls after `n` rounds, for every `n ≥ n₀`, then for every `ε > 0` there are numbers of
pulls `m T` with `m T / log T → ∞` and events `G T` with `∑ T, P((G T)ᶜ) < ∞` on which, for all
large `T`, every arm has at least `m T` pulls at every round `t ≥ ε T`. -/
theorem exists_tendsto_div_log_forall_le_pullCount_of_ae_mem_exploredHist {n₀ : ℕ}
    (h_expl : ∀ᵐ ω ∂P, ∀ n ≥ n₀, history O A R n ω ∈ exploredHist α 𝓨 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ → ℕ, Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop ∧
      ∃ G : ℕ → Set Ω, ∑' T, P (G T)ᶜ ≠ ∞ ∧ ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t : ℕ, ε * T ≤ t →
        ∀ a, m T ≤ pullCount A a t ω := by
  refine ⟨fun T ↦ ⌈√(⌈ε * T⌉₊ : ℝ) / 2⌉₊, ?_,
    fun _ ↦ {ω | ∀ n ≥ n₀, history O A R n ω ∈ exploredHist α 𝓨 n}, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun T ↦ ?_)
      ((tendsto_sqrt_natCeil_mul_div_log hε).const_mul_atTop one_half_pos)
    rw [← mul_div_assoc, one_div_mul_eq_div]
    gcongr
    exact Nat.le_ceil _
  · simp only [mem_ae_iff.1 h_expl, tsum_zero, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]
  · filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop (n₀ : ℝ)]
      with T hT ω hω t ht a
    refine Nat.ceil_le.2 (le_trans ?_
      (history_mem_exploredHist_iff.1 (hω t (Nat.cast_le.1 (hT.trans ht))) a))
    gcongr
    exact Nat.ceil_le.2 ht

omit [Fintype α] in
/-- **Convergence of the empirical means under forced exploration of rate `√n / 2`**
[GK16, Lemma 19]. In a run of any algorithm against the stochastic bandit `Environment.bandit ν`,
let the statistic `g` of an observation of each arm `a` be dominated on `Set.univ` by the member of
mean `μ a` of the nondegenerate exponential family `(ρ a, T a)`. If almost surely every arm has at
least `√n / 2` pulls after `n` rounds, for every `n ≥ n₀`, then for every neighbourhood `W` of `μ`
and every `ε > 0` there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which, for all large `T`, the
empirical means of `g` are in `W` at every round `t ≥ ε T`. This is the convergence of the estimates
that the sample complexity bounds of `Identification/TrackAndStop.lean` assume. -/
theorem exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_ae_mem_exploredHist
    [Finite α] (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ a, MGFDominatedOn g (ν a) (T a)
      ((ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a))) Set.univ)
    {n₀ : ℕ} (h_expl : ∀ᵐ ω ∂P, ∀ n ≥ n₀, history O A R n ω ∈ exploredHist α 𝓨 n) :
    ∀ W ∈ 𝓝 μ, ∀ ε > (0 : ℝ), ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧
      ∀ᶠ T : ℕ in atTop, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
        empMean' t (history O A (fun n ω ↦ g (R n ω)) t ω) ∈ W := by
  intro W hW ε hε
  obtain ⟨m, hm, G, hG_sum, hG⟩ :=
    exists_tendsto_div_log_forall_le_pullCount_of_ae_mem_exploredHist h_expl (lt_min hε one_pos)
  obtain ⟨E, hE_sum, hE⟩ := exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem h hg hT hμ
    hν (min_le_left _ _) (min_le_right _ _) hG_sum
    (hG.mono fun _ hGT ω hω t _ ht ↦ hGT ω hω t ht) hm hW
  exact ⟨E, hE_sum, Eventually.of_forall hE⟩

omit [Fintype α] in
/-- **Convergence of the empirical means of a statistic with exponential moments under sufficient
exploration** [GK16, Lemma 19]. In a run of any algorithm against the stochastic bandit
`Environment.bandit ν`, let the statistic `g` of an observation of each arm have exponential moments
near `0` and not be almost surely constant. Let `ε' ≤ ε` and `ε' ≤ 1`, and suppose that on events
`G T` with `∑ T, P((G T)ᶜ) < ∞` and for all large `T`, every arm has at least `m T` pulls at every
round `t ∈ [ε' T, T]`, with `m T / log T → ∞`. Then for every neighbourhood `W` of the vector of
means `∫ y, g y ∂(ν a)` there are events `E T` with `∑ T, P((E T)ᶜ) < ∞` on which the empirical
means of `g` are in `W` at every round `t ≥ ε T`. -/
theorem exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem_of_mem_nhds_integral
    [Finite α] (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (hg : Measurable g)
    (hg_const : ∀ a c, ¬ g =ᵐ[ν a] fun _ ↦ c)
    (hg_exp : ∀ a, 0 ∈ interior (integrableExpSet g (ν a)))
    {ε ε' : ℝ} (hε : ε' ≤ ε) (hε' : ε' ≤ 1) {G : ℕ → Set Ω} (hG_sum : ∑' T, P (G T)ᶜ ≠ ∞)
    {m : ℕ → ℕ} (hG : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ t ≤ T, ε' * T ≤ t →
      ∀ a, m T ≤ pullCount A a t ω)
    (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop)
    {W : Set (α → ℝ)} (hW : W ∈ 𝓝 fun a ↦ ∫ y, g y ∂(ν a)) :
    ∃ E : ℕ → Set Ω, ∑' T, P (E T)ᶜ ≠ ∞ ∧ ∀ T : ℕ, ∀ ω ∈ E T, ∀ t : ℕ, ε * T ≤ t →
      empMean' t (history O A (fun n ω ↦ g (R n ω)) t ω) ∈ W := by
  -- the law of each arm is the member of natural parameter `0` of the exponential family it
  -- generates with the statistic `g`
  have h_mem (a : α) :
      ν a ∈ (ν a).expFamily g '' interior (integrableExpSet g (ν a)) :=
    ⟨0, hg_exp a, Measure.expFamily_zero (ν a) g⟩
  exact exists_tsum_measure_compl_ne_top_forall_mul_le_empMean'_mem h hg hg_const
    (fun a ↦ Measure.integral_mem_expFamilyMeans_of_mem_image (h_mem a))
    (fun a ↦ mgfDominatedOn_expFamily_natParam_integral_of_mem_image (hg_const a) (h_mem a) _)
    hε hε' hG_sum hG hm hW

end LMLExplore.Identification
