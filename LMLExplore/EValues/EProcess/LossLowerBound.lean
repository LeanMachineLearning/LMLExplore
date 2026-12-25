/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Statlib.EValues.Utility.Log

import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.Utility.Log
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Probability.ProductMeasure
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner

/-!
# A lower bound on the loss of an e-process at one of several times

Let `M` be an e-process for a null `S`, and let `t k` be `N` times. At the time `t k`, the best
e-variable against an alternative `Q` is a numeraire `E k`, and the *loss* of `M` at this time is
`E_Q[log (E k / M (t k))]`. Each `E k` is valid at the time `t k` only, and `M` is valid at every
stopping time. This file proves that `M` has a loss of the order of `log N` at one of the times when
the numeraires are likelihood ratios to mixtures that select disjoint sets of null laws [EVR26,
e-values atlas].

Let `ρ` be a prior of mass at most one on a set `Θ` of parameters, with a null law `P u` for each
`u : Θ`, and for each `u` let `A k u` be disjoint events, with `A k u` known at the time `t k`. The
e-process `M` can be stopped at the time `t k` on the event `A k u`, so that
`∑ k, E_{P u}[M_{t k}; A k u] ≤ 1`. Integrate over `u` and change measure to `Q`: if `g k` is at
most the density with respect to `Q`, on the events known at the time `t k`, of the measure
`∫ P u (· ∩ A k u) ρ(du)`, then `∑ k, E_Q[M_{t k} g k] ≤ 1`. If moreover `E_Q[M_{t k} m k] ≤ 1` for
all `k`, which holds if `m k` is the density of a mixture of null laws, then some `k` has
`E_Q[M_{t k} (m k + N g k)] ≤ 2`, and the loss of `M` at the time `t k` is at least
`E_Q[log (E k (m k + N g k))] - log 2`.

If the laws `P u` have the densities `ℓ k u` with respect to `Q` at the time `t k`, and if `E k` is
the inverse of `m k = ∫ ℓ k u ρ(du)`, the likelihood ratio of `Q` to the mixture, then this bound is
`E_Q[log (1 + N G k)] - log 2`, with `G k` the posterior probability of the parameters `u` for which
`A k u` occurs.

## Main statements

* `ProbabilityTheory.IsEProcess.tsum_setLIntegral_le_one`: an e-process that is stopped at the time
  `t k` on the event `A k`, for disjoint events.
* `ProbabilityTheory.IsEProcess.tsum_lintegral_mul_le_one`: the inequality
  `∑ k, E_Q[M_{t k} g k] ≤ 1`.
* `ProbabilityTheory.integral_le_eintegral_log_div`: a lower bound on a loss at one time.
* `ProbabilityTheory.exists_integral_sub_log_two_le_eintegral_log_div`: the loss at one of the
  times.
* `ProbabilityTheory.IsEProcess.exists_integral_sub_log_two_le_of_density`: the case of null laws
  with densities.
* `ProbabilityTheory.IsEProcess.exists_integral_log_posterior_sub_log_two_le`: the case of the
  likelihood ratios to a mixture, with the posterior probabilities.
* `ProbabilityTheory.IsEProcess.exists_integral_add_measureReal_mul_log_card_sub_log_two_le`: the
  case of a finite prior, with a gain of `log N` where a null law is selected for the first time.
* `ProbabilityTheory.setLIntegral_prod_range_le_infinitePi`: the densities of the laws of
  independent observations.

## Implementation notes

The densities are only asked to be lower bounds, so they can be zero outside an event. In
`tsum_lintegral_mul_le_one` the function `g k` is a density of the mixture, and the laws `P u` can
all be singular with respect to `Q`, for instance laws with a point mass at `u` for an atomless `Q`.

The losses are stated against any positive and finite functions `E k`, through the condition
`∫⁻ F k / E k ∂Q ≤ 1` for one function `F k`. A numeraire at the time `t k` satisfies it for every
e-variable `F k` known at this time, and every `E k` satisfies it with `F k = E k`. The use of an
e-variable `F k` other than the numeraire is for the nulls whose numeraires are not explicit.

The statements and proofs are adapted from `EValuesResearch/Results/Atlas/PriceLowerBound.lean` in
the paper project `RemyDegenne/evalues_research`, which has sequences of i.i.d. observations and a
finite largest expected logarithm.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω Θ ι : Type*} {mΩ : MeasurableSpace Ω} {mΘ : MeasurableSpace Θ} {ℱ : Filtration ℕ mΩ}
  {S : Set (Measure Ω)} {Q : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {P : Θ → Measure Ω} {ρ : Measure Θ}
  {t : ι → ℕ} {A : ι → Θ → Set Ω}

/-! ### Stopping at disjoint events -/

/-- The case of finitely many events of `IsEProcess.tsum_setLIntegral_le_one`. -/
private lemma IsEProcess.sum_setLIntegral_le_one [Fintype ι] (hM : IsEProcess M ℱ S)
    {R : Measure Ω} (hR : R ∈ S) {A : ι → Set Ω} (hA : ∀ k, MeasurableSet[ℱ (t k)] (A k))
    (hdisj : Pairwise (Disjoint on A)) : ∑ k, ∫⁻ ω in A k, M (t k) ω ∂R ≤ 1 := by
  classical
  -- stop at the time `t k` on the event `A k`, and at the last time where no event occurs
  set N := Finset.univ.sup t
  set τ : Ω → WithTop ℕ := fun ω ↦ if h : ∃ k, ω ∈ A k then ((t h.choose : ℕ) : WithTop ℕ) else N
  have hτA (k : ι) (ω : Ω) (hω : ω ∈ A k) : τ ω = t k := by
    have h : ∃ k, ω ∈ A k := ⟨k, hω⟩
    have hk : h.choose = k := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) h.choose_spec hω
    simp only [τ, h, dite_true, hk]
  have hτN (ω : Ω) : τ ω ≤ N := by
    by_cases h : ∃ k, ω ∈ A k
    · obtain ⟨k, hk⟩ := h
      rw [hτA k ω hk]
      exact_mod_cast Finset.le_sup (f := t) (Finset.mem_univ k)
    · simp [τ, h]
  have hτ : IsStoppingTime ℱ τ := by
    intro n
    -- the definition of a stopping time, with the cast of `n` written explicitly
    change MeasurableSet[ℱ n] {ω | τ ω ≤ ((n : ℕ) : WithTop ℕ)}
    by_cases hn : N ≤ n
    · rw [show {ω | τ ω ≤ ((n : ℕ) : WithTop ℕ)} = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ (hτN ω).trans (Nat.cast_le.2 hn)]
      exact .univ
    · have : {ω | τ ω ≤ n} = ⋃ k, ⋃ (_ : t k ≤ n), A k := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        refine ⟨fun h ↦ ?_, fun ⟨k, hk, hω⟩ ↦ by rw [hτA k ω hω]; exact_mod_cast hk⟩
        by_cases hω : ∃ k, ω ∈ A k
        · obtain ⟨k, hk⟩ := hω
          rw [hτA k ω hk] at h
          exact ⟨k, by exact_mod_cast h, hk⟩
        · simp only [τ, hω, dite_false] at h
          exact absurd (by exact_mod_cast h) hn
      rw [this]
      exact .iUnion fun k ↦ .iUnion fun hk ↦ ℱ.mono hk _ (hA k)
  refine le_trans ?_ ((hM.isEVar_stoppedValue_of_le hτ hτN).lintegral_le_one hR)
  simp_rw [← lintegral_indicator (ℱ.le _ _ (hA _))]
  rw [← lintegral_finsetSum _ fun k _ ↦ (hM.measurable _).indicator (ℱ.le _ _ (hA k))]
  refine lintegral_mono fun ω ↦ ?_
  by_cases hω : ∃ k, ω ∈ A k
  · obtain ⟨k, hk⟩ := hω
    rw [Finset.sum_eq_single k]
    · simp [Set.indicator_of_mem hk, stoppedValue, hτA k ω hk]
    · intro j _ hj
      exact Set.indicator_of_notMem (Set.disjoint_right.1 (hdisj hj) hk) _
    · simp
  · push Not at hω
    simp [Set.indicator_of_notMem (hω _)]

/-- **An e-process at disjoint events.** For disjoint events `A k`, each known at the time `t k`,
the expectations of an e-process `M` at the time `t k` on the event `A k` sum to at most `1` under
every member of the null: stop at the time `t k` on the event `A k`. -/
theorem IsEProcess.tsum_setLIntegral_le_one (hM : IsEProcess M ℱ S) {R : Measure Ω} (hR : R ∈ S)
    {A : ι → Set Ω} (hA : ∀ k, MeasurableSet[ℱ (t k)] (A k)) (hdisj : Pairwise (Disjoint on A)) :
    ∑' k, ∫⁻ ω in A k, M (t k) ω ∂R ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← Finset.sum_coe_sort s fun k ↦ ∫⁻ ω in A k, M (t k) ω ∂R]
  exact hM.sum_setLIntegral_le_one (t := fun k : s ↦ t k) hR (fun k ↦ hA k)
    fun j k hjk ↦ hdisj (Subtype.coe_injective.ne hjk)

/-- **An e-process at events that depend on a random null law.** Let `ρ` be a prior of mass at most
one on the parameters `u` of null laws `P u`, and let `A k u` be events known at the time `t k`,
disjoint for each `u`. If `g k` is at most the density with respect to `Q`, on the events known at
the time `t k`, of the measure `∫ P u (· ∩ A k u) ρ(du)`, then `∑ k, E_Q[M_{t k} g k] ≤ 1` for every
e-process `M`. The laws `P u` can be singular with respect to `Q`. -/
theorem IsEProcess.tsum_lintegral_mul_le_one (hM : IsEProcess M ℱ S) (hP : ∀ᵐ u ∂ρ, P u ∈ S)
    (hρ : ρ univ ≤ 1) (hA : ∀ k u, MeasurableSet[ℱ (t k)] (A k u))
    (hdisj : ∀ u, Pairwise (Disjoint on (A · u))) {g : ι → Ω → ℝ≥0∞}
    (hg : ∀ k, ∀ f : Ω → ℝ≥0∞, Measurable[ℱ (t k)] f →
      ∫⁻ ω, f ω * g k ω ∂Q ≤ ∫⁻ u, ∫⁻ ω in A k u, f ω ∂(P u) ∂ρ) :
    ∑' k, ∫⁻ ω, M (t k) ω * g k ω ∂Q ≤ 1 :=
  calc ∑' k, ∫⁻ ω, M (t k) ω * g k ω ∂Q
      ≤ ∑' k, ∫⁻ u, ∫⁻ ω in A k u, M (t k) ω ∂(P u) ∂ρ :=
        tsum_le_tsum fun k ↦ hg k _ (hM.adapted _)
    _ ≤ ∫⁻ u, ∑' k, ∫⁻ ω in A k u, M (t k) ω ∂(P u) ∂ρ := tsum_lintegral_le_lintegral_tsum _ _
    _ ≤ ∫⁻ _, 1 ∂ρ :=
        lintegral_mono_ae <| hP.mono fun u hu ↦ hM.tsum_setLIntegral_le_one hu (hA · u) (hdisj u)
    _ ≤ 1 := by simpa using hρ

/-! ### The loss at one time -/

/-- **A lower bound on a loss.** Let `E` be positive and finite, with `∫⁻ F / E ∂Q ≤ 1`, which holds
if `E` is a numeraire and `F` an e-variable, and for `F = E`. If `∫⁻ M * W ∂Q ≤ 1` and
`exp d ≤ F * W`, then `E_Q[log (E / M)]` is at least `E_Q[d]`. -/
theorem integral_le_eintegral_log_div [IsProbabilityMeasure Q] {E F M W : Ω → ℝ≥0∞}
    (hE : AEMeasurable E Q) (hF : AEMeasurable F Q) (hM : AEMeasurable M Q) (hW : AEMeasurable W Q)
    (hE0 : ∀ᵐ ω ∂Q, E ω ≠ 0) (hEtop : ∀ᵐ ω ∂Q, E ω ≠ ∞) (hFE : ∫⁻ ω, F ω / E ω ∂Q ≤ 1)
    (hMW : ∫⁻ ω, M ω * W ω ∂Q ≤ 1) {d : Ω → ℝ} (hd : Integrable d Q)
    (hdF : ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (d ω)) ≤ F ω * W ω) :
    ((∫ ω, d ω ∂Q : ℝ) : EReal) ≤ ∫ᵉ ω, ENNReal.log (E ω / M ω) ∂Q := by
  have hint : ∫ᵉ ω, ((d ω : ℝ) : EReal) ∂Q = ((∫ ω, d ω ∂Q : ℝ) : EReal) :=
    eintegral_eq_integral hd
  -- the logarithm of `Y = (F / E) * (M * W)` has a nonpositive integral
  have hY := eintegral_log_mul_nonpos (hF.div hE) (hM.mul hW) hFE hMW
  have hYint := eintegrable_log_mul (f := fun ω ↦ F ω / E ω) (g := fun ω ↦ M ω * W ω) (hF.div hE)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hFE) (ne_top_of_le_ne_top ENNReal.one_ne_top hMW)
  -- and `log (E / M) - d` is at least `- log Y`
  have hle : ∀ᵐ ω ∂Q, -ENNReal.log (F ω / E ω * (M ω * W ω)) ≤
      ENNReal.log (E ω / M ω) - ((d ω : ℝ) : EReal) := by
    filter_upwards [hE0, hEtop, hdF] with ω h0 htop hω
    have hinv : E ω / M ω = (M ω / E ω)⁻¹ := (ENNReal.inv_div (.inl htop) (.inl h0)).symm
    rw [hinv, ENNReal.log_inv, ← EReal.neg_add (.inr (EReal.coe_ne_top _))
      (.inr (EReal.coe_ne_bot _)), EReal.neg_le_neg_iff, ← ENNReal.log_ofReal_exp,
      ← ENNReal.log_mul_add]
    refine ENNReal.log_monotone ?_
    calc M ω / E ω * ENNReal.ofReal (Real.exp (d ω)) ≤ M ω / E ω * (F ω * W ω) := by gcongr
      _ = F ω / E ω * (M ω * W ω) := by
        simp only [div_eq_mul_inv]
        ring
  have h0 : 0 ≤ ∫ᵉ ω, ENNReal.log (E ω / M ω) - ((d ω : ℝ) : EReal) ∂Q := by
    refine le_trans ?_ (eintegral_mono_ae hle)
    rw [eintegral_neg hYint]
    exact EReal.neg_nonneg.2 hY
  have hEM : AEMeasurable (fun ω ↦ ENNReal.log (E ω / M ω)) Q :=
    ENNReal.measurable_log.comp_aemeasurable (hE.div hM)
  rwa [eintegral_sub' hEM hd.aemeasurable.coe_real_ereal
    (hint ▸ EReal.coe_ne_top _) (hint ▸ EReal.coe_ne_bot _), hint,
    EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))] at h0

/-- **The choice of the time.** If `∫⁻ M k * m k ∂Q ≤ 1` for all `k` and
`∑ k, ∫⁻ M k * g k ∂Q ≤ 1`, then `∫⁻ M k * (m k + N * g k) ∂Q ≤ 2` for some `k`, with `N` the number
of indices. -/
lemma exists_lintegral_mul_add_card_mul_le_two [Fintype ι] [Nonempty ι] {M m g : ι → Ω → ℝ≥0∞}
    (hM : ∀ k, AEMeasurable (M k) Q) (hgm : ∀ k, AEMeasurable (g k) Q)
    (hm : ∀ k, ∫⁻ ω, M k ω * m k ω ∂Q ≤ 1) (hg : ∑' k, ∫⁻ ω, M k ω * g k ω ∂Q ≤ 1) :
    ∃ k, ∫⁻ ω, M k ω * (m k ω + Fintype.card ι * g k ω) ∂Q ≤ 2 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun k ↦ ∫⁻ ω, M k ω * g k ω ∂Q)
    Finset.univ_nonempty
  refine ⟨k, ?_⟩
  have hMg : AEMeasurable (fun ω ↦ M k ω * g k ω) Q := (hM k).mul (hgm k)
  calc ∫⁻ ω, M k ω * (m k ω + Fintype.card ι * g k ω) ∂Q
      = ∫⁻ ω, M k ω * m k ω ∂Q + Fintype.card ι * ∫⁻ ω, M k ω * g k ω ∂Q := by
        rw [← lintegral_const_mul'' _ hMg, ← lintegral_add_right' _ (hMg.const_mul _)]
        exact lintegral_congr fun ω ↦ by ring
    _ ≤ 1 + 1 := by
        refine add_le_add (hm k) (le_trans ?_ hg)
        rw [tsum_fintype, ← nsmul_eq_mul, ← Finset.card_univ]
        exact Finset.card_nsmul_le_sum _ _ _ fun i hi ↦ hk i hi
    _ = 2 := one_add_one_eq_two

/-- **The loss at one of several times.** Let `E k` be positive and finite functions, with
`∫⁻ F k / E k ∂Q ≤ 1`, which holds if `E k` is a numeraire and `F k` an e-variable, and for
`F k = E k`. If `∫⁻ M k * m k ∂Q ≤ 1` for all `k`, `∑ k, ∫⁻ M k * g k ∂Q ≤ 1` and
`exp (d k) ≤ F k * (m k + N * g k)`, with `N` the number of indices, then `E_Q[log (E k / M k)]` is
at least `E_Q[d k] - log 2` for some `k`. -/
theorem exists_integral_sub_log_two_le_eintegral_log_div [IsProbabilityMeasure Q] [Fintype ι]
    [Nonempty ι] {E F M m g : ι → Ω → ℝ≥0∞} (hE : ∀ k, AEMeasurable (E k) Q)
    (hF : ∀ k, AEMeasurable (F k) Q) (hM : ∀ k, AEMeasurable (M k) Q)
    (hmm : ∀ k, AEMeasurable (m k) Q) (hgm : ∀ k, AEMeasurable (g k) Q)
    (hE0 : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ 0) (hEtop : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ ∞)
    (hFE : ∀ k, ∫⁻ ω, F k ω / E k ω ∂Q ≤ 1) (hm : ∀ k, ∫⁻ ω, M k ω * m k ω ∂Q ≤ 1)
    (hg : ∑' k, ∫⁻ ω, M k ω * g k ω ∂Q ≤ 1) {d : ι → Ω → ℝ} (hd : ∀ k, Integrable (d k) Q)
    (hdF : ∀ k, ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (d k ω)) ≤
      F k ω * (m k ω + Fintype.card ι * g k ω)) :
    ∃ k, ((∫ ω, d k ω ∂Q - Real.log 2 : ℝ) : EReal) ≤ ∫ᵉ ω, ENNReal.log (E k ω / M k ω) ∂Q := by
  obtain ⟨k, hk⟩ := exists_lintegral_mul_add_card_mul_le_two hM hgm hm hg
  refine ⟨k, ?_⟩
  have hWm : AEMeasurable (fun ω ↦ m k ω + Fintype.card ι * g k ω) Q :=
    (hmm k).add ((hgm k).const_mul _)
  have hint : ∫ ω, d k ω ∂Q - Real.log 2 = ∫ ω, d k ω - Real.log 2 ∂Q := by
    rw [integral_sub (hd k) (integrable_const _)]
    simp
  rw [hint]
  refine integral_le_eintegral_log_div (hE k) (hF k) (hM k) (hWm.const_mul 2⁻¹) (hE0 k) (hEtop k)
    (hFE k) ?_ ((hd k).sub (integrable_const _)) ?_
  · simp_rw [mul_left_comm _ (2⁻¹ : ℝ≥0∞)]
    rw [lintegral_const_mul' _ _ (by simp)]
    calc 2⁻¹ * ∫⁻ ω, M k ω * (m k ω + Fintype.card ι * g k ω) ∂Q ≤ 2⁻¹ * 2 := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  · filter_upwards [hdF k] with ω hω
    rw [Real.exp_sub, Real.exp_log two_pos, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
      div_eq_mul_inv, mul_comm, mul_left_comm]
    gcongr

/-! ### Null laws with densities -/

/-- **Densities of a mixture of restrictions.** If the laws `P u` have densities at least `ℓ u` with
respect to `Q` on a sub-σ-algebra `m`, then on `m` the measure `∫ P u (· ∩ A u) ρ(du)` has a density
at least `ω ↦ ∫ ℓ u ω 𝟙{ω ∈ A u} ρ(du)`. -/
lemma lintegral_mul_setLIntegral_le_lintegral_setLIntegral {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} (hle : m ≤ mΩ) {Q : Measure Ω} {P : Θ → Measure Ω} [SFinite Q]
    [SFinite ρ] {A : Θ → Set Ω}
    (hAm : MeasurableSet {p : Θ × Ω | p.2 ∈ A p.1}) (hA : ∀ u, MeasurableSet[m] (A u))
    {ℓ : Θ → Ω → ℝ≥0∞} (hℓm : Measurable (uncurry ℓ))
    (hℓ : ∀ u s, MeasurableSet[m] s → ∫⁻ ω in s, ℓ u ω ∂Q ≤ P u s)
    {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ ω, f ω * ∫⁻ u in {u | ω ∈ A u}, ℓ u ω ∂ρ ∂Q ≤ ∫⁻ u, ∫⁻ ω in A u, f ω ∂(P u) ∂ρ := by
  have hfm : Measurable f := hf.mono hle le_rfl
  have htrim (u : Θ) : (Q.withDensity (ℓ u)).trim hle ≤ (P u).trim hle := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs, withDensity_apply _ (hle s hs)]
    exact hℓ u s hs
  have hu (u : Θ) : ∫⁻ ω, (A u).indicator f ω * ℓ u ω ∂Q ≤ ∫⁻ ω in A u, f ω ∂(P u) := by
    have hfu : Measurable[m] ((A u).indicator f) := hf.indicator (hA u)
    rw [← lintegral_indicator (hle _ (hA u)), ← lintegral_trim hle hfu]
    refine le_trans ?_ (lintegral_mono' (htrim u) le_rfl)
    have hℓu : Measurable (ℓ u) := hℓm.comp measurable_prodMk_left
    rw [lintegral_trim hle hfu, lintegral_withDensity_eq_lintegral_mul _ hℓu
      (hfm.indicator (hle _ (hA u)))]
    exact (lintegral_congr fun ω ↦ mul_comm _ _).le
  have hAω (ω : Ω) : MeasurableSet {u | ω ∈ A u} := measurable_prodMk_right hAm
  calc ∫⁻ ω, f ω * ∫⁻ u in {u | ω ∈ A u}, ℓ u ω ∂ρ ∂Q
      = ∫⁻ ω, ∫⁻ u, (A u).indicator f ω * ℓ u ω ∂ρ ∂Q := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← lintegral_indicator (hAω ω), ← lintegral_const_mul]
        · refine lintegral_congr fun u ↦ ?_
          by_cases hω : ω ∈ A u
          · simp [Set.indicator_of_mem hω, Set.indicator_of_mem (s := {u | ω ∈ A u}) hω]
          · simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem (s := {u | ω ∈ A u}) hω]
        · exact (hℓm.comp measurable_prodMk_right).indicator (hAω ω)
    _ = ∫⁻ u, ∫⁻ ω, (A u).indicator f ω * ℓ u ω ∂Q ∂ρ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have h1 : Measurable fun p : Ω × Θ ↦ (A p.2).indicator f p.1 := by
          have : (fun p : Ω × Θ ↦ (A p.2).indicator f p.1) =
              {p : Ω × Θ | p.1 ∈ A p.2}.indicator fun p ↦ f p.1 := by
            ext p
            by_cases hp : p.1 ∈ A p.2
            · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (s := {p : Ω × Θ | p.1 ∈ A p.2}) hp]
            · rw [Set.indicator_of_notMem hp,
                Set.indicator_of_notMem (s := {p : Ω × Θ | p.1 ∈ A p.2}) hp]
          rw [this]
          exact (hfm.comp measurable_fst).indicator (measurable_swap hAm)
        exact h1.mul (hℓm.comp measurable_swap)
    _ ≤ ∫⁻ u, ∫⁻ ω in A u, f ω ∂(P u) ∂ρ := lintegral_mono hu

/-- The density of a mixture of restrictions is measurable. -/
private lemma measurable_setLIntegral_ofPred [SFinite ρ] {A : Θ → Set Ω}
    (hAm : MeasurableSet {p : Θ × Ω | p.2 ∈ A p.1}) {ℓ : Θ → Ω → ℝ≥0∞}
    (hℓm : Measurable (uncurry ℓ)) : Measurable fun ω ↦ ∫⁻ u in {u | ω ∈ A u}, ℓ u ω ∂ρ := by
  have h1 (ω : Ω) : ∫⁻ u in {u | ω ∈ A u}, ℓ u ω ∂ρ =
      ∫⁻ u, {p : Ω × Θ | p.1 ∈ A p.2}.indicator (fun p ↦ ℓ p.2 p.1) (ω, u) ∂ρ := by
    have h2 : MeasurableSet {u | ω ∈ A u} := measurable_prodMk_right hAm
    rw [← lintegral_indicator h2]
    rfl
  simp_rw [h1]
  exact ((hℓm.comp measurable_swap).indicator (measurable_swap hAm)).lintegral_prod_right'

/-- **The loss of an e-process at one of several times, for null laws with densities.** Let `ρ` be a
prior of mass at most one on the parameters `u` of null laws `P u`, let `ℓ k u` be at most the
density of `P u` with respect to `Q` at the time `t k`, and let `A k u` be events known at the time
`t k`, disjoint for each `u`. Let `E k` be positive and finite functions with
`∫⁻ F k / E k ∂Q ≤ 1`, for instance numeraires at the times `t k` and e-variables `F k`. If
`exp (d k) ≤ F k * (∫ ℓ k u ρ(du) + N * ∫ ℓ k u 𝟙{A k u} ρ(du))`, with `N` the number of times, then
every e-process `M` has a loss `E_Q[log (E k / M (t k))]` at least `E_Q[d k] - log 2` for
some `k`. -/
theorem IsEProcess.exists_integral_sub_log_two_le_of_density [IsProbabilityMeasure Q] [Fintype ι]
    [Nonempty ι] (hM : IsEProcess M ℱ S) (hP : ∀ᵐ u ∂ρ, P u ∈ S) (hρ : ρ univ ≤ 1)
    (hAm : ∀ k, MeasurableSet {p : Θ × Ω | p.2 ∈ A k p.1})
    (hA : ∀ k u, MeasurableSet[ℱ (t k)] (A k u)) (hdisj : ∀ u, Pairwise (Disjoint on (A · u)))
    {ℓ : ι → Θ → Ω → ℝ≥0∞} (hℓm : ∀ k, Measurable (uncurry (ℓ k)))
    (hℓ : ∀ k u s, MeasurableSet[ℱ (t k)] s → ∫⁻ ω in s, ℓ k u ω ∂Q ≤ P u s)
    {E F : ι → Ω → ℝ≥0∞} (hE : ∀ k, AEMeasurable (E k) Q) (hF : ∀ k, AEMeasurable (F k) Q)
    (hE0 : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ 0) (hEtop : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ ∞)
    (hFE : ∀ k, ∫⁻ ω, F k ω / E k ω ∂Q ≤ 1) {d : ι → Ω → ℝ} (hd : ∀ k, Integrable (d k) Q)
    (hdF : ∀ k, ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (d k ω)) ≤
      F k ω * (∫⁻ u, ℓ k u ω ∂ρ + Fintype.card ι * ∫⁻ u in {u | ω ∈ A k u}, ℓ k u ω ∂ρ)) :
    ∃ k, ((∫ ω, d k ω ∂Q - Real.log 2 : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (E k ω / M (t k) ω) ∂Q := by
  have : IsFiniteMeasure ρ := ⟨hρ.trans_lt ENNReal.one_lt_top⟩
  have hmm (k : ι) : Measurable fun ω ↦ ∫⁻ u, ℓ k u ω ∂ρ :=
    ((hℓm k).comp measurable_swap).lintegral_prod_right'
  -- the mixture itself is the case of one time and of the sure event
  have hm (k : ι) : ∫⁻ ω, M (t k) ω * ∫⁻ u, ℓ k u ω ∂ρ ∂Q ≤ 1 := by
    refine le_trans ?_ (hM.tsum_lintegral_mul_le_one (ι := Unit) (t := fun _ ↦ t k) (Q := Q)
      (A := fun _ _ ↦ Set.univ) (g := fun _ ω ↦ ∫⁻ u, ℓ k u ω ∂ρ) hP hρ (fun _ _ ↦ .univ)
      (fun _ _ _ hne ↦ absurd rfl hne) fun _ f hf ↦ ?_)
    · simp
    · simpa using lintegral_mul_setLIntegral_le_lintegral_setLIntegral (ℱ.le (t k)) (Q := Q)
        (ρ := ρ) (A := fun _ ↦ Set.univ) (by simp) (fun _ ↦ .univ) (hℓm k) (hℓ k) hf
  have hg := hM.tsum_lintegral_mul_le_one (Q := Q) hP hρ hA hdisj fun k f hf ↦
    lintegral_mul_setLIntegral_le_lintegral_setLIntegral (ℱ.le (t k)) (Q := Q) (ρ := ρ) (hAm k)
      (hA k) (hℓm k) (hℓ k) hf
  exact exists_integral_sub_log_two_le_eintegral_log_div hE hF
    (fun k ↦ (hM.measurable (t k)).aemeasurable) (fun k ↦ (hmm k).aemeasurable)
    (fun k ↦ (measurable_setLIntegral_ofPred (hAm k) (hℓm k)).aemeasurable) hE0 hEtop hFE hm hg hd
    hdF

/-- **Likelihood ratios to a mixture that selects disjoint sets of null laws.** Let `ρ` be a prior
of mass at most one on the parameters `u` of null laws `P u`, with densities at least `ℓ k u` with
respect to `Q` at the time `t k`, and let `A k u` be events known at the time `t k`, disjoint for
each `u`. If `E k` is the inverse of the density `∫ ℓ k u ρ(du)` of the mixture, positive and
finite, then every e-process `M` has a loss `E_Q[log (E k / M (t k))]` at least
`E_Q[log (1 + N G)] - log 2` for some `k`, with `N` the number of times and `G` the posterior
probability of the parameters `u` for which `A k u` occurs. If this probability is `1`, the bound is
`log (1 + N) - log 2`. -/
theorem IsEProcess.exists_integral_log_posterior_sub_log_two_le [IsProbabilityMeasure Q] [Fintype ι]
    [Nonempty ι] (hM : IsEProcess M ℱ S) (hP : ∀ᵐ u ∂ρ, P u ∈ S) (hρ : ρ univ ≤ 1)
    (hAm : ∀ k, MeasurableSet {p : Θ × Ω | p.2 ∈ A k p.1})
    (hA : ∀ k u, MeasurableSet[ℱ (t k)] (A k u)) (hdisj : ∀ u, Pairwise (Disjoint on (A · u)))
    {ℓ : ι → Θ → Ω → ℝ≥0∞} (hℓm : ∀ k, Measurable (uncurry (ℓ k)))
    (hℓ : ∀ k u s, MeasurableSet[ℱ (t k)] s → ∫⁻ ω in s, ℓ k u ω ∂Q ≤ P u s)
    {E : ι → Ω → ℝ≥0∞} (hE : ∀ k, E k =ᵐ[Q] fun ω ↦ (∫⁻ u, ℓ k u ω ∂ρ)⁻¹)
    (hE0 : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ 0) (hEtop : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ ∞) :
    ∃ k, ((∫ ω, Real.log (1 + Fintype.card ι *
        ((∫⁻ u in {u | ω ∈ A k u}, ℓ k u ω ∂ρ) / ∫⁻ u, ℓ k u ω ∂ρ).toReal) ∂Q - Real.log 2 : ℝ) :
          EReal) ≤ ∫ᵉ ω, ENNReal.log (E k ω / M (t k) ω) ∂Q := by
  have : IsFiniteMeasure ρ := ⟨hρ.trans_lt ENNReal.one_lt_top⟩
  have hmm (k : ι) : Measurable fun ω ↦ ∫⁻ u, ℓ k u ω ∂ρ :=
    ((hℓm k).comp measurable_swap).lintegral_prod_right'
  have hgm (k : ι) := measurable_setLIntegral_ofPred (ρ := ρ) (hAm k) (hℓm k)
  have hEm (k : ι) : AEMeasurable (E k) Q := ⟨_, (hmm k).inv, hE k⟩
  have hG1 (k : ι) (ω : Ω) :
      (∫⁻ u in {u | ω ∈ A k u}, ℓ k u ω ∂ρ) / ∫⁻ u, ℓ k u ω ∂ρ ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using setLIntegral_le_lintegral _ _)
  refine hM.exists_integral_sub_log_two_le_of_density hP hρ hAm hA hdisj hℓm hℓ hEm hEm hE0 hEtop
    (fun k ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_
  · refine (lintegral_mono fun ω ↦ ENNReal.div_self_le_one).trans (by simp)
  · -- the logarithm is between `0` and `log (1 + N)`
    refine .of_bound (Real.measurable_log.comp ((((hgm k).div (hmm k)).ennreal_toReal.const_mul
      _).const_add 1)).aestronglyMeasurable (Real.log (1 + Fintype.card ι)) (ae_of_all _ fun ω ↦ ?_)
    have h0 := ENNReal.toReal_nonneg
      (a := (∫⁻ u in {u | ω ∈ A k u}, ℓ k u ω ∂ρ) / ∫⁻ u, ℓ k u ω ∂ρ)
    have h1 : ((∫⁻ u in {u | ω ∈ A k u}, ℓ k u ω ∂ρ) / ∫⁻ u, ℓ k u ω ∂ρ).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hG1 k ω)
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    refine Real.log_le_log (by positivity) (add_le_add le_rfl ?_)
    exact mul_le_of_le_one_right (by positivity) h1
  · filter_upwards [hE k, hE0 k, hEtop k] with ω hω h0 htop
    rw [hω] at h0 htop ⊢
    rw [Real.exp_log (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hG1 k ω)), mul_add,
      ENNReal.inv_mul_cancel (ENNReal.inv_ne_top.1 htop) (ENNReal.inv_ne_zero.1 h0),
      div_eq_mul_inv]
    exact le_of_eq (by ring)

/-- **The loss of an e-process at one of several times, for a finite prior.** The null laws `P i`
have weights `r i` and densities at least `ℓ k i` with respect to `Q` at the time `t k`, and the
variable `J k`, known at the time `t k`, selects one of them. Let `E k` be positive and finite
functions with `∫⁻ F k / E k ∂Q ≤ 1`, for instance numeraires at the times `t k` and e-variables
`F k`. If `exp (d k) ≤ F k * r (J k) * ℓ k (J k)`, then for every e-process `M` there is a `k` for
which the loss `E_Q[log (E k / M (t k))]` is at least
`E_Q[d k] + Q(J j ≠ J k for all j < k) * log N - log 2`, with `N` the number of times. -/
theorem IsEProcess.exists_integral_add_measureReal_mul_log_card_sub_log_two_le
    [IsProbabilityMeasure Q] [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
    (hM : IsEProcess M ℱ S) {P : κ → Measure Ω} (hP : ∀ i, P i ∈ S) {r : κ → ℝ≥0∞}
    (hr : ∑ i, r i ≤ 1) (ht : Monotone t) {ℓ : ι → κ → Ω → ℝ≥0∞} (hℓm : ∀ k i, Measurable (ℓ k i))
    (hℓ : ∀ k i s, MeasurableSet[ℱ (t k)] s → ∫⁻ ω in s, ℓ k i ω ∂Q ≤ P i s) {J : ι → Ω → κ}
    (hJ : ∀ k i, MeasurableSet[ℱ (t k)] (J k ⁻¹' {i})) {E F : ι → Ω → ℝ≥0∞}
    (hE : ∀ k, AEMeasurable (E k) Q) (hF : ∀ k, AEMeasurable (F k) Q)
    (hE0 : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ 0) (hEtop : ∀ k, ∀ᵐ ω ∂Q, E k ω ≠ ∞)
    (hFE : ∀ k, ∫⁻ ω, F k ω / E k ω ∂Q ≤ 1) {d : ι → Ω → ℝ} (hd : ∀ k, Integrable (d k) Q)
    (hdF : ∀ k, ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (d k ω)) ≤
      F k ω * (r (J k ω) * ℓ k (J k ω) ω)) :
    ∃ k, ((∫ ω, d k ω ∂Q + Q.real {ω | ∀ j < k, J j ω ≠ J k ω} * Real.log (Fintype.card ι) -
      Real.log 2 : ℝ) : EReal) ≤ ∫ᵉ ω, ENNReal.log (E k ω / M (t k) ω) ∂Q := by
  classical
  let _ : MeasurableSpace κ := ⊤
  set G : ι → Set Ω := fun k ↦ {ω | ∀ j < k, J j ω ≠ J k ω}
  -- the process stops for the law `i` at the first of the times `t k` with `J k = i`
  set A : ι → κ → Set Ω := fun k i ↦ {ω | J k ω = i ∧ ∀ j < k, J j ω ≠ i}
  have hA (k : ι) (i : κ) : MeasurableSet[ℱ (t k)] (A k i) := by
    have : A k i = J k ⁻¹' {i} ∩ ⋂ j, ⋂ (_ : j < k), (J j ⁻¹' {i})ᶜ := by
      ext ω
      simp [A]
    rw [this]
    exact (hJ k i).inter (.iInter fun j ↦ .iInter fun hj ↦ (ℱ.mono (ht hj.le) _ (hJ j i)).compl)
  have hAm (k : ι) (i : κ) : MeasurableSet (A k i) := ℱ.le _ _ (hA k i)
  have hGm (k : ι) : MeasurableSet (G k) := by
    have : G k = ⋃ i, A k i := by
      ext ω
      simp [G, A]
    rw [this]
    exact .iUnion (hAm k)
  have hAprod (k : ι) : MeasurableSet {p : κ × Ω | p.2 ∈ A k p.1} := by
    have : {p : κ × Ω | p.2 ∈ A k p.1} = ⋃ i, ({i} : Set κ) ×ˢ A k i := by
      ext p
      simp [A]
    rw [this]
    exact .iUnion fun i ↦ MeasurableSpace.measurableSet_top.prod (hAm k i)
  have hdisj (i : κ) : Pairwise (Disjoint on (A · i)) :=
    (pairwise_disjoint_on _).2 fun j k hjk ↦ Set.disjoint_left.2 fun ω hj hk ↦ hk.2 j hjk hj.1
  -- the integrals with respect to the prior `∑ i, r i • dirac i` are finite sums
  have hsum (f : κ → ℝ≥0∞) : ∫⁻ i, f i ∂(∑ i, r i • Measure.dirac i) = ∑ i, r i * f i := by
    rw [lintegral_finsetSum_measure]
    simp
  have hsum' (f : κ → ℝ≥0∞) (s : Set κ) :
      ∫⁻ i in s, f i ∂(∑ i, r i • Measure.dirac i) = ∑ i, r i * s.indicator f i := by
    rw [← lintegral_indicator MeasurableSpace.measurableSet_top, hsum]
  have hρ : (∑ i, r i • Measure.dirac i : Measure κ) Set.univ ≤ 1 := by simpa using hr
  -- on `G k` the law `J k` is selected for the first time, which gains a factor `N`
  obtain ⟨k, hk⟩ := hM.exists_integral_sub_log_two_le_of_density (ae_of_all _ hP) hρ hAprod hA hdisj
    (fun k ↦ measurable_from_prod_countable_right (hℓm k)) hℓ hE hF hE0 hEtop hFE
    (d := fun k ω ↦ d k ω + (G k).indicator (fun _ ↦ Real.log (Fintype.card ι)) ω)
    (fun k ↦ (hd k).add ((integrable_const _).indicator (hGm k))) fun k ↦ by
      filter_upwards [hdF k] with ω hω
      rw [hsum, hsum']
      by_cases hG : ω ∈ G k
      · have hmem : J k ω ∈ {i | ω ∈ A k i} := ⟨rfl, hG⟩
        rw [Set.indicator_of_mem hG, Real.exp_add, Real.exp_log (by positivity),
          ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast]
        calc ENNReal.ofReal (Real.exp (d k ω)) * Fintype.card ι
            ≤ F k ω * (r (J k ω) * ℓ k (J k ω) ω) * Fintype.card ι := by gcongr
          _ = F k ω * (Fintype.card ι * (r (J k ω) *
                {i | ω ∈ A k i}.indicator (fun i ↦ ℓ k i ω) (J k ω))) := by
              rw [Set.indicator_of_mem hmem]
              ring
          _ ≤ _ := by
              gcongr
              refine le_trans ?_ le_add_self
              gcongr
              exact Finset.single_le_sum (f := fun i ↦ r i *
                {i | ω ∈ A k i}.indicator (fun i ↦ ℓ k i ω) i) (fun _ _ ↦ zero_le)
                (Finset.mem_univ (J k ω))
      · rw [Set.indicator_of_notMem hG, add_zero]
        refine hω.trans ?_
        gcongr
        refine le_trans ?_ le_self_add
        exact Finset.single_le_sum (f := fun i ↦ r i * ℓ k i ω) (fun _ _ ↦ zero_le)
          (Finset.mem_univ (J k ω))
  refine ⟨k, le_trans (le_of_eq ?_) hk⟩
  rw [integral_add (hd k) ((integrable_const _).indicator (hGm k)),
    integral_indicator_const _ (hGm k), smul_eq_mul]

/-! ### Independent observations -/

/-- **Densities of independent observations.** If a probability measure `R` is at least the measure
of density `p` with respect to `Q`, then on the events known after `n` observations the law of
independent observations of law `R` has a density at least `ω ↦ ∏ l < n, p (ω l)` with respect to
that of independent observations of law `Q`. -/
lemma setLIntegral_prod_range_le_infinitePi {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q R : Measure 𝓧}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] {p : 𝓧 → ℝ≥0∞} (hp : Measurable p)
    (hpR : Q.withDensity p ≤ R) (n : ℕ) {s : Set (ℕ → 𝓧)}
    (hs : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) n] s) :
    ∫⁻ ω in s, ∏ l ∈ Finset.range n, p (ω l) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) ≤
      Measure.infinitePi (fun _ : ℕ ↦ R) s := by
  rw [Filtration.piLT_eq_comap_initSeg] at hs
  obtain ⟨B, hB, rfl⟩ := hs
  have hle := Measure.withDensity_prod_le_pi (μ := fun _ : Fin n ↦ Q) (ν := fun _ ↦ R)
    (f := fun _ ↦ p) (fun _ ↦ hp) (fun _ ↦ hpR) B
  have hprod : Measurable fun x : Fin n → 𝓧 ↦ ∏ l, p (x l) :=
    Finset.measurable_fun_prod _ fun l _ ↦ hp.comp (measurable_pi_apply l)
  rw [(measurePreserving_initSeg (fun _ ↦ R) n).measure_preimage hB.nullMeasurableSet]
  refine le_trans (le_of_eq ?_) hle
  rw [withDensity_apply _ hB,
    ← (measurePreserving_initSeg (fun _ ↦ Q) n).setLIntegral_comp_preimage hB hprod]
  exact lintegral_congr fun ω ↦ by simp only [Finset.prod_range, initSeg_apply]

end ProbabilityTheory
