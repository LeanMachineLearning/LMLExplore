/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.InstanceDependentLowerBound
public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.Bandits.BipolarRate.LowerBound
import LMLExplore.Data.EReal.Basic
import LMLExplore.EValues.BipolarRate.CountablyGenerated

/-!
# The Lai–Robbins lower bound

An algorithm is consistent over a class `E` of bandits if its expected regret on every bandit of
`E` is `o(n ^ p)` for every `p > 0` [LS, Definition 16.1]. The Lai–Robbins lower bound
[LS, Theorem 16.2] states that a consistent algorithm cannot do much better than logarithmic regret
on any bandit of an unstructured class `E = ∏_a M_a`, where `M_a` is a set of laws on `ℝ`: for
`ν ∈ E`, with `μ*` the largest mean of `ν`,
`liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d_inf(ν_a, μ*, M_a)`, where
`d_inf(P, m, M) = inf {D(P, Q) : Q ∈ M, mean(Q) > m}`.

The bound on the numbers of pulls is the case of real rewards of the lower bound `1 / d_σ` on the
pulls of an informative arm by algorithms consistent at each alternative
(`eventually_mul_log_le_integral_pullCount_of_sigmaBipolarRate`, [EVR26, Note 47, Theorem 1.2]).
The alternatives to `ν` at an arm `a` are the bandits `ν'` in which the law of `a` is
replaced by a law `Q ∈ M_a` with mean above `μ*`, which makes `a` the unique optimal arm, so that
consistency at `ν'` bounds the pulls of the other arms. The constant `d_σ` of these alternatives is
`d_inf(ν_a, μ*, M_a)`: on `ℝ`, a countably generated space, `d_σ` is the smallest relative
entropy `klInf` (`ProbabilityTheory.sigmaBipolarRate_eq_klInf`), and `d_inf` is the `klInf` of
`ν_a` to the laws of `M_a` with mean above `μ*` (`coe_dInf_eq_klInf`).

Asymptotic statements are in eventual form: `liminf_n u_n / log n ≥ C` is
`∀ c < C, ∀ᶠ n in atTop, c log n ≤ u_n`. The constants are in `ℝ≥0∞`: `d_inf` is `∞` when no law
of `M_a` has a mean above `μ*`, and `Δ_a / d_inf` is `∞` when `d_inf` vanishes, in which case the
regret of a consistent algorithm eventually exceeds every multiple of `log n`.

Means are Bochner integrals `Q[id]`, as in LML's `gap` and `regret`; the statements need no
integrability assumption.

## Main definitions

* `LMLExplore.Bandits.IsConsistent alg E`: the algorithm `alg` is consistent over the class `E`.
* `LMLExplore.Bandits.dInf M P m`: `d_inf(P, m, M)`. For laws of equal mass it is the smallest
  relative entropy `klInf` from `P` to the laws of `M` with a mean above `m`
  (`coe_dInf_eq_klInf`).

## Main statements

* `isConsistent_of_eventually_le_mul_log`: an algorithm whose expected regret on every bandit of a
  class is `O(log n)` is consistent over that class.
* `IsConsistent.eventually_integral_sub_pullCount_le_rpow`: on a bandit of the class at which the
  other arms have gaps at least `Δ > 0`, a consistent algorithm pulls them `o(n ^ p)` times in
  expectation for every `p > 0`.
* `IsConsistent.eventually_measureReal_pullCount_lt_le_rpow`: on such a bandit, it pulls
  the remaining arm fewer than `k` times before round `n` with probability at most `2 n ^ (p - 1)`
  for every large `n`, for every `k` and `p > 0`.
* `IsConsistent.tendsto_measureReal_pullCount_lt`, `IsConsistent.tendsto_integral_pullCount_div`:
  on a bandit of the class, a consistent algorithm pulls a unique best arm at least `k` times with
  probability tending to `1`, for every `k`, and an arm with a positive gap `o(n)` times in
  expectation.
* `eventually_mul_log_le_integral_pullCount_of_klDiv`: the lower bound on the number of pulls of
  an arm given one alternative bandit `ν'` in the class.
* `eventually_mul_log_le_integral_pullCount_of_isConsistent`: [LS, Theorem 16.2] for the numbers
  of pulls, `liminf_n E[T_a(n)] / log n ≥ 1 / d_inf(ν_a, μ*, M_a)`.
* `eventually_mul_log_le_integral_regret_of_isConsistent`: [LS, Theorem 16.2],
  `liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d_inf(ν_a, μ*, M_a)`.
* `dInf_image_expFamily`: for the members of an exponential family, `d_inf` from the member of
  mean `μ` at a mean `m ≥ μ` of the family is the divergence `d(μ, m)` of the family [BK96];
  `dInf_image_expFamily_of_mem_upperBounds`: it is `∞` when `m` is at least every mean of the
  family.
* `dInf_range_gaussianReal`: `d_inf` for Gaussian laws with known variance `σ²` is
  `(m - μ)² / (2 σ²)` [LS, Table 16.1], the case of the Gaussian family of variance `σ²`.
* `eventually_mul_log_le_integral_regret_gaussianBandit`: the Lai–Robbins lower bound for Gaussian
  bandits with variance `σ²`, `liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} 2 σ² / Δ_a`.
* `dInf_range_bernoulliMeasure`: `d_inf` for Bernoulli laws is the binary relative entropy
  `d(p, m)` for `p ≤ m < 1` [LS, Table 16.1], the case of the Bernoulli family for `p > 0`;
  `dInf_range_bernoulliMeasure_of_one_le`: it is `∞` for `m ≥ 1`.
* `eventually_mul_log_le_integral_regret_bernoulliBandit`: the Lai–Robbins lower bound for
  Bernoulli bandits, `liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d(p_a, μ*)`.
* `sum_ofReal_gap_div_dInf_expFamily`: the constant of the Lai–Robbins lower bound for the bandits
  whose arms are members of exponential families is `∑_{a : Δ_a > 0} Δ_a / d_{ρ a}(μ_a, μ*)`.
* `eventually_mul_log_le_integral_regret_expFamily`: the Lai–Robbins lower bound for the bandits
  whose arms are members of exponential families,
  `liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d_{ρ a}(μ_a, μ*)`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Chapter 16.
* T. L. Lai and H. Robbins, *Asymptotically efficient adaptive allocation rules*, Advances in
  Applied Mathematics, 1985.
* [BK96] A. N. Burnetas and M. N. Katehakis, *Optimal adaptive policies for sequential allocation
  problems*, Advances in Applied Mathematics, 1996.
* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 47,
  `results/47-regret-constants-one-sided-models.md`, Theorems 1 and 4.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset Real Learning Bandits
open scoped ENNReal NNReal Topology unitInterval

namespace LMLExplore.Bandits

variable {α : Type*} [MeasurableSpace α]

section Defs

/-- An algorithm `alg` is **consistent** over a class `E` of bandits if, for every Markov kernel
`ν ∈ E`, its expected regret on the stationary bandit `ν` is `o(n ^ p)` for every `p > 0`
[LS, Definition 16.1]. -/
def IsConsistent (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ p : ℝ, 0 < p →
    Tendsto (fun n : ℕ ↦ (∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν))) /
      (n : ℝ) ^ p) atTop (𝓝 0)

lemma isConsistent_def (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) :
    IsConsistent alg E ↔ ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ p : ℝ, 0 < p →
      Tendsto (fun n : ℕ ↦ (∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν))) /
        (n : ℝ) ^ p) atTop (𝓝 0) :=
  Iff.rfl

/-- Consistency over a class of bandits implies consistency over every subclass. -/
lemma IsConsistent.mono {alg : Algorithm Unit α ℝ} {E E' : Set (Kernel α ℝ)}
    (h : IsConsistent alg E) (hE : E' ⊆ E) : IsConsistent alg E' :=
  fun ν hν ↦ h ν (hE hν)

/-- An algorithm whose expected regret on every bandit of `E` is eventually at most a multiple of
`log n` is consistent over `E`. -/
lemma isConsistent_of_eventually_le_mul_log [Finite α] {alg : Algorithm Unit α ℝ}
    {E : Set (Kernel α ℝ)}
    (h : ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∃ c : ℝ, ∀ᶠ n : ℕ in atTop,
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) ≤ c * log n) :
    IsConsistent alg E := by
  intro ν hν _ p hp
  obtain ⟨c, hc⟩ := h ν hν
  -- `c log n / n ^ p → 0`, and the regret is nonnegative.
  have hlog : Tendsto (fun n : ℕ ↦ c * (log n / (n : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (.of_forall fun n ↦ div_nonneg (integral_nonneg fun _ ↦ regret_nonneg) (by positivity)) ?_
  filter_upwards [hc] with n hn
  rw [mul_div_assoc']
  gcongr

/-- `d_inf(P, m, M)`: the infimum of the relative entropies `D(P, Q)` from `P` to the laws `Q ∈ M`
whose mean `Q[id]` exceeds `m` [LS, §16.1]. It is `∞` if no law of `M` has a mean above `m`. -/
noncomputable def dInf (M : Set (Measure ℝ)) (P : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  ⨅ Q ∈ {Q ∈ M | m < Q[id]}, klDiv P Q

variable {M : Set (Measure ℝ)} {P Q : Measure ℝ} {m : ℝ} {x : ℝ≥0∞}

lemma dInf_def (M : Set (Measure ℝ)) (P : Measure ℝ) (m : ℝ) :
    dInf M P m = ⨅ Q ∈ {Q ∈ M | m < Q[id]}, klDiv P Q :=
  (rfl)

lemma dInf_le (hQ : Q ∈ M) (hm : m < Q[id]) : dInf M P m ≤ klDiv P Q := by
  rw [dInf_def]
  exact biInf_le _ ⟨hQ, hm⟩

lemma le_dInf_iff : x ≤ dInf M P m ↔ ∀ Q ∈ M, m < Q[id] → x ≤ klDiv P Q := by
  simp [dInf_def, and_imp]

lemma dInf_lt_iff : dInf M P m < x ↔ ∃ Q ∈ M, m < Q[id] ∧ klDiv P Q < x := by
  simp [dInf_def, iInf_lt_iff, and_assoc]

/-- `d_inf(P, m, M)` can only grow when the set of laws `M` shrinks. -/
lemma dInf_anti {M' : Set (Measure ℝ)} (hMM' : M ⊆ M') : dInf M' P m ≤ dInf M P m :=
  le_dInf_iff.mpr fun _ hQ hm ↦ dInf_le (hMM' hQ) hm

/-- Adding to `M` laws with a mean above `m` that are at infinite relative entropy from `P` leaves
`d_inf(P, m, M)` unchanged. -/
lemma dInf_eq_of_subset {M' : Set (Measure ℝ)} (hMM' : M ⊆ M')
    (h : ∀ Q ∈ M' \ M, m < Q[id] → klDiv P Q = ∞) : dInf M' P m = dInf M P m := by
  refine le_antisymm (dInf_anti hMM') (le_dInf_iff.mpr fun Q hQ hm ↦ ?_)
  by_cases hQM : Q ∈ M
  · exact dInf_le hQM hm
  · rw [h Q ⟨hQ, hQM⟩ hm]
    exact le_top

/-- `d_inf(P, m, M)` is the smallest relative entropy `klInf` from `P` to the laws of `M` with a
mean above `m`, when the laws of `M` have the mass of `P`, for instance for probability
measures. -/
theorem coe_dInf_eq_klInf [IsFiniteMeasure P] (hM : ∀ Q ∈ M, Q Set.univ = P Set.univ) :
    (dInf M P m : EReal) = klInf P {Q ∈ M | m < Q[id]} :=
  (klInf_eq_coe_iInf_klDiv fun Q (hQ : Q ∈ M ∧ m < Q[id]) ↦ hM Q hQ.1).symm

end Defs

variable [Finite α] [StandardBorelSpace α] {alg : Algorithm Unit α ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- **Consistency bounds the pulls of the other arms.** If `alg` is consistent over a class
containing `ν`, and every arm other than `a` has gap at least `Δ > 0` in `ν`, then the arms other
than `a` are pulled `o(n ^ p)` times in expectation, for every `p > 0`: eventually
`E_ν[n - T_a(n)] ≤ n ^ p`. -/
theorem IsConsistent.eventually_integral_sub_pullCount_le_rpow [DecidableEq α]
    {E : Set (Kernel α ℝ)} (halg : IsConsistent alg E) (hν : ν ∈ E) {a : α} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ b ≠ a, Δ ≤ gap ν b) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∫ ω, ((n : ℝ) - pullCount IT.action a n ω)
      ∂trajMeasure alg (Environment.bandit ν) ≤ (n : ℝ) ^ p := by
  filter_upwards [(tendsto_order.1 (halg ν hν p hp)).2 Δ hΔ, eventually_ge_atTop 1] with n hn hn1
  have hnp : 0 < (n : ℝ) ^ p := rpow_pos_of_pos (by exact_mod_cast hn1) p
  have hR := mul_sub_integral_pullCount_le_integral_regret
    (P := trajMeasure alg (Environment.bandit ν)) IT.measurable_action hgap n
  rw [div_lt_iff₀ hnp] at hn
  rw [integral_sub (integrable_const _) (integrable_pullCount IT.measurable_action a n)]
  simp only [integral_const, probReal_univ, one_smul]
  nlinarith

/-- If `alg` is consistent over a class containing `ν`, and every arm other than `a` has gap at
least `Δ > 0` in `ν`, then for every `p > 0` and every `k`, `a` is pulled fewer than `k` times
before `n` with probability at most `2 n ^ (p - 1)`, for every large `n`. -/
theorem IsConsistent.eventually_measureReal_pullCount_lt_le_rpow [DecidableEq α]
    {E : Set (Kernel α ℝ)} (halg : IsConsistent alg E) (hν : ν ∈ E) {a : α} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ b ≠ a, Δ ≤ gap ν b) (k : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, (trajMeasure alg (Environment.bandit ν)).real
      {ω | pullCount IT.action a n ω < k} ≤ 2 * (n : ℝ) ^ (p - 1) := by
  -- for `n ≥ 2 k`, Markov's inequality for the event `2 T_a(n) ≤ n`
  filter_upwards [halg.eventually_integral_sub_pullCount_le_rpow hν hΔ hgap hp,
    eventually_ge_atTop (2 * k), eventually_ne_atTop 0] with n hn hnk hn1
  have hn0 : (0 : ℝ) < n := by positivity
  have hsub : {ω : ℕ → Round Unit α ℝ | pullCount IT.action a n ω < k} ⊆
      {ω | 2 * pullCount IT.action a n ω ≤ n} := fun ω (hω : pullCount IT.action a n ω < k) ↦
    (by omega : 2 * pullCount IT.action a n ω ≤ n)
  refine (measureReal_mono hsub).trans
    (measureReal_two_mul_pullCount_le_le IT.measurable_action hn1 (hn.trans_eq ?_))
  rw [rpow_sub_one hn0.ne']
  field_simp

/-- **Consistent algorithms pull the best arm many times.** If `alg` is consistent over a class
containing `ν`, and every arm other than `a` has gap at least `Δ > 0` in `ν`, then the probability
that `a` is pulled fewer than `k` times before `n` tends to `0`, for every `k`. -/
theorem IsConsistent.tendsto_measureReal_pullCount_lt [DecidableEq α] {E : Set (Kernel α ℝ)}
    (halg : IsConsistent alg E) (hν : ν ∈ E) {a : α} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ b ≠ a, Δ ≤ gap ν b) (k : ℕ) :
    Tendsto (fun n ↦ (trajMeasure alg (Environment.bandit ν)).real
      {ω | pullCount IT.action a n ω < k}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (1 / 2 - 1 : ℝ)) atTop (𝓝 0) := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul 2
  exact squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    (halg.eventually_measureReal_pullCount_lt_le_rpow hν hΔ hgap k (by norm_num)) h0

/-- If `alg` is consistent over a class containing `ν`, an arm with a positive gap in `ν` is pulled
`o(n)` times in expectation. -/
theorem IsConsistent.tendsto_integral_pullCount_div [DecidableEq α] {E : Set (Kernel α ℝ)}
    (halg : IsConsistent alg E) (hν : ν ∈ E) {a : α} (ha : 0 < gap ν a) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (pullCount IT.action a n ω : ℝ)
      ∂trajMeasure alg (Environment.bandit ν)) / n) atTop (𝓝 0) := by
  have h := (halg ν hν 1 one_pos).div_const (gap ν a)
  simp only [zero_div, rpow_one] at h
  refine squeeze_zero (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    n.cast_nonneg) (fun n ↦ ?_) h
  rw [div_right_comm]
  gcongr
  rw [le_div_iff₀' ha]
  exact mul_integral_pullCount_le_integral_regret IT.measurable_action le_rfl n

/-- **Lower bound on the number of pulls from one alternative bandit.** Let `alg` be consistent
over a class containing `ν'`, where `ν'` agrees with `ν` outside an arm `a` and the mean of
`ν' a` exceeds every mean of `ν`. If `D(ν a, ν' a)` is finite, then
`liminf_n E_ν[T_a(n)] / log n ≥ 1 / D(ν a, ν' a)`: for every real `c` with
`c D(ν a, ν' a) < 1`, eventually `c log n ≤ E_ν[T_a(n)]`. No hypothesis on the algorithm at `ν`
is needed. -/
theorem eventually_mul_log_le_integral_pullCount_of_klDiv [DecidableEq α] {E : Set (Kernel α ℝ)}
    (halg : IsConsistent alg E) {ν' : Kernel α ℝ} [IsMarkovKernel ν'] (hν' : ν' ∈ E) {a : α}
    (hνν' : ∀ b ≠ a, ν b = ν' b) (hmean : (⨆ b, (ν b)[id]) < (ν' a)[id])
    (hD : klDiv (ν a) (ν' a) ≠ ∞) {c : ℝ} (hc : c * (klDiv (ν a) (ν' a)).toReal < 1) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, (pullCount IT.action a n ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) := by
  -- the bound with `d_σ` for the single alternative `ν'`, at which `d_σ(ν a, {ν' a}) = D`
  refine eventually_mul_log_le_integral_pullCount_of_sigmaBipolarRate (Λ := {ν'})
    (by rintro _ rfl; infer_instance) (by rintro _ rfl b hb; exact (hνν' b hb).symm)
    (by
      rintro _ rfl _ p hp
      exact halg.eventually_integral_sub_pullCount_le_rpow hν' (sub_pos.2 hmean)
        (fun b hb ↦ sub_iSup_le_gap (hνν' b hb) a) hp) ?_
  rw [Set.image_singleton, sigmaBipolarRate_singleton, ← EReal.coe_ennreal_toReal hD,
    ← EReal.coe_mul]
  exact_mod_cast hc

variable {M : α → Set (Measure ℝ)}

/-- **Lai–Robbins lower bound on the numbers of pulls** [LS, Theorem 16.2]. Let `M` be a set of
laws on `ℝ` for every arm, of which those of the arm `a` are probability laws, and let `alg` be
consistent over the unstructured class of the bandits `ν'` with `ν' b ∈ M b` for every arm `b`.
For a bandit `ν` with `ν b ∈ M b` for every arm `b ≠ a`,
`liminf_n E_ν[T_a(n)] / log n ≥ 1 / d_inf(ν a, μ*, M a)`, where `μ*` is the largest mean of `ν`:
for every real `c < 1 / d_inf(ν a, μ*, M a)`, eventually `c log n ≤ E_ν[T_a(n)]`. -/
theorem eventually_mul_log_le_integral_pullCount_of_isConsistent [DecidableEq α] {a : α}
    (hM : ∀ Q ∈ M a, IsProbabilityMeasure Q) (halg : IsConsistent alg {ν | ∀ a, ν a ∈ M a})
    (hν : ∀ b ≠ a, ν b ∈ M b) {c : ℝ}
    (hc : ENNReal.ofReal c < (dInf (M a) (ν a) (⨆ b, (ν b)[id]))⁻¹) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, (pullCount IT.action a n ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) := by
  set μ := ⨆ b, (ν b)[id]
  -- the alternatives: the bandits that agree with `ν` outside `a`, with a law of `M a` of mean
  -- above `μ*` at `a`
  set Λ : Set (Kernel α ℝ) := {ν' | (∀ b ≠ a, ν b = ν' b) ∧ ν' a ∈ M a ∧ μ < (ν' a)[id]}
  have hΛ : ∀ ν' ∈ Λ, IsMarkovKernel ν' := by
    rintro ν' ⟨hνν', hQM, -⟩
    refine ⟨fun b ↦ ?_⟩
    rcases eq_or_ne b a with rfl | hb
    · exact hM _ hQM
    · rw [← hνν' b hb]
      infer_instance
  have hΛM : ∀ ν' ∈ Λ, ν' ∈ {ν | ∀ a, ν a ∈ M a} := by
    rintro ν' ⟨hνν', hQM, -⟩ b
    rcases eq_or_ne b a with rfl | hb
    · exact hQM
    · rw [← hνν' b hb]
      exact hν b hb
  -- their laws at the arm `a` are the laws of `M a` of mean above `μ*`
  have himage : (fun ν' ↦ ν' a) '' Λ = {Q ∈ M a | μ < Q[id]} := by
    refine Set.Subset.antisymm (by rintro _ ⟨ν', ⟨-, hQM, hQ⟩, rfl⟩; exact ⟨hQM, hQ⟩) ?_
    rintro Q ⟨hQM, hQ⟩
    have := hM Q hQM
    obtain ⟨ν', -, ha, hν'⟩ := Kernel.exists_isMarkovKernel_apply_eq_and_forall_ne ν a Q
    exact ⟨ν', ⟨fun b hb ↦ (hν' b hb).symm, by rwa [ha], by rwa [ha]⟩, ha⟩
  -- the bound `1 / d_σ` for these alternatives, where `d_σ = klInf` on `ℝ`, a countably
  -- generated space, and this `klInf` is `d_inf(ν a, μ*, M a)`
  refine eventually_mul_log_le_integral_pullCount_of_sigmaBipolarRate hΛ
    (by rintro ν' ⟨hνν', -⟩ b hb; exact (hνν' b hb).symm)
    (by
      intro ν' hν' _ p hp
      have hν'M := hΛM ν' hν'
      obtain ⟨hνν', -, hQ⟩ := hν'
      exact halg.eventually_integral_sub_pullCount_le_rpow hν'M (sub_pos.2 hQ)
        (fun b hb ↦ sub_iSup_le_gap (hνν' b hb) a) hp) ?_
  rw [himage, sigmaBipolarRate_eq_klInf _ fun Q (hQ : Q ∈ M a ∧ _) ↦ (hM Q hQ.1).measure_univ.le,
    ← coe_dInf_eq_klInf fun Q hQ ↦ (hM Q hQ).measure_univ.trans measure_univ.symm]
  exact EReal.coe_mul_coe_ennreal_lt_one_of_ofReal_lt_inv hc

/-- **Lai–Robbins lower bound** [LS, Theorem 16.2]. Let `M a` be a set of probability laws on `ℝ`
for every arm `a`, and let `alg` be consistent over the unstructured class of the bandits `ν` with
`ν a ∈ M a` for every arm `a`. For a bandit `ν` of that class, with largest mean `μ*`,
`liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d_inf(ν a, μ*, M a)`: for every real `c` below
that sum in `ℝ≥0∞`, eventually `c log n ≤ E[R_n]`. -/
theorem eventually_mul_log_le_integral_regret_of_isConsistent [Fintype α]
    (hM : ∀ a, ∀ Q ∈ M a, IsProbabilityMeasure Q) (halg : IsConsistent alg {ν | ∀ a, ν a ∈ M a})
    (hν : ∀ a, ν a ∈ M a) {c : ℝ}
    (hc : ENNReal.ofReal c < ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
      ENNReal.ofReal (gap ν a) / dInf (M a) (ν a) (⨆ b, (ν b)[id])) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) := by
  classical
  simp_rw [div_eq_mul_inv] at hc
  exact eventually_le_integral_regret_of_forall_eventually_le_integral_pullCount
    (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action
    (.of_forall log_natCast_nonneg) _
    (fun a _ c hc ↦ eventually_mul_log_le_integral_pullCount_of_isConsistent (hM a) halg
      (fun b _ ↦ hν b) hc) hc

/-- If `d_inf(ν a, μ*, M a) = 0` for an arm `a` with positive gap, then the regret of an algorithm
that is consistent over the unstructured class eventually exceeds every multiple of `log n`: the
Lai–Robbins constant is `∞`. -/
theorem eventually_mul_log_le_integral_regret_of_dInf_eq_zero
    (hM : ∀ a, ∀ Q ∈ M a, IsProbabilityMeasure Q) (halg : IsConsistent alg {ν | ∀ a, ν a ∈ M a})
    (hν : ∀ a, ν a ∈ M a) {a : α} (ha : 0 < gap ν a)
    (h0 : dInf (M a) (ν a) (⨆ b, (ν b)[id]) = 0) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) := by
  have := Fintype.ofFinite α
  refine eventually_mul_log_le_integral_regret_of_isConsistent hM halg hν
    (ENNReal.ofReal_lt_top.trans_le ?_)
  calc ∞ = ENNReal.ofReal (gap ν a) / dInf (M a) (ν a) (⨆ b, (ν b)[id]) := by
        rw [h0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr ha).ne']
    _ ≤ _ := single_le_sum (f := fun a ↦ ENNReal.ofReal (gap ν a) / dInf (M a) (ν a) _)
        (fun _ _ ↦ bot_le) (mem_filter.mpr ⟨mem_univ a, ha⟩)

section ExpFamilyDInf

variable {ρ : Measure ℝ} {μ m : ℝ}

/-- **`d_inf` for an exponential family** [BK96; LS, Table 16.1]. Let `ρ` be a measure on `ℝ`
under which `id` is not almost everywhere constant, with members `ρ_η`, `η` in the interior of
`integrableExpSet id ρ`. For
means `μ ≤ m` of the family, the infimum of the relative entropies from the member `ρ_η(μ)` of
mean `μ` to the members with a mean above `m` is the divergence `d(μ, m)` of the family in the
mean parametrization. -/
theorem dInf_image_expFamily (hρ : ∀ c, ¬ id =ᵐ[ρ] fun _ ↦ c)
    (hμ : μ ∈ ρ.expFamilyMeans id) (hm : m ∈ ρ.expFamilyMeans id) (hμm : μ ≤ m) :
    dInf (ρ.expFamily id '' interior (integrableExpSet id ρ))
        (ρ.expFamily id (ρ.natParam id μ)) m =
      ENNReal.ofReal (ρ.expFamilyDiv id μ m) := by
  refine le_antisymm ?_ (le_dInf_iff.mpr ?_)
  · -- `d(μ, q) → d(μ, m)` as `q → m` from above, and `d_inf ≤ d(μ, q)` for the means `q > m`.
    have h_tendsto : Tendsto (fun q ↦ ENNReal.ofReal (ρ.expFamilyDiv id μ q)) (𝓝[>] m)
        (𝓝 (ENNReal.ofReal (ρ.expFamilyDiv id μ m))) :=
      (ENNReal.tendsto_ofReal
        (Measure.hasDerivAt_expFamilyDiv_right hρ μ hm).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto h_tendsto ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Measure.expFamilyMeans_mem_nhds hρ hm)] with q hq hqM
    rw [← Measure.klDiv_expFamily_natParam hμ hqM]
    exact dInf_le (Measure.expFamily_natParam_mem_image hqM)
      (by rwa [Measure.integral_expFamily_natParam hqM])
  · -- A member with a mean `q > m` is the member of mean `q`, and `d(μ, ·)` is monotone on
    -- the means above `μ`.
    intro Q hQM hQ
    obtain ⟨q, hq, rfl⟩ := (Measure.mem_image_expFamily_iff hρ).mp hQM
    rw [Measure.integral_expFamily_natParam hq] at hQ
    rw [Measure.klDiv_expFamily_natParam hμ hq]
    exact ENNReal.ofReal_le_ofReal <| (Measure.strictMonoOn_expFamilyDiv_right hρ μ).monotoneOn
      ⟨hm, hμm⟩ ⟨hq, hμm.trans hQ.le⟩ hQ.le

/-- **`d_inf` for an exponential family** [BK96]: if `m` is at least every mean of the family of
`ρ`, then no member has a mean above `m`, so that `d_inf(P, m)` is `∞` for every law `P`. -/
lemma dInf_image_expFamily_of_mem_upperBounds (P : Measure ℝ)
    (hm : m ∈ upperBounds (ρ.expFamilyMeans id)) :
    dInf (ρ.expFamily id '' interior (integrableExpSet id ρ)) P m = ∞ := by
  refine top_le_iff.mp (le_dInf_iff.mpr ?_)
  intro Q hQM hQ
  exact absurd (hm (Measure.integral_mem_expFamilyMeans_of_mem_image hQM)) (not_le.mpr hQ)

end ExpFamilyDInf

section Gaussian

/-- **`d_inf` for Gaussian laws with known variance** [LS, Table 16.1]: among the Gaussian laws
with variance `σ² ≠ 0`, the infimum of the relative entropies from `𝒩(μ, σ²)` to the laws with a
mean above `m ≥ μ` is `(m - μ)² / (2 σ²)`. -/
lemma dInf_range_gaussianReal {σ2 : ℝ≥0} (hσ2 : σ2 ≠ 0) {μ m : ℝ} (hμm : μ ≤ m) :
    dInf (Set.range fun x ↦ gaussianReal x σ2) (gaussianReal μ σ2) m =
      ENNReal.ofReal ((m - μ) ^ 2 / (2 * σ2)) := by
  -- The Gaussian laws of variance `σ²` are the members of the exponential family of `𝒩(0, σ²)`,
  -- whose divergence is `(μ - m)² / (2 σ²)`.
  rw [← image_expFamily_gaussianReal 0 hσ2, ← expFamily_natParam_gaussianReal 0 hσ2 μ,
    dInf_image_expFamily (not_ae_eq_const_gaussianReal 0 hσ2)
      (mem_expFamilyMeans_gaussianReal 0 hσ2 μ) (mem_expFamilyMeans_gaussianReal 0 hσ2 m) hμm,
    expFamilyDiv_gaussianReal 0 hσ2, sub_sq_comm]

variable {σ2 : ℝ≥0} {μ : α → ℝ}

/-- **Lai–Robbins lower bound for Gaussian bandits** [LS, Theorem 16.2 and Table 16.1]: if `alg` is
consistent over the Gaussian bandits with variance `σ² ≠ 0`, then on each of them
`liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} 2 σ² / Δ_a`: for every `c` below that sum, eventually
`c log n ≤ E[R_n]`. -/
theorem eventually_mul_log_le_integral_regret_gaussianBandit [Fintype α] (hσ2 : σ2 ≠ 0)
    (halg : IsConsistent alg (Set.range fun μ : α → ℝ ↦ gaussianBandit μ σ2)) (μ : α → ℝ)
    {c : ℝ} (hc : c < ∑ a ∈ univ.filter (fun a ↦ 0 < gap (gaussianBandit μ σ2) a),
      2 * σ2 / gap (gaussianBandit μ σ2) a) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤ ∫ ω, regret (gaussianBandit μ σ2) IT.action n ω
      ∂(trajMeasure alg (Environment.bandit (gaussianBandit μ σ2))) := by
  set ν := gaussianBandit μ σ2
  set S := univ.filter (fun a ↦ 0 < gap ν a)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact .of_forall fun n ↦ (mul_nonpos_of_nonpos_of_nonneg hc0 (log_natCast_nonneg n)).trans
      (integral_nonneg fun _ ↦ regret_nonneg)
  -- The Gaussian bandits with variance `σ²` form the unstructured class of the Gaussian laws.
  set M : α → Set (Measure ℝ) := fun _ ↦ Set.range fun x ↦ gaussianReal x σ2
  have hE : {ν : Kernel α ℝ | ∀ a, ν a ∈ M a} = Set.range fun μ ↦ gaussianBandit μ σ2 :=
    Kernel.setOf_forall_mem_range_eq_range (gaussianBandit_apply · σ2)
  refine eventually_mul_log_le_integral_regret_of_isConsistent (M := M)
    (fun _ _ ⟨x, hx⟩ ↦ hx ▸ inferInstance) (hE ▸ halg)
    (fun a ↦ ⟨μ a, (gaussianBandit_apply μ σ2 a).symm⟩) ?_
  -- The Lai–Robbins constant is `∑_{a : Δ_a > 0} 2 σ² / Δ_a`.
  have hterm : ∀ a ∈ S, ENNReal.ofReal (gap ν a) / dInf (M a) (ν a) (⨆ b, (ν b)[id]) =
      ENNReal.ofReal (2 * σ2 / gap ν a) := fun a ha ↦ by
    have hgap : 0 < gap ν a := (mem_filter.mp ha).2
    have hgap_eq : gap ν a = (⨆ b, (ν b)[id]) - μ a := by
      rw [gap, integral_id_gaussianBandit]
    have hσ : (0 : ℝ) < σ2 := by positivity
    rw [gaussianBandit_apply, dInf_range_gaussianReal hσ2 (by linarith), ← hgap_eq,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  rw [sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (by positivity) gap_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (hc0.trans hc)]
  exact hc

end Gaussian

section Bernoulli

variable {p : I} {m : ℝ}

/-- **`d_inf` for Bernoulli laws** [LS, Table 16.1]: among the Bernoulli laws on `{0, 1}`, the
infimum of the relative entropies from `Ber(p)` to the laws with a mean above `m ∈ [p, 1)` is the
binary relative entropy `d(p, m)`. -/
lemma dInf_range_bernoulliMeasure (hpm : (p : ℝ) ≤ m) (hm : m < 1) :
    dInf (Set.range fun q : I ↦ Ber((1 : ℝ), 0, q)) Ber((1 : ℝ), 0, p) m = klBer p m := by
  rcases p.property.1.eq_or_lt with hp0 | hp0
  · -- `p = 0` is not a mean of the Bernoulli family: `d(0, q) → d(0, m)` as `q → m` from above,
    -- `d_inf ≤ d(0, q)` for `q ∈ (m, 1)`, and `d(0, ·)` is monotone on `[0, 1]`.
    obtain rfl : p = 0 := Subtype.ext hp0.symm
    refine le_antisymm ?_ (le_dInf_iff.mpr ?_)
    · refine ge_of_tendsto (tendsto_klBer_nhdsGT unitInterval.zero_mem hpm hm) ?_
      filter_upwards [Ioo_mem_nhdsGT hm] with q hq
      have hqI : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hpm.trans hq.1.le, hq.2.le⟩
      calc dInf _ _ m ≤ klDiv Ber((1 : ℝ), 0, 0) Ber((1 : ℝ), 0, ⟨q, hqI⟩) :=
            dInf_le (Set.mem_range_self (f := fun q : I ↦ Ber((1 : ℝ), 0, q)) ⟨q, hqI⟩)
              (by simpa [TauCeti.Probability.integral_id_bernoulliMeasure] using hq.1)
        _ = klBer 0 q := klDiv_bernoulliMeasure one_ne_zero 0 ⟨q, hqI⟩
    · rintro _ ⟨q, rfl⟩ hq
      have hq' : m < q := by simpa [TauCeti.Probability.integral_id_bernoulliMeasure] using hq
      rw [klDiv_bernoulliMeasure one_ne_zero]
      exact monotoneOn_klBer _ hpm (hpm.trans hq'.le) hq'.le
  -- For `p ∈ (0, 1)`, the Bernoulli laws with a mean above `m` are the laws `Ber(q)` with
  -- `q ∈ (m, 1)` and `Ber(1)`, which is at divergence `d(p, 1) = ∞`.
  have hpI : (p : ℝ) ∈ Set.Ioo 0 1 := ⟨hp0, hpm.trans_lt hm⟩
  have hmI : m ∈ Set.Ioo 0 1 := ⟨hp0.trans_le hpm, hm⟩
  have h_eq : dInf (Set.range fun q : I ↦ Ber((1 : ℝ), 0, q)) Ber((1 : ℝ), 0, p) m =
      dInf ((fun q : I ↦ Ber((1 : ℝ), 0, q)) '' {q | (q : ℝ) ∈ Set.Ioo 0 1})
        Ber((1 : ℝ), 0, p) m := by
    refine dInf_eq_of_subset (Set.image_subset_range _ _) ?_
    rintro _ ⟨⟨q, rfl⟩, hqM⟩ hq
    have hq' : m < q := by simpa [TauCeti.Probability.integral_id_bernoulliMeasure] using hq
    have hq1 : (q : ℝ) = 1 :=
      q.property.2.lt_or_eq.resolve_left fun hq1 ↦ hqM ⟨q, ⟨hmI.1.trans hq', hq1⟩, rfl⟩
    rw [klDiv_bernoulliMeasure one_ne_zero,
      (klBer_eq_top_iff p.property q.property).mpr (Or.inr ⟨hq1, hpI.2.ne⟩)]
  -- These are the members of the exponential family of `Ber(1 / 2)`, `Ber(p)` is its member of
  -- mean `p`, and its divergence is `d`.
  rw [h_eq, ← image_expFamily_bernoulliMeasure_sigmoid 0,
    ← expFamily_natParam_bernoulliMeasure_sigmoid 0 hpI,
    dInf_image_expFamily (not_ae_eq_const_bernoulliMeasure_sigmoid 0) (by simpa using hpI)
      (by simpa using hmI) hpm,
    expFamilyDiv_bernoulliMeasure_sigmoid 0 hpI hmI,
    ← klBer_eq_ofReal_klBerReal p.property (Set.Ioo_subset_Icc_self hmI) (klBer_ne_top hmI)]

/-- **`d_inf` for Bernoulli laws** [LS, Table 16.1]: no Bernoulli law on `{0, 1}` has a mean above
`m ≥ 1`, so that `d_inf(P, m)` is `∞` for every law `P`. -/
lemma dInf_range_bernoulliMeasure_of_one_le (P : Measure ℝ) (hm : 1 ≤ m) :
    dInf (Set.range fun q : I ↦ Ber((1 : ℝ), 0, q)) P m = ∞ := by
  refine top_le_iff.mp (le_dInf_iff.mpr ?_)
  rintro _ ⟨q, rfl⟩ hq
  have hq' : m < q := by simpa [TauCeti.Probability.integral_id_bernoulliMeasure] using hq
  exact absurd (hm.trans_lt hq') (not_lt.mpr q.property.2)

variable {p : α → I}

/-- **Lai–Robbins lower bound for Bernoulli bandits** [LS, Theorem 16.2 and Table 16.1]: if `alg`
is consistent over the Bernoulli bandits, then on each of them, with `μ* = max_b p_b`,
`liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d(p_a, μ*)`: for every `c` below that sum,
eventually `c log n ≤ E[R_n]`. The terms are computed from the real number `d(p_a, μ*).toReal`,
which is `0` when `d(p_a, μ*) = ∞`, that is, when `μ* = 1`: such terms are then `0`. -/
theorem eventually_mul_log_le_integral_regret_bernoulliBandit [Fintype α]
    (halg : IsConsistent alg (Set.range fun p : α → I ↦ bernoulliBandit p)) (p : α → I)
    {c : ℝ} (hc : c < ∑ a ∈ univ.filter (fun a ↦ 0 < gap (bernoulliBandit p) a),
      gap (bernoulliBandit p) a / (klBer (p a) (⨆ b, (p b : ℝ))).toReal) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤ ∫ ω, regret (bernoulliBandit p) IT.action n ω
      ∂(trajMeasure alg (Environment.bandit (bernoulliBandit p))) := by
  set ν := bernoulliBandit p
  set S := univ.filter (fun a ↦ 0 < gap ν a)
  set μs := ⨆ b, (p b : ℝ)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact .of_forall fun n ↦ (mul_nonpos_of_nonpos_of_nonneg hc0 (log_natCast_nonneg n)).trans
      (integral_nonneg fun _ ↦ regret_nonneg)
  -- The Bernoulli bandits form the unstructured class of the Bernoulli laws.
  set M : α → Set (Measure ℝ) := fun _ ↦ Set.range fun q : I ↦ Ber((1 : ℝ), 0, q)
  have hE : {ν : Kernel α ℝ | ∀ a, ν a ∈ M a} = Set.range fun p ↦ bernoulliBandit p :=
    Kernel.setOf_forall_mem_range_eq_range bernoulliBandit_apply
  refine eventually_mul_log_le_integral_regret_of_isConsistent (M := M)
    (fun _ _ ⟨q, hq⟩ ↦ hq ▸ inferInstance) (hE ▸ halg)
    (fun a ↦ ⟨p a, (bernoulliBandit_apply p a).symm⟩) ?_
  -- The Lai–Robbins constant is `∑_{a : Δ_a > 0} Δ_a / d(p_a, μ*)`.
  have hterm : ∀ a ∈ S, ENNReal.ofReal (gap ν a) / dInf (M a) (ν a) (⨆ b, (ν b)[id]) =
      ENNReal.ofReal (gap ν a / (klBer (p a) μs).toReal) := fun a ha ↦ by
    have : Nonempty α := ⟨a⟩
    have hgap : 0 < gap ν a := (mem_filter.mp ha).2
    have hμs : (⨆ b, (ν b)[id]) = μs := by simp_rw [ν, integral_id_bernoulliBandit, μs]
    have hgap_eq : gap ν a = μs - p a := by rw [gap, hμs, integral_id_bernoulliBandit]
    have hpa : (p a : ℝ) < μs := by linarith
    have hμs1 : μs ≤ 1 := ciSup_le fun b ↦ (p b).property.2
    rw [bernoulliBandit_apply, hμs]
    rcases hμs1.lt_or_eq with hlt | heq
    · -- If `μ* < 1`, then `d(p_a, μ*)` is finite and positive.
      have hμsI : μs ∈ Set.Ioo 0 1 := ⟨(p a).property.1.trans_lt hpa, hlt⟩
      have hne_top := klBer_ne_top (p := p a) hμsI
      have hpos : 0 < (klBer (p a) μs).toReal := ENNReal.toReal_pos
        (fun h ↦ hpa.ne ((klBer_eq_zero_iff (p a).property (Set.Ioo_subset_Icc_self hμsI)).mp h))
        hne_top
      rw [dInf_range_bernoulliMeasure hpa.le hlt, ENNReal.ofReal_div_of_pos hpos,
        ENNReal.ofReal_toReal hne_top]
    · -- If `μ* = 1`, then `d_inf = d(p_a, 1) = ∞` and both sides vanish.
      have htop : klBer (p a) μs = ∞ :=
        (klBer_eq_top_iff (p a).property (by simp [heq])).mpr (Or.inr ⟨heq, (heq ▸ hpa).ne⟩)
      rw [dInf_range_bernoulliMeasure_of_one_le _ heq.ge, htop, ENNReal.div_top,
        ENNReal.toReal_top, div_zero, ENNReal.ofReal_zero]
  rw [sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg gap_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (hc0.trans hc)]
  exact hc

end Bernoulli

section ExpFamily

variable {ρ : Measure ℝ}

omit [Finite α] [StandardBorelSpace α] [IsMarkovKernel ν] in
/-- An arm `a` with a positive gap has a mean below the largest mean `μ*`; if both are means of the
family of `ρ`, then `id` is not almost everywhere constant under `ρ`. -/
lemma not_ae_eq_const_of_gap_pos [Fintype α] [Nonempty α] {a : α}
    (hμ : (ν a)[id] ∈ ρ.expFamilyMeans id) (hμs : (ν (bestArm ν))[id] ∈ ρ.expFamilyMeans id)
    (hgap : 0 < gap ν a) : ∀ c, ¬ id =ᵐ[ρ] fun _ ↦ c :=
  Measure.not_ae_eq_const_of_mem_expFamilyMeans hμ hμs
    (sub_pos.1 (hgap.trans_eq gap_eq_bestArm_sub)).ne

variable [Fintype α] [Nonempty α] {ρ : α → Measure ℝ}

omit [Finite α] [StandardBorelSpace α] [IsMarkovKernel ν] in
/-- **The Lai–Robbins constant of exponential families** [LS, Table 16.1; BK96]. Let the law of
every arm `a` of `ν` be a member of the exponential family of `ρ a`, and let the largest mean `μ*`
be a mean of the family of every arm with positive gap. The Lai–Robbins constant
`∑_{a : Δ_a > 0} Δ_a / d_inf(ν a, μ*)` of the unstructured class of these families is
`∑_{a : Δ_a > 0} Δ_a / d_{ρ a}(μ_a, μ*)`. -/
theorem sum_ofReal_gap_div_dInf_expFamily
    (hν : ∀ a, ν a ∈ (ρ a).expFamily id '' interior (integrableExpSet id (ρ a)))
    (hμs : ∀ a, 0 < gap ν a → (ν (bestArm ν))[id] ∈ (ρ a).expFamilyMeans id) :
    ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a), ENNReal.ofReal (gap ν a) /
        dInf ((ρ a).expFamily id '' interior (integrableExpSet id (ρ a))) (ν a) (⨆ b, (ν b)[id]) =
      ENNReal.ofReal (∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
        gap ν a / (ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id]) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun a ha ↦ div_nonneg gap_nonneg (Measure.expFamilyDiv_nonneg
    (Measure.integral_mem_expFamilyMeans_of_mem_image (hν a)) (hμs a (mem_filter.mp ha).2))]
  refine sum_congr rfl fun a ha ↦ ?_
  have hgap : 0 < gap ν a := (mem_filter.mp ha).2
  have hμa := Measure.integral_mem_expFamilyMeans_of_mem_image (hν a)
  have hρa := not_ae_eq_const_of_gap_pos hμa (hμs a hgap) hgap
  -- `ν a` is the member of its mean `μ_a`, so that `d_inf(ν a, μ*) = d_{ρ a}(μ_a, μ*)`.
  have hdInf := dInf_image_expFamily hρa hμa (hμs a hgap) (le_bestArm a)
  rw [Measure.expFamily_natParam_integral_of_mem_image hρa (hν a)] at hdInf
  rw [iSup_integral_eq_integral_bestArm, hdInf, ENNReal.ofReal_div_of_pos
    (Measure.expFamilyDiv_pos hμa (hμs a hgap) (sub_pos.1 (hgap.trans_eq gap_eq_bestArm_sub)).ne)]

omit [Finite α] in
/-- **Lai–Robbins lower bound for exponential families** [LS, Theorem 16.2; BK96]. Let `ρ a` be
a measure on `ℝ` for every arm `a`, and let `alg` be consistent over the bandits whose arm `a` has
a law in the exponential family of `ρ a`, a member `(ρ a)_η` with `η` in the interior of
`integrableExpSet id (ρ a)`. For a bandit `ν` of that class whose largest mean `μ*` is a mean of
the family of every arm with positive gap,
`liminf_n E[R_n] / log n ≥ ∑_{a : Δ_a > 0} Δ_a / d_{ρ a}(μ_a, μ*)`: for every `c` below that sum,
eventually `c log n ≤ E[R_n]`. -/
theorem eventually_mul_log_le_integral_regret_expFamily
    (halg : IsConsistent alg
      {ν | ∀ a, ν a ∈ (ρ a).expFamily id '' interior (integrableExpSet id (ρ a))})
    (hν : ∀ a, ν a ∈ (ρ a).expFamily id '' interior (integrableExpSet id (ρ a)))
    (hμs : ∀ a, 0 < gap ν a → (ν (bestArm ν))[id] ∈ (ρ a).expFamilyMeans id) {c : ℝ}
    (hc : c < ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
      gap ν a / (ρ a).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id]) :
    ∀ᶠ n : ℕ in atTop, c * log n ≤
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact .of_forall fun n ↦ (mul_nonpos_of_nonpos_of_nonneg hc0 (log_natCast_nonneg n)).trans
      (integral_nonneg fun _ ↦ regret_nonneg)
  refine eventually_mul_log_le_integral_regret_of_isConsistent
    (M := fun a ↦ (ρ a).expFamily id '' interior (integrableExpSet id (ρ a)))
    (fun a _ hQ ↦ Measure.isProbabilityMeasure_of_mem_image_expFamily
      (Set.mem_range_of_mem_image _ _ (hν a)) (Set.image_mono interior_subset hQ)) halg hν ?_
  rwa [sum_ofReal_gap_div_dInf_expFamily hν hμs, ENNReal.ofReal_lt_ofReal_iff (hc0.trans hc)]

end ExpFamily

end LMLExplore.Bandits
