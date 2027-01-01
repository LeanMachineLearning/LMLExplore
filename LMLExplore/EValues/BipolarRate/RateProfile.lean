/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.EValues.BipolarRate.LowerRate
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.OffsetBlockBet
import LMLExplore.EValues.EProcess.Closure
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable

/-!
# Attainable rate profiles

Let `S₁` be a set of probability measures on a measurable space `𝓧` (the null), with the i.i.d.
laws `Measure.infinitePi fun _ ↦ Q` on the sequences of observations `ℕ → 𝓧` and the filtration
`Filtration.piLT`. The *cash-hedged* e-processes, e-processes for the i.i.d. null with values at
least `1/2` (`ProbabilityTheory.IsCashHedged`), and the *lower rate*
`lowerRate E Q = liminf (1/n) 𝔼_Q[log (E n)]` of a process `E` at `Q`
(`ProbabilityTheory.lowerRate`) are defined in `LMLExplore.EValues.BipolarRate.LowerRate`. A
*rate profile* `r : Measure 𝓧 → EReal` is *attainable* on a class `𝒬` if one cash-hedged
e-process has `r Q ≤ lowerRate E Q` at every probability measure `Q ∈ 𝒬`
(`ProbabilityTheory.IsAttainableProfile`).

No e-process has a lower rate above the bipolar rate `bipolarRate Q S₁`
(`ProbabilityTheory.IsEProcess.lowerRate_le_bipolarRate`), and the bipolar rate is
attainable on every class on which one e-process attains it almost surely, every countable class
for instance. This file proves the parts of [Ram26, Proposition 3.27] that rest on the countable
mixtures of e-processes:

* a countable mixture `1/2 + (1/2) ∑ i, w i E i` of e-processes is cash-hedged and has at every
  probability measure a lower rate at least that of each of them [Ram26, (3.22)], so the attainable
  profiles are closed under countable suprema [Ram26, Proposition 3.27 (i)];
* if the bipolar rate is not attainable on `𝒬`, every e-process has a lower rate below it at
  uncountably many probability measures `Q ∈ 𝒬`; and if moreover the bipolar rate is positive on
  `𝒬` and no cash-hedged e-process has a positive lower rate on all of `𝒬`, every e-process has a
  nonpositive lower rate at uncountably many of them [Ram26, Proposition 3.27 (ii)];
* for a nonnegative profile `r`, the best worst-case relative rate
  `⨆ E, ⨅ Q, lowerRate E Q / r Q` and the best worst-case deficit
  `⨅ E, ⨆ Q, (r Q - lowerRate E Q)` over the cash-hedged e-processes, with `Q` ranging over the
  probability measures of `𝒬`, are attained [Ram26, (3.21)]; if `r` is not attainable, the first
  is below `1` when `0 < r < ⊤` on `𝒬`, and the second is positive; and if the bipolar rate is
  not attainable, the lower rate of every e-process is matched at every probability measure, and
  strictly improved at some probability measure `Q ∈ 𝒬`, by that of a cash-hedged e-process
  [Ram26, Proposition 3.27 (iii)].

A cash-hedged e-process has a nonnegative lower rate at every probability measure
(`ProbabilityTheory.IsCashHedged.lowerRate_nonneg`), so for it a nonpositive lower rate is a lower
rate `0`, as in [Ram26].

## Main definitions

* `ProbabilityTheory.IsAttainableProfile r S₁ 𝒬`: some cash-hedged e-process has
  `r Q ≤ lowerRate E Q` at every probability measure `Q ∈ 𝒬`.

## Main statements

* `ProbabilityTheory.isAttainableProfile_iff_exists_isEProcess`: a profile is attainable exactly
  when some e-process, cash-hedged or not, has a lower rate at least the profile.
* `ProbabilityTheory.exists_isCashHedged_forall_lowerRate_le`: countable mixtures [Ram26, (3.22)].
* `ProbabilityTheory.IsAttainableProfile.iSup`: closure under countable suprema
  [Ram26, Proposition 3.27 (i), last claim].
* `ProbabilityTheory.isAttainableProfile_iff_exists_le_iSup_integral_div`: the attainable profiles
  are those dominated by the normalized expected logarithms of countably many bounded block bets
  [Ram26, Proposition 3.27 (i)].
* `ProbabilityTheory.AttainsBipolarRate.isAttainableProfile`: the bipolar rate is attainable on a
  class on which an e-process attains it almost surely.
* `ProbabilityTheory.isGreatest_lowerRate_bipolarRate`: the bipolar rate at a probability measure
  `Q` is the largest lower rate at `Q` of an e-process for the i.i.d. null, an attained form of the
  optimality of the bipolar rate in [RR26, Lemma 3.3 and Theorem 3.5].
* `ProbabilityTheory.not_countable_setOf_lowerRate_lt_bipolarRate`,
  `ProbabilityTheory.not_countable_setOf_lowerRate_nonpos`: uncountable deficits
  [Ram26, Proposition 3.27 (ii)].
* `ProbabilityTheory.exists_isCashHedged_forall_le_of_monotone`: a criterion of the lower rates,
  monotone in their values at the probability measures, is maximized by some cash-hedged e-process
  [Ram26, (3.21)].
* `ProbabilityTheory.exists_isCashHedged_forall_iInf_lowerRate_div_le`,
  `ProbabilityTheory.exists_lt_one_forall_iInf_lowerRate_div_le`,
  `ProbabilityTheory.exists_isCashHedged_forall_iSup_sub_lowerRate_le`,
  `ProbabilityTheory.exists_pos_forall_le_iSup_sub_lowerRate`,
  `ProbabilityTheory.exists_isCashHedged_lowerRate_le_and_exists_lt`: scalar optima and strict
  improvement [Ram26, Proposition 3.27 (iii)].

## Implementation notes

[Ram26] states Proposition 3.27 for a class `𝒬` of probability measures and the oracle profile,
the bipolar rate. Here the conditions bear on the probability measures of `𝒬` only, the deficits of
(ii) and the strict improvement of (iii) are proved for every e-process rather than every
cash-hedged one, and the scalar optima of (iii) for any nonnegative profile `r`, with their bounds
when `r` is not attainable. The attainment of the optima is stated as the existence of a
cash-hedged e-process whose worst-case relative rate (or deficit) is at least as good as that of
every other one, and the bounds as the existence of a uniform bound, which says that the supremum
(or infimum) over the cash-hedged e-processes is below `1` (or positive). The uncountability
statements of (iii) at the levels `ρ ∈ (ρ*, 1]` and `d ∈ [0, Δ*)` are not formalized.

The paper closes attainable profiles under countable suprema through the bounded block bets of
part (i). Here the closure comes directly from the mixture with a cash reserve
`1/2 + (1/2) ∑ i, w i E i`, with positive weights `w i` of sum at most `1`: its logarithm is at
least `log (w i / 2) + log (E i)`, and a constant factor does not change a lower rate
(`ProbabilityTheory.lowerRate_le_of_const_mul_le`). On a class on which an e-process attains the
bipolar rate almost surely, the bipolar rate is attainable because it is the profile of the family
of block bets of `ProbabilityTheory.exists_attainsBipolarRate_tfae`. The statements and proofs are
adapted from `Ramdas2026Complete/Ram2026/Proposition3_27.lean` and the definition
`IsAttainableProfile` of `Ramdas2026Complete/Ram2026/Defs.lean` (commit `de071d9`) in the paper
project `RemyDegenne/Ramdas2026Complete`, rewritten on the API of LMLExplore.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒬 : Set (Measure 𝓧)}
  {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} {r : Measure 𝓧 → EReal}

/-! ### Countable mixtures -/

/-- **Countable mixtures of e-processes** [Ram26, (3.22)]. For countably many e-processes `E i`
for the i.i.d. null, some cash-hedged e-process has, at every probability measure `Q`, a lower rate
at least that of each `E i`. -/
theorem exists_isCashHedged_forall_lowerRate_le {ι : Type*} [Countable ι]
    {E : ι → ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : ∀ i, IsEProcess (E i) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)) :
    ∃ F, IsCashHedged F S₁ ∧
      ∀ i (Q : Measure 𝓧) [IsProbabilityMeasure Q], lowerRate (E i) Q ≤ lowerRate F Q := by
  -- the mixture `1/2 + (1/2) ∑ i, w i E i`, with positive weights of sum at most `1`
  obtain ⟨w, hw₀, hw⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero ι
  refine ⟨_, (isEProcess_tsum_mul hE hw.le).isCashHedged_inv_two_add_inv_two_mul,
    fun i Q _ ↦ lowerRate_le_of_const_mul_le (c := 2⁻¹ * w i) (by simpa using (hw₀ i).ne')
      (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
      (fun n ↦ ((hE i).measurable n).aemeasurable) fun n ω ↦ ?_⟩
  rw [mul_assoc]
  exact le_add_left (by gcongr; exact le_tsum (fun i ↦ (w i : ℝ≥0∞) * E i n ω) i)

/-! ### Attainable profiles -/

/-- **An attainable rate profile** [Ram26, §3.6]: some cash-hedged e-process has
`r Q ≤ lowerRate E Q` at every probability measure `Q ∈ 𝒬`. -/
def IsAttainableProfile (r : Measure 𝓧 → EReal) (S₁ 𝒬 : Set (Measure 𝓧)) : Prop :=
  ∃ E, IsCashHedged E S₁ ∧ ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → r Q ≤ lowerRate E Q

/-- A profile is attainable if and only if some cash-hedged e-process has a lower rate at least
the profile at every probability measure of the class. -/
theorem isAttainableProfile_iff : IsAttainableProfile r S₁ 𝒬 ↔
    ∃ E, IsCashHedged E S₁ ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → r Q ≤ lowerRate E Q :=
  Iff.rfl

/-- A profile is attainable if and only if some e-process for the i.i.d. null, cash-hedged or not,
has a lower rate at least the profile at every probability measure of the class. -/
theorem isAttainableProfile_iff_exists_isEProcess : IsAttainableProfile r S₁ 𝒬 ↔
    ∃ E, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → r Q ≤ lowerRate E Q := by
  refine ⟨fun ⟨E, hE, hr⟩ ↦ ⟨E, hE.isEProcess, hr⟩, fun ⟨E, hE, hr⟩ ↦ ?_⟩
  obtain ⟨F, hF, hle⟩ := exists_isCashHedged_forall_lowerRate_le (ι := Unit) fun _ ↦ hE
  exact ⟨F, hF, fun Q _ hQ ↦ (hr Q hQ).trans (hle () Q)⟩

/-- A profile attainable on a class is attainable on every smaller class, and so is every smaller
profile. -/
theorem IsAttainableProfile.mono {r' : Measure 𝓧 → EReal} {𝒬' : Set (Measure 𝓧)}
    (h : IsAttainableProfile r S₁ 𝒬) (h𝒬 : 𝒬' ⊆ 𝒬) (hr : ∀ Q ∈ 𝒬', r' Q ≤ r Q) :
    IsAttainableProfile r' S₁ 𝒬' :=
  let ⟨E, hE, hrE⟩ := h
  ⟨E, hE, fun Q _ hQ ↦ (hr Q hQ).trans (hrE Q (h𝒬 hQ))⟩

/-- **Countable suprema of attainable profiles** [Ram26, Proposition 3.27 (i), last claim]: the
supremum of countably many attainable profiles is attainable. -/
theorem IsAttainableProfile.iSup {ι : Type*} [Countable ι] {r : ι → Measure 𝓧 → EReal}
    (hr : ∀ i, IsAttainableProfile (r i) S₁ 𝒬) :
    IsAttainableProfile (fun Q ↦ ⨆ i, r i Q) S₁ 𝒬 := by
  choose E hE hrE using hr
  obtain ⟨F, hF, hle⟩ := exists_isCashHedged_forall_lowerRate_le fun i ↦ (hE i).isEProcess
  exact ⟨F, hF, fun Q _ hQ ↦ iSup_le fun i ↦ (hrE i Q hQ).trans (hle i Q)⟩

/-- **Attainable profiles are the profiles of bounded block bets** [Ram26, Proposition 3.27 (i)].
For a null `S₁` of probability measures, a profile `r` is attainable on `𝒬` if and only if there
are bounded measurable functions `g i` of blocks of `len i ≥ 1` observations, with `exp (g i)` an
e-variable for the `len i`-sample null, such that `r Q ≤ sup_i (1 / len i) ∫ g i ∂Q ^ len i` for
every probability measure `Q ∈ 𝒬`. -/
theorem isAttainableProfile_iff_exists_le_iSup_integral_div
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) : IsAttainableProfile r S₁ 𝒬 ↔
      ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, 1 ≤ len i) ∧
        (∀ i, Measurable (g i)) ∧ (∀ i, ∃ C, ∀ x, |g i x| ≤ C) ∧
        (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          r Q ≤
            ⨆ i, (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) := by
  refine ⟨fun ⟨E, hE, hrE⟩ ↦ ?_, fun ⟨len, g, hlen, hgm, hgb, hge, hle⟩ ↦ ?_⟩
  · obtain ⟨len, g, hlen, hgm, hgb, hge, hle⟩ :=
      hE.isEProcess.exists_lowerRate_le_iSup_integral_div hS₁
    exact ⟨len, g, hlen, hgm, hgb, hge, fun Q _ hQ ↦ (hrE Q hQ).trans (hle Q)⟩
  · -- the cash-hedged mixture of the offset block bets
    have hlen0 (i : ℕ) : len i ≠ 0 := Nat.one_le_iff_ne_zero.1 (hlen i)
    refine ⟨expBlockMixture len g 0, isCashHedged_expBlockMixture hlen0 hge fun _ ↦ le_rfl,
      fun Q _ hQ ↦ ((hle Q hQ).trans (le_max_right _ _)).trans
        (le_lowerRate_expBlockMixture_of_forall Q hlen0 fun i ↦
          LMLExplore.integrable_of_abs_le (hgm i) (hgb i).choose_spec _)⟩

/-- **The bipolar rate is attainable where it is attained.** If an e-process for the i.i.d. null
attains the bipolar rate almost surely on a class `𝒬`, the bipolar rate is attainable on `𝒬`. -/
theorem AttainsBipolarRate.isAttainableProfile (h : AttainsBipolarRate E S₁ 𝒬)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)) :
    IsAttainableProfile (fun Q ↦ bipolarRate Q S₁) S₁ 𝒬 := by
  -- the bipolar rate is the profile of the family of block bets of the class
  have h13 := (exists_attainsBipolarRate_tfae hS₁ 𝒬).out 1 3
  obtain ⟨len, g, hlen, hgm, hgb, hge, hsup⟩ := h13.1 ⟨E, hE, h⟩
  exact (isAttainableProfile_iff_exists_le_iSup_integral_div hS₁).2
    ⟨len, g, hlen, hgm, hgb, hge, fun Q _ hQ ↦ (hsup Q hQ).ge⟩

/-- **The bipolar rate is the largest lower rate of an e-process.** For a null `S₁` of probability
measures and a probability measure `Q`, the largest lower rate `lowerRate E Q` at `Q`, over the
e-processes `E` for the i.i.d. null in the filtration `Filtration.piLT` of the observations, is
`bipolarRate Q S₁`. The upper bound is the bound in expectation of [RR26, Lemma 3.3];
[RR26, Theorem 3.5] attains every rate below the bipolar rate, and here the bipolar rate itself is
attained. -/
theorem isGreatest_lowerRate_bipolarRate (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    IsGreatest ((lowerRate · Q) ''
        {E | IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)})
      (bipolarRate Q S₁) := by
  refine ⟨?_, forall_mem_image.2 fun E hE ↦ hE.lowerRate_le_bipolarRate Q hS₁⟩
  obtain ⟨G, hG, hatt⟩ :=
    exists_isEProcess_attainsBipolarRate_of_countable hS₁ (countable_singleton Q)
  obtain ⟨E, hE, hQ⟩ := hatt.isAttainableProfile hS₁ hG
  exact ⟨E, hE.isEProcess,
    (hE.isEProcess.lowerRate_le_bipolarRate Q hS₁).antisymm (hQ Q (mem_singleton Q))⟩

/-- **Patching countably many alternatives** [Ram26, proof of Proposition 3.27 (ii), (iii)]. For
an e-process `E` for the i.i.d. null and a countable set `D`, some cash-hedged e-process has a
lower rate at least that of `E` at every probability measure, and at least the bipolar rate at every
probability measure of `D`. -/
theorem exists_isCashHedged_lowerRate_le_and_bipolarRate_le
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)) {D : Set (Measure 𝓧)}
    (hD : D.Countable) :
    ∃ F, IsCashHedged F S₁ ∧
      (∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], lowerRate E Q ≤ lowerRate F Q) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ D → bipolarRate Q S₁ ≤ lowerRate F Q := by
  obtain ⟨G, hG, hatt⟩ := exists_isEProcess_attainsBipolarRate_of_countable hS₁ hD
  obtain ⟨H, hH, hHD⟩ := hatt.isAttainableProfile hS₁ hG
  obtain ⟨F, hF, hle⟩ := exists_isCashHedged_forall_lowerRate_le (ι := Bool)
    (E := fun b ↦ bif b then E else H) fun b ↦ by cases b; exacts [hH.isEProcess, hE]
  exact ⟨F, hF, fun Q _ ↦ by simpa using hle true Q,
    fun Q _ hQ ↦ (hHD Q hQ).trans (by simpa using hle false Q)⟩

/-! ### Uncountable deficits -/

/-- **Uncountable deficits** [Ram26, Proposition 3.27 (ii), first claim]. If the bipolar rate is
not attainable on `𝒬`, every e-process for the i.i.d. null has a lower rate below the bipolar rate
at uncountably many probability measures `Q ∈ 𝒬`. -/
theorem not_countable_setOf_lowerRate_lt_bipolarRate (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hna : ¬ IsAttainableProfile (fun Q ↦ bipolarRate Q S₁) S₁ 𝒬)
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)) :
    ¬ {Q ∈ 𝒬 | IsProbabilityMeasure Q ∧ lowerRate E Q < bipolarRate Q S₁}.Countable := by
  intro hD
  -- patching the countable set of deficits would make the bipolar rate attainable
  obtain ⟨F, hF, hEF, hDF⟩ := exists_isCashHedged_lowerRate_le_and_bipolarRate_le hS₁ hE hD
  refine hna ⟨F, hF, fun Q _ hQ ↦ ?_⟩
  by_cases hlt : lowerRate E Q < bipolarRate Q S₁
  · exact hDF Q (mem_sep_iff.2 ⟨hQ, inferInstance, hlt⟩)
  · exact (not_lt.1 hlt).trans (hEF Q)

/-- **Uncountable zero rates** [Ram26, Proposition 3.27 (ii), second claim]. If the bipolar rate
is positive at every probability measure of `𝒬` and no cash-hedged e-process has a positive lower
rate at every probability measure of `𝒬`, every e-process for the i.i.d. null has a nonpositive
lower rate at uncountably many probability measures `Q ∈ 𝒬`. For a cash-hedged e-process, whose
lower rate is nonnegative, these are lower rates `0`. -/
theorem not_countable_setOf_lowerRate_nonpos (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hpos : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → 0 < bipolarRate Q S₁)
    (hne : ¬ ∃ F, IsCashHedged F S₁ ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → 0 < lowerRate F Q)
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)) :
    ¬ {Q ∈ 𝒬 | IsProbabilityMeasure Q ∧ lowerRate E Q ≤ 0}.Countable := by
  intro hD
  -- patching the countable set of zero rates would give a positive rate everywhere
  obtain ⟨F, hF, hEF, hDF⟩ := exists_isCashHedged_lowerRate_le_and_bipolarRate_le hS₁ hE hD
  refine hne ⟨F, hF, fun Q _ hQ ↦ ?_⟩
  by_cases h0 : lowerRate E Q ≤ 0
  · exact (hpos Q hQ).trans_le (hDF Q (mem_sep_iff.2 ⟨hQ, inferInstance, h0⟩))
  · exact (not_le.1 h0).trans_le (hEF Q)

/-! ### Scalar optima -/

/-- **Monotone criteria of the lower rates are optimized** [Ram26, (3.21)]. For a criterion `Φ`
of the lower rates, monotone in their values at the probability measures, some cash-hedged e-process
`E` has `Φ (lowerRate E ·)` at least that of every cash-hedged e-process. -/
theorem exists_isCashHedged_forall_le_of_monotone {α : Type*} [CompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [FirstCountableTopology α]
    {Φ : (Measure 𝓧 → EReal) → α} (hΦ : ∀ ⦃f g : Measure 𝓧 → EReal⦄,
      (∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], f Q ≤ g Q) → Φ f ≤ Φ g) :
    ∃ E, IsCashHedged E S₁ ∧ ∀ F, IsCashHedged F S₁ → Φ (lowerRate F ·) ≤ Φ (lowerRate E ·) := by
  -- mix a sequence of cash-hedged e-processes whose criteria approach the supremum
  have hne : {E | IsCashHedged E S₁}.Nonempty := ⟨1, isCashHedged_one⟩
  obtain ⟨u, -, hu, huS⟩ :=
    exists_seq_tendsto_sSup (hne.image fun E ↦ Φ (lowerRate E ·)) (OrderTop.bddAbove _)
  choose E hE hEu using huS
  obtain ⟨F, hF, hle⟩ := exists_isCashHedged_forall_lowerRate_le fun k ↦ (hE k).isEProcess
  refine ⟨F, hF, fun G hG ↦ (le_sSup (mem_image_of_mem (fun E ↦ Φ (lowerRate E ·)) hG)).trans
    (le_of_tendsto' hu fun k ↦ ?_)⟩
  rw [← hEu k]
  exact hΦ fun Q _ ↦ hle k Q

/-- **The best worst-case relative rate is attained** [Ram26, (3.21), Proposition 3.27 (iii)].
For a profile `r` nonnegative at the probability measures of `𝒬`, some cash-hedged e-process `E`
has a worst-case relative rate `⨅ Q, lowerRate E Q / r Q`, over the probability measures
`Q ∈ 𝒬`, at least that of every cash-hedged e-process. -/
theorem exists_isCashHedged_forall_iInf_lowerRate_div_le
    (hr : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → 0 ≤ r Q) :
    ∃ E, IsCashHedged E S₁ ∧ ∀ F, IsCashHedged F S₁ →
      ⨅ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, lowerRate F Q / r Q ≤
        ⨅ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, lowerRate E Q / r Q :=
  exists_isCashHedged_forall_le_of_monotone
    (Φ := fun f ↦ ⨅ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, f Q / r Q)
    fun _ _ hfg ↦ iInf₂_mono fun Q hQ ↦
    haveI := hQ.2
    EReal.div_le_div_right_of_nonneg (hr Q hQ.1) (hfg Q)

/-- **The best worst-case relative rate is below `1`** [Ram26, Proposition 3.27 (iii)]. For a
profile `r` with `0 < r < ⊤` at the probability measures of `𝒬` that is not attainable, the
worst-case relative rates `⨅ Q, lowerRate E Q / r Q`, over the probability measures `Q ∈ 𝒬`, of
the cash-hedged e-processes are at most some `c < 1`. -/
theorem exists_lt_one_forall_iInf_lowerRate_div_le
    (hr : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → 0 < r Q ∧ r Q < ⊤)
    (hna : ¬ IsAttainableProfile r S₁ 𝒬) :
    ∃ c < 1, ∀ F, IsCashHedged F S₁ →
      ⨅ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, lowerRate F Q / r Q ≤ c := by
  obtain ⟨E, hE, hle⟩ := exists_isCashHedged_forall_iInf_lowerRate_div_le (S₁ := S₁)
    fun Q _ hQ ↦ (hr Q hQ).1.le
  refine ⟨_, lt_of_not_ge fun h1 ↦ hna ⟨E, hE, fun Q _ hQ ↦ ?_⟩, hle⟩
  -- a worst-case relative rate `1` would make the profile attainable
  have h := h1.trans (biInf_le _ (mem_sep_iff.2 ⟨hQ, inferInstance⟩))
  rwa [EReal.le_div_iff_mul_le (hr Q hQ).1 (hr Q hQ).2.ne, one_mul] at h

/-- **The best worst-case deficit is attained** [Ram26, (3.21), Proposition 3.27 (iii)]. For a
profile `r`, some cash-hedged e-process `E` has a worst-case deficit `⨆ Q, (r Q - lowerRate E Q)`,
over the probability measures `Q ∈ 𝒬`, at most that of every cash-hedged e-process. -/
theorem exists_isCashHedged_forall_iSup_sub_lowerRate_le :
    ∃ E, IsCashHedged E S₁ ∧ ∀ F, IsCashHedged F S₁ →
      ⨆ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, (r Q - lowerRate E Q) ≤
        ⨆ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, (r Q - lowerRate F Q) :=
  -- the criterion is the deficit, in the dual order
  exists_isCashHedged_forall_le_of_monotone
    (Φ := fun f ↦ OrderDual.toDual (⨆ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, (r Q - f Q)))
    fun _ _ hfg ↦ OrderDual.toDual_le_toDual.2 <|
      iSup₂_mono fun Q hQ ↦
        haveI := hQ.2
        EReal.sub_le_sub le_rfl (hfg Q)

/-- **The best worst-case deficit is positive** [Ram26, Proposition 3.27 (iii)]. For a profile `r`
that is not attainable on `𝒬`, the worst-case deficits `⨆ Q, (r Q - lowerRate E Q)`, over the
probability measures `Q ∈ 𝒬`, of the cash-hedged e-processes are at least some `c > 0`. -/
theorem exists_pos_forall_le_iSup_sub_lowerRate (hna : ¬ IsAttainableProfile r S₁ 𝒬) :
    ∃ c > 0, ∀ F, IsCashHedged F S₁ →
      c ≤ ⨆ Q ∈ {Q ∈ 𝒬 | IsProbabilityMeasure Q}, (r Q - lowerRate F Q) := by
  obtain ⟨E, hE, hle⟩ := exists_isCashHedged_forall_iSup_sub_lowerRate_le (S₁ := S₁) (𝒬 := 𝒬)
    (r := r)
  -- a worst-case deficit `0` would make the profile attainable
  exact ⟨_, lt_of_not_ge fun h0 ↦ hna ⟨E, hE, fun Q _ hQ ↦
    EReal.sub_nonpos.1 ((le_biSup (fun Q ↦ r Q - lowerRate E Q)
      (mem_sep (p := fun Q ↦ IsProbabilityMeasure Q) hQ inferInstance)).trans h0)⟩, hle⟩

/-- **No lower rate is undominated** [Ram26, Proposition 3.27 (iii), last claim]. If the bipolar
rate is not attainable on `𝒬`, for every e-process `E` for the i.i.d. null, some cash-hedged
e-process has a lower rate at least that of `E` at every probability measure, and greater than that
of `E` at some probability measure `Q ∈ 𝒬`. -/
theorem exists_isCashHedged_lowerRate_le_and_exists_lt (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hna : ¬ IsAttainableProfile (fun Q ↦ bipolarRate Q S₁) S₁ 𝒬)
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁)) :
    ∃ F, IsCashHedged F S₁ ∧
      (∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], lowerRate E Q ≤ lowerRate F Q) ∧
      ∃ Q ∈ 𝒬, IsProbabilityMeasure Q ∧ lowerRate E Q < lowerRate F Q := by
  -- a deficit at one alternative, patched with the bipolar rate there
  obtain ⟨Q₀, _, hQ₀, hlt⟩ : ∃ (Q : Measure 𝓧) (_ : IsProbabilityMeasure Q), Q ∈ 𝒬 ∧
      lowerRate E Q < bipolarRate Q S₁ := by
    by_contra! h
    exact hna (isAttainableProfile_iff_exists_isEProcess.2 ⟨E, hE, h⟩)
  obtain ⟨F, hF, hEF, hF₀⟩ :=
    exists_isCashHedged_lowerRate_le_and_bipolarRate_le hS₁ hE (countable_singleton Q₀)
  exact ⟨F, hF, hEF, Q₀, hQ₀, inferInstance, hlt.trans_le (hF₀ Q₀ rfl)⟩

end ProbabilityTheory
