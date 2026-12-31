/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.ConditionalLaws
public import LMLExplore.Probability.Process.EmpiricalCDF
import LMLExplore.Analysis.Normed.Module.RademacherSum
import LMLExplore.Data.Finset.Sort
import LMLExplore.MeasureTheory.Group.Arithmetic
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Probability.Martingale.SubGaussian
import LMLExplore.Probability.ProductMeasure.Blocks
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Dependent observations for which the empirical distribution function is far from its target

For real observations `X 0, X 1, …` with conditional laws `G 0, G 1, …` given the past, the
empirical distribution function `F̂_t` of the first `t` observations is compared to the average
`A_t` of the conditional distribution functions (`ProbabilityTheory.empiricalCDF`,
`ProbabilityTheory.averageCDF`). At one point, the difference is at most of order `1 / √t`, by the
Azuma–Hoeffding inequality. For i.i.d. observations this is also the order of the largest difference
over all the points. This file proves that it is not under arbitrary dependence.

* Among `k` points, the largest difference can be of order `√(log k / t)`, which is the order that a
  union bound over the points gives: for `K = ⌊log₂ k⌋ ≤ t` there is a law of the observations for
  which it is at least `√(K / t) / 8 - 1 / √(8 β t)` with probability at least `1 - β`, for every
  `β > 0`.
* Over all the points, it does not tend to `0` uniformly over the laws: for every `T` there is a law
  of the observations for which the largest difference at the time `T` is at least `1 / 8` with
  probability at least `1 - exp (-T / 8)`. So the "Martingale Version of DKW Inequality" of [YAZ22],
  a Dvoretzky–Kiefer–Wolfowitz inequality for all the sequences of random variables, does not hold.

The conditional laws are given the previous observations only. This is the most favorable case for a
statistician: a statement about all the filtrations contains it.

## Main statements

The laws are probability measures on the sequences `ℕ → ℝ`, and the statements hold for all versions
`G` of the conditional laws of the coordinates given the previous ones
(`ProbabilityTheory.HasCondLaws`, for the filtration `Filtration.piLT`).

* `ProbabilityTheory.exists_le_measure_sqrt_log_card_sub_le_empiricalCDF_sub_averageCDF`: the lower
  bound for a nonempty finite set of points and a time `t ≥ K`, for each sign of the difference.
* `ProbabilityTheory.exists_le_measure_one_div_eight_le_empiricalCDF_sub_averageCDF`: the lower
  bound `1 / 8` at the time `T` at one of the points of a set of at least `2 ^ T` points, for each
  sign.
* `ProbabilityTheory.exists_le_measure_one_div_eight_le_ciSup_abs_empiricalCDF_sub_averageCDF`: the
  lower bound `1 / 8` for the supremum over the real line.
* `ProbabilityTheory.eventually_exists_lt_measure_le_ciSup_abs_empiricalCDF_sub_averageCDF`: the
  inequality of [YAZ22] is false for every deviation `a ∈ (0, 1 / 8]` and all large `T`.

## Implementation notes

The observations follow a binary search among `2 ^ K` points `y 0 < … < y (2 ^ K - 1)`, in `K`
stages of `n` observations. A stage has a current set of consecutive points, all the points at
first. Its observations are independent and uniform on the first points of the two halves of the
current set, and the next current set is one of the two halves. The search goes on in the first half
if more than half of the observations of the stage are its first point. Then these observations are
at most the final point of the search and the others are larger than it, so that the empirical
distribution function of the stage exceeds the conditional one at this point. Otherwise it goes on
in the second half, all the observations of the stage are at most the final point, and there is no
difference. All the differences have the same sign, so that they add up over the stages. This is the
search for the sign `σ = 1` of the difference. For `σ = -1` it goes on in the first half if fewer
than half of the observations of the stage are its first point.

The observations are functions of independent fair signs, one for each observation. The two possible
values of an observation are always different, also after the last stage, where they are smaller
than all the points. So the signs can be computed from the observations, and the conditional laws
given the previous observations are the conditional laws given the previous signs. The current set
after `i` stages is given by its index `searchPos n σ ω i < 2 ^ i` among the sets of `2 ^ (K - i)`
consecutive points: the final index is the index of the last point, and the previous ones are its
quotients by powers of `2`.

The construction is adapted from `EValuesResearch/Results/DistributionBands/TwoPointLaw.lean`,
`EValuesResearch/Results/DistributionBands/BinarySearch.lean` and
`EValuesResearch/Results/DistributionBands/FinitelyManyPoints.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 66, Proposition 5 (ii) and the remark that follows it.
* [YAZ22] S. Yin, S. Agrawal and A. Zeevi, *Online allocation and learning in the presence of
  strategic agents*, arXiv:2209.12112.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### The path of the search -/

/-- The sum of the signs of a stage, multiplied by the sign `σ`. The search goes on in the first
half of the current set if it is positive. -/
private noncomputable def signedSum {n : ℕ} (σ : ℤˣ) (z : Fin n → ℤˣ) : ℝ :=
  ((σ : ℤ) : ℝ) * ∑ j, ((z j : ℤ) : ℝ)

/-- The index of the current set of the search after `i` stages of `n` signs, among the `2 ^ i` sets
of consecutive points at this stage. -/
private noncomputable def searchPos (n : ℕ) (σ : ℤˣ) (ω : ℕ → ℤˣ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * searchPos n σ ω i + if 0 < signedSum σ (seqBlock n i ω) then 0 else 1

/-- The observation `s` as a function of its sign `e`, given the previous signs. During the stage
`i = s / n < K`, it is the first point of the first half of the current set if `e = 1`, and that of
the second half if `e = -1`. After the last stage, it is smaller than all the points. -/
private noncomputable def searchObs (y : ℕ → ℝ) (K n : ℕ) (σ : ℤˣ) (s : ℕ) (ω : ℕ → ℤˣ)
    (e : ℤˣ) : ℝ :=
  if s < n * K then
    y ((2 * searchPos n σ ω (s / n) + if e = 1 then 0 else 1) * 2 ^ (K - (s / n + 1)))
  else y 0 - if e = 1 then 1 else 2

section Path

variable {y : ℕ → ℝ} {K n : ℕ} {σ : ℤˣ} {ω : ℕ → ℤˣ} {s i : ℕ}

/-- The index of the current set after `i` stages is smaller than `2 ^ i`. -/
private lemma searchPos_lt (i : ℕ) : searchPos n σ ω i < 2 ^ i := by
  induction i with
  | zero => simp [searchPos]
  | succ i ih =>
    rw [searchPos, pow_succ]
    split_ifs <;> omega

/-- The previous indices are the quotients of an index by the powers of `2`. -/
private lemma searchPos_add_div (i d : ℕ) :
    searchPos n σ ω (i + d) / 2 ^ d = searchPos n σ ω i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : searchPos n σ ω (i + (d + 1)) / 2 = searchPos n σ ω (i + d) := by
      rw [← add_assoc, searchPos]
      split_ifs <;> omega
    rw [← ih, pow_succ', ← Nat.div_div_eq_div_mul, h]

/-- The first points of the two halves of the current set are among the `2 ^ K` points. -/
private lemma searchPos_mul_two_pow_lt (hi : i < K) {b : ℕ} (hb : b ≤ 1) :
    (2 * searchPos n σ ω i + b) * 2 ^ (K - (i + 1)) < 2 ^ K := by
  have h := searchPos_lt (n := n) (σ := σ) (ω := ω) i
  calc (2 * searchPos n σ ω i + b) * 2 ^ (K - (i + 1))
      < 2 ^ (i + 1) * 2 ^ (K - (i + 1)) := by
        gcongr
        rw [pow_succ]
        omega
    _ = 2 ^ K := by rw [← pow_add, Nat.add_sub_cancel' hi]

/-- The first point of the first half (`b = 0`) of the current set of the stage `i` is at most the
final point of the search, and the first point of the second half (`b = 1`) is if and only if the
search goes on in the second half. -/
private lemma searchPos_mul_two_pow_le_iff (hi : i < K) (b : ℕ) :
    (2 * searchPos n σ ω i + b) * 2 ^ (K - (i + 1)) ≤ searchPos n σ ω K ↔
      b ≤ if 0 < signedSum σ (seqBlock n i ω) then 0 else 1 := by
  have h := searchPos_add_div (n := n) (σ := σ) (ω := ω) (i + 1) (K - (i + 1))
  rw [Nat.add_sub_cancel' hi] at h
  rw [← Nat.le_div_iff_mul_le (by positivity), h, searchPos, Nat.add_le_add_iff_left]

/-- An observation of a stage is at most the final point of the search if and only if it is the
first point of the first half or the search goes on in the second half. -/
private lemma searchObs_le_iff (hy : StrictMonoOn y (Iio (2 ^ K))) (hs : s < n * K) (e : ℤˣ) :
    searchObs y K n σ s ω e ≤ y (searchPos n σ ω K) ↔
      e = 1 ∨ ¬ 0 < signedSum σ (seqBlock n (s / n) ω) := by
  have hi := Nat.div_lt_of_lt_mul hs
  rw [searchObs, ite_eq_left hs, hy.le_iff_le
    (searchPos_mul_two_pow_lt hi (by split_ifs <;> simp)) (searchPos_lt K),
    searchPos_mul_two_pow_le_iff hi]
  split_ifs <;> simp_all

/-- The two possible values of an observation are different. -/
private lemma searchObs_injective (hy : StrictMonoOn y (Iio (2 ^ K))) :
    Function.Injective (searchObs y K n σ s ω) := by
  have key : searchObs y K n σ s ω 1 ≠ searchObs y K n σ s ω (-1) := by
    simp only [searchObs, ite_true, show (-1 : ℤˣ) ≠ 1 by decide, ite_false]
    split_ifs with hs
    · have hi := Nat.div_lt_of_lt_mul hs
      refine (hy (searchPos_mul_two_pow_lt hi zero_le_one)
        (searchPos_mul_two_pow_lt hi le_rfl) ?_).ne
      gcongr
      exact zero_lt_one
    · linarith
  intro e e' h
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl
  exacts [rfl, (key h).elim, (key h.symm).elim, rfl]

/-- The difference between the distribution function of one observation and its conditional
distribution function, at the final point of the search. -/
private lemma cdf_dirac_searchObs_sub (hy : StrictMonoOn y (Iio (2 ^ K))) (e : ℤˣ) :
    cdf (Measure.dirac (searchObs y K n σ s ω e)) (y (searchPos n σ ω K)) -
      cdf ((uniformOn univ).map (searchObs y K n σ s ω)) (y (searchPos n σ ω K)) =
      if s < n * K ∧ 0 < signedSum σ (seqBlock n (s / n) ω) then ((e : ℤ) : ℝ) / 2 else 0 := by
  rw [TauCeti.Probability.cdf_map_uniformOn_univ, TauCeti.Probability.cdf_dirac]
  by_cases hs : s < n * K
  · simp only [searchObs_le_iff hy hs, hs, true_and]
    by_cases h : 0 < signedSum σ (seqBlock n (s / n) ω)
    · rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num [h, Finset.filter_eq']
    · simp [h]
  · have h0 : y 0 ≤ y (searchPos n σ ω K) :=
      (hy.le_iff_le (by simp) (searchPos_lt K)).2 (Nat.zero_le _)
    have h (e' : ℤˣ) : searchObs y K n σ s ω e' ≤ y (searchPos n σ ω K) := by
      rw [searchObs, ite_eq_right hs]
      split_ifs <;> linarith
    simp [h, hs]

/-- The index of the current set after `i` stages is a function of the signs of these stages. -/
private lemma measurable_piLT_searchPos (hs : i * n ≤ s) :
    Measurable[Filtration.piLT (X := fun _ : ℕ ↦ ℤˣ) s] fun ω ↦ searchPos n σ ω i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have h1 := (measurable_piLT_seqBlock (𝓧 := ℤˣ) n i).mono (Filtration.mono _ hs) le_rfl
    have h2 := (ih (by nlinarith)).prodMk h1
    exact (Measurable.of_discrete (f := fun p : ℕ × (Fin n → ℤˣ) ↦
      2 * p.1 + if 0 < signedSum σ p.2 then 0 else 1)).comp h2

variable (y K n σ s) in
/-- Each of the two possible values of an observation is a function of the previous signs. -/
private lemma measurable_piLT_searchObs (e : ℤˣ) :
    Measurable[Filtration.piLT (X := fun _ : ℕ ↦ ℤˣ) s] fun ω ↦ searchObs y K n σ s ω e := by
  by_cases hs : s < n * K
  · simp only [searchObs, hs, ite_true]
    exact (Measurable.of_discrete (f := fun m ↦
      y ((2 * m + if e = 1 then 0 else 1) * 2 ^ (K - (s / n + 1))))).comp
        (measurable_piLT_searchPos (Nat.div_mul_le_self s n))
  · simp only [searchObs, hs, ite_false]
    exact measurable_const

end Path

/-! ### The law of the observations -/

/-- The law of a sequence of independent fair signs. -/
private noncomputable def signLaw : Measure (ℕ → ℤˣ) :=
  Measure.infinitePi fun _ ↦ uniformOn univ

/-- The law of the signs is a probability measure. -/
private instance : IsProbabilityMeasure signLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

section Law

variable {y : ℕ → ℝ} {K n : ℕ} {σ : ℤˣ}

variable (y K n σ) in
/-- Given the previous signs, an observation is uniform on its two possible values. -/
private lemma hasCondLaws_searchObs :
    HasCondLaws (fun s ω ↦ searchObs y K n σ s ω (ω s))
      (fun s ω ↦ (uniformOn univ).map (searchObs y K n σ s ω)) Filtration.piLT signLaw :=
  (hasCondLaws_infinitePi fun _ ↦ uniformOn univ).map (f := searchObs y K n σ) fun s ↦ by
    let : MeasurableSpace (ℕ → ℤˣ) := Filtration.piLT (X := fun _ : ℕ ↦ ℤˣ) s
    exact measurable_from_prod_countable_left (measurable_piLT_searchObs y K n σ s)

variable (y K n σ) in
/-- The sequence of the observations is a measurable function of the signs. -/
private lemma measurable_searchObs : Measurable fun ω s ↦ searchObs y K n σ s ω (ω s) :=
  .of_eval (hasCondLaws_searchObs y K n σ).measurable'

variable (y K n σ) in
/-- The law of the observations of the search. -/
private noncomputable def searchLaw : Measure (ℕ → ℝ) :=
  signLaw.map fun ω s ↦ searchObs y K n σ s ω (ω s)

/-- The law of the observations is a probability measure. -/
private instance : IsProbabilityMeasure (searchLaw y K n σ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_searchObs y K n σ).aemeasurable).2 inferInstance

/-- Given the previous observations, an observation is uniform on its two possible values. -/
private lemma ae_eq_of_hasCondLaws_searchLaw (hy : StrictMonoOn y (Iio (2 ^ K)))
    {G : ℕ → (ℕ → ℝ) → Measure ℝ}
    (hG : HasCondLaws (fun s x ↦ x s) G Filtration.piLT (searchLaw y K n σ)) :
    ∀ᵐ ω ∂signLaw, ∀ s, G s (fun r ↦ searchObs y K n σ r ω (ω r)) =
      (uniformOn univ).map (searchObs y K n σ s ω) := by
  have h := hasCondLaws_searchObs y K n σ
  -- the observations and the signs generate the same filtration
  have heq := h.naturalLT_le.antisymm <| Filtration.piLT_eq_naturalLT.trans_le <|
    Filtration.naturalLT_le_naturalLT_of_injective measurable_pi_apply h.measurable'
      (f := searchObs y K n σ) (fun _ _ ↦ rfl)
      (by rw [← Filtration.piLT_eq_naturalLT]; exact measurable_piLT_searchObs y K n σ)
      fun _ _ ↦ searchObs_injective hy
  rw [← heq] at h
  exact ae_all_iff.2 <| (hG.comp_hasLaw ⟨(measurable_searchObs y K n σ).aemeasurable, rfl⟩
    (Filtration.naturalLT_eq_comap_piLT h.measurable')).ae_eq h

variable (K n σ) in
/-- The sum over the stages of the positive parts of `S / 2`, where `S` is the sum of the signs of
the stage multiplied by `σ`. -/
private noncomputable def searchDev (ω : ℕ → ℤˣ) : ℝ :=
  ∑ i ∈ Finset.range K, (signedSum σ (seqBlock n i ω))⁺ / 2

/-- The sum of the differences of the observations at the final point of the search, multiplied
by `σ`. -/
private lemma mul_sum_cdf_dirac_searchObs_sub (hy : StrictMonoOn y (Iio (2 ^ K))) {t : ℕ}
    (ht : n * K ≤ t) (ω : ℕ → ℤˣ) :
    ((σ : ℤ) : ℝ) * ∑ s ∈ Finset.range t,
      (cdf (Measure.dirac (searchObs y K n σ s ω (ω s))) (y (searchPos n σ ω K)) -
        cdf ((uniformOn univ).map (searchObs y K n σ s ω)) (y (searchPos n σ ω K))) =
      searchDev K n σ ω := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  simp_rw [cdf_dirac_searchObs_sub hy]
  -- the differences after the last stage are zero
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range r) (by simp), add_zero]
  rw [Finset.sum_range_mul_eq_sum_sum, Finset.mul_sum, searchDev]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      (if n * i + j < n * K ∧ 0 < signedSum σ (seqBlock n ((n * i + j) / n) ω) then
        ((ω (n * i + j) : ℤ) : ℝ) / 2 else 0) =
      if 0 < signedSum σ (seqBlock n i ω) then ((ω (i * n + j) : ℤ) : ℝ) / 2 else 0 := by
    rw [Finset.mem_range] at hi hj
    have h1 : (n * i + j) / n = i := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
    have h2 : n * i + j < n * K := by nlinarith
    simp only [h1, h2, true_and]
    rw [Nat.mul_comm n i]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · rw [posPart_eq_self.2 h.le, signedSum, ← Finset.sum_div, ← mul_div_assoc]
    simp only [seqBlock_apply, Fin.sum_univ_eq_sum_range fun j ↦ ((ω (i * n + j) : ℤ) : ℝ)]
  · simp [posPart_eq_zero.2 (not_lt.1 h)]

/-- The differences at the points `y m`, under the law of the search, from the law of the signs. -/
private lemma measure_le_searchDev_le (hy : StrictMonoOn y (Iio (2 ^ K))) {t : ℕ} (ht : n * K ≤ t)
    {G : ℕ → (ℕ → ℝ) → Measure ℝ}
    (hG : HasCondLaws (fun s x ↦ x s) G Filtration.piLT (searchLaw y K n σ)) (c : ℝ) :
    signLaw {ω | c ≤ searchDev K n σ ω / t} ≤ searchLaw y K n σ {x | ∃ m < 2 ^ K,
      c ≤ ((σ : ℤ) : ℝ) * (empiricalCDF x t (y m) - averageCDF (G · x) t (y m))} := by
  refine le_trans (measure_mono_ae ?_)
    (Measure.le_map_apply (measurable_searchObs y K n σ).aemeasurable _)
  filter_upwards [ae_eq_of_hasCondLaws_searchLaw hy hG] with ω hω h
  refine ⟨searchPos n σ ω K, searchPos_lt K, ?_⟩
  simp only [empiricalCDF_def, averageCDF_apply, hω]
  rw [← sub_div, ← Finset.sum_sub_distrib, ← mul_div_assoc,
    mul_sum_cdf_dirac_searchObs_sub hy ht]
  exact h

end Law

/-! ### The size of the difference at the final point -/

section Deviation

/-- The sum of the signs has the same law as the sum multiplied by `σ`. -/
private lemma expect_comp_signedSum (n : ℕ) (σ : ℤˣ) (g : ℝ → ℝ) :
    𝔼 z : Fin n → ℤˣ, g (signedSum σ z) = 𝔼 z : Fin n → ℤˣ, g (∑ j, ((z j : ℤ) : ℝ)) :=
  Fintype.expect_equiv (Equiv.mulLeft fun _ ↦ σ) _ _ fun z ↦ by simp [signedSum, Finset.mul_sum]

/-- The integral of a function of the signs of a stage is its mean over all the signs. -/
private lemma integral_comp_seqBlock_signLaw (n i : ℕ) (f : (Fin n → ℤˣ) → ℝ) :
    ∫ ω, f (seqBlock n i ω) ∂signLaw = 𝔼 z, f z := by
  rw [signLaw, integral_comp_seqBlock _ n i Measurable.of_discrete.aestronglyMeasurable,
    ← uniformOn_pi, pi_univ, TauCeti.Probability.integral_uniformOn_univ]
  rw [Fintype.expect_eq_sum_div_card, smul_eq_mul, inv_mul_eq_div]

variable (n i K : ℕ) (σ : ℤˣ)

/-- The mean of the contribution of a stage to the difference. -/
private lemma integral_posPart_signedSum : ∫ ω, (signedSum σ (seqBlock n i ω))⁺ / 2 ∂signLaw =
    (𝔼 z : Fin n → ℤˣ, |∑ j, ((z j : ℤ) : ℝ)|) / 4 := by
  rw [integral_comp_seqBlock_signLaw n i fun z ↦ (signedSum σ z)⁺ / 2,
    expect_comp_signedSum n σ fun x ↦ x⁺ / 2, ← Finset.expect_div,
    LMLExplore.expect_posPart_sum_units]
  ring

/-- The contribution of a stage to the difference is square integrable. -/
private lemma memLp_posPart_signedSum :
    MemLp (fun ω ↦ (signedSum σ (seqBlock n i ω))⁺ / 2) 2 signLaw :=
  (MemLp.of_discrete (f := fun z : Fin n → ℤˣ ↦ (signedSum σ z)⁺ / 2)).comp_measurePreserving
    (measurePreserving_seqBlock _ n i)

/-- The contributions of the stages to the difference are independent. -/
private lemma iIndepFun_posPart_signedSum :
    iIndepFun (fun i ω ↦ (signedSum σ (seqBlock n i ω))⁺ / 2) signLaw :=
  (iIndepFun_seqBlock (fun _ ↦ uniformOn (univ : Set ℤˣ)) n).comp
    (fun _ z ↦ (signedSum σ z)⁺ / 2) fun _ ↦ .of_discrete

/-- The sum of the differences as a sum of functions of the signs. -/
private lemma searchDev_eq :
    searchDev K n σ = ∑ i ∈ Finset.range K, fun ω ↦ (signedSum σ (seqBlock n i ω))⁺ / 2 := by
  ext ω
  simp [searchDev]

variable {n} in
/-- Each of the `K` stages of `n ≠ 0` observations contributes at least `√(n + 1) / 8` to the mean
of the sum of the differences. -/
private lemma mul_sqrt_div_le_integral_searchDev (hn : n ≠ 0) :
    K * √(n + 1) / 8 ≤ ∫ ω, searchDev K n σ ω ∂signLaw := by
  have : NeZero n := ⟨hn⟩
  have h := LMLExplore.sqrt_card_add_one_div_two_le_expect_abs_sum_units
    (Finset.univ_nonempty (α := Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp_rw [searchDev]
  rw [integral_finsetSum _ fun i _ ↦ (memLp_posPart_signedSum n i σ).integrable one_le_two]
  simp only [integral_posPart_signedSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith [K.cast_nonneg (α := ℝ)]

/-- The variance of the sum of the differences is at most an eighth of the number of observations of
the `K` stages. -/
private lemma variance_searchDev_le : Var[searchDev K n σ; signLaw] ≤ n * K / 8 := by
  have h (i : ℕ) : Var[fun ω ↦ (signedSum σ (seqBlock n i ω))⁺ / 2; signLaw] ≤ n / 8 := by
    refine (variance_le_expectation_sq
      (memLp_posPart_signedSum n i σ).aestronglyMeasurable).trans_eq ?_
    refine (integral_comp_seqBlock_signLaw n i fun z ↦ ((signedSum σ z)⁺ / 2) ^ 2).trans ?_
    rw [expect_comp_signedSum n σ fun x ↦ (x⁺ / 2) ^ 2]
    simp_rw [div_pow]
    rw [← Finset.expect_div, LMLExplore.expect_posPart_sum_units_sq, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [searchDev_eq, IndepFun.variance_sum (fun i _ ↦ memLp_posPart_signedSum n i σ)
    fun i _ j _ hij ↦ (iIndepFun_posPart_signedSum n σ).indepFun hij]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h i).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]
  ring

/-- For `t` observations in `K ≤ t` stages, the sum of the differences divided by `t` is at least
`√(K / t) / 8 - 1 / √(8 β t)` with probability at least `1 - β`. -/
private lemma le_measure_sqrt_div_sub_le_searchDev {K t : ℕ} (hKt : K ≤ t) {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (1 - β) ≤
      signLaw {ω | √(K / t) / 8 - 1 / √(8 * β * t) ≤ searchDev K (t / K) σ ω / t} := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h (ω : ℕ → ℤˣ) : √((0 : ℕ) / t) / 8 - 1 / √(8 * β * t) ≤ searchDev 0 (t / 0) σ ω / t := by
      have : 0 ≤ 1 / √(8 * β * t) := by positivity
      simpa [searchDev] using this
    simp only [h, ofPred_true, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast hK.trans_le hKt
  have hmean : t * √(K / t) / 8 ≤ ∫ ω, searchDev K (t / K) σ ω ∂signLaw := by
    refine le_trans ?_ (mul_sqrt_div_le_integral_searchDev K σ (Nat.div_pos hKt hK).ne')
    have h : (t : ℝ) < K * ((t / K : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ t hK
    refine div_le_div_of_nonneg_right ((sq_le_sq₀ (by positivity) (by positivity)).1 ?_)
      (by norm_num)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    exact h.le
  -- Chebyshev's inequality, with the deviation `t / √(8 β t)`
  have hc : 0 < t / √(8 * β * t) := by positivity
  rw [ENNReal.ofReal_sub _ hβ.le, ENNReal.ofReal_one]
  refine one_sub_le_prob_of_prob_compl_le ((measure_mono fun ω hω ↦ ?_).trans
    ((meas_ge_le_variance_div_sq (X := searchDev K (t / K) σ) ?_ hc).trans
      (ENNReal.ofReal_le_ofReal ?_)))
  · rw [mem_compl_iff, mem_ofPred_eq, not_le, div_lt_iff₀ ht0] at hω
    rw [mem_ofPred_eq, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith [div_eq_mul_one_div (t : ℝ) √(8 * β * t)]
  · rw [searchDev_eq]
    exact memLp_finsetSum' _ fun i _ ↦ memLp_posPart_signedSum _ i σ
  · have h : (t / K : ℕ) * (K : ℝ) ≤ t := by exact_mod_cast Nat.div_mul_le_self t K
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    refine (variance_searchDev_le (t / K) K σ).trans (le_of_le_of_eq (b := (t : ℝ) / 8) ?_ ?_)
    · gcongr
    · field_simp

/-- For `T` stages of one observation, the sum of the differences divided by `T` is at least `1 / 8`
with probability at least `1 - exp (-T / 8)`. -/
private lemma le_measure_one_div_eight_le_searchDev {T : ℕ} (hT : T ≠ 0) :
    ENNReal.ofReal (1 - Real.exp (-(T / 8))) ≤ signLaw {ω | 1 / 8 ≤ searchDev T 1 σ ω / T} := by
  have hT0 : (0 : ℝ) < T := by positivity
  have habs (z : Fin 1 → ℤˣ) : |∑ j, ((z j : ℤ) : ℝ)| = 1 := by simp [abs_unit_intCast]
  have hmem (z : Fin 1 → ℤˣ) : (signedSum σ z)⁺ / 2 ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    gcongr
    refine max_le ((le_abs_self _).trans_eq ?_) zero_le_one
    rw [signedSum, abs_mul, habs, abs_unit_intCast, one_mul]
  -- Hoeffding's inequality for independent variables of mean `1 / 4` in `[0, 1 / 2]`
  have h := LMLExplore.measure_exists_le_sum_integral_sub_le_of_iIndepFun
    (iIndepFun_posPart_signedSum 1 σ) (fun i ↦ (memLp_posPart_signedSum 1 i σ).aemeasurable)
    (fun i ↦ .of_forall fun ω ↦ hmem (seqBlock 1 i ω)) (ε := T / 8) (by positivity) T
  simp only [integral_posPart_signedSum, habs, Finset.expect_const Finset.univ_nonempty,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  refine one_sub_le_prob_of_prob_compl_le ((measure_mono fun ω hω ↦ ?_).trans (h.trans_eq ?_))
  · rw [mem_compl_iff, mem_ofPred_eq, not_le, div_lt_iff₀ hT0, searchDev] at hω
    exact ⟨T, le_rfl, by linarith⟩
  · congr 3
    field_simp
    norm_num

end Deviation

/-! ### The lower bounds -/

/-- **The largest difference among `k` points** [EVR26, Note 66, proof of Proposition 5 (ii)]. Let
`V` be a nonempty finite set of `k` points, let `t ≥ K = ⌊log₂ k⌋` and let `σ` be a sign. There is a
law `P` of the sequence of observations such that, for all versions `G` of the conditional laws of
the observations given the previous ones and every `β > 0`,
`σ (F̂_t v - A_t v) ≥ √(K / t) / 8 - 1 / √(8 β t)` at some point `v ∈ V` with probability at least
`1 - β`. Here `F̂_t` is the empirical distribution function of the first `t` observations and `A_t`
is the average of their conditional distribution functions. The law depends on `V`, `t` and `σ`, and
not on `β`. -/
theorem exists_le_measure_sqrt_log_card_sub_le_empiricalCDF_sub_averageCDF {V : Finset ℝ}
    (hV : V.Nonempty) {t : ℕ} (ht : Nat.log 2 V.card ≤ t) (σ : ℤˣ) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      ∀ G, HasCondLaws (fun s x ↦ x s) G Filtration.piLT P → ∀ β > 0,
        ENNReal.ofReal (1 - β) ≤ P {x | ∃ v ∈ V,
          √(Nat.log 2 V.card / t) / 8 - 1 / √(8 * β * t) ≤
            ((σ : ℤ) : ℝ) * (empiricalCDF x t v - averageCDF (G · x) t v)} := by
  obtain ⟨y, hy, hyV⟩ :=
    Finset.exists_strictMonoOn_Iio_forall_mem (Nat.pow_log_le_self 2 hV.card_pos.ne')
  refine ⟨searchLaw y (Nat.log 2 V.card) (t / Nat.log 2 V.card) σ, inferInstance,
    fun G hG β hβ ↦ (le_measure_sqrt_div_sub_le_searchDev σ ht hβ).trans
      ((measure_le_searchDev_le hy (Nat.div_mul_le_self t _) hG _).trans (measure_mono ?_))⟩
  rintro x ⟨m, hm, h⟩
  exact ⟨y m, hyV m hm, h⟩

/-- **A difference that stays large, among `2 ^ T` points** [EVR26, Note 66, remark after
Proposition 5]. Let `V` be a finite set of at least `2 ^ T` points and let `σ` be a sign. There is a
law `P` of the sequence of observations such that, for all versions `G` of the conditional laws of
the observations given the previous ones, `σ (F̂_T v - A_T v) ≥ 1 / 8` at some point `v ∈ V` with
probability at least `1 - exp (-T / 8)`. Here `F̂_T` is the empirical distribution function of the
first `T` observations and `A_T` is the average of their conditional distribution functions. -/
theorem exists_le_measure_one_div_eight_le_empiricalCDF_sub_averageCDF {V : Finset ℝ} {T : ℕ}
    (hV : 2 ^ T ≤ V.card) (σ : ℤˣ) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      ∀ G, HasCondLaws (fun s x ↦ x s) G Filtration.piLT P →
        ENNReal.ofReal (1 - Real.exp (-(T / 8))) ≤ P {x | ∃ v ∈ V,
          1 / 8 ≤ ((σ : ℤ) : ℝ) * (empiricalCDF x T v - averageCDF (G · x) T v)} := by
  obtain ⟨y, hy, hyV⟩ := Finset.exists_strictMonoOn_Iio_forall_mem hV
  refine ⟨searchLaw y T 1 σ, inferInstance, fun G hG ↦ ?_⟩
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  refine (le_measure_one_div_eight_le_searchDev σ hT).trans
    ((measure_le_searchDev_le hy (one_mul T).le hG _).trans (measure_mono ?_))
  rintro x ⟨m, hm, h⟩
  exact ⟨y m, hyV m hm, h⟩

/-- **A law for which the uniform deviation stays large** [EVR26, Note 66, remark after
Proposition 5]. For every `T` there is a law `P` of the sequence of observations such that, for all
versions `G` of the conditional laws of the observations given the previous ones,
`sup_v |F̂_T v - A_T v| ≥ 1 / 8` with probability at least `1 - exp (-T / 8)`, for the empirical
distribution function `F̂_T` of the first `T` observations and the average `A_T` of their
conditional distribution functions. So a bound on this deviation that holds for all the laws with a
fixed positive probability does not tend to `0` when `T` tends to infinity. -/
theorem exists_le_measure_one_div_eight_le_ciSup_abs_empiricalCDF_sub_averageCDF (T : ℕ) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      ∀ G, HasCondLaws (fun s x ↦ x s) G Filtration.piLT P →
        ENNReal.ofReal (1 - Real.exp (-(T / 8))) ≤
          P {x | 1 / 8 ≤ ⨆ v, |empiricalCDF x T v - averageCDF (G · x) T v|} := by
  obtain ⟨V, hV⟩ := Infinite.exists_subset_card_eq ℝ (2 ^ T)
  obtain ⟨P, hP, h⟩ := exists_le_measure_one_div_eight_le_empiricalCDF_sub_averageCDF hV.ge 1
  refine ⟨P, hP, fun G hG ↦ (h G hG).trans (measure_mono ?_)⟩
  rintro x ⟨v, _, hv⟩
  rw [Units.val_one, Int.cast_one, one_mul] at hv
  refine hv.trans ((le_abs_self _).trans (le_ciSup
    (f := fun v ↦ |empiricalCDF x T v - averageCDF (G · x) T v|) ⟨1, ?_⟩ v))
  rintro _ ⟨v, rfl⟩
  rw [empiricalCDF_def]
  exact abs_sub_le_of_nonneg_of_le (averageCDF_nonneg _ T v) (averageCDF_le_one _ T v)
    (averageCDF_nonneg _ T v) (averageCDF_le_one _ T v)

/-- **The "Martingale Version of DKW Inequality" of [YAZ22] does not hold** [EVR26, Note 66, remark
after Proposition 5]. The lemma, in the TeX source of arXiv:2209.12112, is: "Given a sequence of
random variables `Y_1, …, Y_T`, let `𝓕_t = σ(Y_1, …, Y_t)`, `t = 1, …, T` be the filtration
representing the information in the first `t` variables. Let `F_t(y) := Pr(Y_t ≤ y | 𝓕_{t-1})`, and
`\bar F_T(y) := (1 / T) ∑_{t=1}^T 1[Y_t ≤ y]`. Then,
`P(sup_y |\bar F_T(y) - (1 / T) ∑_{t=1}^T F_t(y)| ≥ α) ≤ (128 e T / α) e^{-T α ^ 2 / 128}`."

For every `a ∈ (0, 1 / 8]` and all large `T`, there is a law `P` of the observations for which the
reverse strict inequality holds, for all versions `G` of the conditional laws of the observations
given the previous ones. The empirical distribution function, `\bar F_T` in the quotation, is
`empiricalCDF x T`, and the average of the `F_t` is `averageCDF (G · x) T`. -/
theorem eventually_exists_lt_measure_le_ciSup_abs_empiricalCDF_sub_averageCDF {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / 8) :
    ∀ᶠ T : ℕ in atTop, ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      ∀ G, HasCondLaws (fun s x ↦ x s) G Filtration.piLT P →
        ENNReal.ofReal (128 * Real.exp 1 * T / a * Real.exp (-(T * a ^ 2 / 128))) <
          P {x | a ≤ ⨆ v, |empiricalCDF x T v - averageCDF (G · x) T v|} := by
  -- the bound tends to `0`, and `1 - exp (-T / 8)` tends to `1`
  have h1 : Tendsto (fun T : ℕ ↦ 128 * Real.exp 1 * T / a * Real.exp (-(T * a ^ 2 / 128))) atTop
      (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a ^ 2 / 128)
      (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul (128 * Real.exp 1 / a)
    rw [mul_zero] at h
    refine h.congr fun T ↦ ?_
    simp only [Function.comp_apply, Real.rpow_one]
    ring_nf
  have h2 : Tendsto (fun T : ℕ ↦ 1 - Real.exp (-(T / 8 : ℝ))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 8))).const_sub 1
  filter_upwards [h1.eventually_lt h2 zero_lt_one] with T hT
  obtain ⟨P, hP, h⟩ :=
    exists_le_measure_one_div_eight_le_ciSup_abs_empiricalCDF_sub_averageCDF T
  refine ⟨P, hP, fun G hG ↦ ?_⟩
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hT).trans_le
    ((h G hG).trans (measure_mono fun x hx ↦ ha'.trans hx))

end ProbabilityTheory
