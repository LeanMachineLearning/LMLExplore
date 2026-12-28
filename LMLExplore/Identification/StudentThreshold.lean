/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.PairwiseGLRT
public import LMLExplore.Identification.Task.GaussianUnknownVariance.Basic
public import LMLExplore.Probability.Distributions.Gaussian.SampleVariance
public import LMLExplore.SequentialLearning.EmpiricalVariance
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Generalized likelihood ratio tests for Gaussian arms with unknown variances

In the model of Gaussian arms with unknown variances (`LMLExplore.Bandits.gaussianMeanVarBandit`),
the generalized likelihood ratio (GLR) statistic is the plug-in statistic
(`IdentTask.plugInCost`) at the empirical means `μ̂_a` and the empirical variances `σ̂²_a` of the
arms, `empMeanVar`. When the alternatives constrain the means of the arms of a set `S` only,
minimizing it over the free variances gives the infimum over the vectors of means `l` of the
alternatives of the *evidence* `∑ a ∈ S, N_a log (1 + (μ̂_a - l a)² / σ̂²_a) / 2`,
`unknownVarEvidence S n h l` [JDK23, Section 2.3].

On a sample of `n ≥ 2` observations of an arm of mean `μ` and positive variance, the ratio
`(n - 1) (μ̂ - μ)² / σ̂²` is the square of a variable of Student's law with `n - 1` degrees of
freedom, whatever the variance. Hence the term of the arm in the evidence exceeds the *Student
threshold* `n log (1 + q² / (n - 1)) / 2`, with `q` the quantile of level `1 - p` of that law, with
probability at most `2 p`. A union bound over the number of pulls, with the levels
`p_n = x / (ζ(s) n ^ s)` that add up to `x`, and over the arms gives thresholds for the evidence
that hold at all rounds, for every sampling rule, and `δ`-correct stopping rules
[JDK23, Lemma 49].

## Main definitions

* `unknownVarEvidence S n h l`: the evidence of the arms of `S` against the means `l`.
* `empMeanVar n h`: the empirical means and variances of the arms, an estimate of the model.
* `studentThreshold p n`: the Student threshold of level `p` for `n` observations, `∞` for `n < 2`.
* `zetaLevel s x n`: the level `x / (ζ(s) n ^ s)`.
* `sumStudentThreshold p S n h`, `maxStudentThreshold p S n h`: the sum over the arms of `S` of the
  Student thresholds of levels `p N_a` for `N_a` observations, and twice their maximum.

## Main statements

* `iInf_plugInCost_empMeanVar_eq_iInf_unknownVarEvidence`: the infimum of the plug-in statistic over
  the models with positive variances whose means satisfy a constraint on the arms of `S` is the
  infimum of the evidence of `S`, when the empirical variances are not `0`.
* `measure_pi_studentThreshold_lt_le`: the deviation inequality for one sample.
* `measureReal_exists_exists_sumStudentThreshold_lt_unknownVarEvidence_le`: along a run of any
  sampling rule on `K` arms, the evidence of some set of arms against the true means exceeds the sum
  of the thresholds of levels `x / (ζ(s) N_a ^ s)` at some round with probability at most `2 K x`.
* `isDeltaPAC_glrt_sumStudentThreshold`: on every identification task about these arms, the
  stopping rule that compares the evidence of all the arms with the sum of the thresholds of levels
  `δ / (2 K ζ(s) N_a ^ s)` is `δ`-PAC when it stops almost surely.
* `isDeltaPAC_coverGlrt_baiTask_sumStudentThreshold`: for best arm identification, it is enough to
  compare the evidence of each pair of arms with the sum of the two thresholds of the pair.
* `isDeltaPAC_coverGlrt_baiTask_maxStudentThreshold`: the same with twice the larger of the two
  thresholds, at the levels `δ / (4 (K - 1) ζ(s) N_a ^ s)` [JDK23, Lemma 49].

## Implementation notes

* The threshold `β^S(t, δ)` of [JDK23, (18)] is twice `studentThreshold`, and the threshold of the
  pair `a, b` in [JDK23, Lemma 49] is `maxStudentThreshold` at the pair, up to the initial time: the
  thresholds here are infinite until each arm has been pulled twice, and the second condition of
  [JDK23, (19)], `N_a ≥ (δ / (4 (K - 1) ζ(s))) ^ (1 / s)`, holds as soon as `N_a ≥ 1` for
  `δ ≤ 1` and `K ≥ 2`.
* The deviation inequality is about all the arms at once, so that the union bound is over `K` arms
  and not over the `2 (K - 1)` terms of the `K - 1` pairs that contain the best arm.
* The empirical variance of an arm can be `0`. Its term in the evidence is then `0`, by the
  convention `x / 0 = 0`. For an arm of positive variance, this almost surely never happens after
  two pulls.
* Arms of variance `0` are allowed in the correctness theorems.

## References

* [JDK23] M. Jourdan, R. Degenne and E. Kaufmann, *Dealing with unknown variances in best-arm
  identification*, ALT 2023 (numbering of arXiv:2210.00974), Sections 2.3 and 3.1 and
  Appendix G.1 (Lemma 49).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Real Finset
open TauCeti.Probability (studentTMeasure)

open scoped ENNReal NNReal

namespace LMLExplore.Identification

/-! ### The evidence -/

section Evidence

variable {α : Type*} [DecidableEq α] {S : Finset α} {n : ℕ} {h : Hist Unit α ℝ n}

/-- The *evidence* of the arms of `S` against the vector of means `l` in the history `h` of `n`
rounds, for Gaussian arms with unknown variances:
`∑ a ∈ S, N_a log (1 + (μ̂_a - l a)² / σ̂²_a) / 2`, where `N_a`, `μ̂_a` and `σ̂²_a` are the number
of pulls, the empirical mean and the empirical variance of the arm `a` in `h`. The terms of the arms
with empirical variance `0` are `0`. -/
noncomputable def unknownVarEvidence (S : Finset α) (n : ℕ) (h : Hist Unit α ℝ n) (l : α → ℝ) :
    ℝ≥0∞ :=
  ∑ a ∈ S, ENNReal.ofReal
    (pullCount' n h a * (log (1 + (empMean' n h a - l a) ^ 2 / empVar' n h a) / 2))

/-- The defining formula of `unknownVarEvidence`. -/
lemma unknownVarEvidence_def (S : Finset α) (n : ℕ) (h : Hist Unit α ℝ n) (l : α → ℝ) :
    unknownVarEvidence S n h l = ∑ a ∈ S, ENNReal.ofReal
      (pullCount' n h a * (log (1 + (empMean' n h a - l a) ^ 2 / empVar' n h a) / 2)) := (rfl)

/-- The evidence against a vector of means is a measurable function of the history. -/
@[fun_prop]
lemma measurable_unknownVarEvidence {mα : MeasurableSpace α} [MeasurableSingletonClass α]
    (S : Finset α) (n : ℕ) (l : α → ℝ) :
    Measurable fun h : Hist Unit α ℝ n ↦ unknownVarEvidence S n h l := by
  simp_rw [unknownVarEvidence_def]
  refine Finset.measurable_sum _ fun a _ ↦ ?_
  have : Measurable fun h : Hist Unit α ℝ n ↦ (pullCount' n h a : ℝ) :=
    measurable_from_nat.comp (measurable_pullCount' n a)
  fun_prop

/-- The empirical means and variances of the arms in the history `h` of `n` rounds, an estimate of
the model `θ : α → ℝ × ℝ≥0` of Gaussian arms with unknown variances. -/
noncomputable def empMeanVar (n : ℕ) (h : Hist Unit α ℝ n) (a : α) : ℝ × ℝ≥0 :=
  (empMean' n h a, (empVar' n h a).toNNReal)

lemma empMeanVar_apply (n : ℕ) (h : Hist Unit α ℝ n) (a : α) :
    empMeanVar n h a = (empMean' n h a, (empVar' n h a).toNNReal) := (rfl)

@[simp]
lemma fst_empMeanVar (n : ℕ) (h : Hist Unit α ℝ n) (a : α) :
    (empMeanVar n h a).1 = empMean' n h a := (rfl)

@[simp]
lemma coe_snd_empMeanVar (n : ℕ) (h : Hist Unit α ℝ n) (a : α) :
    ((empMeanVar n h a).2 : ℝ) = empVar' n h a := Real.coe_toNNReal _ empVar'_nonneg

/-- The empirical means and variances of the arms are a measurable function of the history. -/
@[fun_prop]
lemma measurable_empMeanVar {mα : MeasurableSpace α} [MeasurableSingletonClass α] (n : ℕ) :
    Measurable fun h : Hist Unit α ℝ n ↦ empMeanVar n h :=
  .of_eval fun a ↦
    (measurable_empMean' n a).prodMk (measurable_empVar' n a).real_toNNReal

/-- **The GLR statistic with unknown variances** [JDK23, Section 2.3]. Consider an identification
task about Gaussian arms with unknown variances, and a history in which every arm has a nonzero
empirical variance. Let `C` be a set of vectors of means that constrains the arms of `S` only. The
infimum of the plug-in statistic of the empirical means and variances over the models with positive
variances and means in `C` is the infimum over `C` of the evidence of the arms of `S`. -/
theorem iInf_plugInCost_empMeanVar_eq_iInf_unknownVarEvidence {ℐ : Type*} [Fintype α]
    {mα : MeasurableSpace α} [MeasurableSingletonClass α]
    {task : IdentTask α (α → ℝ × ℝ≥0) ℐ ℝ} (hνt : task.ν = Bandits.gaussianMeanVarBandit)
    (hvar : ∀ a, empVar' n h a ≠ 0) {C : Set (α → ℝ)}
    (hC : ∀ l ∈ C, ∀ l', (∀ a ∈ S, l' a = l a) → l' ∈ C) :
    ⨅ (θ' : α → ℝ × ℝ≥0) (_ : (∀ a, (θ' a).2 ≠ 0) ∧ (fun a ↦ (θ' a).1) ∈ C),
        task.plugInCost empMeanVar n h θ' =
      ⨅ l ∈ C, unknownVarEvidence S n h l := by
  have hw : 0 ≤ fun a ↦ (pullCount' n h a : ℝ) := fun _ ↦ Nat.cast_nonneg _
  have hvar' (a : α) : (empMeanVar n h a).2 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, coe_snd_empMeanVar]
    exact hvar a
  simp_rw [IdentTask.plugInCost_def]
  refine le_antisymm (le_iInf₂ fun l hl ↦ ?_) (le_iInf₂ fun θ' hθ' ↦ ?_)
  · -- the models whose arms of `S` have the means `l` are in the alternative
    have h_inf := IdentTask.iInf_cost_gaussianMeanVarBandit hνt hw S l hvar'
    simp only [fst_empMeanVar, coe_snd_empMeanVar] at h_inf
    rw [unknownVarEvidence_def, ← h_inf]
    exact le_iInf₂ fun θ' hθ' ↦ iInf₂_le θ' ⟨hθ'.1, hC l hl _ hθ'.2⟩
  · refine (iInf₂_le _ hθ'.2).trans ?_
    have h_le := IdentTask.sum_ofReal_mul_log_le_cost_gaussianMeanVarBandit hνt hw (θ' := θ')
      (s := S) (fun a _ ↦ hvar' a) fun _ _ ↦ rfl
    simpa only [fst_empMeanVar, coe_snd_empMeanVar, unknownVarEvidence_def] using h_le

end Evidence

/-! ### Student thresholds -/

section Threshold

variable {p : ℝ} {n : ℕ}

/-- The *Student threshold* of level `p` for `n` observations [JDK23, (18), up to a factor `2`]:
`n log (1 + q² / (n - 1)) / 2`, where `q` is the quantile of level `1 - p` of Student's law with
`n - 1` degrees of freedom. It is `∞` for `n < 2`. -/
noncomputable def studentThreshold (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if n < 2 then ∞ else ENNReal.ofReal
    (n * (log (1 + (studentTMeasure (n - 1)).quantile (1 - p) ^ 2 / (n - 1)) / 2))

/-- The defining formula of `studentThreshold`. -/
lemma studentThreshold_def (p : ℝ) (n : ℕ) :
    studentThreshold p n = if n < 2 then ∞ else ENNReal.ofReal
      (n * (log (1 + (studentTMeasure (n - 1)).quantile (1 - p) ^ 2 / (n - 1)) / 2)) := (rfl)

/-- The Student threshold for fewer than two observations is `∞`. -/
lemma studentThreshold_of_lt_two (hn : n < 2) : studentThreshold p n = ∞ := by
  rw [studentThreshold_def, ite_eq_left hn]

/-- The Student threshold for at least two observations. -/
lemma studentThreshold_of_two_le (hn : 2 ≤ n) :
    studentThreshold p n = ENNReal.ofReal
      (n * (log (1 + (studentTMeasure (n - 1)).quantile (1 - p) ^ 2 / (n - 1)) / 2)) := by
  rw [studentThreshold_def, ite_eq_right hn.not_gt]

/-- **Deviation inequality for the evidence of a sample.** Let `x` be a sample of `n` independent
observations of law `𝒩(μ, v)`, with empirical mean `μ̂` and empirical variance `σ̂²`. The evidence
`n log (1 + (μ̂ - μ)² / σ̂²) / 2` exceeds the Student threshold of level `p` with probability at
most `2 p`, for every variance `v`, if `p > 0` or `n < 2`. -/
theorem measure_pi_studentThreshold_lt_le (μ : ℝ) (v : ℝ≥0) (hp : 2 ≤ n → 0 < p) :
    Measure.pi (fun _ : Fin n ↦ gaussianReal μ v) {x | studentThreshold p n < ENNReal.ofReal
      (n * (log (1 + ((∑ i, x i) / n - μ) ^ 2 /
        ((∑ i, (x i - (∑ j, x j) / n) ^ 2) / n)) / 2))} ≤ ENNReal.ofReal (2 * p) := by
  rcases lt_or_ge n 2 with hn | hn
  · simp [studentThreshold_of_lt_two hn]
  have hp := hp hn
  rcases lt_or_ge (1 / 2) p with hp2 | hp2
  · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; gcongr; linarith)
  have hlaw (i : Fin n) : HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal μ v)
      (Measure.pi fun _ ↦ gaussianReal μ v) :=
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal μ v) i).hasLaw
  rw [studentThreshold_of_two_le hn]
  rcases eq_or_ne v 0 with rfl | hv
  · -- with zero variance, the sample mean is almost surely `μ`
    have hμ : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ gaussianReal μ 0), ∀ i, x i = μ :=
      ae_all_iff.2 fun i ↦ by
        have hi := hlaw i
        rw [gaussianReal_zero_var] at hi ⊢
        exact hasLaw_dirac_iff.1 hi
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
    filter_upwards [hμ] with x hx
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [hx, hn0]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h_indep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
      (Measure.pi fun _ ↦ gaussianReal μ v) := by
    simpa using iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal μ v) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id
  have h_dev := h_indep.measureReal_quantile_sq_div_lt_sq_sub_div_gaussianReal hlaw hv hp hp2
  rw [Fintype.card_fin] at h_dev
  rw [← h_dev, ofReal_measureReal]
  refine measure_mono fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq] at hx ⊢
  contrapose! hx
  gcongr

/-- The level `x / (ζ(s) n ^ s)`, for a union bound over `n`: for `s > 1`, these levels add up to
`x`. -/
noncomputable def zetaLevel (s x : ℝ) (n : ℕ) : ℝ := x / ((riemannZeta s).re * (n : ℝ) ^ s)

/-- The defining formula of `zetaLevel`. -/
lemma zetaLevel_def (s x : ℝ) (n : ℕ) :
    zetaLevel s x n = x / ((riemannZeta s).re * (n : ℝ) ^ s) := (rfl)

/-- The levels `x / (ζ(s) n ^ s)` add up to `x`, for `s > 1`. -/
lemma hasSum_zetaLevel {s : ℝ} (hs : 1 < s) (x : ℝ) : HasSum (zetaLevel s x) x := by
  have hζ := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs
  have hζ0 : (riemannZeta s).re ≠ 0 := (riemannZeta_re_pos_of_one_lt hs).ne'
  convert hζ.mul_left (x / (riemannZeta s).re) using 1
  · ext n
    rw [zetaLevel_def, rpow_neg n.cast_nonneg]
    field_simp
  · field_simp

/-- The level `x / (ζ(s) n ^ s)` is positive for `s > 1`, `x > 0` and `n ≠ 0`. -/
lemma zetaLevel_pos {s x : ℝ} (hs : 1 < s) (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    0 < zetaLevel s x n := by
  have := riemannZeta_re_pos_of_one_lt hs
  rw [zetaLevel_def]
  positivity

end Threshold

section Deviation

variable {α : Type*} [DecidableEq α] {S : Finset α} {n : ℕ}

/-- The sum over the arms `a ∈ S` of the Student thresholds of levels `p N_a` for `N_a`
observations, where `N_a` is the number of pulls of `a` in the history `h`. It is `∞` if an arm of
`S` has been pulled fewer than two times. -/
noncomputable def sumStudentThreshold (p : ℕ → ℝ) (S : Finset α) (n : ℕ) (h : Hist Unit α ℝ n) :
    ℝ≥0∞ :=
  ∑ a ∈ S, studentThreshold (p (pullCount' n h a)) (pullCount' n h a)

/-- The defining formula of `sumStudentThreshold`. -/
lemma sumStudentThreshold_def (p : ℕ → ℝ) (S : Finset α) (n : ℕ) (h : Hist Unit α ℝ n) :
    sumStudentThreshold p S n h =
      ∑ a ∈ S, studentThreshold (p (pullCount' n h a)) (pullCount' n h a) := (rfl)

/-- Twice the maximum over the arms `a ∈ S` of the Student thresholds of levels `p N_a` for `N_a`
observations, where `N_a` is the number of pulls of `a` in the history `h`: the threshold of
[JDK23, Lemma 49]. It is `∞` if an arm of `S` has been pulled fewer than two times. -/
noncomputable def maxStudentThreshold (p : ℕ → ℝ) (S : Finset α) (n : ℕ) (h : Hist Unit α ℝ n) :
    ℝ≥0∞ :=
  S.sup fun a ↦ 2 * studentThreshold (p (pullCount' n h a)) (pullCount' n h a)

/-- The defining formula of `maxStudentThreshold`. -/
lemma maxStudentThreshold_def (p : ℕ → ℝ) (S : Finset α) (n : ℕ) (h : Hist Unit α ℝ n) :
    maxStudentThreshold p S n h =
      S.sup fun a ↦ 2 * studentThreshold (p (pullCount' n h a)) (pullCount' n h a) := (rfl)

/-- The sum of the thresholds of the arms of `S` is a measurable function of the history. -/
@[fun_prop]
lemma measurable_sumStudentThreshold {mα : MeasurableSpace α} [MeasurableSingletonClass α]
    (p : ℕ → ℝ) (S : Finset α) (n : ℕ) : Measurable (sumStudentThreshold p S n) := by
  refine Finset.measurable_sum _ fun a _ ↦ ?_
  exact (measurable_from_nat (f := fun k ↦ studentThreshold (p k) k)).comp
    (measurable_pullCount' n a)

/-- Twice the maximum of the thresholds of the arms of `S` is a measurable function of the
history. -/
@[fun_prop]
lemma measurable_maxStudentThreshold {mα : MeasurableSpace α} [MeasurableSingletonClass α]
    (p : ℕ → ℝ) (S : Finset α) (n : ℕ) : Measurable (maxStudentThreshold p S n) := by
  simp only [funext (maxStudentThreshold_def p S n), Finset.sup_eq_iSup, ← mem_coe]
  refine .biSup _ S.countable_toSet fun a _ ↦ ?_
  exact (measurable_from_nat (f := fun k ↦ 2 * studentThreshold (p k) k)).comp
    (measurable_pullCount' n a)

/-- For at most two arms, the sum of the thresholds is at most twice their maximum. -/
lemma sumStudentThreshold_le_maxStudentThreshold (p : ℕ → ℝ) (hS : #S ≤ 2) (n : ℕ)
    (h : Hist Unit α ℝ n) : sumStudentThreshold p S n h ≤ maxStudentThreshold p S n h := by
  rw [sumStudentThreshold_def, maxStudentThreshold_def,
    ← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, mul_sum]
  refine (sum_le_card_nsmul S _ _ fun a ha ↦ le_sup (f := fun a ↦
    2 * studentThreshold (p (pullCount' n h a)) (pullCount' n h a)) ha).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast hS

variable {mα : MeasurableSpace α} [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {alg : Algorithm Unit α ℝ} {O : ℕ → Ω → Unit}
  {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {θ : α → ℝ × ℝ≥0} {p : ℕ → ℝ}

/-- **Time-uniform deviation inequality for the evidence of an arm.** Let `p n > 0` for `n ≥ 2`.
Along a run of any sampling rule on Gaussian arms of model `θ`, the probability that at some round,
the evidence of the arm `a` against its true mean exceeds the Student threshold of level `p N_a` for
its number `N_a` of pulls is at most `∑ n, 2 p n`. -/
theorem measure_exists_sumStudentThreshold_singleton_lt_unknownVarEvidence_le [Countable α]
    (hp : ∀ n, 2 ≤ n → 0 < p n)
    (hseq : IsAlgEnvSeq O A R alg (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) P)
    (a : α) :
    P {ω | ∃ n, sumStudentThreshold p {a} n (history O A R n ω) <
        unknownVarEvidence {a} n (history O A R n ω) fun a ↦ (θ a).1} ≤
      ∑' n, ENNReal.ofReal (2 * p n) := by
  -- the event for the first `n` observations `x` of the arm
  let q (n : ℕ) (x : Fin n → ℝ) : Prop := studentThreshold (p n) n < ENNReal.ofReal
    (n * (log (1 + ((∑ i, x i) / n - (θ a).1) ^ 2 /
      ((∑ i, (x i - (∑ j, x j) / n) ^ 2) / n)) / 2))
  calc P {ω | ∃ n, sumStudentThreshold p {a} n (history O A R n ω) <
        unknownVarEvidence {a} n (history O A R n ω) fun a ↦ (θ a).1}
  _ ≤ P {ω | ∃ n, q (pullCount A a n ω) (armObs A R a n ω)} := by
    refine measure_mono fun ω ⟨n, hn⟩ ↦ ⟨n, ?_⟩
    simpa only [q, sumStudentThreshold_def, unknownVarEvidence_def, sum_singleton, empVar'_history,
      ← empMean_eq_empMean' (O := O), ← pullCount_eq_pullCount' (O := O), empMean, sum_armObs]
      using hn
  _ ≤ Bandits.streamMeasure (Bandits.gaussianMeanVarBandit θ) {x | ∃ n, q n fun i ↦ x i a} :=
    measure_exists_pullCount_armObs_le hseq a q
  _ ≤ ∑' n, Bandits.streamMeasure (Bandits.gaussianMeanVarBandit θ) {x | q n fun i ↦ x i a} := by
    rw [Set.ofPred_exists]
    exact measure_iUnion_le _
  _ ≤ ∑' n, ENNReal.ofReal (2 * p n) := by
    refine tsum_le_tsum fun n ↦ ?_
    have hX := hasLaw_arm_fin_streamMeasure (Bandits.gaussianMeanVarBandit θ) a n
    refine (Measure.le_map_apply hX.aemeasurable {x | q n x}).trans ?_
    rw [hX.map_eq, Bandits.gaussianMeanVarBandit_apply]
    exact measure_pi_studentThreshold_lt_le _ _ (hp n)

/-- **Time-uniform deviation inequality for the evidence of all sets of arms.** Let `p n > 0` for
`n ≥ 2`. Along a run of any sampling rule on `K` Gaussian arms of model `θ`, the probability that at
some round, for some set `S` of arms, the evidence of `S` against the true means exceeds the sum
over `S` of the Student thresholds of levels `p N_a` is at most `K ∑ n, 2 p n`. -/
theorem measure_exists_exists_sumStudentThreshold_lt_unknownVarEvidence_le [Fintype α]
    (hp : ∀ n, 2 ≤ n → 0 < p n)
    (hseq : IsAlgEnvSeq O A R alg (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) P) :
    P {ω | ∃ n, ∃ S, sumStudentThreshold p S n (history O A R n ω) <
        unknownVarEvidence S n (history O A R n ω) fun a ↦ (θ a).1} ≤
      Fintype.card α * ∑' n, ENNReal.ofReal (2 * p n) := by
  calc P {ω | ∃ n, ∃ S, sumStudentThreshold p S n (history O A R n ω) <
        unknownVarEvidence S n (history O A R n ω) fun a ↦ (θ a).1}
  _ ≤ P (⋃ a, {ω | ∃ n, sumStudentThreshold p {a} n (history O A R n ω) <
        unknownVarEvidence {a} n (history O A R n ω) fun a ↦ (θ a).1}) := by
    refine measure_mono fun ω ⟨n, S, hn⟩ ↦ ?_
    -- if the sum over `S` exceeds the sum of the thresholds, so does one of the terms
    rw [sumStudentThreshold_def, unknownVarEvidence_def] at hn
    obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt hn
    refine Set.mem_iUnion.2 ⟨a, n, ?_⟩
    rwa [sumStudentThreshold_def, unknownVarEvidence_def, sum_singleton, sum_singleton]
  _ ≤ ∑ a, P {ω | ∃ n, sumStudentThreshold p {a} n (history O A R n ω) <
        unknownVarEvidence {a} n (history O A R n ω) fun a ↦ (θ a).1} :=
    measure_iUnion_fintype_le _ _
  _ ≤ Fintype.card α * ∑' n, ENNReal.ofReal (2 * p n) := by
    rw [← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun a _ ↦
      measure_exists_sumStudentThreshold_singleton_lt_unknownVarEvidence_le hp hseq a

/-- **Time-uniform deviation inequality with the levels `x / (ζ(s) n ^ s)`.** For `s > 1` and
`x > 0`, along a run of any sampling rule on `K` Gaussian arms of model `θ`, the probability that at
some round, for some set `S` of arms, the evidence of `S` against the true means exceeds the sum
over `S` of the Student thresholds of levels `x / (ζ(s) N_a ^ s)` is at most `2 K x`. -/
theorem measureReal_exists_exists_sumStudentThreshold_lt_unknownVarEvidence_le [Fintype α]
    {s x : ℝ} (hs : 1 < s) (hx : 0 < x)
    (hseq : IsAlgEnvSeq O A R alg (Environment.bandit (Bandits.gaussianMeanVarBandit θ)) P) :
    P.real {ω | ∃ n, ∃ S, sumStudentThreshold (zetaLevel s x) S n (history O A R n ω) <
        unknownVarEvidence S n (history O A R n ω) fun a ↦ (θ a).1} ≤
      2 * Fintype.card α * x := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_exists_exists_sumStudentThreshold_lt_unknownVarEvidence_le
      (fun n hn ↦ zetaLevel_pos hs hx (by lia)) hseq).trans_eq ?_)
  have h_sum := (hasSum_zetaLevel hs x).mul_left 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ?_) h_sum.summable, h_sum.tsum_eq,
    mul_right_comm, mul_comm (2 * x), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  have := riemannZeta_re_pos_of_one_lt hs
  rw [zetaLevel_def]
  positivity

end Deviation

/-! ### Correctness of the stopping rules -/

section Correctness

variable {α : Type*} [DecidableEq α] [Fintype α] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ} {δ s : ℝ}

/-- **The GLRT with Student thresholds is `δ`-PAC**, for every sampling rule and every
identification task about Gaussian arms with unknown variances. For `s > 1` and `δ > 0`, consider
the stopping rule that compares the infimum over the alternatives of the evidence of all the arms
with the sum of the Student thresholds of levels `δ / (2 K ζ(s) N_a ^ s)`, where `K` is the number
of arms. If the sets of correct answers are measurable and it stops almost surely on every
admissible model, then it is `δ`-PAC. -/
theorem isDeltaPAC_glrt_sumStudentThreshold {ℐ : Type*} {mℐ : MeasurableSpace ℐ}
    {task : IdentTask α (α → ℝ × ℝ≥0) ℐ ℝ} (hνt : task.ν = Bandits.gaussianMeanVarBandit)
    (hs : 1 < s) (hδ : 0 < δ) (rec : (n : ℕ) → Hist Unit α ℝ n → ℐ) (hrec : ∀ n, Measurable (rec n))
    (hstop : ∀ n, MeasurableSet {h | sumStudentThreshold (zetaLevel s (δ / (2 * Fintype.card α)))
      univ n h < task.glr (fun n h θ ↦ unknownVarEvidence univ n h fun a ↦ (θ a).1) n h (rec n h)})
    (hc : ∀ θ ∈ task.M, MeasurableSet (task.correct θ))
    (h_stops : ∀ θ ∈ task.M, StopsAS
      (task.glrt (fun n h θ ↦ unknownVarEvidence univ n h fun a ↦ (θ a).1) alg
        (sumStudentThreshold (zetaLevel s (δ / (2 * Fintype.card α))) univ) rec hrec hstop)
      (Environment.bandit (task.ν θ))) :
    task.IsDeltaPAC
      (task.glrt (fun n h θ ↦ unknownVarEvidence univ n h fun a ↦ (θ a).1) alg
        (sumStudentThreshold (zetaLevel s (δ / (2 * Fintype.card α))) univ) rec hrec hstop) δ := by
  refine task.isDeltaPAC_glrt _ alg _ rec hrec hstop hc (fun θ _ ↦ ?_) h_stops
  rcases isEmpty_or_nonempty α with _ | _
  · simpa [sumStudentThreshold_def, unknownVarEvidence_def] using hδ.le
  have hK : (Fintype.card α : ℝ) ≠ 0 := by simp
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (task.ν θ))
  simp only [hνt] at hseq ⊢
  have h_dev := measureReal_exists_exists_sumStudentThreshold_lt_unknownVarEvidence_le hs
    (x := δ / (2 * Fintype.card α)) (by positivity) hseq
  refine (measureReal_mono ?_).trans (h_dev.trans_eq (by field_simp))
  exact fun ω ⟨n, hn⟩ ↦ ⟨n, univ, hn⟩

/-- **Error probability of the pairwise GLRT for best arm identification with unknown variances**,
for every sampling rule. The alternatives to the arm `i` are covered by the half-spaces
`{θ' | μ'_i ≤ μ'_b}`, `b ≠ i`; on the piece of `b`, the statistic is the evidence of the arms `i, b`
and the threshold is `β {i, b}`. Let `s > 1` and `x > 0`, and for the sets `S` of at most two arms,
let `β S` be at least the sum over `S` of the Student thresholds of levels `x / (ζ(s) N_a ^ s)`. If
the model `θ` has a best arm, the GLRT with these pieces stops with an arm that is not a best arm of
`θ` with probability at most `2 K x`, where `K` is the number of arms. -/
theorem measureReal_histOutputMeasure_coverGlrt_baiTask_le_of_sumStudentThreshold_le {x : ℝ}
    (hs : 1 < s) (hx : 0 < x) (β : Finset α → (n : ℕ) → Hist Unit α ℝ n → ℝ≥0∞)
    (hβ : ∀ S n h, #S ≤ 2 → sumStudentThreshold (zetaLevel s x) S n h ≤ β S n h)
    (rec : (n : ℕ) → Hist Unit α ℝ n → α) (hrec : ∀ n, Measurable (rec n))
    (hstop : ∀ n, MeasurableSet {h | ∀ b : {b // b ≠ rec n h}, β {rec n h, b.val} n h <
      ⨅ θ' ∈ {θ' : α → ℝ × ℝ≥0 | (θ' (rec n h)).1 ≤ (θ' b).1},
        unknownVarEvidence {rec n h, b.val} n h fun a ↦ (θ' a).1})
    {θ : α → ℝ × ℝ≥0} {a : α}
    (ha : a ∈ (baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).correct θ) :
    (histOutputMeasure (coverGlrt alg
        (fun i (b : {b // b ≠ i}) ↦ {θ' : α → ℝ × ℝ≥0 | (θ' i).1 ≤ (θ' b).1})
        (fun i b n h θ' ↦ unknownVarEvidence {i, b.val} n h fun a ↦ (θ' a).1)
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop)
        (Environment.bandit (Bandits.gaussianMeanVarBandit θ))).real
      {p | p.1 ∈ (coverGlrt alg
        (fun i (b : {b // b ≠ i}) ↦ {θ' : α → ℝ × ℝ≥0 | (θ' i).1 ≤ (θ' b).1})
        (fun i b n h θ' ↦ unknownVarEvidence {i, b.val} n h fun a ↦ (θ' a).1)
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop).stopSet ∧
        p.2 ∉ (baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).correct θ} ≤
      2 * Fintype.card α * x := by
  refine (measureReal_histOutputMeasure_coverGlrt_baiTask_le_measureReal unknownVarEvidence β rec
    hrec hstop ha).trans ((measureReal_mono ?_).trans
    (measureReal_exists_exists_sumStudentThreshold_lt_unknownVarEvidence_le hs hx
      (IT.isAlgEnvSeq_trajMeasure alg _)))
  exact fun ω ⟨p, _, n, hn⟩ ↦ ⟨n, {p.1, p.2}, (hβ _ n _ card_le_two).trans_lt hn⟩

/-- **The pairwise GLRT with Student thresholds is `δ`-PAC for best arm identification**, for every
sampling rule. For `s > 1` and `δ > 0`, consider the GLRT whose pieces for the arm `i` are the
half-spaces `{θ' | μ'_i ≤ μ'_b}`, `b ≠ i`, with the evidence of the arms `i, b` and the sum of the
Student thresholds of levels `δ / (2 K ζ(s) N_a ^ s)` of these two arms, where `K` is the number of
arms. If it stops almost surely on every model of `S` with a best arm, then it is `δ`-PAC for best
arm identification on `S`. -/
theorem isDeltaPAC_coverGlrt_baiTask_sumStudentThreshold {S : Set (α → ℝ × ℝ≥0)}
    (hs : 1 < s) (hδ : 0 < δ) (rec : (n : ℕ) → Hist Unit α ℝ n → α) (hrec : ∀ n, Measurable (rec n))
    (hstop : ∀ n, MeasurableSet {h | ∀ b : {b // b ≠ rec n h},
      sumStudentThreshold (zetaLevel s (δ / (2 * Fintype.card α))) {rec n h, b.val} n h <
        ⨅ θ' ∈ {θ' : α → ℝ × ℝ≥0 | (θ' (rec n h)).1 ≤ (θ' b).1},
          unknownVarEvidence {rec n h, b.val} n h fun a ↦ (θ' a).1})
    (h_stops : ∀ θ ∈ ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).M,
      StopsAS (coverGlrt alg
        (fun i (b : {b // b ≠ i}) ↦ {θ' : α → ℝ × ℝ≥0 | (θ' i).1 ≤ (θ' b).1})
        (fun i b n h θ' ↦ unknownVarEvidence {i, b.val} n h fun a ↦ (θ' a).1)
        (fun i b ↦ sumStudentThreshold (zetaLevel s (δ / (2 * Fintype.card α))) {i, b.val})
        rec hrec hstop) (Environment.bandit (Bandits.gaussianMeanVarBandit θ))) :
    ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).IsDeltaPAC
      (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' : α → ℝ × ℝ≥0 | (θ' i).1 ≤ (θ' b).1})
        (fun i b n h θ' ↦ unknownVarEvidence {i, b.val} n h fun a ↦ (θ' a).1)
        (fun i b ↦ sumStudentThreshold (zetaLevel s (δ / (2 * Fintype.card α))) {i, b.val})
        rec hrec hstop) δ := by
  refine isDeltaPAC_coverGlrt_baiTask_of_le unknownVarEvidence
    (sumStudentThreshold (zetaLevel s (δ / (2 * Fintype.card α)))) rec hrec hstop
    (fun θ _ a ha ↦ ?_) h_stops
  have hK : (Fintype.card α : ℝ) ≠ 0 := by
    have : Nonempty α := ⟨a⟩
    simp
  exact (measureReal_histOutputMeasure_coverGlrt_baiTask_le_of_sumStudentThreshold_le hs
    (by positivity) _ (fun _ _ _ _ ↦ le_rfl) rec hrec hstop ha).trans_eq (by field_simp)

/-- **The Student thresholds of [JDK23, Lemma 49] are `δ`-correct**, for every sampling rule. For
`s > 1` and `δ > 0`, consider the GLRT for best arm identification among `K` Gaussian arms with
unknown variances whose pieces for the arm `i` are the half-spaces `{θ' | μ'_i ≤ μ'_b}`, `b ≠ i`,
with the evidence of the arms `i, b` and twice the larger of the Student thresholds of levels
`δ / (4 (K - 1) ζ(s) N_a ^ s)` of these two arms. If it stops almost surely on every model of `S`
with a best arm, then it is `δ`-PAC for best arm identification on `S`. -/
theorem isDeltaPAC_coverGlrt_baiTask_maxStudentThreshold {S : Set (α → ℝ × ℝ≥0)}
    (hs : 1 < s) (hδ : 0 < δ) (rec : (n : ℕ) → Hist Unit α ℝ n → α) (hrec : ∀ n, Measurable (rec n))
    (hstop : ∀ n, MeasurableSet {h | ∀ b : {b // b ≠ rec n h},
      maxStudentThreshold (zetaLevel s (δ / (4 * (Fintype.card α - 1)))) {rec n h, b.val} n h <
        ⨅ θ' ∈ {θ' : α → ℝ × ℝ≥0 | (θ' (rec n h)).1 ≤ (θ' b).1},
          unknownVarEvidence {rec n h, b.val} n h fun a ↦ (θ' a).1})
    (h_stops : ∀ θ ∈ ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).M,
      StopsAS (coverGlrt alg
        (fun i (b : {b // b ≠ i}) ↦ {θ' : α → ℝ × ℝ≥0 | (θ' i).1 ≤ (θ' b).1})
        (fun i b n h θ' ↦ unknownVarEvidence {i, b.val} n h fun a ↦ (θ' a).1)
        (fun i b ↦ maxStudentThreshold (zetaLevel s (δ / (4 * (Fintype.card α - 1)))) {i, b.val})
        rec hrec hstop) (Environment.bandit (Bandits.gaussianMeanVarBandit θ))) :
    ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).IsDeltaPAC
      (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' : α → ℝ × ℝ≥0 | (θ' i).1 ≤ (θ' b).1})
        (fun i b n h θ' ↦ unknownVarEvidence {i, b.val} n h fun a ↦ (θ' a).1)
        (fun i b ↦ maxStudentThreshold (zetaLevel s (δ / (4 * (Fintype.card α - 1)))) {i, b.val})
        rec hrec hstop) δ := by
  refine isDeltaPAC_coverGlrt_baiTask_of_le unknownVarEvidence
    (maxStudentThreshold (zetaLevel s (δ / (4 * (Fintype.card α - 1))))) rec hrec hstop
    (fun θ _ a ha ↦ ?_) h_stops
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- the only arm is the best arm
    have h_univ : (baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).correct θ = Set.univ :=
      Set.eq_univ_of_forall fun b ↦ Subsingleton.elim a b ▸ ha
    simp only [h_univ, Set.mem_univ, not_true_eq_false, and_false, Set.ofPred_false,
      measureReal_empty]
    exact hδ.le
  have hK : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.one_lt_card (α := α)
  have hK1 : (0 : ℝ) < Fintype.card α - 1 := by linarith
  refine (measureReal_histOutputMeasure_coverGlrt_baiTask_le_of_sumStudentThreshold_le hs
    (by positivity) _ (fun _ n h hS ↦ sumStudentThreshold_le_maxStudentThreshold _ hS n h) rec
    hrec hstop ha).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Correctness

end LMLExplore.Identification
