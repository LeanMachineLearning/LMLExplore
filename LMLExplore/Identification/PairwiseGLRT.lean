/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.GLR
public import LMLExplore.Identification.Task.Classical

/-!
# Pairwise GLRTs for best arm and top-`m` identification

In best arm identification, a wrong answer `i` is ruled out by the data of a pair of arms `i, b` on
the half-space `{θ' | mean θ' i ≤ mean θ' b}`, for each `b ≠ i`. The pairwise GLRT
(`LMLExplore.Identification.coverGlrt` with these pieces) uses on the piece of `b` an *evidence*
`Z {i, b} n h (mean θ')` of the two arms only, a function of the history `h` and of the means of the
model `θ'`, and a threshold `β {i, b} n h`. It only errs when the evidence of a pair of the best arm
with another arm, against the means of the true model, exceeds its threshold at some round: its
correctness reduces to a deviation inequality for the evidence of the pairs containing the best arm.
Top-`m` identification is the same, with the pairs of an arm outside the `m` best arms and an arm
among them.

These reductions hold for any evidence, any thresholds and every sampling rule. They are used with
the generalized likelihood ratio evidence of exponential families
(`LMLExplore.Identification.expFamilyEvidence`) and with that of Gaussian arms with unknown
variances (`LMLExplore.Identification.unknownVarEvidence`).

## Main statements

* `measureReal_histOutputMeasure_coverGlrt_baiTask_le_measureReal`,
  `measureReal_histOutputMeasure_coverGlrt_topMTask_le_measureReal`: the error probability of the
  pairwise GLRT is at most the probability that the evidence of a pair that contains the true
  answer exceeds its threshold at some round.
* `isDeltaPAC_coverGlrt_baiTask_of_le`, `isDeltaPAC_coverGlrt_topMTask_of_le`: the pairwise GLRT is
  `δ`-PAC when its error probabilities are at most `δ` and it stops almost surely.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Proposition 12, for best arm identification in exponential families.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace LMLExplore.Identification

variable {α Θ 𝓨 : Type*} [DecidableEq α] {mα : MeasurableSpace α}
  {m𝓨 : MeasurableSpace 𝓨} {alg : Algorithm Unit α 𝓨} {ν : Θ → Kernel α 𝓨}
  [∀ θ, IsMarkovKernel (ν θ)] {mean : Θ → α → ℝ} {δ : ℝ}

/-- **Error probability of the pairwise GLRT for best arm identification, for any evidence and
thresholds of the pairs**, for every sampling rule. The alternatives to the arm `i` are covered by
the half-spaces `{θ' | mean θ' i ≤ mean θ' b}`, `b ≠ i`; on the piece of `b`, the statistic is the
evidence `Z {i, b}` of the arms `i, b` against the means of `θ'` and the threshold is `β {i, b}`. If
`a` is a best arm of the model `θ`, the probability that the GLRT with these pieces stops with an
arm that is not a best arm of `θ` is at most the probability that, for some arm `b ≠ a`, the
evidence of the arms `b, a` against the means of `θ` exceeds the threshold `β {b, a}` at some
round. -/
theorem measureReal_histOutputMeasure_coverGlrt_baiTask_le_measureReal [Fintype α]
    [MeasurableSingletonClass α]
    (Z : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → (α → ℝ) → ℝ≥0∞)
    (β : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
    (rec : (n : ℕ) → Hist Unit α 𝓨 n → α) (hrec : ∀ n, Measurable (rec n))
    (hstop : ∀ n, MeasurableSet {h | ∀ b : {b // b ≠ rec n h}, β {rec n h, b.val} n h <
      ⨅ θ' ∈ {θ' | mean θ' (rec n h) ≤ mean θ' b}, Z {rec n h, b.val} n h
        (mean θ')})
    {θ : Θ} {a : α} (ha : a ∈ (baiTask ν mean).correct θ) :
    (histOutputMeasure (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' | mean θ' i ≤ mean θ' b})
        (fun i b n h θ' ↦ Z {i, b.val} n h (mean θ'))
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop) (Environment.bandit (ν θ))).real
      {p | p.1 ∈ (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' | mean θ' i ≤ mean θ' b})
        (fun i b n h θ' ↦ Z {i, b.val} n h (mean θ'))
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop).stopSet ∧
        p.2 ∉ (baiTask ν mean).correct θ} ≤
      (trajMeasure alg (Environment.bandit (ν θ))).real {ω | ∃ p ∈ (univ.erase a) ×ˢ {a}, ∃ n,
        β {p.1, p.2} n (history IT.obs IT.action IT.feedback n ω) <
          Z {p.1, p.2} n (history IT.obs IT.action IT.feedback n ω)
            (mean θ)} := by
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (ν θ))
  have ha' : ∀ b ≠ a, mean θ b < mean θ a := by simpa using ha
  refine (measureReal_histOutputMeasure_coverGlrt_le alg _ _ _ rec hrec hstop hseq θ
    (Set.toFinite _).measurableSet).trans (measureReal_mono fun ω hω ↦ ?_)
  -- a wrong recommendation `b` is not `a`, and the piece of the pair `b, a` contains `θ`
  obtain ⟨n, hn, hdev⟩ := hω
  set b := rec n (history IT.obs IT.action IT.feedback n ω)
  have hb : b ≠ a := fun h ↦ hn (h ▸ ha)
  exact ⟨(b, a), by simp [hb], n, hdev ⟨a, hb.symm⟩ (ha' _ hb).le⟩

/-- **The pairwise GLRT for best arm identification is `δ`-PAC, for any evidence and thresholds of
the pairs**, for every sampling rule. Let every bandit of a set `S` of models have a best arm.
Consider the GLRT whose pieces for the arm `i` are the half-spaces
`{θ' | mean θ' i ≤ mean θ' b}`, `b ≠ i`, with the evidence `Z {i, b}` of the arms `i, b` and the
thresholds `β {i, b}`. If for every model `θ` of `S` with a best arm, this GLRT stops with an arm
that is not a best arm of `θ` with probability at most `δ`, and it stops almost surely on every
model of `S` with a best arm, then it is `δ`-PAC for best arm identification on `S`. -/
theorem isDeltaPAC_coverGlrt_baiTask_of_le [Finite α] [MeasurableSingletonClass α]
    {S : Set Θ}
    (Z : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → (α → ℝ) → ℝ≥0∞)
    (β : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
    (rec : (n : ℕ) → Hist Unit α 𝓨 n → α) (hrec : ∀ n, Measurable (rec n))
    (hstop : ∀ n, MeasurableSet {h | ∀ b : {b // b ≠ rec n h}, β {rec n h, b.val} n h <
      ⨅ θ' ∈ {θ' | mean θ' (rec n h) ≤ mean θ' b}, Z {rec n h, b.val} n h
        (mean θ')})
    (hdev : ∀ θ ∈ ((baiTask ν mean).restrict S).M, ∀ a ∈ (baiTask ν mean).correct θ,
      (histOutputMeasure (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' | mean θ' i ≤ mean θ' b})
        (fun i b n h θ' ↦ Z {i, b.val} n h (mean θ'))
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop) (Environment.bandit (ν θ))).real
      {p | p.1 ∈ (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' | mean θ' i ≤ mean θ' b})
        (fun i b n h θ' ↦ Z {i, b.val} n h (mean θ'))
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop).stopSet ∧
        p.2 ∉ (baiTask ν mean).correct θ} ≤ δ)
    (h_stops : ∀ θ ∈ ((baiTask ν mean).restrict S).M, StopsAS
      (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' | mean θ' i ≤ mean θ' b})
        (fun i b n h θ' ↦ Z {i, b.val} n h (mean θ'))
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop) (Environment.bandit (ν θ))) :
    ((baiTask ν mean).restrict S).IsDeltaPAC
      (coverGlrt alg (fun i (b : {b // b ≠ i}) ↦ {θ' | mean θ' i ≤ mean θ' b})
        (fun i b n h θ' ↦ Z {i, b.val} n h (mean θ'))
        (fun i b n h ↦ β {i, b.val} n h) rec hrec hstop) δ := by
  refine (IdentTask.isDeltaCorrectOnStop_iff.2 fun θ hθ ↦ ?_).isDeltaPAC
    (fun θ _ ↦ (Set.toFinite _).measurableSet)
    fun θ hθ ↦ by simpa only [IdentTask.ν_restrict, ν_baiTask] using h_stops θ hθ
  have hθM : θ ∈ (baiTask ν mean).M := by
    rw [IdentTask.M_restrict] at hθ
    exact hθ.1
  rw [M_baiTask, Set.mem_ofPred_eq] at hθM
  obtain ⟨a, ha⟩ := hθM
  simp only [IdentTask.ν_restrict, ν_baiTask, IdentTask.correct_restrict]
  exact hdev θ hθ a (by rwa [correct_baiTask, Set.mem_ofPred_eq])

/-- **Error probability of the pairwise GLRT for top-`m` identification, for any evidence and
thresholds of the pairs**, for every sampling rule. The alternatives to a set `s` of `m` arms are
covered by the half-spaces `{θ' | mean θ' b ≤ mean θ' c}`, `b ∈ s`, `c ∉ s`; on the piece of
`(b, c)`, the statistic is the evidence `Z {b, c}` of the arms `b, c` against the means of `θ'` and
the threshold is `β {b, c}`. Let the
recommendation rule return sets of `m` arms, and let `t` be the set of the `m` arms with the
largest means of the model `θ`. The probability that the GLRT with these pieces stops with a set
that is not `t` is at most the probability that, for some arm `b ∉ t` and some arm `c ∈ t`, the
evidence of the arms `b, c` against the means of `θ` exceeds the threshold `β {b, c}` at some
round. -/
theorem measureReal_histOutputMeasure_coverGlrt_topMTask_le_measureReal [Fintype α] {m : ℕ}
    (Z : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → (α → ℝ) → ℝ≥0∞)
    (β : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
    (rec : (n : ℕ) → Hist Unit α 𝓨 n → Finset α) (hrec : ∀ n, Measurable (rec n))
    (hrec_card : ∀ n h, #(rec n h) = m)
    (hstop : ∀ n, MeasurableSet {h | ∀ p : {p : α × α // p.1 ∈ rec n h ∧ p.2 ∉ rec n h},
      β {p.val.1, p.val.2} n h < ⨅ θ' ∈ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2},
        Z {p.val.1, p.val.2} n h (mean θ')})
    {θ : Θ} {t : Finset α} (ht : t ∈ (topMTask ν mean m).correct θ) :
    (histOutputMeasure (coverGlrt alg
        (fun s (p : {p : α × α // p.1 ∈ s ∧ p.2 ∉ s}) ↦ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2})
        (fun _ p n h θ' ↦ Z {p.val.1, p.val.2} n h (mean θ'))
        (fun _ p n h ↦ β {p.val.1, p.val.2} n h) rec hrec hstop)
        (Environment.bandit (ν θ))).real
      {p | p.1 ∈ (coverGlrt alg
        (fun s (p : {p : α × α // p.1 ∈ s ∧ p.2 ∉ s}) ↦ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2})
        (fun _ p n h θ' ↦ Z {p.val.1, p.val.2} n h (mean θ'))
        (fun _ p n h ↦ β {p.val.1, p.val.2} n h) rec hrec hstop).stopSet ∧
        p.2 ∉ (topMTask ν mean m).correct θ} ≤
      (trajMeasure alg (Environment.bandit (ν θ))).real {ω | ∃ p ∈ tᶜ ×ˢ t, ∃ n,
        β {p.1, p.2} n (history IT.obs IT.action IT.feedback n ω) <
          Z {p.1, p.2} n (history IT.obs IT.action IT.feedback n ω)
            (mean θ)} := by
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (ν θ))
  have ht' : #t = m ∧ ∀ a ∈ t, ∀ b ∉ t, mean θ b < mean θ a := by simpa using ht
  refine (measureReal_histOutputMeasure_coverGlrt_le alg _ _ _ rec hrec hstop hseq θ
    (Set.to_countable _).measurableSet).trans (measureReal_mono fun ω hω ↦ ?_)
  -- a wrong recommendation `s` of `m` arms has an arm `b ∉ t` and misses an arm `c ∈ t`, and the
  -- piece of the pair `(b, c)` contains `θ`
  obtain ⟨n, hn, hdev⟩ := hω
  set s := rec n (history IT.obs IT.action IT.feedback n ω)
  have hst : s ≠ t := fun h ↦ hn (h ▸ ht)
  have hcard : #s = #t := (hrec_card _ _).trans ht'.1.symm
  obtain ⟨b, hbs, hbt⟩ := not_subset.1 fun h ↦ hst (eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨c, hct, hcs⟩ := not_subset.1 fun h ↦ hst (eq_of_subset_of_card_le h hcard.le).symm
  exact ⟨(b, c), by simp [hbt, hct], n, hdev ⟨(b, c), hbs, hcs⟩ (ht'.2 c hct b hbt).le⟩

/-- **The pairwise GLRT for top-`m` identification is `δ`-PAC, for any evidence and thresholds of
the pairs**, for every sampling rule. Let every bandit of a set `S` of models have a set of `m`
arms with the largest means, and let the recommendation rule return sets of `m` arms. Consider the
GLRT whose pieces for the set `s` are the half-spaces `{θ' | mean θ' b ≤ mean θ' c}`, `b ∈ s`,
`c ∉ s`, with the evidence `Z {b, c}` of the arms `b, c` and the thresholds `β {b, c}`. If for
every model `θ` of `S` with such a set `t` of arms, this GLRT stops with a set other than `t` with
probability at most `δ`, and it stops almost surely on every model of `S` with such a set of arms,
then it is `δ`-PAC for top-`m` identification on `S`. -/
theorem isDeltaPAC_coverGlrt_topMTask_of_le [Finite α] {m : ℕ} {S : Set Θ}
    (Z : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → (α → ℝ) → ℝ≥0∞)
    (β : Finset α → (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞)
    (rec : (n : ℕ) → Hist Unit α 𝓨 n → Finset α) (hrec : ∀ n, Measurable (rec n))
    (hstop : ∀ n, MeasurableSet {h | ∀ p : {p : α × α // p.1 ∈ rec n h ∧ p.2 ∉ rec n h},
      β {p.val.1, p.val.2} n h < ⨅ θ' ∈ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2},
        Z {p.val.1, p.val.2} n h (mean θ')})
    (hdev : ∀ θ ∈ ((topMTask ν mean m).restrict S).M, ∀ t ∈ (topMTask ν mean m).correct θ,
      (histOutputMeasure (coverGlrt alg
        (fun s (p : {p : α × α // p.1 ∈ s ∧ p.2 ∉ s}) ↦ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2})
        (fun _ p n h θ' ↦ Z {p.val.1, p.val.2} n h (mean θ'))
        (fun _ p n h ↦ β {p.val.1, p.val.2} n h) rec hrec hstop)
        (Environment.bandit (ν θ))).real
      {p | p.1 ∈ (coverGlrt alg
        (fun s (p : {p : α × α // p.1 ∈ s ∧ p.2 ∉ s}) ↦ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2})
        (fun _ p n h θ' ↦ Z {p.val.1, p.val.2} n h (mean θ'))
        (fun _ p n h ↦ β {p.val.1, p.val.2} n h) rec hrec hstop).stopSet ∧
        p.2 ∉ (topMTask ν mean m).correct θ} ≤ δ)
    (h_stops : ∀ θ ∈ ((topMTask ν mean m).restrict S).M, StopsAS (coverGlrt alg
      (fun s (p : {p : α × α // p.1 ∈ s ∧ p.2 ∉ s}) ↦ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2})
      (fun _ p n h θ' ↦ Z {p.val.1, p.val.2} n h (mean θ'))
      (fun _ p n h ↦ β {p.val.1, p.val.2} n h) rec hrec hstop) (Environment.bandit (ν θ))) :
    ((topMTask ν mean m).restrict S).IsDeltaPAC (coverGlrt alg
      (fun s (p : {p : α × α // p.1 ∈ s ∧ p.2 ∉ s}) ↦ {θ' | mean θ' p.val.1 ≤ mean θ' p.val.2})
      (fun _ p n h θ' ↦ Z {p.val.1, p.val.2} n h (mean θ'))
      (fun _ p n h ↦ β {p.val.1, p.val.2} n h) rec hrec hstop) δ := by
  refine (IdentTask.isDeltaCorrectOnStop_iff.2 fun θ hθ ↦ ?_).isDeltaPAC
    (fun θ _ ↦ (Set.to_countable _).measurableSet)
    fun θ hθ ↦ by simpa only [IdentTask.ν_restrict, ν_topMTask] using h_stops θ hθ
  have hθM : θ ∈ (topMTask ν mean m).M := by
    rw [IdentTask.M_restrict] at hθ
    exact hθ.1
  rw [M_topMTask, Set.mem_ofPred_eq] at hθM
  obtain ⟨t, ht⟩ := hθM
  simp only [IdentTask.ν_restrict, ν_topMTask, IdentTask.correct_restrict]
  exact hdev θ hθ t (by rwa [correct_topMTask, Set.mem_ofPred_eq])

end LMLExplore.Identification
