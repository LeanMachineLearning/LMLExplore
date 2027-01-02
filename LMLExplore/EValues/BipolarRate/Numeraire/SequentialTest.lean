/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.MinSampleSize
public import LMLExplore.EValues.BipolarRate.Numeraire.Price
import LMLExplore.EValues.Numeraire
import TauCeti.Probability.Process.Stopping

/-!
# Sequential tests and the numeraires

Let `S` be a set of probability measures on `𝓧` (the null), `Q` a probability measure on `𝓧` (the
alternative) and `E* n = seqNumeraire Q S n` the numeraire of the first `n` i.i.d. observations.
This file bounds the numbers of observations of the sequential tests of the i.i.d. null of `S`,
under the i.i.d. law of `Q`, by the laws of the numeraires [EVR26, Note 60, Section 2].

**No sequential test is faster than the numeraires.** Let `τ` be a sequential test of level `α`,
which may read auxiliary variables independent of the observations. At each time `n`, given the
observations, the probability that `τ` has stopped is a test of level `α` of `n` observations, hence
`α` times an e-variable, and the numeraire property bounds its ratio to `E* n`: under `Q`, the mean
of `1 / E* n` on the event `{τ ≤ n}` is at most `α`. So `τ` stops by the time `n` with probability
at most `c * α + Q (c < E* n)` for every finite `c`. With `α = exp (-b)` and `c = exp (b - t)`, this
is `Q (τ ≤ n) ≤ exp (-t) + Q (log (E* n) > b - t)`: for each fixed `n`, if `log (E* n)` is rarely
more than `b - t`, for a large `t`, then a test of level `exp (-b)` has rarely stopped by the time
`n`.

**Tests that look at the numeraires at checkpoints.** Conversely, a test may stop at the first of
finitely many times `N 0, …, N J` at which the numeraire `E* (N j)` is at least `1 / α j`. If there
is none and the bipolar rate of `Q` against `S` is more than `d' > 0`, it may continue after the
time `N J` with a test of the next observations, of a level proportional to `E* (N J)`. The expected
number of further observations is at most a constant plus the positive part of
`log (1 / (β * E* (N J))) / d'`. The constant does not depend on the levels nor on the checkpoints.

## Main statements

* `ProbabilityTheory.IsLevelStoppingTime.setLIntegral_inv_seqNumeraire_le`: the bound on the mean of
  `1 / E* n` on the event `{τ ≤ n}`, for probability measures.
* `ProbabilityTheory.IsLevelStoppingTime.measure_le_natCast_le_mul_add_measure_seqNumeraire`: the
  bound on the probability of `{τ ≤ n}`, for probability measures.
* `ProbabilityTheory.tsum_one_sub_le_minRandSampleSize`: the lower bound that it gives on the
  smallest expected number of observations, for probability measures.
* `ProbabilityTheory.exists_forall_minSampleSize_sum_add_le`: the upper bound on the smallest
  expected number of observations by the numeraires at checkpoints, for probability measures and a
  positive bipolar rate.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderRate/Bounds.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`. There the tests read only the observations, the checkpoints are ordered, the
levels `α j` are equal, the bipolar rate is assumed to be finite, and the last term of the upper
bound is an integral over the whole space. The bounds are stated here with the numeraires and not
with their logarithms, so that they hold also where a numeraire is infinite.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {𝓧 𝓢 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓢 : MeasurableSpace 𝓢} {S : Set (Measure 𝓧)}
  {Q : Measure 𝓧} [IsProbabilityMeasure Q] {𝒢 : Filtration ℕ m𝓢} {π : Measure 𝓢}
  [IsProbabilityMeasure π] {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} {α : ℝ≥0∞}

/-- **Sequential tests against the numeraires.** Let `τ` be a sequential test of level `α` of the
i.i.d. null of a set `S` of probability measures, that reads auxiliary variables with a probability
law `π`, independent of the observations and revealed along a filtration `𝒢`. Under `π` and the
i.i.d. law of the probability measure `Q`, the integral on the event `{τ ≤ n}` of the inverse of the
numeraire of the first `n` observations is at most `α`. -/
theorem IsLevelStoppingTime.setLIntegral_inv_seqNumeraire_le
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hτ : IsLevelStoppingTime τ (𝒢.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S)) α)
    (n : ℕ) :
    ∫⁻ ω in {ω | τ ω ≤ n}, (seqNumeraire Q S n ω.2)⁻¹
      ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≤ α := by
  -- it is enough to prove the bound with a finite level `β > α`, which is positive
  refine le_of_forall_gt_imp_ge_of_dense fun β hβ ↦ ?_
  rcases eq_or_ne β ∞ with rfl | hβ_top
  · exact le_top
  have hβ0 : β ≠ 0 := hβ.ne_bot
  obtain ⟨φ, hφ, hφτ, -⟩ := (hτ.mono hβ.le).exists_isTest hS n
  have hs : MeasurableSet {ω | τ ω ≤ n} :=
    (𝒢.prod Filtration.piLT).le n _ (hτ.isStoppingTime.measurableSet_le_natCast n)
  have hE := measurable_seqNumeraire Q S n
  have hφm : Measurable φ := hφ.measurable
  have hY : IsEVar (fun x : ℕ → 𝓧 ↦ φ (initSeg n x) / β) (iidNull S) := hφ.isEVar_div.comp_initSeg
  calc ∫⁻ ω in {ω | τ ω ≤ n}, (seqNumeraire Q S n ω.2)⁻¹
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)
  _ = ∫⁻ x, φ (initSeg n x) * (seqNumeraire Q S n x)⁻¹ ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
    rw [← lintegral_indicator hs, lintegral_prod_symm _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    have hsx : MeasurableSet {u | τ (u, x) ≤ n} := measurable_prodMk_right hs
    rw [hφτ, mul_comm, ← setLIntegral_const, ← lintegral_indicator hsx]
    exact lintegral_congr fun u ↦ (indicator_comp_right (·, x)).symm
  _ = β * ∫⁻ x, φ (initSeg n x) / β / seqNumeraire Q S n x
        ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [div_eq_mul_inv _ (seqNumeraire Q S n x), ← mul_assoc, ENNReal.mul_div_cancel hβ0 hβ_top]
  _ ≤ β * 1 := by
    gcongr
    exact hY.lintegral_div_seqNumeraire_le_one hS
      ((hφm.comp (Filtration.measurable_piLT_initSeg le_rfl)).div_const β)
  _ = β := mul_one β

/-- On the samples where the numeraire of `n` observations is at most `c`, the law `Q^n` is at most
`c` times a member of the effective null. -/
private lemma exists_restrict_numeraire_le_smul (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (n : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∃ R ∈ effectiveSet (sampleNull S n), (Measure.pi fun _ ↦ Q).restrict
      {x | numeraire (Measure.pi fun _ ↦ Q) (sampleNull S n) x ≤ c} ≤ c • R := by
  have hS1 := measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hS P hP).measure_univ.le) n
  have hX := isNumeraire_numeraire (Measure.pi fun _ ↦ Q) hS1
  have hm := hX.measurable
  refine ⟨_, hX.withDensity_inv_mem_effectiveSet, ?_⟩
  rw [← withDensity_smul _ (by fun_prop),
    ← withDensity_indicator_one (measurableSet_le hm measurable_const)]
  refine withDensity_mono ?_
  filter_upwards [hX.ae_ne_zero hS1] with x hx0
  refine indicator_apply_le' (fun hx ↦ ?_) fun _ ↦ zero_le
  rw [Pi.one_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl hx0) (.inr hc), one_mul]
  exact hx

/-- The probability that the numeraire of the first `n` observations is more than `c`, as that of an
event of samples of `n` observations. -/
private lemma measure_lt_seqNumeraire (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (S : Set (Measure 𝓧)) (n : ℕ) (c : ℝ≥0∞) :
    Measure.infinitePi (fun _ : ℕ ↦ Q) {x | c < seqNumeraire Q S n x} = Measure.pi (fun _ ↦ Q)
      {x | numeraire (Measure.pi fun _ ↦ Q) (sampleNull S n) x ≤ c}ᶜ := by
  simp only [seqNumeraire_apply, compl_ofPred, not_le]
  exact (measurePreserving_initSeg (fun _ ↦ Q) n).measure_preimage
    (measurableSet_lt measurable_const (measurable_numeraire _ _)).nullMeasurableSet

/-- **No sequential test is faster than the numeraires** [EVR26, Note 60, inequality (2.1)]. Let `τ`
be a sequential test of level `α` of the i.i.d. null of a set `S` of probability measures, that
reads auxiliary variables with a probability law `π`, independent of the observations and revealed
along a filtration `𝒢`. Under `π` and the i.i.d. law of the probability measure `Q`, for every
finite `c`, the test stops by the time `n` with probability at most `c * α` plus the probability
that the numeraire of the first `n` observations is more than `c`. -/
theorem IsLevelStoppingTime.measure_le_natCast_le_mul_add_measure_seqNumeraire
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hτ : IsLevelStoppingTime τ (𝒢.prod Filtration.piLT) (image2 Measure.prod {π} (iidNull S)) α)
    (n : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) {ω | τ ω ≤ n} ≤
      c * α + Measure.infinitePi (fun _ : ℕ ↦ Q) {x | c < seqNumeraire Q S n x} := by
  obtain ⟨R, hR, h⟩ := exists_restrict_numeraire_le_smul Q hS n hc
  rw [measure_lt_seqNumeraire]
  exact hτ.measure_le_natCast_le_mul_add_measure_compl hS
    (measurableSet_le (measurable_numeraire _ _) measurable_const) hR h

/-- **The numeraires bound the smallest expected number of observations from below**, also for the
tests that read a uniform variable known at the start. Let `S` be a set of probability measures and
`Q` a probability measure. For finite thresholds `c n`, the expected number of observations of a
test of level `α` is at least the sum over the times `n` of
`1 - (c n * α + Q^ℕ (c n < seqNumeraire Q S n))`, where the negative terms are replaced by `0`. -/
theorem tsum_one_sub_le_minRandSampleSize (hS : ∀ P ∈ S, IsProbabilityMeasure P) (α : ℝ≥0∞)
    {c : ℕ → ℝ≥0∞} (hc : ∀ n, c n ≠ ∞) :
    ∑' n, (1 - (c n * α + Measure.infinitePi (fun _ : ℕ ↦ Q) {x | c n < seqNumeraire Q S n x})) ≤
      minRandSampleSize Q S α := by
  choose R hR h using fun n ↦ exists_restrict_numeraire_le_smul Q hS n (hc n)
  simp only [measure_lt_seqNumeraire]
  exact tsum_one_sub_le_minRandSampleSize_of_restrict_le hS α
    (fun n ↦ measurableSet_le (measurable_numeraire _ _) measurable_const) hR h

/-- **The numeraires at checkpoints bound the smallest expected number of observations from above**
[EVR26, Note 60, proof of Theorem 1 (B)]. Let `S` be a set of probability measures, `Q` a
probability measure and `d' > 0` a real number below the bipolar rate of `Q` against `S`. There is a
finite `C` such that for all checkpoints `N 0, …, N J` and all levels `α 0, …, α J` and `β`, the
smallest expected number of observations at the level `∑ j ≤ J, α j + β` is at most `N 0`, plus the
sum over `j < J` of `N (j + 1) - N j` times the probability of `seqNumeraire Q S (N j) < (α j)⁻¹`,
plus the integral of `C + log (1 / (β * seqNumeraire Q S (N J))) / d'` over the event
`seqNumeraire Q S (N J) < (α J)⁻¹`, where the logarithm is replaced by `0` if it is negative. The
probabilities and the integral are for i.i.d. observations of law `Q`. By
`minRandSampleSize_le_minSampleSize`, this also bounds `minRandSampleSize`. -/
theorem exists_forall_minSampleSize_sum_add_le (hS : ∀ P ∈ S, IsProbabilityMeasure P) {d' : ℝ}
    (hd' : 0 < d') (hd'd : (d' : EReal) < bipolarRate Q S) :
    ∃ C : ℝ≥0, ∀ (J : ℕ) (N : ℕ → ℕ) (α : ℕ → ℝ≥0∞) (β : ℝ≥0∞),
      minSampleSize Q S (∑ j ∈ Finset.range (J + 1), α j + β) ≤
        N 0 + ∑ j ∈ Finset.range J, ((N (j + 1) - N j : ℕ) : ℝ≥0∞) *
          Measure.infinitePi (fun _ : ℕ ↦ Q) {x | seqNumeraire Q S (N j) x < (α j)⁻¹} +
        ∫⁻ x in {x | seqNumeraire Q S (N J) x < (α J)⁻¹},
          (C + (ENNReal.log (β * seqNumeraire Q S (N J) x)⁻¹).toENNReal * ENNReal.ofReal d'⁻¹)
          ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
  have hS' : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  obtain ⟨C, hC⟩ := exists_forall_minSampleSize_le hS hd' hd'd
  -- the factor `1 / 2` on the level of the last test costs `log 2 / d'` observations
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ≥0∞) = (ENNReal.log 2).toENNReal * ENNReal.ofReal d'⁻¹ :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)⟩
  refine ⟨C + A, fun J N α β ↦ (minSampleSize_sum_add_le hS (N := N) (J := J)
    (fun j _ ↦ isEVar_seqNumeraire Q hS' (N j)) (fun j _ ↦ adapted_seqNumeraire Q S (N j)) α
    β).trans ?_⟩
  gcongr with x
  calc minSampleSize Q S (β * seqNumeraire Q S (N J) x / 2)
  _ ≤ C + (ENNReal.log (β * seqNumeraire Q S (N J) x / 2)⁻¹).toENNReal * ENNReal.ofReal d'⁻¹ :=
    hC _
  _ ≤ C + ((ENNReal.log 2).toENNReal + (ENNReal.log (β * seqNumeraire Q S (N J) x)⁻¹).toENNReal) *
      ENNReal.ofReal d'⁻¹ := by
    gcongr
    rw [ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv, ENNReal.log_mul_add]
    exact EReal.toENNReal_add_le
  _ = _ := by rw [add_mul, ENNReal.coe_add, hA, add_assoc]

end ProbabilityTheory
