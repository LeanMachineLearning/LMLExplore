/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Stein
public import LMLExplore.Probability.MarkovChain.PathRate
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.SequenceNull.LikelihoodRatio
import LMLExplore.EValues.SequenceNull.Markov.Rate

/-!
# The exponent of the size of the tests of a null of Markov laws, for a Markov alternative

The observations are the letters of a sequence in a finite set `A`. The null is the set of the laws
of the Markov chains with initial measures `μ i` and transition kernels `κ i`, for `i` in any type.
The alternative `Q` is the law of a Markov chain with initial measure `ν` and transition kernel `η`,
with any communicating classes and any period. The largest rate of the evidence against the null is
the random variable `𝐝 = η.markovPathRate μ κ`, which depends on the class in which the path ends.

A test of the first `n` letters rejects on an event of time `n` of `Filtration.piLT`. The tests
whose size is at most `exp (-n r)` almost surely reject only finitely often where `𝐝 < r`, and the
tests that reject when the likelihood ratio of `Q` to the null is at least `exp (n r)`, whose size
is at most `exp (-n r)`
(`ProbabilityTheory.measure_ofReal_exp_le_wordProb_div_maxWordProb_le`), almost surely reject for
all large `n` where `𝐝 > r`. So the exponent of the smallest size of a test depends on its power:
at the power `β`, it is the largest `r` for which `Q {𝐝 ≥ r} ≥ β`, if `Q {𝐝 ≥ r} > β` for this `r`.
For i.i.d. observations and an i.i.d. null, on the contrary, the exponent is the same for all the
powers in `(0, 1)` (`ProbabilityTheory.tendsto_neg_log_minTestSize_div_bipolarRate`).

## Main statements

* `ProbabilityTheory.ae_eventually_notMem_of_markovPathRate_lt`: for finite `ν` and `μ i`, if the
  events `C n` of the first `n` letters eventually have probability at most `exp (-n r)` under all
  the laws of the null, then almost surely, if `𝐝 < r`, they occur finitely often.
* `ProbabilityTheory.ae_eventually_ofReal_exp_le_wordProb_div_maxWordProb`: for a finite `ν` and
  `μ i` of mass at most `1`, almost surely, for every real `r < 𝐝`, the likelihood ratio of the
  first `n` letters is at least `exp (n r)` for all large `n`.
* `ProbabilityTheory.le_liminf_neg_log_minTestSize_markovChainLaw_div`: for a probability measure
  `ν` and `μ i` of mass at most `1`, the smallest size `α*_n(β)` of a test of the first `n` letters
  with power at least `β` has `r ≤ liminf -(1/n) log α*_n(β)` if `β < Q {r ≤ 𝐝}`.
* `ProbabilityTheory.limsup_neg_log_minTestSize_markovChainLaw_div_le`: for finite `ν` and `μ i`, it
  has `limsup -(1/n) log α*_n(β) ≤ r` if `Q {s ≤ 𝐝} < β` for every `s > r`.
* `ProbabilityTheory.tendsto_neg_log_minTestSize_markovChainLaw_div`: under the hypotheses of both
  bounds, `-(1/n) log α*_n(β) → r`.

## Implementation notes

The statements about test sizes are the cases of Markov laws of
`ProbabilityTheory.le_liminf_neg_log_minTestSize_map_initSeg_div` and
`ProbabilityTheory.limsup_neg_log_minTestSize_map_initSeg_div_le`, which hold for any null and any
alternative. Their hypotheses describe the exponent `r` without a definition for the largest `r`
such that `Q {𝐝 ≥ r} ≥ β`.

The file is adapted from `EValuesResearch/Results/DependentNulls/Markov.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62, Theorem 1.
-/

public section

open ExpGrowth Filter MeasureTheory TauCeti.Probability Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {A ι : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
  (ν : Measure A) (η : Kernel A A) [IsMarkovKernel η] {μ : ι → Measure A} {κ : ι → Kernel A A}
  [∀ i, IsMarkovKernel (κ i)]

/-! ### Almost sure behaviour of the tests -/

/-- **Events of an exponentially small size occur finitely often where the rate is smaller.** Let
`Q` be the law of a Markov chain on a finite set, with a finite initial measure `ν` and transition
kernel `η`, and let the null be any set of Markov laws, with finite initial measures `μ i` and
transition kernels `κ i`. Let `r` be a real, and let `C n` be an event of the first `n` letters, for
every `n`, that has probability at most `exp (-n r)` under all the laws of the null, for all large
`n`. Then, almost surely under `Q`, if the rate `η.markovPathRate μ κ` along the path is less than
`r`, the path is outside `C n` for all large `n`. -/
theorem ae_eventually_notMem_of_markovPathRate_lt [IsFiniteMeasure ν] [∀ i, IsFiniteMeasure (μ i)]
    {C : ℕ → Set (ℕ → A)} (hC : ∀ n, MeasurableSet[Filtration.piLT n] (C n)) {r : ℝ}
    (hCr : ∀ᶠ n : ℕ in atTop, ∀ i,
      markovChainLaw (μ i) (κ i) (C n) ≤ ENNReal.ofReal (Real.exp (-(n * r)))) :
    ∀ᵐ ω ∂markovChainLaw ν η, (η.markovPathRate μ κ ω : EReal) < r → ∀ᶠ n in atTop, ω ∉ C n := by
  have hr : (r : EReal) ≤ -expGrowthSup fun n ↦
      ⨆ P ∈ Set.range fun i ↦ markovChainLaw (μ i) (κ i), P (C n) := by
    refine EReal.le_neg_of_le_neg (expGrowthSup_le_iff_forall_real.2 fun s hs ↦ ?_)
    filter_upwards [hCr] with n hn
    refine iSup₂_le (Set.forall_mem_range.2 fun i ↦ (hn i).trans ?_)
    rw [← mul_neg]
    gcongr
    exact_mod_cast hs.le
  exact (ae_eventually_notMem_of_lt_neg_expGrowthSup
    (fun _ hM hMN ↦ ae_expGrowthSup_le_markovPathRate ν η hM hMN) hC).mono
      fun ω hω hlt ↦ hω (hlt.trans_le hr)

/-- **The likelihood ratio tests eventually always reject where the rate is larger.** Let `Q` be the
law of a Markov chain on a finite set, with a finite initial measure `ν` and transition kernel `η`,
and let the null be any set of Markov laws, with initial measures `μ i` of mass at most `1` and
transition kernels `κ i`. Almost surely under `Q`, for every real `r` smaller than the rate
`η.markovPathRate μ κ` along the path, the ratio of the probability of the first `n` letters under
`Q` to the supremum of their probabilities under the null is at least `exp (n r)` for all large
`n`. -/
theorem ae_eventually_ofReal_exp_le_wordProb_div_maxWordProb [IsFiniteMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    ∀ᵐ ω ∂markovChainLaw ν η, ∀ r : ℝ, (r : EReal) < η.markovPathRate μ κ ω →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (n * r)) ≤ wordProb (markovChainLaw ν η) n ω /
        maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n ω := by
  filter_upwards [ae_tendsto_log_wordProb_div_maxWordProb_markovChainLaw ν η hμ κ] with ω hω
  exact (tendsto_log_div_iff.1 hω).1

/-! ### The smallest size of a test -/

/-- **Tests of a null of Markov laws, achievability.** Let `Q` be the law of a Markov chain on a
finite set, with an initial probability measure `ν` and transition kernel `η`, and let the null be
any set of Markov laws, with initial measures `μ i` of mass at most `1` and transition kernels
`κ i`. If the rate `η.markovPathRate μ κ` is at least `r` with a probability larger than `β` under
`Q`, then the smallest size `α*_n(β)` of a test of the first `n` letters with power at least `β`
satisfies `r ≤ liminf -(1/n) log α*_n(β)`. -/
theorem le_liminf_neg_log_minTestSize_markovChainLaw_div [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) {β r : ℝ≥0∞}
    (hβ : β < markovChainLaw ν η {ω | r ≤ η.markovPathRate μ κ ω}) :
    r ≤ liminf (fun n : ℕ ↦ -ENNReal.log (minTestSize ((markovChainLaw ν η).map (initSeg n))
      (mapNull (initSeg n) (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) β) / (n : EReal))
        atTop := by
  have hE := isEProcess_wordProb_div_maxWordProb (Q := markovChainLaw ν η) (by simp)
    (Set.range fun i ↦ markovChainLaw (μ i) (κ i))
  refine le_liminf_neg_log_minTestSize_map_initSeg_div hE.adapted hE.isEVar
    (hβ.trans_le (measure_mono_ae ?_))
  filter_upwards [ae_tendsto_log_wordProb_div_maxWordProb_markovChainLaw ν η hμ κ] with ω hω hr
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 hr).trans (tendsto_log_div_iff_expGrowth.1 hω).1

/-- **Tests of a null of Markov laws, strong converse.** Let `Q` be the law of a Markov chain on a
finite set, with a finite initial measure `ν` and transition kernel `η`, and let the null be any set
of Markov laws, with finite initial measures `μ i` and transition kernels `κ i`. If, for every
`s > r`, the rate `η.markovPathRate μ κ` is at least `s` with a probability less than `β` under `Q`,
then the smallest size `α*_n(β)` of a test of the first `n` letters with power at least `β`
satisfies `limsup -(1/n) log α*_n(β) ≤ r`. -/
theorem limsup_neg_log_minTestSize_markovChainLaw_div_le [IsFiniteMeasure ν]
    [∀ i, IsFiniteMeasure (μ i)] {β r : ℝ≥0∞}
    (hr : ∀ s, r < s → markovChainLaw ν η {ω | s ≤ η.markovPathRate μ κ ω} < β) :
    limsup (fun n : ℕ ↦ -ENNReal.log (minTestSize ((markovChainLaw ν η).map (initSeg n))
      (mapNull (initSeg n) (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) β) / (n : EReal))
        atTop ≤ r := by
  refine limsup_neg_log_minTestSize_map_initSeg_div_le
    (fun _ hM hMN ↦ ae_expGrowthSup_le_markovPathRate ν η hM hMN) fun c hc ↦ ?_
  lift c to ℝ≥0∞ using (EReal.coe_ennreal_nonneg r).trans hc.le
  simpa only [EReal.coe_ennreal_le_coe_ennreal_iff] using
    hr c (EReal.coe_ennreal_lt_coe_ennreal_iff.1 hc)

/-- **The exponent of the size of the tests of a null of Markov laws depends on the power.** Let `Q`
be the law of a Markov chain on a finite set, with an initial probability measure `ν` and transition
kernel `η`, and let the null be any set of Markov laws, with initial measures `μ i` of mass at most
`1` and transition kernels `κ i`. Let `r` be the largest number such that the rate
`𝐝 = η.markovPathRate μ κ` is at least `r` with probability at least `β` under `Q`, and suppose that
this probability is larger than `β`: `Q {𝐝 ≥ r} > β`, and `Q {𝐝 ≥ s} < β` for every `s > r`. Then
the smallest size `α*_n(β)` of a test of the first `n` letters with power at least `β` has
`-(1/n) log α*_n(β) → r`, also when `r` is infinite. -/
theorem tendsto_neg_log_minTestSize_markovChainLaw_div [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) {β r : ℝ≥0∞}
    (hβ : β < markovChainLaw ν η {ω | r ≤ η.markovPathRate μ κ ω})
    (hr : ∀ s, r < s → markovChainLaw ν η {ω | s ≤ η.markovPathRate μ κ ω} < β) :
    Tendsto (fun n : ℕ ↦ -ENNReal.log (minTestSize ((markovChainLaw ν η).map (initSeg n))
      (mapNull (initSeg n) (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) β) / (n : EReal))
        atTop (𝓝 r) := by
  have hfin (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_neg_log_minTestSize_markovChainLaw_div ν η hμ hβ)
    (limsup_neg_log_minTestSize_markovChainLaw_div_le ν η hr)

end ProbabilityTheory
