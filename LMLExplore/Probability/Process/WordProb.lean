/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Kernel.IonescuTulcea.Traj
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.ProductMeasure
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Process.ChangeOfMeasure
import LMLExplore.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.HasCondDistrib
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivTrim
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Process.StoppedValue

/-!
# The probability of the first letters of a sequence

For a law `P` on the sequences of letters of an alphabet `A`, `ProbabilityTheory.wordProb P n ω` is
the probability of the word `ω 0, …, ω (n - 1)`: the mass under `P` of the sequences that start with
the first `n` letters of `ω`. As a function of the sequence `ω`, it is the likelihood of `P` at the
first `n` observations, and it is measurable for time `n` of the filtration `Filtration.piLT` when
the alphabet is countable.

On a countable alphabet, the ratio `wordProb P n ω / wordProb Q n ω` of these probabilities is the
likelihood ratio of two laws `P` and `Q` at the first `n` letters, and the change of measure from
`Q` to `P` goes through it, for the functions of the first `n` letters and for the functions known
at a stopping time `τ`, on the event `{τ ≠ ⊤}`. It is an inequality,
`𝔼_Q[f P(ω 0, …, ω (n - 1)) / Q(ω 0, …, ω (n - 1))] ≤ 𝔼_P[f]` for `f ≥ 0`, for any two measures,
and an equality if the restriction of `P` to the first `n` letters is absolutely continuous with
respect to that of `Q`, for a finite measure `Q`. This condition is weaker than `P ≪ Q`, which
fails for the laws of two i.i.d. sequences whose letters have different laws.

## Main definitions

* `ProbabilityTheory.wordProb P n ω`: the probability under `P` of the first `n` letters of `ω`.

## Main statements

* `ProbabilityTheory.wordProb_eq_measure_preimage_initSeg`, `ProbabilityTheory.wordProb_eq_map`: it
  is the mass of a cylinder, and the mass of a word under the law of the first `n` letters.
* `ProbabilityTheory.wordProb_smul`, `ProbabilityTheory.wordProb_sum`: the probability of a word
  under a multiple and under a sum of measures, hence under a mixture of countably many laws.
* `ProbabilityTheory.wordProb_infinitePi`: for independent letters it is the product of the
  probabilities of the letters.
* `ProbabilityTheory.HasCondDistrib.wordProb_succ`: under an s-finite measure for which the letter
  `n` has conditional law `κ` given the first `n` letters, for an s-finite kernel `κ`, the
  probability of `n + 1` letters is that of the first `n` letters times that of the last one under
  `κ`.
* `ProbabilityTheory.wordProb_trajMeasureFin`: for letters with given conditional laws, Markov
  kernels, it is the product of the conditional probabilities of the letters.
* `ProbabilityTheory.tsum_wordProb_update`: on a countable alphabet, the probabilities of the words
  of `n + 1` letters that extend a word of `n` letters sum to the probability of that word.
* `ProbabilityTheory.tsum_wordProb_appendSeq`: on a countable alphabet, the probabilities of all the
  words of `n` letters sum to the total mass.
* `ProbabilityTheory.adapted_wordProb`, `ProbabilityTheory.adapted_wordProb_div`,
  `ProbabilityTheory.measurable_wordProb`: on a countable alphabet, the process
  `n ↦ wordProb P n` and the process of the ratios `wordProb P n / wordProb Q n` are adapted to
  `Filtration.piLT`, and `wordProb P n` is measurable.
* `ProbabilityTheory.ae_forall_wordProb_ne_zero`: on a countable alphabet, `wordProb P n ω` is
  positive for every `n`, for `P`-almost every `ω`.
* `ProbabilityTheory.absolutelyContinuous_trim_piLT_iff_wordProb`: on a countable alphabet, `P` is
  absolutely continuous with respect to `Q` on the first `n` letters exactly when the words of `n`
  letters of probability `0` under `Q` have probability `0` under `P`.
* `ProbabilityTheory.rnDeriv_trim_piLT_ae_eq_wordProb_div`: for finite measures on a countable
  alphabet, the ratio `wordProb P n ω / wordProb Q n ω` is the Radon–Nikodym derivative of the
  restrictions of `P` and `Q` to the first `n` letters.
* `ProbabilityTheory.lintegral_mul_wordProb_div_le`,
  `ProbabilityTheory.lintegral_mul_wordProb_div_eq`: the change of measure at a fixed time, as an
  inequality and as an equality.
* `ProbabilityTheory.setLIntegral_mul_stoppedValue_wordProb_div_le`,
  `ProbabilityTheory.setLIntegral_mul_stoppedValue_wordProb_div_eq`: the change of measure at a
  stopping time, as an inequality and as an equality.
* `ProbabilityTheory.setLIntegral_inv_stoppedValue_wordProb_div_le`: for a finite measure `Q`, the
  mean under `Q` of the inverse of the ratio `wordProb Q n / wordProb P n` at a stopping time `τ`,
  on `{τ ≠ ⊤}`, is at most `P {τ ≠ ⊤}`.

## Implementation notes

The definition, its first properties and the inequalities `lintegral_mul_wordProb_div_le` and
`setLIntegral_mul_stoppedValue_wordProb_div_le` are adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/WordProb.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`. The inequality `setLIntegral_inv_stoppedValue_wordProb_div_le` is adapted from
`setLIntegral_ratio_le` in `EValuesResearch/Results/DependentNulls/Lemmas.lean` at the same commit,
which is for a law `P` chosen among finitely many. The probability of a word under
`Kernel.trajMeasureFin` is adapted from `EValuesResearch/Results/DependentNulls/Universal.lean` at
the same commit.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A]

/-- The **probability of the first `n` letters** of the sequence `ω` under the law `P`: the mass of
the sequences that start with these letters. -/
noncomputable def wordProb (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) : ℝ≥0∞ :=
  P {η | ∀ i < n, η i = ω i}

/-- Unfolding lemma for `wordProb`. -/
lemma wordProb_def (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    wordProb P n ω = P {η | ∀ i < n, η i = ω i} := (rfl)

/-- The probability of the first `n` letters of `ω` is the mass of the cylinder of the sequences
with the same first `n` letters. -/
lemma wordProb_eq_measure_preimage_initSeg (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    wordProb P n ω = P (initSeg n ⁻¹' {initSeg n ω}) := by
  rw [wordProb_def]
  congr 1
  ext η
  simp [funext_iff, Fin.forall_iff]

/-- The probability of the first `n` letters of `ω` is the mass of the word `initSeg n ω` under the
law of the first `n` letters. -/
lemma wordProb_eq_map [MeasurableSingletonClass A] (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    wordProb P n ω = P.map (initSeg n) {initSeg n ω} := by
  rw [Measure.map_apply (measurable_initSeg n) (measurableSet_singleton _),
    wordProb_eq_measure_preimage_initSeg]

/-- The probability of the empty word is the total mass, which is `1` for a probability measure. -/
@[simp]
lemma wordProb_zero (P : Measure (ℕ → A)) (ω : ℕ → A) : wordProb P 0 ω = P univ := by
  simp [wordProb_def]

/-- The probability of the first letter of `ω` is its mass under the law of the first letter. -/
lemma wordProb_one [MeasurableSingletonClass A] (P : Measure (ℕ → A)) (ω : ℕ → A) :
    wordProb P 1 ω = P.map (fun η ↦ η 0) {ω 0} := by
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _), wordProb_def]
  simp [preimage]

/-- A longer word has a smaller probability. -/
lemma antitone_wordProb (P : Measure (ℕ → A)) (ω : ℕ → A) : Antitone fun n ↦ wordProb P n ω :=
  fun _ _ hmn ↦ measure_mono fun _ hη i hi ↦ hη i (hi.trans_le hmn)

/-- The probability of a word is at most the total mass of the measure. -/
lemma wordProb_le_measure_univ (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    wordProb P n ω ≤ P univ :=
  measure_mono (subset_univ _)

/-- Under a probability measure, or the zero measure, the probability of a word is at most `1`. -/
lemma wordProb_le_one (P : Measure (ℕ → A)) [IsZeroOrProbabilityMeasure P] (n : ℕ) (ω : ℕ → A) :
    wordProb P n ω ≤ 1 :=
  prob_le_one

/-- Under a finite measure, the mass of a word is finite. -/
lemma wordProb_ne_top (P : Measure (ℕ → A)) [IsFiniteMeasure P] (n : ℕ) (ω : ℕ → A) :
    wordProb P n ω ≠ ∞ :=
  measure_ne_top _ _

/-- Multiplying a measure by a constant multiplies the probabilities of the words. -/
@[simp]
lemma wordProb_smul (c : ℝ≥0∞) (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    wordProb (c • P) n ω = c * wordProb P n ω := by
  simp [wordProb_def]

/-- The probability of a word under a sum of measures is the sum of its probabilities. -/
lemma wordProb_sum [MeasurableSingletonClass A] {ι : Type*} (P : ι → Measure (ℕ → A)) (n : ℕ)
    (ω : ℕ → A) : wordProb (Measure.sum P) n ω = ∑' i, wordProb (P i) n ω := by
  simp_rw [wordProb_eq_measure_preimage_initSeg]
  exact Measure.sum_apply _ (measurable_initSeg n (measurableSet_singleton _))

/-- The probability of the first `n` letters of a sequence only depends on these letters. -/
lemma dependsOn_wordProb (P : Measure (ℕ → A)) (n : ℕ) : DependsOn (wordProb P n) (Iio n) := by
  intro ω ω' h
  rw [wordProb_eq_measure_preimage_initSeg, wordProb_eq_measure_preimage_initSeg,
    dependsOn_initSeg n h]

/-- **Independent letters.** If the letters are independent, the letter `i` with law `μ i`, the
probability of a word is the product of the probabilities of its letters. For an i.i.d. sequence,
`μ` is constant. -/
lemma wordProb_infinitePi [MeasurableSingletonClass A] (μ : ℕ → Measure A)
    [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) (ω : ℕ → A) :
    wordProb (Measure.infinitePi μ) n ω = ∏ i ∈ Finset.range n, μ i {ω i} := by
  rw [wordProb_eq_measure_preimage_initSeg, infinitePi_initSeg_preimage_singleton,
    ← Fin.prod_univ_eq_prod_range fun i ↦ μ i {ω i}]
  simp only [initSeg_apply]

/-- **The probability of the next letter.** If the letter `n` has conditional law `κ` given the
first `n` letters, for an s-finite kernel `κ` and under an s-finite measure `P`, then the
probability of the first `n + 1` letters of `ω` is the probability of the first `n` letters times
the probability of the letter `ω n` under `κ` at these letters. -/
lemma HasCondDistrib.wordProb_succ [MeasurableSingletonClass A] {P : Measure (ℕ → A)} [SFinite P]
    {n : ℕ} {κ : Kernel (Fin n → A) A} [IsSFiniteKernel κ]
    (h : HasCondDistrib (fun ω ↦ ω n) (initSeg n) κ P) (ω : ℕ → A) :
    wordProb P (n + 1) ω = wordProb P n ω * κ (initSeg n ω) {ω n} := by
  rw [wordProb_eq_measure_preimage_initSeg, wordProb_eq_measure_preimage_initSeg, initSeg_succ,
    initSeg_succ_preimage_singleton_snoc]
  exact h.measure_inter_preimage_eq_mul_of_eqOn_const (measurableSet_singleton _) (by simp)
    (measurableSet_singleton _)

/-- **Letters with given conditional laws.** Under LML's law `Kernel.trajMeasureFin κ`, for which
the letter `t` has the conditional law `κ t` given the first `t` letters, the probability of a word
is the product of the conditional probabilities of its letters. -/
lemma wordProb_trajMeasureFin [MeasurableSingletonClass A] (κ : (n : ℕ) → Kernel (Fin n → A) A)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) (ω : ℕ → A) :
    wordProb (Kernel.trajMeasureFin (X := fun _ ↦ A) κ) n ω =
      ∏ t ∈ Finset.range n, κ t (initSeg t ω) {ω t} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_cond := Kernel.hasCondDistrib_trajMeasureFin (X := fun _ ↦ A) (κ' := κ) n
    rw [← initSeg_def] at h_cond
    rw [h_cond.wordProb_succ, ih, Finset.prod_range_succ]

variable [Countable A] [MeasurableSingletonClass A]

/-- **The sum over the next letter.** The probabilities of the words made of the first `n` letters
of `ω` and of a letter `a`, summed over `a`, give the probability of the first `n` letters of
`ω`. -/
lemma tsum_wordProb_update (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    ∑' a, wordProb P (n + 1) (Function.update ω n a) = wordProb P n ω := by
  have h_snoc (a : A) : initSeg (n + 1) (Function.update ω n a) = Fin.snoc (initSeg n ω) a := by
    rw [initSeg_succ, Function.update_self,
      dependsOn_initSeg n fun i (hi : i < n) ↦ Function.update_of_ne hi.ne a ω]
  -- the cylinder of the first `n` letters splits according to the letter of index `n`
  have h_univ : ⋃ a, (fun η : ℕ → A ↦ η n) ⁻¹' {a} = univ := by
    ext η
    simp
  simp_rw [wordProb_eq_measure_preimage_initSeg, h_snoc, initSeg_succ_preimage_singleton_snoc]
  rw [← measure_iUnion
    (fun a b hab ↦ ((pairwise_disjoint_fiber _) hab).mono inter_subset_right inter_subset_right)
    fun a ↦ (measurable_initSeg n (measurableSet_singleton _)).inter
      (measurable_pi_apply n (measurableSet_singleton a)), ← inter_iUnion, h_univ, inter_univ]

/-- **The sum over all the words.** The probabilities of all the words of `n` letters, each read off
a sequence `appendSeq u η` that starts with the word `u`, sum to the total mass. -/
lemma tsum_wordProb_appendSeq (P : Measure (ℕ → A)) (n : ℕ) (η : ℕ → A) :
    ∑' u : Fin n → A, wordProb P n (appendSeq u η) = P univ := by
  have h := (P.map (initSeg n)).tsum_measure_singleton
  simpa [wordProb_eq_map, Measure.map_apply (measurable_initSeg n)] using h

/-- The process of the probabilities of the first letters is adapted to `Filtration.piLT`: the
probability of the first `n` letters is measurable at time `n`. -/
lemma adapted_wordProb (P : Measure (ℕ → A)) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) (wordProb P) :=
  fun n ↦ Filtration.measurable_piLT_of_dependsOn_of_countable (dependsOn_wordProb P n)

/-- The process of the ratios of the probabilities of the first letters under two measures is
adapted to `Filtration.piLT`. -/
lemma adapted_wordProb_div (P Q : Measure (ℕ → A)) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) fun n ω ↦ wordProb P n ω / wordProb Q n ω :=
  fun n ↦ (adapted_wordProb P n).div (adapted_wordProb Q n)

/-- The probability of the first `n` letters is a measurable function of the sequence. -/
@[fun_prop]
lemma measurable_wordProb (P : Measure (ℕ → A)) (n : ℕ) : Measurable (wordProb P n) :=
  (adapted_wordProb P n).mono (Filtration.piLT.le n) le_rfl

/-- For `P`-almost every sequence, the first `n` letters have positive probability under `P` for
every `n`. -/
lemma ae_forall_wordProb_ne_zero (P : Measure (ℕ → A)) : ∀ᵐ ω ∂P, ∀ n, wordProb P n ω ≠ 0 := by
  refine ae_all_iff.2 fun n ↦ ?_
  simp_rw [wordProb_eq_map]
  exact ae_of_ae_map (measurable_initSeg n).aemeasurable (ae_iff_of_countable.2 fun _ hw ↦ hw)

/-! ### Change of measure -/

variable {P Q : Measure (ℕ → A)} {n : ℕ}

/-- On the first `n` letters, that is on time `n` of `Filtration.piLT`, `P` is absolutely continuous
with respect to `Q` exactly when the words of `n` letters of probability `0` under `Q` have
probability `0` under `P`. -/
lemma absolutelyContinuous_trim_piLT_iff_wordProb :
    P.trim (Filtration.piLT.le n) ≪ Q.trim (Filtration.piLT.le n) ↔
      ∀ ω, wordProb Q n ω = 0 → wordProb P n ω = 0 := by
  refine ⟨fun h ω hω ↦ ?_, fun h ↦ .mk fun s hs hQs ↦ ?_⟩
  · rw [wordProb_eq_map] at hω ⊢
    exact Filtration.absolutelyContinuous_trim_piLT_iff_map_initSeg.1 h hω
  · -- an event of the first `n` letters contains the cylinders of its points
    rw [trim_measurableSet_eq _ hs] at hQs ⊢
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_forall_wordProb_ne_zero P] with ω hω hωs
    refine hω n (h ω ?_)
    rw [wordProb_def]
    exact measure_mono_null (fun η hη ↦ (hs.dependsOn_of_piLT hη).2 hωs) hQs

/-- **The likelihood ratio on the first `n` letters.** For finite measures `P` and `Q`, the ratio of
the probabilities of the first `n` letters is the Radon–Nikodym derivative of the restrictions of
`P` and `Q` to the first `n` letters, time `n` of `Filtration.piLT`. No absolute continuity is
assumed. -/
lemma rnDeriv_trim_piLT_ae_eq_wordProb_div (P Q : Measure (ℕ → A)) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (n : ℕ) :
    (P.trim (Filtration.piLT.le n)).rnDeriv (Q.trim (Filtration.piLT.le n)) =ᵐ[Q]
      fun ω ↦ wordProb P n ω / wordProb Q n ω := by
  have h := rnDeriv_map_comp_ae_eq_rnDeriv_trim (μ := P) (ν := Q) (measurable_initSeg n)
  -- the σ-algebra at time `n` is generated by `initSeg n`; the rewrite is `rw!` because the proof
  -- `piLT.le n` in the goal depends on this σ-algebra
  rw! [← Filtration.piLT_eq_comap_initSeg] at h
  filter_upwards [h, ae_forall_wordProb_ne_zero Q] with ω hω hω0
  have hω0 := hω0 n
  rw [wordProb_eq_map] at hω0
  rw [← hω, wordProb_eq_map, wordProb_eq_map,
    Measure.rnDeriv_eq_measure_singleton_div hω0 (measure_ne_top _ _)]

/-- An event `s` of the first `n` letters is given by a set `t` of words. The mass of `s` under the
measure whose density with respect to `Q` is the ratio of the probabilities of the first `n` letters
under `P` and `Q` is the mass of `t` under the measure on words with density the ratio of the masses
of the words, and the mass of `s` under `P` is the mass of `t` under the law of the first `n`
letters. -/
private lemma exists_trim_withDensity_wordProb_div_apply_eq (P Q : Measure (ℕ → A))
    {s : Set (ℕ → A)} (hs : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ A) n] s) :
    ∃ t : Set (Fin n → A),
      (Q.withDensity fun ω ↦ wordProb P n ω / wordProb Q n ω).trim (Filtration.piLT.le n) s =
        (Q.map (initSeg n)).withDensity
          (fun w ↦ P.map (initSeg n) {w} / Q.map (initSeg n) {w}) t ∧
      P.trim (Filtration.piLT.le n) s = P.map (initSeg n) t := by
  rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs]
  rw [Filtration.piLT_eq_comap_initSeg] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  refine ⟨t, ?_, (Measure.map_apply (measurable_initSeg n) ht).symm⟩
  rw [withDensity_apply _ (measurable_initSeg n ht), withDensity_apply _ ht,
    setLIntegral_map ht .of_discrete (measurable_initSeg n)]
  simp_rw [wordProb_eq_map]

/-- On the first `n` letters, the measure whose density with respect to `Q` is the ratio of the
probabilities of the first `n` letters under `P` and `Q` is at most `P`. This holds for any two
measures. -/
theorem trim_withDensity_wordProb_div_le (P Q : Measure (ℕ → A)) (n : ℕ) :
    (Q.withDensity fun ω ↦ wordProb P n ω / wordProb Q n ω).trim (Filtration.piLT.le n) ≤
      P.trim (Filtration.piLT.le n) := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  obtain ⟨t, h_ratio, h_P⟩ := exists_trim_withDensity_wordProb_div_apply_eq P Q hs
  rw [h_ratio, h_P]
  exact Measure.withDensity_measure_singleton_div_le _ _ t

/-- On the first `n` letters, if `P` is absolutely continuous with respect to the finite measure
`Q`, then its density is the ratio of the probabilities of the first `n` letters under `P` and
`Q`. -/
theorem trim_withDensity_wordProb_div_eq [IsFiniteMeasure Q]
    (hPQ : P.trim (Filtration.piLT.le n) ≪ Q.trim (Filtration.piLT.le n)) :
    (Q.withDensity fun ω ↦ wordProb P n ω / wordProb Q n ω).trim (Filtration.piLT.le n) =
      P.trim (Filtration.piLT.le n) := by
  refine @Measure.ext _ (Filtration.piLT n) _ _ fun s hs ↦ ?_
  obtain ⟨t, h_ratio, h_P⟩ := exists_trim_withDensity_wordProb_div_apply_eq P Q hs
  rw [h_ratio, h_P, Measure.withDensity_measure_singleton_div_eq
    (Filtration.absolutelyContinuous_trim_piLT_iff_map_initSeg.1 hPQ) fun _ ↦ measure_ne_top _ _]

/-- **Change of measure at a fixed time, without absolute continuity.** For any two measures `P` and
`Q` and a function `f ≥ 0` of the first `n` letters, the integral under `Q` of `f` times the ratio
of the probabilities of the first `n` letters under `P` and `Q` is at most the integral of `f`
under `P`. -/
theorem lintegral_mul_wordProb_div_le (P Q : Measure (ℕ → A)) {f : (ℕ → A) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ A) n] f) :
    ∫⁻ ω, f ω * (wordProb P n ω / wordProb Q n ω) ∂Q ≤ ∫⁻ ω, f ω ∂P :=
  lintegral_mul_le_lintegral_of_trim_withDensity_le (Filtration.piLT.le n) (by fun_prop)
    (trim_withDensity_wordProb_div_le P Q n) hf

/-- **Change of measure at a fixed time.** If on the first `n` letters `P` is absolutely continuous
with respect to the finite measure `Q`, then for a function `f ≥ 0` of the first `n` letters, the
integral under `Q` of `f` times the ratio of the probabilities of the first `n` letters under `P`
and `Q` is the integral of `f` under `P`. -/
theorem lintegral_mul_wordProb_div_eq [IsFiniteMeasure Q]
    (hPQ : P.trim (Filtration.piLT.le n) ≪ Q.trim (Filtration.piLT.le n))
    {f : (ℕ → A) → ℝ≥0∞} (hf : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ A) n] f) :
    ∫⁻ ω, f ω * (wordProb P n ω / wordProb Q n ω) ∂Q = ∫⁻ ω, f ω ∂P :=
  lintegral_mul_eq_lintegral_of_trim_withDensity_eq (Filtration.piLT.le n) (by fun_prop)
    (trim_withDensity_wordProb_div_eq hPQ) hf

variable {τ : (ℕ → A) → WithTop ℕ} {f : (ℕ → A) → ℝ≥0∞}

/-- The ratio of the probabilities of the first letters under two measures, read at a stopping time,
is measurable. -/
private lemma measurable_stoppedValue_wordProb_div (P Q : Measure (ℕ → A))
    (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ A)) τ) :
    Measurable (stoppedValue (fun n ω ↦ wordProb P n ω / wordProb Q n ω) τ) :=
  ((adapted_wordProb_div P Q).measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl

/-- **Change of measure at a stopping time, without absolute continuity.** Let `P` and `Q` be any
two measures, `τ` a stopping time of `Filtration.piLT` and `f ≥ 0` a function that is measurable for
the σ-algebra of `τ`, such as the value at `τ` of an adapted process. On the event `{τ ≠ ⊤}`, the
integral under `Q` of `f` times the ratio of the probabilities of the first `τ` letters under `P`
and `Q` is at most the integral of `f` under `P`. -/
theorem setLIntegral_mul_stoppedValue_wordProb_div_le (P Q : Measure (ℕ → A))
    (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ A)) τ)
    (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω * stoppedValue (fun n ω ↦ wordProb P n ω / wordProb Q n ω) τ ω ∂Q ≤
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂P :=
  lintegral_mul_le_lintegral_of_trim_withDensity_le hτ.measurableSpace_le
    (measurable_stoppedValue_wordProb_div P Q hτ).aemeasurable
    (hτ.trim_withDensity_stoppedValue_le fun n ↦ trim_withDensity_wordProb_div_le P Q n) hf

/-- **The inverse of a likelihood ratio at a stopping time.** Let `P` be a measure, `Q` a finite
measure and `τ` a stopping time of `Filtration.piLT`. On the event `{τ ≠ ⊤}`, the integral under `Q`
of the inverse of the ratio of the probabilities of the first `τ` letters under `Q` and `P` is at
most the mass under `P` of this event. -/
theorem setLIntegral_inv_stoppedValue_wordProb_div_le (P Q : Measure (ℕ → A)) [IsFiniteMeasure Q]
    (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ A)) τ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, (stoppedValue (fun n ω ↦ wordProb Q n ω / wordProb P n ω) τ ω)⁻¹ ∂Q ≤
      P {ω | τ ω ≠ ⊤} := by
  have h := setLIntegral_mul_stoppedValue_wordProb_div_le P Q hτ (f := fun _ ↦ 1) measurable_const
  simp only [one_mul, setLIntegral_one] at h
  refine le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_)) h
  filter_upwards [ae_forall_wordProb_ne_zero Q] with ω hω
  exact (ENNReal.inv_div (.inr (wordProb_ne_top Q _ ω)) (.inr (hω _))).le

/-- **Change of measure at a stopping time.** Let `Q` be a finite measure and `P` a measure that,
for every `n`, is absolutely continuous with respect to `Q` on the first `n` letters. Let `τ` be a
stopping time of `Filtration.piLT` and `f ≥ 0` a function that is measurable for the σ-algebra of
`τ`, such as the value at `τ` of an adapted process. On the event `{τ ≠ ⊤}`, the integral under `Q`
of `f` times the ratio of the probabilities of the first `τ` letters under `P` and `Q` is the
integral of `f` under `P`. -/
theorem setLIntegral_mul_stoppedValue_wordProb_div_eq [IsFiniteMeasure Q]
    (hPQ : ∀ n, P.trim (Filtration.piLT.le n) ≪ Q.trim (Filtration.piLT.le n))
    (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ A)) τ)
    (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω * stoppedValue (fun n ω ↦ wordProb P n ω / wordProb Q n ω) τ ω ∂Q =
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂P :=
  lintegral_mul_eq_lintegral_of_trim_withDensity_eq hτ.measurableSpace_le
    (measurable_stoppedValue_wordProb_div P Q hτ).aemeasurable
    (hτ.trim_withDensity_stoppedValue_eq fun n ↦ trim_withDensity_wordProb_div_eq (hPQ n)) hf

end ProbabilityTheory
