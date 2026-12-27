/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.Probability.ProductMeasure.SingleVisit

import LMLExplore.Analysis.SpecificLimits.Normed
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.Order.Filter.AtTopBot.Basic

/-!
# Rare letters and small atoms: the laws of a null

Let `Q` be the alternative, a probability measure on any measurable space whose singletons are
measurable, and let `P` be a probability measure at least `c • Q`. Let `a i` be letters, which are
rare under `Q`, and let `b i` be letters that `Q` does not charge. For a letter `u`, the law
`rareLetterLaw P (a i) (b i) u` is `P` in which the mass of `a i` is moved to `b i`, and the mass of
`b i` to `u`. If `a i` is neither `b i` nor `u`, this law never shows the letter `a i`. If `P` gives
mass zero to `u`, and `b i ≠ u`, the mass of its atom at `u` is that of `b i` under `P`. The null
`rareLetterNull P a b Y` is formed by `P` and by these laws, for all `i` and all `u` in a set `Y`.
It is the null of an example of [EVR26, e-values atlas], which compares the test martingales with
the e-processes.

In the first two results below, `a i ≠ b i` for all `i`, and `K` is a set of indices such that
`a i ∉ Y` for `i ∈ K`.

* **One test for all the null laws but some.** A law of the null never shows one of the letters
  `a i`, `i ∈ K`, or it gives to every measurable set that contains `Y` and the letters `a i` and
  `b i` for `i ∉ K` the same mass as `P`.
* **Words without repeated letters.** Let `D` be a measurable set that contains no `b i`, `i ∉ K`,
  and let `P` give mass zero to the letters of `Y`. A law of the null never shows one of the letters
  `a i`, `i ∈ K`, or its i.i.d. sequences have their first `t` letters in `D`, and show no letter of
  `Y` twice among them, with probability at most `P D ^ t + t * (m * P D ^ (t - 1))`, for `m` at
  least the masses `P {b i}`, `i ∉ K`.
* **A random atom.** Let `a ≠ b` be letters such that `Q` does not charge `b`, and let `Q` give mass
  zero to the letters of a measurable set `Y`. Let `u` be drawn from `Q` on `Y`. The mixture over
  `u` of the i.i.d. laws of the `rareLetterLaw P a b u`, on the events that `u` is seen at the time
  `s` and at no other time before `t`, is at least `P {b} * c ^ (t - 1)` times the i.i.d. law of
  `Q` on the event that the letter `s` is in `Y` and that the other letters before `t` are not
  `a`, for the events of the first `t` letters.

The last result, `exists_rareLetter_times`, chooses times `T j` and the masses of the rare letters
one after the other, such that for `i < j` and `t ≥ T j`, `t` times the probability that the letter
`a i` is absent from `t` independent letters is as small as wanted.

## Main definitions

* `ProbabilityTheory.rareLetterLaw P a b u`: the law `P` in which the mass of `a` is moved to `b`,
  and the mass of `b` to `u`.
* `ProbabilityTheory.rareLetterNull P a b Y`: the null of `P` and of the laws
  `rareLetterLaw P (a i) (b i) u` for all `i` and all `u ∈ Y`.

## Main statements

* `ProbabilityTheory.isProbabilityMeasure_of_mem_rareLetterNull`: if `P` is a probability measure
  and `a i ≠ b i` for all `i`, then the members of the null are probability measures.
* `ProbabilityTheory.klInf_rareLetterNull_le`: if `c • Q ≤ P` for a probability measure `Q` and a
  finite measure `P`, then the smallest relative entropy from `Q` to the null is at most
  `log (1 / c)`.
* `ProbabilityTheory.measure_eq_or_exists_of_mem_rareLetterNull`: the sets to which the laws of the
  null give the same mass as `P`.
* `ProbabilityTheory.infinitePi_le_or_exists_of_mem_rareLetterNull`: the words without repeated
  letters, and `ProbabilityTheory.infinitePi_rareLetterLaw_le` for one law.
* `ProbabilityTheory.mul_setLIntegral_singleVisit_le_lintegral_rareLetterLaw`: a random atom.
* `ProbabilityTheory.exists_rareLetter_times`: the times and the masses of the rare letters.

## Implementation notes

The code is adapted from `EValuesResearch/Results/Atlas/RareLetters/Basic.lean`, `Words.lean` and
`Constants.lean` in `RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 ι : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-! ### One law -/

section Law

variable {P Q : Measure 𝓧} {a b u : 𝓧} {B D Y : Set 𝓧} {c : ℝ≥0∞} {s t : ℕ}

/-- The law `P` in which the mass of the letter `a` is moved to the letter `b`, and the mass of `b`
is moved to the letter `u`. -/
noncomputable def rareLetterLaw (P : Measure 𝓧) (a b u : 𝓧) : Measure 𝓧 :=
  P.restrict {a, b}ᶜ + P {a} • Measure.dirac b + P {b} • Measure.dirac u

/-- The defining formula of `rareLetterLaw`. -/
lemma rareLetterLaw_def (P : Measure 𝓧) (a b u : 𝓧) :
    rareLetterLaw P a b u =
      P.restrict {a, b}ᶜ + P {a} • Measure.dirac b + P {b} • Measure.dirac u := (rfl)

/-- The masses of the measurable sets under `rareLetterLaw P a b u`. -/
lemma rareLetterLaw_apply (hB : MeasurableSet B) :
    rareLetterLaw P a b u B =
      P (B \ {a, b}) + P {a} * B.indicator 1 b + P {b} * B.indicator 1 u := by
  simp [rareLetterLaw_def, Measure.restrict_apply hB, Measure.dirac_apply' _ hB, sdiff_eq]

/-- If `c • Q ≤ P` and `Q` does not charge `b`, then `rareLetterLaw P a b u` is at least `c • Q`
outside of the letter `a`, plus an atom of mass `P {b}` at `u`. -/
lemma smul_restrict_add_smul_dirac_le_rareLetterLaw (hP : c • Q ≤ P) (hb : Q {b} = 0) :
    c • Q.restrict {a}ᶜ + P {b} • Measure.dirac u ≤ rareLetterLaw P a b u := by
  have h : Q.restrict {a}ᶜ = Q.restrict {a, b}ᶜ := by
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hb] with x hx
    simp [mem_singleton_iff.not.1 hx]
  rw [rareLetterLaw_def, h, ← Measure.restrict_smul]
  gcongr
  exact (Measure.restrict_mono_measure hP _).trans (Measure.le_add_right le_rfl)

variable [MeasurableSingletonClass 𝓧]

/-- If a measurable set contains the three letters `a ≠ b` and `u`, it has the same mass under
`rareLetterLaw P a b u` and under `P`. -/
lemma rareLetterLaw_apply_of_mem (hab : a ≠ b) (hB : MeasurableSet B) (ha : a ∈ B) (hb : b ∈ B)
    (hu : u ∈ B) : rareLetterLaw P a b u B = P B := by
  have hpair : P {a, b} = P {a} + P {b} := by
    rw [insert_eq, measure_union (by simpa using hab) (measurableSet_singleton b)]
  have hsub : ({a, b} : Set 𝓧) ⊆ B := insert_subset ha (singleton_subset_iff.2 hb)
  rw [rareLetterLaw_apply hB, ← measure_sdiff_add_inter B (toFinite {a, b}).measurableSet,
    inter_eq_self_of_subset_right hsub, hpair]
  simp [hb, hu, add_assoc]

/-- For a probability measure `P` and `a ≠ b`, `rareLetterLaw P a b u` is a probability measure. -/
lemma isProbabilityMeasure_rareLetterLaw [IsProbabilityMeasure P] (hab : a ≠ b) (u : 𝓧) :
    IsProbabilityMeasure (rareLetterLaw P a b u) :=
  ⟨(rareLetterLaw_apply_of_mem hab .univ (mem_univ a) (mem_univ b) (mem_univ u)).trans
    measure_univ⟩

/-- The letter `a` is never seen under `rareLetterLaw P a b u`, if `b` and `u` are other letters. -/
lemma rareLetterLaw_singleton_left (hab : a ≠ b) (hu : u ≠ a) :
    rareLetterLaw P a b u {a} = 0 := by
  have h : ({a} : Set 𝓧) \ {a, b} = ∅ := sdiff_eq_empty.2 (by simp)
  simp [rareLetterLaw_apply (measurableSet_singleton a), h, hab.symm, hu]

/-- If `P` gives mass zero to `u`, and `b ≠ u`, the mass of `u` under `rareLetterLaw P a b u` is
the mass of `b` under `P`. -/
lemma rareLetterLaw_singleton_right (hbu : b ≠ u) (hu : P {u} = 0) :
    rareLetterLaw P a b u {u} = P {b} := by
  simp [rareLetterLaw_apply (measurableSet_singleton u), measure_mono_null sdiff_subset hu, hbu]

/-- **Words in which the atom is seen at most once.** Let `P` be a probability measure that gives
mass zero to `u`, let `a ≠ b`, and let `D` be a measurable set that does not contain `b`. Under the
i.i.d. law of `rareLetterLaw P a b u`, the first `t` letters are in `D` and at most one of them is
`u` with probability at most `P D ^ t + t * (P {b} * P D ^ (t - 1))`. -/
theorem infinitePi_rareLetterLaw_le [IsProbabilityMeasure P] (hab : a ≠ b) (hD : MeasurableSet D)
    (hbD : b ∉ D) (hu : P {u} = 0) (t : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ rareLetterLaw P a b u)
        {ω | (∀ s < t, ω s ∈ D) ∧ (Iio t ∩ ω ⁻¹' {u}).Subsingleton} ≤
      P D ^ t + t * (P {b} * P D ^ (t - 1)) := by
  have := isProbabilityMeasure_rareLetterLaw (P := P) hab u
  have hum := measurableSet_singleton u
  have h1 : rareLetterLaw P a b u (D \ {u}) ≤ P D := by
    rw [rareLetterLaw_apply (hD.diff hum), indicator_of_notMem (fun h : b ∈ D \ {u} ↦ hbD h.1),
      indicator_of_notMem (fun h : u ∈ D \ {u} ↦ h.2 rfl), mul_zero, mul_zero, add_zero, add_zero]
    exact measure_mono (sdiff_subset.trans sdiff_subset)
  have h2 : rareLetterLaw P a b u (D ∩ {u}) ≤ P {b} := by
    rw [rareLetterLaw_apply (hD.inter hum), indicator_of_notMem (fun h : b ∈ D ∩ {u} ↦ hbD h.1),
      measure_mono_null (sdiff_subset.trans inter_subset_right) hu, mul_zero, zero_add, zero_add]
    exact mul_le_of_le_one_right' (indicator_le_self _ _ _)
  refine (infinitePi_setOf_forall_mem_and_subsingleton_le _ hD {u} t).trans ?_
  gcongr

/-- **A random atom.** Let `Q` be a probability measure and `P` a probability measure with
`c • Q ≤ P`. Let `Y` be a measurable set of letters of `Q`-mass zero, let `a ≠ b`, and suppose that
`Q` does not charge `b`. For `s < t` and a function `f` of the first `t` letters, the integral of
`f` under the i.i.d. law of `rareLetterLaw P a b u`, on the event that `u` is seen at the time `s`
and at no other time before `t`, integrated over `u ∈ Y` for `Q`, is at least `P {b} * c ^ (t - 1)`
times the integral of `f` under the i.i.d. law of `Q`, on the event that the letter `s` is in `Y`
and that the other letters before `t` are not `a`. -/
theorem mul_setLIntegral_singleVisit_le_lintegral_rareLetterLaw [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : c • Q ≤ P) (hab : a ≠ b) (hb : Q {b} = 0)
    (hY : MeasurableSet Y) (hQY : ∀ u ∈ Y, Q {u} = 0) (hs : s < t)
    {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) t] f) :
    P {b} * c ^ (t - 1) *
        ∫⁻ ω in singleVisit Y {a}ᶜ s t, f ω ∂(Measure.infinitePi fun _ ↦ Q) ≤
      ∫⁻ u in Y, ∫⁻ ω in singleVisit {u} {u}ᶜ s t, f ω
        ∂(Measure.infinitePi fun _ ↦ rareLetterLaw P a b u) ∂Q :=
  have := isProbabilityMeasure_rareLetterLaw (P := P) hab
  mul_setLIntegral_singleVisit_le_lintegral hY (measurableSet_singleton a).compl hQY
    (fun _ _ ↦ smul_restrict_add_smul_dirac_le_rareLetterLaw hP hb) hs hf

end Law

/-! ### The null -/

section Null

variable {P Q R : Measure 𝓧} {a b : ι → 𝓧} {B D Y : Set 𝓧} {K : Set ι} {c m : ℝ≥0∞}

/-- The null of the law `P` and of the laws `rareLetterLaw P (a i) (b i) u`, in which the mass of
`a i` is moved to `b i` and the mass of `b i` to `u`, for all `i` and all `u ∈ Y`. -/
def rareLetterNull (P : Measure 𝓧) (a b : ι → 𝓧) (Y : Set 𝓧) : Set (Measure 𝓧) :=
  insert P {R | ∃ i, ∃ u ∈ Y, R = rareLetterLaw P (a i) (b i) u}

/-- The members of the null `rareLetterNull P a b Y`. -/
@[simp]
lemma mem_rareLetterNull :
    R ∈ rareLetterNull P a b Y ↔ R = P ∨ ∃ i, ∃ u ∈ Y, R = rareLetterLaw P (a i) (b i) u := Iff.rfl

/-- If `P` is a probability measure and `a i ≠ b i` for all `i`, then the members of the null
`rareLetterNull P a b Y` are probability measures. -/
lemma isProbabilityMeasure_of_mem_rareLetterNull [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure P] (hab : ∀ i, a i ≠ b i) :
    ∀ R ∈ rareLetterNull P a b Y, IsProbabilityMeasure R := by
  rintro R (rfl | ⟨i, u, -, rfl⟩)
  · assumption
  · exact isProbabilityMeasure_rareLetterLaw (hab i) u

/-- If `c • Q ≤ P` for a probability measure `Q` and a finite measure `P`, then the smallest
relative entropy from `Q` to the null `rareLetterNull P a b Y` is at most `log (1 / c)`. -/
theorem klInf_rareLetterNull_le [IsProbabilityMeasure Q] [IsFiniteMeasure P] (hP : c • Q ≤ P) :
    klInf Q (rareLetterNull P a b Y) ≤ ENNReal.log c⁻¹ := by
  have hc : c ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top P univ) ?_
    simpa using hP univ
  exact (klInf_le_klIntegral (mem_insert P _)).trans
    ((klIntegral_anti_right hP).trans_eq (klIntegral_smul_right_self_eq_log_inv hc))

/-- **One test for all the null laws but some.** Let `a i ≠ b i` for all `i`. Let `K` be a set of
indices with `a i ∉ Y` for `i ∈ K`, and let `B` be a measurable set that contains `Y`, and the
letters `a i` and `b i` for `i ∉ K`. A law of the null `rareLetterNull P a b Y` gives to `B` the
same mass as `P`, or it never shows one of the letters `a i`, `i ∈ K`. -/
theorem measure_eq_or_exists_of_mem_rareLetterNull [MeasurableSingletonClass 𝓧]
    (hR : R ∈ rareLetterNull P a b Y) (hab : ∀ i, a i ≠ b i) (haY : ∀ i ∈ K, a i ∉ Y)
    (hB : MeasurableSet B) (hYB : Y ⊆ B) (haB : ∀ i ∉ K, a i ∈ B) (hbB : ∀ i ∉ K, b i ∈ B) :
    R B = P B ∨ ∃ i ∈ K, R {a i} = 0 := by
  rcases hR with rfl | ⟨i, u, hu, rfl⟩
  · exact .inl rfl
  by_cases hi : i ∈ K
  · exact .inr ⟨i, hi, rareLetterLaw_singleton_left (hab i) fun h ↦ haY i hi (h ▸ hu)⟩
  · exact .inl (rareLetterLaw_apply_of_mem (hab i) hB (haB i hi) (hbB i hi) (hYB hu))

/-- **Words without repeated letters.** Let `P` be a probability measure that gives mass zero to the
letters of `Y`, and let `a i ≠ b i` for all `i`. Let `K` be a set of indices with `a i ∉ Y` for
`i ∈ K`, and let `D` be a measurable set and `m` a number such that `b i ∉ D` and `P {b i} ≤ m` for
`i ∉ K`. A law of the null `rareLetterNull P a b Y` never shows one of the letters `a i`, `i ∈ K`,
or under its i.i.d. law the first `t` letters are in `D` and show no letter of `Y` twice with
probability at most `P D ^ t + t * (m * P D ^ (t - 1))`. -/
theorem infinitePi_le_or_exists_of_mem_rareLetterNull [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure P] (hR : R ∈ rareLetterNull P a b Y) (hab : ∀ i, a i ≠ b i)
    (haY : ∀ i ∈ K, a i ∉ Y) (hPY : ∀ u ∈ Y, P {u} = 0) (hD : MeasurableSet D)
    (hbD : ∀ i ∉ K, b i ∉ D) (hm : ∀ i ∉ K, P {b i} ≤ m) (t : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ R)
        {ω | (∀ s < t, ω s ∈ D) ∧ InjOn ω (Iio t ∩ ω ⁻¹' Y)} ≤ P D ^ t + t * (m * P D ^ (t - 1)) ∨
      ∃ i ∈ K, R {a i} = 0 := by
  rcases hR with rfl | ⟨i, u, hu, rfl⟩
  · left
    calc Measure.infinitePi (fun _ : ℕ ↦ R) {ω | (∀ s < t, ω s ∈ D) ∧ InjOn ω (Iio t ∩ ω ⁻¹' Y)}
    _ ≤ Measure.infinitePi (fun _ : ℕ ↦ R)
        {ω | (∀ s < t, ω s ∈ D) ∧ (Iio t ∩ ω ⁻¹' ∅).Subsingleton} :=
      measure_mono fun ω hω ↦ ⟨hω.1, by simp⟩
    _ ≤ R D ^ t := by simpa using infinitePi_setOf_forall_mem_and_subsingleton_le R hD ∅ t
    _ ≤ R D ^ t + t * (m * R D ^ (t - 1)) := le_self_add
  by_cases hi : i ∈ K
  · exact .inr ⟨i, hi, rareLetterLaw_singleton_left (hab i) fun h ↦ haY i hi (h ▸ hu)⟩
  left
  calc Measure.infinitePi (fun _ : ℕ ↦ rareLetterLaw P (a i) (b i) u)
        {ω | (∀ s < t, ω s ∈ D) ∧ InjOn ω (Iio t ∩ ω ⁻¹' Y)}
  _ ≤ Measure.infinitePi (fun _ : ℕ ↦ rareLetterLaw P (a i) (b i) u)
        {ω | (∀ s < t, ω s ∈ D) ∧ (Iio t ∩ ω ⁻¹' {u}).Subsingleton} := by
    refine measure_mono fun ω hω ↦ ⟨hω.1, fun r hr r' hr' ↦ ?_⟩
    have h : ω r = u := hr.2
    have h' : ω r' = u := hr'.2
    exact hω.2 ⟨hr.1, by simpa [h] using hu⟩ ⟨hr'.1, by simpa [h'] using hu⟩ (h.trans h'.symm)
  _ ≤ P D ^ t + t * (P {b i} * P D ^ (t - 1)) :=
    infinitePi_rareLetterLaw_le (hab i) hD (hbD i hi) (hPY u hu) t
  _ ≤ P D ^ t + t * (m * P D ^ (t - 1)) := by
    gcongr
    exact hm i hi

end Null

/-! ### The masses of the rare letters -/

/-- **The times and the masses of the rare letters.** Let `F i n` be positive, let `ε i` be positive
and let `g i` be natural numbers. There are times `T i ≥ g i` such that, for the masses
`F i (T i)` and all `i < j`, every `t ≥ T j` satisfies `t * (1 - F i (T i)) ^ t ≤ ε i`. Here
`(1 - F i (T i)) ^ t` is the probability that a letter of mass `F i (T i)` is absent from `t`
independent letters. -/
theorem exists_rareLetter_times {F : ℕ → ℕ → ℝ≥0∞} (hF : ∀ i n, F i n ≠ 0) {ε : ℕ → ℝ≥0∞}
    (hε : ∀ i, ε i ≠ 0) (g : ℕ → ℕ) :
    ∃ T : ℕ → ℕ, (∀ i, g i ≤ T i) ∧
      ∀ i j, i < j → ∀ t ≥ T j, (t : ℝ≥0∞) * (1 - F i (T i)) ^ t ≤ ε i := by
  refine exists_seq_forall_lt_of_forall_eventually (l := atTop)
    (P := fun i (n m : ℕ) ↦ ∀ t ≥ m, (t : ℝ≥0∞) * (1 - F i n) ^ t ≤ ε i)
    (fun i ↦ eventually_ge_atTop (g i)) fun i n ↦ eventually_forall_ge_atTop.2 ?_
  have h : 1 - F i n < 1 := ENNReal.sub_lt_self (by simp) (by simp) (hF i n)
  exact (ENNReal.tendsto_natCast_mul_pow_atTop_nhds_zero h).eventually_le_const
    (pos_iff_ne_zero.2 (hε i))

end ProbabilityTheory
