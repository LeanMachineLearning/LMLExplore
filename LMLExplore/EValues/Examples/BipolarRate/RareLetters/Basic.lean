/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ProductMeasure.VisitAt

/-!
# Rare letters and small atoms: the laws of a null

Let `Q` be the alternative, a probability measure on any measurable space whose singletons are
measurable, and let `P` be a probability measure at least `c • Q`. Let `a i` be letters, which are
rare under `Q`, and let `b i` be letters that `Q` does not charge. For a letter `u`, the law
`rareLetterLaw P (a i) (b i) u` is `P` in which the mass of `a i` is moved to `b i`, and the mass of
`b i` to `u`. If `a i` is neither `b i` nor `u`, this law never shows the letter `a i`. If `P` gives
mass zero to `u`, and `b i` is neither `a i` nor `u`, the mass of its atom at `u` is that of `b i`
under `P`. The null `rareLetterNull P a b Y` is formed by `P` and by these laws, for all `i` and all
`u` in a set `Y`. It is the null of an example of [EVR26, e-values atlas], which compares the test
martingales with the e-processes.

In the first two results below, `K` is a set of indices such that `a i ≠ b i` and `a i ∉ Y` for
`i ∈ K`.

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
  `s < t` and at no other time before `t`, is at least `P {b} * c ^ (t - 1)` times the i.i.d. law of
  `Q` on the event that the letter `s` is in `Y` and that the other letters before `t` are not
  `a`, for the events of the first `t` letters.

## Main definitions

* `ProbabilityTheory.rareLetterLaw P a b u`: the law `P` in which the mass of `a` is moved to `b`,
  and the mass of `b` to `u`.
* `ProbabilityTheory.rareLetterNull P a b Y`: the null of `P` and of the laws
  `rareLetterLaw P (a i) (b i) u` for all `i` and all `u ∈ Y`.

## Main statements

* `ProbabilityTheory.isProbabilityMeasure_of_mem_rareLetterNull`: if `P` is a probability measure,
  then the members of the null are probability measures.
* `ProbabilityTheory.measure_eq_or_exists_of_mem_rareLetterNull`: the sets to which the laws of the
  null give the same mass as `P`.
* `ProbabilityTheory.infinitePi_le_or_exists_of_mem_rareLetterNull`: the words without repeated
  letters, and `ProbabilityTheory.infinitePi_rareLetterLaw_le` for one law.
* `ProbabilityTheory.mul_setLIntegral_visitAt_le_lintegral_rareLetterLaw`: a random atom.

## Implementation notes

The code is adapted from `EValuesResearch/Results/Atlas/RareLetters/Basic.lean` and `Words.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 ι : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-! ### One law -/

section Law

variable {P Q : Measure 𝓧} {a b u : 𝓧} {B D Y : Set 𝓧} {c : ℝ≥0∞} {s t : ℕ}

open Classical in
/-- The law `P` in which the mass of the letter `a` is moved to the letter `b`, and the mass of `b`
is moved to the letter `u`: the image of `P` by the map that sends `a` to `b` and `b` to `u`, and
that fixes the other letters. If `a = b`, this map sends `a` to itself, and the law is `P`. -/
noncomputable def rareLetterLaw (P : Measure 𝓧) (a b u : 𝓧) : Measure 𝓧 :=
  P.map (update (update id b u) a b)

open Classical in
/-- The defining formula of `rareLetterLaw`. -/
lemma rareLetterLaw_def (P : Measure 𝓧) (a b u : 𝓧) :
    rareLetterLaw P a b u = P.map (update (update id b u) a b) := (rfl)

variable [MeasurableSingletonClass 𝓧]

open Classical in
/-- The map that sends `a` to `b` and `b` to `u` is measurable. -/
private lemma measurable_update_update_id : Measurable (update (update id b u) a b) := by
  refine measurable_id.measurable_of_countable_ne ((toFinite {a, b}).countable.mono fun x hx ↦ ?_)
  by_contra h
  simp_all

open Classical in
/-- The masses of the measurable sets under `rareLetterLaw P a b u`. -/
lemma rareLetterLaw_apply (hB : MeasurableSet B) :
    rareLetterLaw P a b u B = P (update (update id b u) a b ⁻¹' B) := by
  rw [rareLetterLaw_def, Measure.map_apply measurable_update_update_id hB]

/-- If `P` is a probability measure, then `rareLetterLaw P a b u` is a probability measure. -/
instance isProbabilityMeasure_rareLetterLaw [IsProbabilityMeasure P] :
    IsProbabilityMeasure (rareLetterLaw P a b u) := by
  rw [rareLetterLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_update_update_id.aemeasurable).2
    inferInstance

/-- If `c • Q ≤ P`, `a ≠ b` and `Q` does not charge `b`, then `rareLetterLaw P a b u` is at least
`c • Q` outside of the letter `a`, plus an atom of mass `P {b}` at `u`. -/
lemma smul_restrict_add_smul_dirac_le_rareLetterLaw (hP : c • Q ≤ P) (hab : a ≠ b)
    (hb : Q {b} = 0) :
    c • Q.restrict {a}ᶜ + P {b} • Measure.dirac u ≤ rareLetterLaw P a b u := by
  refine Measure.le_iff.2 fun B hB ↦ ?_
  have hQ : Q (B ∩ {a}ᶜ) ≤ Q (B \ {a, b}) := by
    rw [← measure_sdiff_null (s := B ∩ {a}ᶜ) hb]
    exact measure_mono fun x hx ↦ by simp_all
  have hdisj : Disjoint (B \ {a, b}) {b} := by simp
  calc (c • Q.restrict {a}ᶜ + P {b} • Measure.dirac u) B
  _ = c * Q (B ∩ {a}ᶜ) + P {b} * B.indicator 1 u := by
    simp [Measure.restrict_apply hB, Measure.dirac_apply' _ hB]
  _ ≤ P (B \ {a, b}) + P {b} * B.indicator 1 u := by
    gcongr
    exact (mul_le_mul_right hQ c).trans (hP _)
  _ ≤ rareLetterLaw P a b u B := by
    rw [rareLetterLaw_apply hB]
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu, Pi.one_apply, mul_one,
        ← measure_union hdisj (measurableSet_singleton b)]
      refine measure_mono fun x hx ↦ ?_
      rcases hx with hx | rfl
      · simp_all
      · simpa [hab.symm] using hu
    · rw [indicator_of_notMem hu, mul_zero, add_zero]
      exact measure_mono fun x hx ↦ by simp_all

/-- If a measurable set contains the letters `a`, `b` and `u`, it has the same mass under
`rareLetterLaw P a b u` and under `P`. -/
lemma rareLetterLaw_apply_of_mem (hB : MeasurableSet B) (ha : a ∈ B) (hb : b ∈ B) (hu : u ∈ B) :
    rareLetterLaw P a b u B = P B := by
  rw [rareLetterLaw_apply hB]
  congr 1
  ext x
  simp only [mem_preimage, update_apply, id_eq]
  grind

/-- The letter `a` is never seen under `rareLetterLaw P a b u`, if `b` and `u` are other letters. -/
lemma rareLetterLaw_singleton_left (hab : a ≠ b) (hu : u ≠ a) :
    rareLetterLaw P a b u {a} = 0 := by
  rw [rareLetterLaw_apply (measurableSet_singleton a)]
  convert measure_empty (μ := P)
  ext x
  simp only [mem_preimage, update_apply, id_eq]
  grind

/-- If `P` gives mass zero to `u`, and `b` is neither `a` nor `u`, the mass of `u` under
`rareLetterLaw P a b u` is the mass of `b` under `P`. -/
lemma rareLetterLaw_singleton_right (hab : a ≠ b) (hbu : b ≠ u) (hu : P {u} = 0) :
    rareLetterLaw P a b u {u} = P {b} := by
  rw [rareLetterLaw_apply (measurableSet_singleton u), ← measure_sdiff_null hu]
  congr 1
  ext x
  simp only [mem_sdiff, mem_preimage, mem_singleton_iff, update_apply, id_eq]
  grind

/-- **Words in which the atom is seen at most once.** Let `P` be a probability measure that gives
mass zero to `u`, and let `D` be a measurable set that does not contain `b`. Under the i.i.d. law of
`rareLetterLaw P a b u`, the first `t` letters are in `D` and at most one of them is `u` with
probability at most `P D ^ t + t * (P {b} * P D ^ (t - 1))`. -/
theorem infinitePi_rareLetterLaw_le [IsProbabilityMeasure P] (hD : MeasurableSet D) (hbD : b ∉ D)
    (hu : P {u} = 0) (t : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ rareLetterLaw P a b u)
        {ω | (∀ s < t, ω s ∈ D) ∧ (Iio t ∩ ω ⁻¹' {u}).Subsingleton} ≤
      P D ^ t + t * (P {b} * P D ^ (t - 1)) := by
  have hum := measurableSet_singleton u
  have h1 : rareLetterLaw P a b u (D \ {u}) ≤ P D := by
    rw [rareLetterLaw_apply (hD.diff hum)]
    refine measure_mono fun x hx ↦ ?_
    simp only [mem_preimage, mem_sdiff, mem_singleton_iff, update_apply, id_eq] at hx ⊢
    grind
  have h2 : rareLetterLaw P a b u (D ∩ {u}) ≤ P {b} := by
    rw [rareLetterLaw_apply (hD.inter hum), ← measure_sdiff_null hu]
    refine measure_mono fun x hx ↦ ?_
    simp only [mem_preimage, mem_sdiff, mem_inter_iff, mem_singleton_iff, update_apply,
      id_eq] at hx ⊢
    grind
  refine (infinitePi_setOf_forall_mem_and_subsingleton_le _ hD {u} t).trans ?_
  gcongr

/-- **A random atom.** Let `Q` be a probability measure and `P` a probability measure with
`c • Q ≤ P`. Let `Y` be a measurable set of letters of `Q`-mass zero, let `a ≠ b`, and suppose that
`Q` does not charge `b`. For `s < t` and a function `f` of the first `t` letters, the integral of
`f` under the i.i.d. law of `rareLetterLaw P a b u`, on the event that `u` is seen at the time `s`
and at no other time before `t`, integrated over `u ∈ Y` for `Q`, is at least `P {b} * c ^ (t - 1)`
times the integral of `f` under the i.i.d. law of `Q`, on the event that the letter `s` is in `Y`
and that the other letters before `t` are not `a`. -/
theorem mul_setLIntegral_visitAt_le_lintegral_rareLetterLaw [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : c • Q ≤ P) (hab : a ≠ b) (hb : Q {b} = 0)
    (hY : MeasurableSet Y) (hQY : ∀ u ∈ Y, Q {u} = 0) (hs : s < t)
    {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) t] f) :
    P {b} * c ^ (t - 1) *
        ∫⁻ ω in visitAt Y {a}ᶜ s t, f ω ∂(Measure.infinitePi fun _ ↦ Q) ≤
      ∫⁻ u in Y, ∫⁻ ω in visitAt {u} {u}ᶜ s t, f ω
        ∂(Measure.infinitePi fun _ ↦ rareLetterLaw P a b u) ∂Q :=
  mul_setLIntegral_visitAt_le_lintegral hY (measurableSet_singleton a).compl hQY
    (fun _ _ ↦ smul_restrict_add_smul_dirac_le_rareLetterLaw hP hab hb) hs hf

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

/-- If `P` is a probability measure, then the members of the null `rareLetterNull P a b Y` are
probability measures. -/
lemma isProbabilityMeasure_of_mem_rareLetterNull [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure P] : ∀ R ∈ rareLetterNull P a b Y, IsProbabilityMeasure R := by
  rintro R (rfl | ⟨i, u, -, rfl⟩)
  · assumption
  · infer_instance

/-- **One test for all the null laws but some.** Let `K` be a set of indices with `a i ≠ b i`
and `a i ∉ Y` for `i ∈ K`, and let `B` be a measurable set that contains `Y`, and the letters `a i`
and `b i` for `i ∉ K`. A law of the null `rareLetterNull P a b Y` gives to `B` the same mass as `P`,
or it never shows one of the letters `a i`, `i ∈ K`. -/
theorem measure_eq_or_exists_of_mem_rareLetterNull [MeasurableSingletonClass 𝓧]
    (hR : R ∈ rareLetterNull P a b Y) (hab : ∀ i ∈ K, a i ≠ b i) (haY : ∀ i ∈ K, a i ∉ Y)
    (hB : MeasurableSet B) (hYB : Y ⊆ B) (haB : ∀ i ∉ K, a i ∈ B) (hbB : ∀ i ∉ K, b i ∈ B) :
    R B = P B ∨ ∃ i ∈ K, R {a i} = 0 := by
  rcases hR with rfl | ⟨i, u, hu, rfl⟩
  · exact .inl rfl
  by_cases hi : i ∈ K
  · exact .inr ⟨i, hi, rareLetterLaw_singleton_left (hab i hi) fun h ↦ haY i hi (h ▸ hu)⟩
  · exact .inl (rareLetterLaw_apply_of_mem hB (haB i hi) (hbB i hi) (hYB hu))

/-- **Words without repeated letters.** Let `P` be a probability measure that gives mass zero to the
letters of `Y`. Let `K` be a set of indices with `a i ≠ b i` and `a i ∉ Y` for `i ∈ K`, and let `D`
be a measurable set and `m` a number such that `b i ∉ D` and `P {b i} ≤ m` for `i ∉ K`. A law of the
null `rareLetterNull P a b Y` never shows one of the letters `a i`, `i ∈ K`, or under its i.i.d. law
the first `t` letters are in `D` and show no letter of `Y` twice with probability at most
`P D ^ t + t * (m * P D ^ (t - 1))`. -/
theorem infinitePi_le_or_exists_of_mem_rareLetterNull [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure P] (hR : R ∈ rareLetterNull P a b Y) (hab : ∀ i ∈ K, a i ≠ b i)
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
  · exact .inr ⟨i, hi, rareLetterLaw_singleton_left (hab i hi) fun h ↦ haY i hi (h ▸ hu)⟩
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
    infinitePi_rareLetterLaw_le hD (hbD i hi) (hPY u hu) t
  _ ≤ P D ^ t + t * (m * P D ^ (t - 1)) := by
    gcongr
    exact hm i hi

end Null

end ProbabilityTheory
