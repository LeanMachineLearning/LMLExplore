/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.ProductMeasure

/-!
# Letters that an i.i.d. sequence shows once

For sets `A` and `B` of letters and times `s < t`, `singleVisit A B s t` is the event that the
letter `s` of a sequence is in `A` and that its other letters before `t` are in `B`. For a letter
`u`, the event `singleVisit {u} {u}ᶜ s t` is that `u` is seen at the time `s` and at no other time
before `t`. This file has two bounds on the laws of i.i.d. sequences.

* **Upper bound.** Under the i.i.d. law of `P`, the first `t` letters are in a measurable set `D`,
  and at most one of them is in a set `C`, with probability at most
  `P (D \ C) ^ t + t * (P (D ∩ C) * P (D \ C) ^ (t - 1))`.
* **Lower bound, for a random letter.** Let `Q` be a probability measure that gives mass zero to the
  letters `u` of a measurable set `Y`. For each `u ∈ Y`, let `P u` be a probability measure which is
  at least `c • Q.restrict N + m • dirac u`, with `N` measurable. If `u` is itself drawn from `Q` on
  `Y`, then the mixture over `u` of the i.i.d. laws of the `P u`, on the events that `u` is seen at
  the time `s` and at no other time before `t`, is at least `m * c ^ (t - 1)` times the i.i.d. law
  of `Q` on the event that the letter `s` is in `Y` and the other letters before `t` are in `N`, for
  the events of the first `t` letters.

## Main definitions

* `ProbabilityTheory.singleVisit A B s t`: the sequences whose term `s` is in `A` and whose other
  terms before `t` are in `B`.

## Main statements

* `ProbabilityTheory.infinitePi_singleVisit`: the probability of `singleVisit A B s t` under the
  i.i.d. law of a probability measure `P` is `P A * P B ^ (t - 1)`, for measurable `A` and `B`
  and `s < t`.
* `ProbabilityTheory.infinitePi_setOf_forall_mem_and_subsingleton_le`: the upper bound.
* `ProbabilityTheory.mul_setLIntegral_singleVisit_le_lintegral`: the lower bound.

## Implementation notes

The lower bound is stated for the integrals of the functions that are measurable at time `t` of
`Filtration.piLT`, such as the value at the time `t` of an e-process.

The code is adapted from `EValuesResearch/Results/Atlas/RareLetters/Words.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {A A' B B' : Set 𝓧} {s s' t t' : ℕ} {ω : ℕ → 𝓧}

/-- The sequences whose term `s` is in `A`, and whose other terms before `t` are in `B`. -/
def singleVisit (A B : Set 𝓧) (s t : ℕ) : Set (ℕ → 𝓧) :=
  {ω | ω s ∈ A ∧ ∀ r < t, r ≠ s → ω r ∈ B}

/-- The sequences of `singleVisit A B s t`. -/
@[simp]
lemma mem_singleVisit : ω ∈ singleVisit A B s t ↔ ω s ∈ A ∧ ∀ r < t, r ≠ s → ω r ∈ B := Iff.rfl

/-- The set `singleVisit A B s t` is monotone in `A` and `B`. -/
@[gcongr]
lemma singleVisit_mono (hA : A ⊆ A') (hB : B ⊆ B') :
    singleVisit A B s t ⊆ singleVisit A' B' s t :=
  fun _ hω ↦ ⟨hA hω.1, fun r hr hrs ↦ hB (hω.2 r hr hrs)⟩

/-- For disjoint `A` and `B`, a sequence whose term `s` is in `A` is not in `singleVisit A B s' t'`
if `s < t'` is not the time `s'`. -/
lemma disjoint_singleVisit (hAB : Disjoint A B) (hs : s ≠ s') (hst : s < t') :
    Disjoint (singleVisit A B s t) (singleVisit A B s' t') :=
  Set.disjoint_left.2 fun _ hω hω' ↦ Set.disjoint_left.1 hAB hω.1 (hω'.2 s hst hs)

/-- In terms of the first `t` terms of the sequence, `singleVisit A B i t` is a box. -/
lemma singleVisit_eq_preimage_initSeg (i : Fin t) :
    singleVisit A B i t = initSeg t ⁻¹' univ.pi (update (fun _ ↦ B) i A) := by
  ext ω
  simp only [mem_singleVisit, mem_preimage, mem_univ_pi, initSeg_apply]
  refine ⟨fun h j ↦ ?_, fun h ↦ ⟨by simpa using h i, fun r hr hri ↦ ?_⟩⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using h.1
    · simpa [hj] using h.2 j j.isLt (Fin.val_ne_of_ne hj)
  · have hne : (⟨r, hr⟩ : Fin t) ≠ i := fun h' ↦ hri (congrArg Fin.val h')
    simpa [hne] using h ⟨r, hr⟩

variable {m𝓧 : MeasurableSpace 𝓧}

/-- For measurable `A` and `B` and `s < t`, `singleVisit A B s t` is an event of the first `t`
terms. -/
lemma measurableSet_singleVisit (hA : MeasurableSet A) (hB : MeasurableSet B) (hs : s < t) :
    MeasurableSet[Filtration.piLT t] (singleVisit A B s t) := by
  have : singleVisit A B s t = (fun ω : ℕ → 𝓧 ↦ ω s) ⁻¹' A ∩
      ⋂ r, ⋂ (_ : r < t), ⋂ (_ : r ≠ s), (fun ω : ℕ → 𝓧 ↦ ω r) ⁻¹' B := by
    ext; simp
  rw [this]
  exact (Filtration.measurable_piLT_apply hs hA).inter
    (.iInter fun r ↦ .iInter fun hr ↦ .iInter fun _ ↦ Filtration.measurable_piLT_apply hr hB)

/-- The box of `singleVisit_eq_preimage_initSeg` is measurable, for measurable `A` and `B`. -/
private lemma measurableSet_univ_pi_update (hA : MeasurableSet A) (hB : MeasurableSet B)
    (i : Fin t) : MeasurableSet (univ.pi (update (fun _ : Fin t ↦ B) i A)) :=
  .univ_pi fun r ↦ (forall_update_iff (fun _ : Fin t ↦ B) fun _ C ↦ MeasurableSet C).2
    ⟨hA, fun _ _ ↦ hB⟩ r

/-- Under a product of probability measures, the integral over `singleVisit A B i t` of a function
of the first `t` terms is its integral under the product of the first `t` factors, restricted to `A`
for the factor `i` and to `B` for the others. -/
lemma setLIntegral_singleVisit_infinitePi (μ : ℕ → Measure 𝓧) [∀ r, IsProbabilityMeasure (μ r)]
    (hA : MeasurableSet A) (hB : MeasurableSet B) (i : Fin t) {g : (Fin t → 𝓧) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω in singleVisit A B i t, g (initSeg t ω) ∂(Measure.infinitePi μ) =
      ∫⁻ x, g x ∂Measure.pi
        (update (fun r : Fin t ↦ (μ r).restrict B) i ((μ i).restrict A)) := by
  rw [singleVisit_eq_preimage_initSeg, (measurePreserving_initSeg μ t).setLIntegral_comp_preimage
    (measurableSet_univ_pi_update hA hB i) hg, Measure.restrict_pi_pi]
  congr 2
  ext1 r
  exact apply_update (fun r : Fin t ↦ (μ r).restrict) _ _ _ _

/-- Under the i.i.d. law of a probability measure `P`, for measurable `A` and `B` and `s < t`, the
probability that the term `s` is in `A` and that the other terms before `t` are in `B` is
`P A * P B ^ (t - 1)`. -/
lemma infinitePi_singleVisit (P : Measure 𝓧) [IsProbabilityMeasure P] (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hs : s < t) :
    Measure.infinitePi (fun _ : ℕ ↦ P) (singleVisit A B s t) = P A * P B ^ (t - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin t, (i : ℕ) = s := ⟨⟨s, hs⟩, rfl⟩
  rw [singleVisit_eq_preimage_initSeg, (measurePreserving_initSeg _ t).measure_preimage
    (measurableSet_univ_pi_update hA hB i).nullMeasurableSet, Measure.pi_pi]
  simp_rw [apply_update (fun _ ↦ P), Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp [Finset.card_sdiff]

/-- **A letter that is seen at most once.** Under the i.i.d. law of a probability measure `P`, the
probability that the first `t` letters are in a measurable set `D` and that at most one of them is
in `C` is at most `P (D \ C) ^ t + t * (P (D ∩ C) * P (D \ C) ^ (t - 1))`. The set `C` need not be
measurable. -/
theorem infinitePi_setOf_forall_mem_and_subsingleton_le (P : Measure 𝓧) [IsProbabilityMeasure P]
    {D : Set 𝓧} (hD : MeasurableSet D) (C : Set 𝓧) (t : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ P)
        {ω | (∀ s < t, ω s ∈ D) ∧ (Iio t ∩ ω ⁻¹' C).Subsingleton} ≤
      P (D \ C) ^ t + t * (P (D ∩ C) * P (D \ C) ^ (t - 1)) := by
  calc Measure.infinitePi (fun _ : ℕ ↦ P)
        {ω | (∀ s < t, ω s ∈ D) ∧ (Iio t ∩ ω ⁻¹' C).Subsingleton}
  _ ≤ Measure.pi (fun _ : Fin t ↦ P)
      ({x | {i | x i ∈ C}.Subsingleton} ∩ univ.pi fun _ ↦ D) := by
    rw [← (measurePreserving_initSeg (fun _ ↦ P) t).map_eq]
    refine (measure_mono fun ω hω ↦ ?_).trans
      (Measure.le_map_apply (measurable_initSeg t).aemeasurable _)
    exact ⟨fun i hi j hj ↦ Fin.ext (hω.2 ⟨i.isLt, by simpa using hi⟩ ⟨j.isLt, by simpa using hj⟩),
      fun i _ ↦ by simpa using hω.1 i i.isLt⟩
  _ ≤ Measure.pi (fun _ : Fin t ↦ P.restrict D) {x | {i | x i ∈ C}.Subsingleton} := by
    rw [← Measure.restrict_pi_pi]
    exact Measure.le_restrict_apply _ _
  _ ≤ ∏ _ : Fin t, P.restrict D Cᶜ +
      ∑ i : Fin t, P.restrict D C * ∏ _ ∈ Finset.univ.erase i, P.restrict D Cᶜ :=
    Measure.pi_setOf_subsingleton_le (fun _ ↦ P.restrict D) fun _ ↦ C
  _ = P (D \ C) ^ t + t * (P (D ∩ C) * P (D \ C) ^ (t - 1)) := by
    simp [Measure.restrict_apply' hD, inter_comm _ D, sdiff_eq]

/-- **An atom that is seen once.** Let `P` be a probability measure at least `c • ν + m • dirac u`,
for a measure `ν` that gives mass zero to `u`. The integral of a function `g` of the first `t`
letters under the i.i.d. law of `P`, on the event that the letter `i` is `u` and that the others
are not, is at least `m * c ^ (t - 1)` times the integral of `g` under the product of `dirac u` for
the letter `i` and of copies of `ν` for the others. -/
private lemma mul_lintegral_pi_update_dirac_le [MeasurableSingletonClass 𝓧] {P ν : Measure 𝓧}
    [IsProbabilityMeasure P] {c m : ℝ≥0∞} {u : 𝓧} (hP : c • ν + m • Measure.dirac u ≤ P)
    (hν : ν {u} = 0) (i : Fin t) {g : (Fin t → 𝓧) → ℝ≥0∞} (hg : Measurable g) :
    m * c ^ (t - 1) * ∫⁻ x, g x ∂Measure.pi (update (fun _ ↦ ν) i (Measure.dirac u)) ≤
      ∫⁻ ω in singleVisit {u} {u}ᶜ i t, g (initSeg t ω) ∂(Measure.infinitePi fun _ ↦ P) := by
  classical
  have hmu := measurableSet_singleton u
  -- the two parts of `P`
  have hatom : m • Measure.dirac u ≤ P.restrict {u} := by
    refine le_trans ?_ (Measure.restrict_mono_measure hP {u})
    rw [Measure.restrict_add, Measure.restrict_smul m, restrict_dirac]
    simp [hν]
  have hrest : c • ν ≤ P.restrict {u}ᶜ := by
    have hν' : ν.restrict {u}ᶜ = ν :=
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hν)
    refine le_trans ?_ (Measure.restrict_mono_measure hP {u}ᶜ)
    rw [Measure.restrict_add, Measure.restrict_smul c, hν']
    exact Measure.le_add_right le_rfl
  rw [setLIntegral_singleVisit_infinitePi (fun _ ↦ P) hmu hmu.compl i hg, ← smul_eq_mul,
    ← lintegral_smul_measure]
  refine lintegral_mono' ?_ le_rfl
  have hw : m * c ^ (t - 1) = ∏ r, update (fun _ : Fin t ↦ c) i m r := by
    simp [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.card_sdiff]
  rw [hw]
  refine (Measure.prod_smul_pi_le _ _).trans (Measure.pi_mono fun r ↦ ?_)
  rcases eq_or_ne r i with rfl | hr
  · simpa using hatom
  · simpa [hr] using hrest

/-- **A letter that is seen once, for a random letter.** Let `Q` be a probability measure and `Y` a
measurable set of letters of `Q`-mass zero. For `u ∈ Y`, let the probability measure `P u` be at
least `c • Q.restrict N + m • dirac u`, with `N` measurable. Then, for `s < t` and a function `f` of
the first `t` letters, the integral of `f` under the i.i.d. law of `P u`, on the event that `u` is
seen at the time `s` and at no other time before `t`, integrated over `u ∈ Y` for `Q`, is at least
`m * c ^ (t - 1)` times the integral of `f` under the i.i.d. law of `Q` on the event that the letter
`s` is in `Y` and the other letters before `t` are in `N`. -/
theorem mul_setLIntegral_singleVisit_le_lintegral [MeasurableSingletonClass 𝓧] {Q : Measure 𝓧}
    [IsProbabilityMeasure Q] {P : 𝓧 → Measure 𝓧} [∀ u, IsProbabilityMeasure (P u)] {Y N : Set 𝓧}
    (hY : MeasurableSet Y) (hN : MeasurableSet N) (hQY : ∀ u ∈ Y, Q {u} = 0) {c m : ℝ≥0∞}
    (hP : ∀ u ∈ Y, c • Q.restrict N + m • Measure.dirac u ≤ P u) (hs : s < t)
    {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) t] f) :
    m * c ^ (t - 1) * ∫⁻ ω in singleVisit Y N s t, f ω ∂(Measure.infinitePi fun _ ↦ Q) ≤
      ∫⁻ u in Y, ∫⁻ ω in singleVisit {u} {u}ᶜ s t, f ω ∂(Measure.infinitePi fun _ ↦ P u) ∂Q := by
  obtain ⟨g, hg, rfl⟩ := hf.exists_eq_comp_initSeg_of_piLT
  obtain ⟨i, rfl⟩ : ∃ i : Fin t, (i : ℕ) = s := ⟨⟨s, hs⟩, rfl⟩
  have hG : Measurable fun u ↦ ∫⁻ x, g x ∂Measure.pi
      (update (fun _ : Fin t ↦ Q.restrict N) i (Measure.dirac u)) :=
    (Measure.measurable_lintegral hg).comp (Measure.measurable_pi_update_dirac _ i)
  simp only [comp_apply]
  rw [setLIntegral_singleVisit_infinitePi (fun _ ↦ Q) hY hN i hg,
    ← Measure.lintegral_lintegral_pi_update_dirac _ i _ hg, ← lintegral_const_mul _ hG]
  refine setLIntegral_mono' hY fun u hu ↦ mul_lintegral_pi_update_dirac_le (hP u hu) ?_ i hg
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hQY u hu)) zero_le

end ProbabilityTheory
