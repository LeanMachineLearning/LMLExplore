/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.UniformOn

/-!
# Random-time counterexample for eBH

This module proves the independent-time level-loss phenomenon of
[EVR26, Note 34].  It constructs a finite probability space with four
hypotheses, three true nulls, two observation times, and level
`α = 1/16`.

The sample space is `Fin 4 → Fin 64`, equipped with the uniform
probability measure.  Each true-null coordinate takes the value `1/64`
with mass `1/64`, the value `1/32` with mass `1/64`, and the value `1`
with the remaining mass.  The true-null p-variables are valid, mutually
independent, and constant across both observation times.  The complete
family of four p-variables is mutually independent at each deterministic
observation time.  A measurable, surjective `Bool`-valued random time `T` is
defined using only the fourth uniform coordinate, so `T` is independent
of the joint true-null p-value vector.  At each fixed time the fourth
coordinate is reversed conditional on the true values and time,
preserving its uniform law; at the selected time this makes the
non-null p-value `1/64` precisely when one true p-value is `1/32` and
the other true p-values are `1`, and otherwise makes it `1`.
Nevertheless, the expected false discovery proportion of eBH applied to
the reciprocal p-values at the random time `T` strictly exceeds `1/16`.

## Main statements

* `ProbabilityTheory.exists_lintegral_fdp_eBH_inv_randomTime_gt_level_of_indepFun`:
  there exist a finite explicit probability space, a probability measure
  on it, a measurable surjective `Bool`-valued random time, and measurable
  p-variables such that the true nulls are valid and constant across
  times, the full family of p-variables is independent at each fixed
  time, the random time is independent of the joint true-null p-value
  vector, and the expected fdp of eBH applied to the reciprocal
  p-values at the random time is strictly greater than `1/16`.

## References

* [EVR26] Answers to open questions in e-values and anytime-valid
  inference, research notes of
  github.com/RemyDegenne/evalues_research, 2026, written and refereed
  by AI agents, Note 34,
  `results/34-stopped-bh-monotone-evidence.md`.

This proves the independent-clock level-loss part of the roadmap.
-/

public section

namespace ProbabilityTheory
/-- At level `1/16` for four indices, if `p j = 1` then `j` is not in
`eBH` applied to the reciprocal p-values. -/
private lemma clock_not_mem_eBH_inv_of_eq_one {p : Fin 4 → ENNReal} {j : Fin 4}
    (hp : p j = 1) :
    j ∉ ProbabilityTheory.eBH (fun i ↦ (p i)⁻¹) (1 / 16 : ENNReal) := by
  intro hmem
  rw [mem_eBH_iff_le_mul_card] at hmem
  have hcard : (ProbabilityTheory.eBH (fun j => (p j)⁻¹)
      (1 / 16 : ENNReal)).card ≤ 4 := by
    calc (ProbabilityTheory.eBH (fun j => (p j)⁻¹)
          (1 / 16 : ENNReal)).card
        ≤ Finset.univ.card := Finset.card_le_univ _
      _ = 4 := by simp
  rw [hp] at hmem
  norm_num at hmem
  rw [← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)] at hmem
  norm_num at hmem
  simp only [one_div] at hcard
  omega
/-- At level `1/16`, if one true index has p-value `1/64` and every other
coordinate has p-value `1`, then eBH applied to the reciprocal p-values
rejects exactly that index, and the false discovery proportion relative
to `Finset.univ.erase 3` is `1`. -/
private theorem eBH_reciprocal_singleton_fdp_eq_one {i : Fin 4} (hi : i ≠ 3)
    (p : Fin 4 → ENNReal)
    (hp_i : p i = 1 / 64)
    (hp_other : ∀ j : Fin 4, j ≠ i → p j = 1) :
    ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal)
        = {i} ∧
      ProbabilityTheory.fdp (Finset.univ.erase 3)
        (ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal)) = 1 := by
  -- Step 1: the singleton `{i}` is self-consistent for the reciprocal
  -- p-values, since its sole e-value is `64`.
  have hself : IsSelfConsistent (fun j => (p j)⁻¹) (1 / 16 : ENNReal) {i} := by
    rw [isSelfConsistent_iff]
    intro j hj
    simp only [Finset.mem_singleton] at hj
    subst hj
    rw [hp_i]
    norm_num
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  -- Step 2: self-consistency gives the lower inclusion `{i} ⊆ eBH`.
  have hi_mem : i ∈ ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal) :=
    hself.subset_eBH (Finset.mem_singleton_self i)
  -- Step 3: no coordinate with p-value `1` can belong to `eBH`.
  have hnot_mem : ∀ j : Fin 4, j ≠ i →
      j ∉ ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal) :=
    fun j hj ↦ clock_not_mem_eBH_inv_of_eq_one (hp_other j hj)
  -- Step 4: the rejection set is exactly `{i}`.
  have hset : ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal) = {i} := by
    ext j
    constructor
    · intro hj
      by_contra hnot
      exact hnot_mem j (by simpa using hnot) hj
    · intro hj
      rw [Finset.mem_singleton] at hj
      subst hj
      exact hi_mem
  refine ⟨hset, ?_⟩
  -- Step 5: the false discovery proportion is `1`.
  rw [hset, fdp_def]
  simp [hi]

/-- At level `1/16`, if one true index has p-value `1/32`, index `3`
has p-value `1/64`, and every other coordinate has p-value `1`, then
eBH applied to the reciprocal p-values rejects exactly `{i, 3}`, and
the false discovery proportion relative to `Finset.univ.erase 3` is
`1/2`. -/
private theorem eBH_reciprocal_pair_fdp_eq_half {i : Fin 4} (hi : i ≠ 3)
    (p : Fin 4 → ENNReal)
    (hp_i : p i = 1 / 32)
    (hp_3 : p 3 = 1 / 64)
    (hp_other : ∀ j : Fin 4, j ≠ i → j ≠ 3 → p j = 1) :
    ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal)
        = {i, 3} ∧
      ProbabilityTheory.fdp (Finset.univ.erase 3)
        (ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal)) = 1 / 2 := by
  -- Step 1: the pair `{i, 3}` is self-consistent for the reciprocal
  -- p-values, since its e-values are `32` and `64`.
  have hself : IsSelfConsistent (fun j => (p j)⁻¹) (1 / 16 : ENNReal) {i, 3} := by
    rw [isSelfConsistent_iff]
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hp_i]
      rw [Finset.card_pair hi]
      norm_num
      rw [mul_assoc]
      norm_num
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
    · rw [hp_3]
      rw [Finset.card_pair hi]
      norm_num
      rw [mul_assoc]
      norm_num
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  -- Step 2: self-consistency gives the lower inclusion `{i, 3} ⊆ eBH`.
  have hi_mem : i ∈ ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal) :=
    hself.subset_eBH (by simp)
  have h3_mem : (3 : Fin 4) ∈ ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal) :=
    hself.subset_eBH (by simp)
  -- Step 3: no coordinate with p-value `1` can belong to `eBH`.
  have hnot_mem : ∀ j : Fin 4, j ≠ i → j ≠ 3 →
      j ∉ ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal) :=
    fun j hji hj3 ↦ clock_not_mem_eBH_inv_of_eq_one (hp_other j hji hj3)
  -- Step 4: the rejection set is exactly `{i, 3}`.
  have hset : ProbabilityTheory.eBH (fun j => (p j)⁻¹) (1 / 16 : ENNReal) = {i, 3} := by
    ext j
    constructor
    · intro hj
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot_mem j hnot.1 hnot.2 hj
    · intro hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hi_mem
      · exact h3_mem
  refine ⟨hset, ?_⟩
  -- Step 5: the false discovery proportion is `1/2`.
  rw [hset, fdp_def]
  have hinter : ({i, 3} : Finset (Fin 4)) ∩ Finset.univ.erase 3 = {i} := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h | rfl, hj⟩
      · exact h
      · exact absurd rfl hj
    · intro hj
      exact ⟨Or.inl hj, by rw [hj]; exact hi⟩
  rw [hinter, Finset.card_singleton, Finset.card_pair hi]
  norm_num

open MeasureTheory Set

/-- The finite clock space: four coordinates, each taking one of
`64` values.  Coordinates `0`, `1`, and `2` encode the true-null
p-values, while coordinate `3` encodes the non-null p-value and the
random-time selection mechanism. -/
private abbrev ClockSpace := Fin 4 → Fin 64

/-- The uniform law on the finite clock space. -/
private noncomputable def clockLaw : Measure ClockSpace :=
  uniformOn Set.univ

/-- The deterministic observation time encoded by coordinate `3`:
`true` when its value is below `32`, and `false` otherwise. -/
private def clockTime (ω : ClockSpace) : Bool :=
  decide ((ω 3).val < 32)

/-- Whether some true-null coordinate has value `1` (the small
p-value `1/32`) while every other true-null coordinate has value at
least `2`.  This predicate depends only on coordinates `≠ 3`. -/
private noncomputable def selectedSmall (ω : ClockSpace) : Bool :=
  decide (∃ i : Fin 4, i ≠ 3 ∧ ω i = 1 ∧
    ∀ j : Fin 4, j ≠ 3 → j ≠ i → 2 ≤ (ω j).val)

/-- The involution on the clock space which reverses coordinate `3`
exactly when the requested time `t` differs from the selected-small
status of `ω`.  All true-null coordinates are left unchanged. -/
private noncomputable def clockPerm (t : Bool) (ω : ClockSpace) :
    ClockSpace :=
  fun j ↦ if j = 3 ∧ t ≠ selectedSmall ω then (ω j).rev else ω j

/-- The permutation `clockPerm t` preserves every true-null
coordinate. -/
private theorem clockPerm_apply_true {t : Bool} {ω : ClockSpace}
    {j : Fin 4} (hj : j ≠ 3) : clockPerm t ω j = ω j := by
  simp [clockPerm, hj]

/-- The permutation `clockPerm t` preserves the selected-small
status, since that status depends only on true-null coordinates. -/
private theorem selectedSmall_clockPerm (t : Bool) (ω : ClockSpace) :
    selectedSmall (clockPerm t ω) = selectedSmall ω := by
  unfold selectedSmall
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi, hi1, hother⟩
    refine ⟨i, hi, ?_, ?_⟩
    · rw [clockPerm_apply_true hi] at hi1
      exact hi1
    · intro j hj3 hji
      have := hother j hj3 hji
      rwa [clockPerm_apply_true hj3] at this
  · rintro ⟨i, hi, hi1, hother⟩
    refine ⟨i, hi, ?_, ?_⟩
    · rw [clockPerm_apply_true hi]
      exact hi1
    · intro j hj3 hji
      simpa only [clockPerm_apply_true hj3] using hother j hj3 hji

/-- The permutation `clockPerm t` is an involution. -/
private theorem clockPerm_involutive (t : Bool) :
    Function.Involutive (clockPerm t) := by
  intro ω
  funext j
  -- Unfolding the definition of `clockPerm` for the coordinatewise identity.
  change (if j = 3 ∧ t ≠ selectedSmall (clockPerm t ω) then
      (clockPerm t ω j).rev else clockPerm t ω j) = ω j
  rw [selectedSmall_clockPerm]
  by_cases h : j = 3 ∧ t ≠ selectedSmall ω
  · simp [clockPerm, h, Fin.rev_rev]
  · simp [clockPerm, h]

/-- The permutation `clockPerm t` preserves the uniform clock law. -/
private theorem clockPerm_map_clockLaw (t : Bool) :
    Measure.map (clockPerm t) clockLaw = clockLaw := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs]
  unfold clockLaw
  rw [uniformOn_univ, uniformOn_univ]
  rw [Measure.count_apply hs,
    Measure.count_apply (measurable_of_finite _ hs)]
  rw [Set.encard_preimage_of_bijective
    (clockPerm_involutive t).bijective]
open scoped ENNReal
/-- The true-null p-value encoded by a clock coordinate. -/
private noncomputable def trueP : Fin 64 → ℝ≥0∞ :=
  fun x ↦ if x = 0 then 1 / 64 else if x = 1 then 1 / 32 else 1

/-- The p-value encoded by coordinate `i` before applying the clock
permutation. -/
private noncomputable def baseP (i : Fin 4) (x : Fin 64) : ℝ≥0∞ :=
  if i = 3 then (if x.val < 32 then 1 / 64 else 1) else trueP x

/-- The p-value of hypothesis `i` at deterministic time `t`. -/
private noncomputable def clockP (t : Bool) (i : Fin 4)
    (ω : ClockSpace) : ℝ≥0∞ :=
  baseP i (clockPerm t ω i)

private theorem clockP_true_eq {t : Bool} {i : Fin 4} (hi : i ≠ 3)
    (ω : ClockSpace) : clockP t i ω = trueP (ω i) := by
  simp [clockP, baseP, clockPerm_apply_true hi, hi]

private theorem clockLaw_eq_pi :
    clockLaw = Measure.pi (fun _ : Fin 4 ↦
      uniformOn (Set.univ : Set (Fin 64))) := by
  unfold clockLaw
  have huniv : (Set.univ : Set ClockSpace) =
      Set.pi Set.univ (fun _ : Fin 4 ↦ (Set.univ : Set (Fin 64))) := by
    simp [Set.pi_univ]
  rw [huniv, uniformOn_pi]

private theorem iIndepFun_coord :
    iIndepFun (fun i (ω : ClockSpace) ↦ ω i) clockLaw := by
  rw [clockLaw_eq_pi]
  exact iIndepFun_pi
    (μ := fun _ : Fin 4 ↦ uniformOn (Set.univ : Set (Fin 64)))
    (X := fun (_ : Fin 4) (x : Fin 64) ↦ x)
    (fun _ ↦ aemeasurable_id)

private theorem iIndepFun_baseP :
    iIndepFun (fun i (ω : ClockSpace) ↦ baseP i (ω i)) clockLaw := by
  have h := iIndepFun_coord.comp (fun i ↦ baseP i)
    (fun i ↦ measurable_of_finite (baseP i))
  simpa only [Function.comp_def] using h

private theorem iIndepFun_clockP (t : Bool) :
    iIndepFun (fun i (ω : ClockSpace) ↦ clockP t i ω) clockLaw := by
  have : IsProbabilityMeasure clockLaw := by
    unfold clockLaw
    infer_instance
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun _ ↦ (measurable_of_finite _).aemeasurable)).2 ?_
  have hjoint : Measure.map (fun ω : ClockSpace ↦ fun i ↦ clockP t i ω) clockLaw
      = Measure.map (fun ω' : ClockSpace ↦ fun i ↦ baseP i (ω' i)) clockLaw := by
    have hcomp : (fun ω : ClockSpace ↦ fun i ↦ clockP t i ω)
        = (fun ω' : ClockSpace ↦ fun i ↦ baseP i (ω' i)) ∘ clockPerm t := by
      funext ω i
      rfl
    rw [hcomp,
      ← Measure.map_map
        (measurable_of_finite (fun ω' : ClockSpace ↦ fun i ↦ baseP i (ω' i)))
        (measurable_of_finite (clockPerm t)),
      clockPerm_map_clockLaw]
  have hmarg : ∀ i : Fin 4,
      Measure.map (fun ω : ClockSpace ↦ clockP t i ω) clockLaw
        = Measure.map (fun ω' : ClockSpace ↦ baseP i (ω' i)) clockLaw := by
    intro i
    have hcomp : (fun ω : ClockSpace ↦ clockP t i ω)
        = (fun ω' : ClockSpace ↦ baseP i (ω' i)) ∘ clockPerm t := by
      funext ω
      rfl
    rw [hcomp,
      ← Measure.map_map
        (measurable_of_finite (fun ω' : ClockSpace ↦ baseP i (ω' i)))
        (measurable_of_finite (clockPerm t)),
      clockPerm_map_clockLaw]
  rw [hjoint]
  simp_rw [hmarg]
  exact iIndepFun_baseP.map_fun_eq_pi_map
    (fun _ ↦ (measurable_of_finite _).aemeasurable)

private theorem trueP_isPVar :
    IsPVar trueP {uniformOn (Set.univ : Set (Fin 64))} := by
  rw [isPVar_singleton_iff]
  refine ⟨measurable_of_finite _, fun a ↦ ?_⟩
  have hsmall : (1 / 64 : ℝ≥0∞) < 1 / 32 := by norm_num
  have hmid : (1 / 32 : ℝ≥0∞) < 1 := by norm_num
  by_cases ha1 : (1 : ℝ≥0∞) ≤ a
  · exact le_trans (prob_le_one) ha1
  by_cases ha : a < 1 / 64
  · have hev : {x : Fin 64 | trueP x ≤ a} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases hx0 : x = 0
      · have hval : trueP x = 1 / 64 := by simp [trueP, hx0]
        rw [hval]
        exact not_le.mpr ha
      · by_cases hx1 : x = 1
        · have hval : trueP x = 1 / 32 := by simp [trueP, hx1]
          rw [hval]
          exact not_le.mpr (lt_trans ha hsmall)
        · have hval : trueP x = 1 := by simp [trueP, hx0, hx1]
          rw [hval]
          exact not_le.mpr (lt_trans ha (lt_trans hsmall hmid))
    rw [hev]
    simp
  have ha : 1 / 64 ≤ a := le_of_not_gt ha
  by_cases ha2 : a < 1 / 32
  · have hev : {x : Fin 64 | trueP x ≤ a} = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hx
        by_contra hx0
        by_cases hx1 : x = 1
        · have hval : trueP x = 1 / 32 := by simp [trueP, hx1]
          rw [hval] at hx
          exact not_le.mpr ha2 hx
        · have hval : trueP x = 1 := by simp [trueP, hx0, hx1]
          rw [hval] at hx
          exact not_le.mpr (lt_trans ha2 hmid) hx
      · intro hx
        subst hx
        have hval : trueP (0 : Fin 64) = 1 / 64 := by simp [trueP]
        rw [hval]
        exact ha
    rw [hev]
    have hmeas : uniformOn (Set.univ : Set (Fin 64)) ({0} : Set (Fin 64)) = 1 / 64 := by
      rw [uniformOn_univ, Measure.count_apply (measurableSet_singleton _),
        Set.encard_singleton]
      norm_num [Set.encard_univ]
    rw [hmeas]
    exact ha
  have ha2 : 1 / 32 ≤ a := le_of_not_gt ha2
  have hev : {x : Fin 64 | trueP x ≤ a} = {0, 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx01
      push Not at hx01
      have hval : trueP x = 1 := by simp [trueP, hx01.1, hx01.2]
      rw [hval] at hx
      exact ha1 hx
    · rintro (rfl | rfl)
      · have hval : trueP (0 : Fin 64) = 1 / 64 := by simp [trueP]
        rw [hval]
        exact ha
      · have hval : trueP (1 : Fin 64) = 1 / 32 := by
          simp [trueP, (by norm_num : (1 : Fin 64) ≠ 0)]
        rw [hval]
        exact ha2
  rw [hev]
  have hmeas : uniformOn (Set.univ : Set (Fin 64)) ({0, 1} : Set (Fin 64)) = 1 / 32 := by
    rw [uniformOn_univ,
      Measure.count_apply (measurableSet_singleton _ |>.insert _),
      Set.encard_pair (by decide : (0 : Fin 64) ≠ 1)]
    norm_num [Set.encard_univ]
    rw [← one_div (32 : ENNReal),
      ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hmeas]
  exact ha2

private theorem clockLaw_map_eval (i : Fin 4) :
    clockLaw.map (fun ω : ClockSpace ↦ ω i) =
      uniformOn (Set.univ : Set (Fin 64)) := by
  rw [clockLaw_eq_pi]
  exact (measurePreserving_eval (fun _ : Fin 4 ↦ uniformOn (Set.univ : Set (Fin 64))) i).map_eq

private theorem clockP_isPVar {t : Bool} {i : Fin 4} (hi : i ≠ 3) :
    IsPVar (clockP t i) {clockLaw} := by
  rw [isPVar_singleton_iff]
  refine ⟨measurable_of_finite _, fun a ↦ ?_⟩
  have hev : {ω : ClockSpace | clockP t i ω ≤ a} =
      (fun ω : ClockSpace ↦ ω i) ⁻¹' {x : Fin 64 | trueP x ≤ a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [clockP_true_eq hi]
  have hs : MeasurableSet {x : Fin 64 | trueP x ≤ a} := (Set.toFinite _).measurableSet
  rw [hev,
    ← Measure.map_apply (measurable_of_finite (fun ω : ClockSpace ↦ ω i)) hs,
    clockLaw_map_eval]
  exact (isPVar_singleton_iff.mp trueP_isPVar).2 a

private theorem indepFun_clockTime_trueNull :
    IndepFun clockTime (fun ω (i : {i : Fin 4 // i ≠ 3}) ↦ clockP false i ω) clockLaw := by
  have hdisj : Disjoint ({3} : Set (Fin 4)) {i : Fin 4 | i ≠ 3} := by
    rw [Set.disjoint_singleton_left]
    simp
  have h := iIndepFun.indepFun_set ({3} : Set (Fin 4)) {i : Fin 4 | i ≠ 3} hdisj
    iIndepFun_coord (fun _ ↦ measurable_of_finite _)
  have hcomp := h.comp
    (φ := fun v : {i // i ∈ ({3} : Set (Fin 4))} → Fin 64 ↦
      decide ((v ⟨3, by simp⟩).val < 32))
    (ψ := fun v : {i // i ∈ {i : Fin 4 | i ≠ 3}} → Fin 64 ↦
      fun i : {i : Fin 4 // i ≠ 3} ↦ trueP (v ⟨i.val, i.property⟩))
    (measurable_of_finite _)
    (measurable_of_finite _)
  have htrue : (fun ω (i : {i : Fin 4 // i ≠ 3}) ↦ clockP false i ω)
      = (fun ω i ↦ trueP (ω i)) := by
    funext ω i
    rw [clockP_true_eq i.property]
  rw [htrue]
  -- Unfolding the definition of `clockTime` as `decide ((ω 3).val < 32)`.
  change IndepFun (fun ω : ClockSpace ↦ decide ((ω 3).val < 32))
    (fun ω (i : {i : Fin 4 // i ≠ 3}) ↦ trueP (ω i)) clockLaw
  simpa only [Function.comp_def] using hcomp

private theorem clockP_clockTime_three (ω : ClockSpace) :
    clockP (clockTime ω) 3 ω = if selectedSmall ω = true then 1 / 64 else 1 := by
  have hlt : (ω 3).val < 64 := (ω 3).isLt
  cases hs : selectedSmall ω <;> by_cases h : (ω 3).val < 32 <;>
    simp [clockP, baseP, clockPerm, clockTime, hs, h] <;> omega

private def clockEvent (k : Fin 3 × Bool) : Set ClockSpace :=
  {ω : ClockSpace | ω (k.1.castSucc : Fin 4) = (if k.2 then 1 else 0) ∧
    ∀ j : Fin 4, j ≠ 3 → j ≠ (k.1.castSucc : Fin 4) → 2 ≤ (ω j).val}

private theorem clockEvent_j0_ne_three (k : Fin 3 × Bool) :
    (k.1.castSucc : Fin 4) ≠ 3 :=
  Fin.castSucc_ne_last k.1

private theorem clockEvent_eq_pi (k : Fin 3 × Bool) :
    clockEvent k = Set.univ.pi (fun j : Fin 4 ↦
      if j = (k.1.castSucc : Fin 4) then {(if k.2 then 1 else 0 : Fin 64)}
      else if j = 3 then Set.univ else Set.Ici 2) := by
  ext ω
  simp only [clockEvent, Set.mem_ofPred_eq, Set.mem_univ_pi]
  constructor
  · rintro ⟨h0, hrest⟩ j
    by_cases hj0 : j = (k.1.castSucc : Fin 4)
    · subst hj0
      simp [h0]
    · by_cases hj3 : j = 3
      · subst j
        simp [Ne.symm (clockEvent_j0_ne_three k)]
      · simp only [hj0, hj3, ite_false, Set.mem_Ici]
        exact hrest j hj3 hj0
  · intro h
    refine ⟨?_, ?_⟩
    · have hj := h (k.1.castSucc : Fin 4)
      simpa using hj
    · intro j hj3 hj0
      have hj := h j
      simp only [hj0, hj3, ite_false, Set.mem_Ici] at hj
      exact hj

private theorem clockLaw_clockEvent (k : Fin 3 × Bool) :
    clockLaw (clockEvent k) = (1 / 64 : ENNReal) * (62 / 64) ^ 2 := by
  have hs : ∀ x : Fin 64, uniformOn (Set.univ : Set (Fin 64)) {x} = 1 / 64 := by
    intro x
    rw [uniformOn_univ, Measure.count_apply (Set.toFinite _).measurableSet,
      Set.encard_singleton]
    norm_num
  have hIci : uniformOn (Set.univ : Set (Fin 64)) (Set.Ici 2) = 62 / 64 := by
    rw [uniformOn_univ, Measure.count_apply (Set.toFinite _).measurableSet,
      ← Finset.coe_Ici, Set.encard_coe_eq_coe_finsetCard, Fin.card_Ici]
    norm_num
  rw [clockEvent_eq_pi, clockLaw_eq_pi, Measure.pi_pi, Fin.prod_univ_four]
  rcases k with ⟨i, b⟩
  fin_cases i <;> simp [hs, hIci] <;> ring

private noncomputable def clockFDP (ω : ClockSpace) : ENNReal :=
  fdp (Finset.univ.erase 3)
    (eBH (fun j ↦ (clockP (clockTime ω) j ω)⁻¹) (1 / 16))

private theorem clockEvent_unique {k l : Fin 3 × Bool} {ω : ClockSpace}
    (hk : ω ∈ clockEvent k) (hl : ω ∈ clockEvent l) : k = l := by
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hl1, hl2⟩ := hl
  have hfirst : k.1 = l.1 := by
    by_contra hne
    have hcast : (k.1.castSucc : Fin 4) ≠ (l.1.castSucc : Fin 4) :=
      fun h => hne (Fin.castSucc_injective 3 h)
    have hge := hk2 (l.1.castSucc : Fin 4) (Fin.castSucc_ne_last l.1) (Ne.symm hcast)
    rw [hl1] at hge
    cases hl2' : l.2 <;> simp [hl2'] at hge
  apply Prod.ext hfirst
  rw [hfirst] at hk1
  have heq : (if k.2 then 1 else 0 : Fin 64) = (if l.2 then 1 else 0) :=
    hk1.symm.trans hl1
  cases hk2' : k.2 <;> cases hl2' : l.2 <;> simp [hk2', hl2'] at heq ⊢

private theorem clockFDP_on_event (k : Fin 3 × Bool) (ω : ClockSpace)
    (hω : ω ∈ clockEvent k) :
    clockFDP ω = if k.2 then 1 / 2 else 1 := by
  obtain ⟨i, b⟩ := k
  obtain ⟨hωi, hωother⟩ := hω
  change ω i.castSucc = (if b then 1 else 0) at hωi
  have hi3 : (i.castSucc : Fin 4) ≠ 3 := Fin.castSucc_ne_last i
  have htrue : ∀ j : Fin 4, j ≠ 3 → j ≠ (i.castSucc : Fin 4) →
      clockP (clockTime ω) j ω = 1 := by
    intro j hj3 hji
    rw [clockP_true_eq hj3]
    have hge := hωother j hj3 hji
    have h0 : ω j ≠ 0 := by
      intro h
      rw [h] at hge
      norm_num at hge
    have h1 : ω j ≠ 1 := by
      intro h
      rw [h] at hge
      norm_num at hge
    simp [trueP, h0, h1]
  cases hb : b with
  | true =>
      have hsel : selectedSmall ω = true := by
        unfold selectedSmall
        apply decide_eq_true_eq.mpr
        exact ⟨i.castSucc, hi3, by simpa [hb] using hωi, hωother⟩
      have hp3 : clockP (clockTime ω) 3 ω = 1 / 64 := by
        rw [clockP_clockTime_three, hsel]
        simp
      have hpi : clockP (clockTime ω) (i.castSucc : Fin 4) ω = 1 / 32 := by
        rw [clockP_true_eq hi3]
        have hval : ω i.castSucc = 1 := by simpa [hb] using hωi
        rw [hval]
        simp [trueP]
      have hpair := (eBH_reciprocal_pair_fdp_eq_half hi3
        (fun j ↦ clockP (clockTime ω) j ω) hpi hp3
        (fun j hj h3 => htrue j h3 hj)).2
      simpa [clockFDP, hb] using hpair
  | false =>
      have hsel : selectedSmall ω = false := by
        unfold selectedSmall
        apply decide_eq_false_iff_not.mpr
        rintro ⟨j, hj3, hj1, _⟩
        by_cases hj : j = i.castSucc
        · subst j
          have hval : ω i.castSucc = 0 := by simpa [hb] using hωi
          rw [hval] at hj1
          norm_num at hj1
        · have hge := hωother j hj3 hj
          rw [hj1] at hge
          norm_num at hge
      have hp3 : clockP (clockTime ω) 3 ω = 1 := by
        rw [clockP_clockTime_three, hsel]
        simp
      have hpi : clockP (clockTime ω) (i.castSucc : Fin 4) ω = 1 / 64 := by
        rw [clockP_true_eq hi3]
        have hval : ω i.castSucc = 0 := by simpa [hb] using hωi
        rw [hval]
        simp [trueP]
      have hsing := (eBH_reciprocal_singleton_fdp_eq_one hi3
        (fun j ↦ clockP (clockTime ω) j ω) hpi
        (fun j hj => by
          by_cases h3 : j = 3
          · subst h3; exact hp3
          · exact htrue j h3 hj)).2
      simpa [clockFDP, hb] using hsing

private theorem clockFDP_lintegral_gt : (1 / 16 : ENNReal) < ∫⁻ ω, clockFDP ω ∂clockLaw := by
  let w : Fin 3 × Bool → ENNReal := fun k ↦ if k.2 then 1 / 2 else 1
  let f : Fin 3 × Bool → ClockSpace → ENNReal :=
    fun k ↦ (clockEvent k).indicator (fun _ : ClockSpace ↦ w k)
  have hpoint : ∀ ω : ClockSpace, ∑ k, f k ω ≤ clockFDP ω := by
    intro ω
    by_cases h : ∃ k, ω ∈ clockEvent k
    · obtain ⟨k, hk⟩ := h
      have hsum : ∑ l, f l ω = f k ω := by
        apply Finset.sum_eq_single k
        · intro l _ hlk
          have hnot : ω ∉ clockEvent l := by
            intro hl
            exact hlk (clockEvent_unique (k := l) (l := k) hl hk)
          simp [f, Set.indicator_of_notMem hnot]
        · intro hknot
          exact absurd (Finset.mem_univ k) hknot
      rw [hsum]
      simp only [f, Set.indicator_of_mem hk]
      exact le_of_eq (clockFDP_on_event k ω hk).symm
    · have hn (k : Fin 3 × Bool) : ω ∉ clockEvent k := fun hk ↦ h ⟨k, hk⟩
      have hzero : ∀ k, f k ω = 0 := by
        intro k
        simp [f, Set.indicator_of_notMem (hn k)]
      simp [hzero]
  have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin 3 × Bool)), Measurable (f k) := by
    intro k _
    exact measurable_of_finite _
  have hint : ∀ k, ∫⁻ ω, f k ω ∂clockLaw = w k * ((1 / 64 : ENNReal) * (62 / 64) ^ 2) := by
    intro k
    simp only [f]
    rw [lintegral_indicator_const (Set.toFinite _).measurableSet, clockLaw_clockEvent]
  calc (1 / 16 : ENNReal)
      < ∑ k, w k * ((1 / 64 : ENNReal) * (62 / 64) ^ 2) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
        simp only [Fintype.sum_bool, w, Bool.false_eq_true, ite_false, ite_true,
          one_mul]
        rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
        repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]
    _ = ∑ k, ∫⁻ ω, f k ω ∂clockLaw := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hint k]
    _ = ∫⁻ ω, ∑ k, f k ω ∂clockLaw := by
        rw [lintegral_finsetSum Finset.univ hmeas]
    _ ≤ ∫⁻ ω, clockFDP ω ∂clockLaw := by
        exact lintegral_mono hpoint

/-- Independent-time level-loss phenomenon of [EVR26, Note 34]: even when the
true-null p-variables are valid, mutually independent, and constant across
two deterministic observation times, and the full family of p-variables is
mutually independent at each deterministic time, applying eBH to reciprocal
p-values at a random time independent of the true-null p-value vector can
produce expected false discovery proportion strictly above the nominal level
`1 / 16`. -/
theorem exists_lintegral_fdp_eBH_inv_randomTime_gt_level_of_indepFun :
    ∃ (P : Measure (Fin 4 → Fin 64)) (p : Bool → Fin 4 → (Fin 4 → Fin 64) → ENNReal)
      (T : (Fin 4 → Fin 64) → Bool),
      IsProbabilityMeasure P ∧ Measurable T ∧ Function.Surjective T ∧
      (∀ t i, Measurable (p t i)) ∧
      (∀ t i, i ≠ 3 → IsPVar (p t i) {P}) ∧
      (∀ i, i ≠ 3 → ∀ ω, p false i ω = p true i ω) ∧
      (∀ t, iIndepFun (p t) P) ∧
      IndepFun T (fun ω (i : {i : Fin 4 // i ≠ 3}) ↦ p false i ω) P ∧
      (1 / 16 : ENNReal) <
        ∫⁻ ω, fdp (Finset.univ.erase 3)
          (eBH (fun i ↦ (p (T ω) i ω)⁻¹) (1 / 16)) ∂P := by
  have hP : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  refine ⟨clockLaw, clockP, clockTime, hP, measurable_of_finite _,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    by_cases hb : b = true
    · refine ⟨fun _ ↦ 0, ?_⟩
      simp [clockTime, hb]
    · have hb' : b = false := by cases b <;> simp_all
      refine ⟨fun _ ↦ 63, ?_⟩
      simp [clockTime, hb']
  · intro t i
    exact measurable_of_finite _
  · intro t i hi
    exact clockP_isPVar (t := t) hi
  · intro i hi ω
    simp only [clockP_true_eq hi]
  · intro t
    exact iIndepFun_clockP t
  · exact ⟨indepFun_clockTime_trueNull, clockFDP_lintegral_gt⟩

end ProbabilityTheory
