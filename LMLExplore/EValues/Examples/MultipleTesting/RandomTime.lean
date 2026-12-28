/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.Simes
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# The Benjamini–Hochberg procedure at a random time independent of the true nulls

The Benjamini–Hochberg procedure (BH) at level `α` on p-values `p` is e-BH applied to the e-values
`p⁻¹`. This file gives p-values observed at two times and a random time `T`, independent of the
p-values of the true nulls, such that BH at the time `T` has false discovery rate above its level
[EVR26, Note 34]. The p-values of the true nulls do not change with time, and at each fixed time
all the p-values are independent.

The sample space is `Fin 4 → Fin 64` with the uniform law, the level is `1 / 16`, and the
hypotheses `0`, `1` and `2` are the true nulls. The p-value of a true null `i` is a function of the
coordinate `i`: it is `1 / 64` with probability `1 / 64`, `1 / 32` with probability `1 / 64`, and
`1` otherwise. The time `T` is a function of the coordinate `3`, so that it is independent of the
p-values of the true nulls. The p-value of the hypothesis `3` at a fixed time is `1 / 64` or `1`,
with probability `1 / 2` each, and is a function of the coordinate `3`, which is reversed or not
according to the time and the coordinates of the true nulls. Reversing preserves the uniform law,
so that at a fixed time the four p-values are independent. At the time `T`, the p-value of the
hypothesis `3` is `1 / 64` exactly when one p-value of a true null is `1 / 32` and the two others
are `1`, in which case BH rejects a true null that it would not reject alone.

## Main statements

* `ProbabilityTheory.exists_iIndepFun_indepFun_lt_lintegral_fdp_eBH_inv`: there are a law on
  `Fin 4 → Fin 64`, p-values for four hypotheses at two times and a random time `T` such that the
  p-values of the three true nulls are p-variables which do not depend on the time, the four
  p-values are independent at each time, `T` is independent of the p-values of the true nulls, and
  BH at level `1 / 16` at the time `T` has false discovery rate above `1 / 16`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, research notes of
  github.com/RemyDegenne/evalues_research, 2026, written and refereed by AI agents, Note 34,
  `results/34-stopped-bh-monotone-evidence.md`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

/-! ### BH at level `1 / 16` on four p-values -/

section BH

variable {p : Fin 4 → ℝ≥0∞} {i : Fin 4}

/-- BH at level `1 / 16` on four p-values does not reject a p-value equal to `1`. -/
private lemma notMem_eBH_inv_of_eq_one (hp : p i = 1) : i ∉ eBH (fun j ↦ (p j)⁻¹) (1 / 16) := by
  intro hi
  have hle := isSelfConsistent_eBH.card_mul_le hi
  have hcard : (#(eBH (fun j ↦ (p j)⁻¹) (1 / 16)) : ℝ≥0∞) ≤ 4 :=
    mod_cast card_le_univ (eBH (fun j ↦ (p j)⁻¹) (1 / 16))
  have h : (4 : ℝ≥0∞) ≤ 4 / 16 := by
    simpa [hp, ENNReal.div_eq_inv_mul] using hle.trans (mul_le_mul_right hcard (1 / 16))
  norm_num [ENNReal.le_div_iff_mul_le] at h

/-- BH at level `1 / 16` on four p-values rejects exactly `R` when the p-values of `R` are at most
`#R / 64` and the p-values outside `R` are `1`. -/
private lemma eBH_inv_eq {R : Finset (Fin 4)} (hR : ∀ j ∈ R, p j ≤ #R / 64)
    (hp : ∀ j ∉ R, p j = 1) : eBH (fun j ↦ (p j)⁻¹) (1 / 16) = R := by
  refine Subset.antisymm (fun j hj ↦ by_contra fun h ↦ notMem_eBH_inv_of_eq_one (hp j h) hj)
    ((isSelfConsistent_inv_iff (by simp) (by simp)).2 fun j hj ↦ ?_).subset_eBH
  have h : (4 : ℝ≥0∞) * 64⁻¹ = 16⁻¹ :=
    (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (by norm_num)
  calc (Fintype.card (Fin 4) : ℝ≥0∞) * p j ≤ 4 * (#R / 64) := by
        rw [Fintype.card_fin, Nat.cast_ofNat]
        gcongr
        exact hR j hj
    _ = 1 / 16 * #R := by rw [one_div, ← h, div_eq_mul_inv]; ring

/-- One p-value `1 / 64` of a true null, the others being `1`: BH rejects this true null only. -/
private lemma fdp_eBH_inv_eq_one (hi : i ≠ 3) (hpi : p i = 1 / 64) (hp : ∀ j ≠ i, p j = 1) :
    fdp (univ.erase 3) (eBH (fun j ↦ (p j)⁻¹) (1 / 16)) = 1 := by
  rw [eBH_inv_eq (R := {i}) (by simp [hpi]) (by simpa using hp)]
  simp [fdp_def, hi]

/-- One p-value `1 / 32` of a true null, the p-value `1 / 64` for the false null, the others being
`1`: BH rejects this true null and the false null. -/
private lemma fdp_eBH_inv_eq_half (hi : i ≠ 3) (hpi : p i = 1 / 32) (hp3 : p 3 = 1 / 64)
    (hp : ∀ j ≠ i, j ≠ 3 → p j = 1) :
    fdp (univ.erase 3) (eBH (fun j ↦ (p j)⁻¹) (1 / 16)) = 1 / 2 := by
  have h : (1 / 32 : ℝ≥0∞) = 2 / 64 :=
    (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (by norm_num)
  have h' : (64 : ℝ≥0∞)⁻¹ ≤ 2 / 64 := by rw [← one_div]; gcongr; norm_num
  rw [eBH_inv_eq (R := {i, 3}) (by simp [card_pair hi, hpi, hp3, h, h']) (by simpa using hp)]
  simp [fdp_def, card_pair hi, insert_inter_of_mem, hi]

end BH

/-! ### The p-values and the time -/

/-- The sample space: the coordinates `0`, `1` and `2` give the p-values of the true nulls, and the
coordinate `3` gives the time and the p-value of the false null. -/
private abbrev ClockSpace := Fin 4 → Fin 64

/-- The uniform law on the sample space. -/
private noncomputable abbrev clockLaw : Measure ClockSpace := uniformOn Set.univ

/-- The random time, a function of the coordinate `3`: `true` when it is below `32`, and `false`
otherwise. -/
private def clockTime (ω : ClockSpace) : Bool := decide ((ω 3).val < 32)

/-- Whether one coordinate of a true null is `1` (the p-value `1 / 32`) and the two others are at
least `2` (the p-value `1`). -/
private def selectedSmall (ω : ClockSpace) : Bool :=
  decide (∃ i ≠ 3, ω i = 1 ∧ ∀ j ≠ 3, j ≠ i → 2 ≤ ω j)

/-- Reverse the coordinate `3` when `t` differs from `selectedSmall ω`. -/
private def clockPerm (t : Bool) (ω : ClockSpace) : ClockSpace :=
  fun j ↦ if j = 3 ∧ t ≠ selectedSmall ω then (ω j).rev else ω j

/-- The p-value of a true null, as a function of its coordinate. -/
private noncomputable def trueP (x : Fin 64) : ℝ≥0∞ :=
  if x = 0 then 1 / 64 else if x = 1 then 1 / 32 else 1

private lemma trueP_of_two_le {x : Fin 64} (hx : 2 ≤ x) : trueP x = 1 := by
  have h0 : x ≠ 0 := by omega
  have h1 : x ≠ 1 := by omega
  simp [trueP, h0, h1]

/-- The p-value of the hypothesis `i` as a function of the coordinate `i`, before the reversal. -/
private noncomputable def baseP (i : Fin 4) (x : Fin 64) : ℝ≥0∞ :=
  if i = 3 then if x.val < 32 then 1 / 64 else 1 else trueP x

/-- The p-value of the hypothesis `i` at the fixed time `t`. -/
private noncomputable def clockP (t : Bool) (i : Fin 4) : ClockSpace → ℝ≥0∞ :=
  (fun ω ↦ baseP i (ω i)) ∘ clockPerm t

private lemma clockPerm_of_ne_three (t : Bool) (ω : ClockSpace) {j : Fin 4} (hj : j ≠ 3) :
    clockPerm t ω j = ω j := by
  simp [clockPerm, hj]

/-- The p-values of the true nulls do not depend on the time. -/
private lemma clockP_of_ne_three (t : Bool) {i : Fin 4} (hi : i ≠ 3) :
    clockP t i = trueP ∘ fun ω ↦ ω i := by
  ext ω
  simp [clockP, baseP, clockPerm_of_ne_three t ω hi, hi]

private lemma selectedSmall_clockPerm (t : Bool) (ω : ClockSpace) :
    selectedSmall (clockPerm t ω) = selectedSmall ω := by
  rw [selectedSmall, selectedSmall, decide_eq_decide]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  simp +contextual only [clockPerm_of_ne_three, hi, ne_eq, not_false_eq_true]

private lemma clockPerm_involutive (t : Bool) : Function.Involutive (clockPerm t) := by
  intro ω
  ext j
  by_cases h : j = 3 ∧ t ≠ selectedSmall ω
  · rw [clockPerm, selectedSmall_clockPerm, ite_eq_left h, clockPerm, ite_eq_left h, Fin.rev_rev]
  · rw [clockPerm, selectedSmall_clockPerm, ite_eq_right h, clockPerm, ite_eq_right h]

/-- At the random time, the p-value of the false null is `1 / 64` when `selectedSmall ω` holds, and
`1` otherwise. -/
private lemma clockP_clockTime_three (ω : ClockSpace) :
    clockP (clockTime ω) 3 ω = if selectedSmall ω then 1 / 64 else 1 := by
  cases hs : selectedSmall ω <;> by_cases h : (ω 3).val < 32 <;>
    simp [clockP, baseP, clockPerm, clockTime, hs, h] <;> omega

/-! ### Validity and independence -/

private lemma clockLaw_eq_pi :
    clockLaw = Measure.pi fun _ ↦ uniformOn (Set.univ : Set (Fin 64)) := by
  rw [← uniformOn_pi, Set.pi_univ]

private lemma map_clockPerm (t : Bool) : clockLaw.map (clockPerm t) = clockLaw :=
  (clockPerm_involutive t).toPerm.map_uniformOn_univ

private lemma iIndepFun_coord : iIndepFun (fun i (ω : ClockSpace) ↦ ω i) clockLaw := by
  rw [clockLaw_eq_pi]
  exact iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id

/-- The four p-values are independent at each fixed time. -/
private lemma iIndepFun_clockP (t : Bool) : iIndepFun (clockP t) clockLaw := by
  refine (iIndepFun_map_iff (measurable_of_finite (clockPerm t)).aemeasurable
    fun _ ↦ (measurable_of_finite _).aemeasurable).1 ?_
  rw [map_clockPerm]
  exact iIndepFun_coord.comp baseP fun _ ↦ measurable_of_finite _

/-- The random time is independent of the p-values of the true nulls. -/
private lemma indepFun_clockTime :
    IndepFun clockTime (fun ω (i : {i : Fin 4 // i ≠ 3}) ↦ clockP false i ω) clockLaw := by
  have hp : (fun ω (i : {i : Fin 4 // i ≠ 3}) ↦ clockP false i ω) = fun ω i ↦ trueP (ω i) := by
    ext ω i
    rw [clockP_of_ne_three false i.property, Function.comp_apply]
  have hT : clockTime = fun ω ↦ decide ((ω 3).val < 32) := by
    ext ω
    rw [clockTime]
  have h := (iIndepFun_coord.indepFun_set {3} {i | i ≠ 3} (by simp)
    fun _ ↦ measurable_of_finite _).comp
    (φ := fun v ↦ decide ((v ⟨3, rfl⟩).val < 32))
    (ψ := fun v (i : {i : Fin 4 // i ≠ 3}) ↦ trueP (v ⟨i, i.property⟩))
    (measurable_of_finite _) (measurable_of_finite _)
  simpa only [hp, hT, Function.comp_def] using h

private lemma uniformOn_univ_coe (s : Finset (Fin 64)) :
    uniformOn (Set.univ : Set (Fin 64)) s = #s / 64 := by
  simp [uniformOn_univ]

private lemma isPVar_trueP : IsPVar trueP {uniformOn (Set.univ : Set (Fin 64))} := by
  refine isPVar_singleton_iff.2 ⟨measurable_of_finite _, fun a ↦ ?_⟩
  have hle (s : Finset (Fin 64)) (hs : ∀ x ∉ s, a < trueP x) :
      uniformOn Set.univ {x | trueP x ≤ a} ≤ #s / 64 :=
    (measure_mono fun x hx ↦ by_contra fun h ↦ (hs x h).not_ge hx).trans_eq (uniformOn_univ_coe s)
  have h64 : (1 / 64 : ℝ≥0∞) < 1 / 32 := by norm_num
  have h32 : (2 / 64 : ℝ≥0∞) = 1 / 32 :=
    (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (by norm_num)
  -- `trueP` is `1 / 64` at `0`, `1 / 32` at `1` and `1` elsewhere.
  rcases le_or_gt 1 a with h1 | h1
  · exact prob_le_one.trans h1
  rcases le_or_gt (1 / 32) a with h2 | h2
  · refine (hle {0, 1} fun x hx ↦ ?_).trans (by simpa [h32] using h2)
    simp_all [trueP]
  rcases le_or_gt (1 / 64) a with h3 | h3
  · refine (hle {0} fun x hx ↦ ?_).trans (by simpa using h3)
    rw [trueP, ite_eq_right (by simpa using hx)]
    split_ifs <;> assumption
  · refine (hle ∅ fun x _ ↦ ?_).trans (by simp)
    rw [trueP]
    split_ifs <;> assumption

private lemma isPVar_clockP (t : Bool) {i : Fin 4} (hi : i ≠ 3) :
    IsPVar (clockP t i) {clockLaw} := by
  have hmap : clockLaw.map (fun ω ↦ ω i) = uniformOn Set.univ := by
    rw [clockLaw_eq_pi]
    exact (measurePreserving_eval _ i).map_eq
  rw [clockP_of_ne_three t hi]
  exact IsPVar.comp (measurable_pi_apply i) (by simpa [hmap] using isPVar_trueP)

/-! ### The false discovery rate at the random time -/

/-- The false discovery proportion of BH at level `1 / 16` at the random time. -/
private noncomputable def clockFDP (ω : ClockSpace) : ℝ≥0∞ :=
  fdp (univ.erase 3) (eBH (fun i ↦ (clockP (clockTime ω) i ω)⁻¹) (1 / 16))

/-- The event that the coordinate of the true null `k.1` is `1` (if `k.2` holds) or `0` (otherwise),
and that the coordinates of the two other true nulls are at least `2`. -/
private def clockEvent (k : Fin 3 × Bool) : Set ClockSpace :=
  {ω | ω k.1.castSucc = (if k.2 then 1 else 0) ∧ ∀ j ≠ 3, j ≠ k.1.castSucc → 2 ≤ ω j}

private lemma mem_clockEvent {k : Fin 3 × Bool} {ω : ClockSpace} :
    ω ∈ clockEvent k ↔
      ω k.1.castSucc = (if k.2 then 1 else 0) ∧ ∀ j ≠ 3, j ≠ k.1.castSucc → 2 ≤ ω j :=
  Iff.rfl

private lemma clockLaw_clockEvent (k : Fin 3 × Bool) :
    clockLaw (clockEvent k) = 1 / 64 * (62 / 64) ^ 2 := by
  have h1 (x : Fin 64) : uniformOn (Set.univ : Set (Fin 64)) {x} = 1 / 64 := by
    simpa using uniformOn_univ_coe {x}
  have h2 : uniformOn (Set.univ : Set (Fin 64)) (Set.Ici 2) = 62 / 64 := by
    simpa using uniformOn_univ_coe (Finset.Ici 2)
  have hpi : clockEvent k = Set.univ.pi fun j ↦ if j = 3 then Set.univ else
      if j = k.1.castSucc then {if k.2 then 1 else 0} else Set.Ici 2 := by
    ext ω
    have h3 : k.1.castSucc ≠ 3 := Fin.castSucc_ne_last k.1
    rw [mem_clockEvent, Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h ↦ ⟨by simpa [h3] using h k.1.castSucc, fun j hj3 hj ↦ by
      simpa [hj3, hj] using h j⟩⟩
    by_cases hj3 : j = 3
    · simp [hj3]
    by_cases hj : j = k.1.castSucc
    · simp [hj, h3, h.1]
    · simpa [hj3, hj] using h.2 j hj3 hj
  rw [hpi, clockLaw_eq_pi, Measure.pi_pi, Fin.prod_univ_four]
  obtain ⟨i, b⟩ := k
  fin_cases i <;> simp [h1, h2] <;> ring

private lemma pairwise_disjoint_clockEvent : Pairwise (Function.onFun Disjoint clockEvent) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ hne
  refine Set.disjoint_left.2 fun ω hk hl ↦ hne ?_
  rw [mem_clockEvent] at hk hl
  -- Otherwise the coordinate `i'` would be both at most `1` and at least `2`.
  obtain rfl : i = i' := by
    by_contra h
    have h2 := hk.2 i'.castSucc (Fin.castSucc_ne_last i')
      fun h' ↦ h (Fin.castSucc_injective 3 h').symm
    rw [hl.1] at h2
    cases b' <;> simp at h2
  have hb := hk.1.symm.trans hl.1
  cases b <;> cases b' <;> simp_all

private lemma selectedSmall_eq_of_mem_clockEvent {k : Fin 3 × Bool} {ω : ClockSpace}
    (hω : ω ∈ clockEvent k) : selectedSmall ω = k.2 := by
  obtain ⟨i, b⟩ := k
  rw [mem_clockEvent] at hω
  cases b
  · rw [selectedSmall, decide_eq_false_iff_not]
    rintro ⟨j, hj3, hj1, -⟩
    rcases eq_or_ne j i.castSucc with rfl | hj
    · simp [hω.1] at hj1
    · have h2 := hω.2 j hj3 hj
      simp [hj1] at h2
  · rw [selectedSmall, decide_eq_true_iff]
    exact ⟨i.castSucc, Fin.castSucc_ne_last i, hω.1, hω.2⟩

/-- On the event `clockEvent k`, BH rejects the true null `k.1`, with the false null when `k.2`
holds and alone otherwise. -/
private lemma clockFDP_of_mem_clockEvent {k : Fin 3 × Bool} {ω : ClockSpace}
    (hω : ω ∈ clockEvent k) : clockFDP ω = if k.2 then 1 / 2 else 1 := by
  have hp3 := clockP_clockTime_three ω
  rw [selectedSmall_eq_of_mem_clockEvent hω] at hp3
  obtain ⟨i, b⟩ := k
  rw [mem_clockEvent] at hω
  have hi : i.castSucc ≠ 3 := Fin.castSucc_ne_last i
  have hpi : clockP (clockTime ω) i.castSucc ω = trueP (if b then 1 else 0) := by
    rw [clockP_of_ne_three _ hi, Function.comp_apply, hω.1]
  have hp (j : Fin 4) (hj : j ≠ i.castSucc) (hj3 : j ≠ 3) : clockP (clockTime ω) j ω = 1 := by
    rw [clockP_of_ne_three _ hj3, Function.comp_apply, trueP_of_two_le (hω.2 j hj3 hj)]
  rw [clockFDP]
  cases b
  · refine fdp_eBH_inv_eq_one hi (by simpa [trueP] using hpi) fun j hj ↦ ?_
    rcases eq_or_ne j 3 with rfl | hj3
    · simpa using hp3
    · exact hp j hj hj3
  · exact fdp_eBH_inv_eq_half hi (by simpa [trueP] using hpi) (by simpa using hp3) hp

/-- The false discovery rate of BH at level `1 / 16` at the random time is above `1 / 16`. -/
private lemma lt_lintegral_clockFDP : 1 / 16 < ∫⁻ ω, clockFDP ω ∂clockLaw := by
  have hsum : ∑ k : Fin 3 × Bool, (if k.2 then 1 / 2 else 1 : ℝ≥0∞) = 9 / 2 := by
    have h : (3 * 2⁻¹ + 3 : ℝ≥0∞) = 9 / 2 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    simpa [Fintype.sum_prod_type] using h
  calc (1 / 16 : ℝ≥0∞) < 9 / 2 * (1 / 64 * (62 / 64) ^ 2) := by
        rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
        norm_num
    _ = ∑ k : Fin 3 × Bool, (if k.2 then 1 / 2 else 1) * (1 / 64 * (62 / 64) ^ 2) := by
        rw [← hsum, sum_mul]
    _ = ∑ k, ∫⁻ ω in clockEvent k, clockFDP ω ∂clockLaw := sum_congr rfl fun k _ ↦ by
        rw [setLIntegral_congr_fun (Set.toFinite _).measurableSet
          fun _ ↦ clockFDP_of_mem_clockEvent, setLIntegral_const, clockLaw_clockEvent]
    _ = ∫⁻ ω in ⋃ k, clockEvent k, clockFDP ω ∂clockLaw := by
        rw [lintegral_iUnion (fun _ ↦ (Set.toFinite _).measurableSet)
          pairwise_disjoint_clockEvent, tsum_fintype]
    _ ≤ ∫⁻ ω, clockFDP ω ∂clockLaw := setLIntegral_le_lintegral _ _

/-- **BH at a random time independent of the true nulls can lose its level** [EVR26, Note 34]:
there are a probability measure on `Fin 4 → Fin 64`, p-values for four hypotheses at two times and
a random time `T`, which takes both values, such that the p-values of the three hypotheses `i ≠ 3`
are p-variables that do not depend on the time, the four p-values are independent at each fixed
time, `T` is independent of the p-values of the hypotheses `i ≠ 3`, and the false discovery
proportion for the true nulls `i ≠ 3` of BH at level `1 / 16` on the p-values at the time `T`, that
is, of e-BH on their inverses, has expectation larger than `1 / 16`. -/
theorem exists_iIndepFun_indepFun_lt_lintegral_fdp_eBH_inv :
    ∃ (P : Measure (Fin 4 → Fin 64)) (p : Bool → Fin 4 → (Fin 4 → Fin 64) → ℝ≥0∞)
      (T : (Fin 4 → Fin 64) → Bool),
      IsProbabilityMeasure P ∧ Measurable T ∧ Function.Surjective T ∧
      (∀ t i, Measurable (p t i)) ∧
      (∀ t i, i ≠ 3 → IsPVar (p t i) {P}) ∧
      (∀ i, i ≠ 3 → ∀ ω, p false i ω = p true i ω) ∧
      (∀ t, iIndepFun (p t) P) ∧
      IndepFun T (fun ω (i : {i : Fin 4 // i ≠ 3}) ↦ p false i ω) P ∧
      1 / 16 < ∫⁻ ω, fdp (univ.erase 3) (eBH (fun i ↦ (p (T ω) i ω)⁻¹) (1 / 16)) ∂P := by
  refine ⟨clockLaw, clockP, clockTime, inferInstance, measurable_of_finite _, fun b ↦ ?_,
    fun _ _ ↦ measurable_of_finite _, fun t _ ↦ isPVar_clockP t, fun i hi ω ↦ ?_,
    iIndepFun_clockP, indepFun_clockTime, lt_lintegral_clockFDP⟩
  · exact ⟨fun _ ↦ if b then 0 else 63, by cases b <;> simp [clockTime]⟩
  · rw [clockP_of_ne_three false hi, clockP_of_ne_three true hi]

end ProbabilityTheory
