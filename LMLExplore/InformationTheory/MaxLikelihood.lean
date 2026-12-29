/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import LMLExplore.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The largest likelihood of a set of laws on a finite alphabet

For a set `T` of measures on a finite type `ι` and exponents `v : ι → ℝ`, the *largest likelihood*
is `maxRpowLikelihood T v = ⨆ P ∈ T, ∏ a, P {a} ^ v a`. For natural numbers `v a`, it is the largest
probability, under independent draws from one law of `T`, of a word with `v a` occurrences of each
letter `a`. `LMLExplore.iidMaxLikelihood` is the case of all the laws, where the supremum is
attained at the empirical distribution of the word
(`LMLExplore.maxRpowLikelihood_setOf_isProbabilityMeasure`).

For measures of mass at most one, the largest likelihood is antitone in the exponents, and
`maxRpowLikelihood T (t • v) = maxRpowLikelihood T v ^ t` for `t > 0`. So it is continuous along
nonnegative exponents that converge and vanish eventually where their limit vanishes. No compactness
of `T` is needed. The condition on the exponents cannot be removed: if every `P ∈ T` gives mass zero
to the letter `a`, the largest likelihood is `0` for the exponents with `v a > 0` and may be
positive for `v a = 0`.

## Main definitions

* `LMLExplore.maxRpowLikelihood T v`: the largest likelihood `⨆ P ∈ T, ∏ a, P {a} ^ v a`.

## Main statements

* `LMLExplore.maxRpowLikelihood_const_mul`: the exponents `t * v a`, `t > 0`, give the power `t` of
  the largest likelihood.
* `LMLExplore.maxRpowLikelihood_anti`: the largest likelihood is antitone in the exponents, for
  measures of mass at most one.
* `LMLExplore.tendsto_maxRpowLikelihood`: its continuity, for measures of mass at most one and
  nonnegative exponents that vanish eventually where their limit vanishes.

## Implementation notes

This file is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/MaxLikelihood.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LMLExplore

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] {T : Set (Measure ι)} {v w : ι → ℝ}

/-- The **largest likelihood** `⨆ P ∈ T, ∏ a, P {a} ^ v a` of the exponents `v` under a set `T` of
measures on a finite type. -/
noncomputable def maxRpowLikelihood (T : Set (Measure ι)) (v : ι → ℝ) : ℝ≥0∞ :=
  ⨆ P ∈ T, ∏ a, P {a} ^ v a

lemma maxRpowLikelihood_def (T : Set (Measure ι)) (v : ι → ℝ) :
    maxRpowLikelihood T v = ⨆ P ∈ T, ∏ a, P {a} ^ v a := (rfl)

/-- The likelihood of the exponents under a member of `T` is at most the largest likelihood. -/
lemma prod_rpow_le_maxRpowLikelihood {P : Measure ι} (hP : P ∈ T) (v : ι → ℝ) :
    ∏ a, P {a} ^ v a ≤ maxRpowLikelihood T v :=
  le_iSup₂ (f := fun (P : Measure ι) (_ : P ∈ T) ↦ ∏ a, P {a} ^ v a) P hP

/-- The largest likelihood is at most `c` if and only if the likelihood under every member of `T`
is. -/
lemma maxRpowLikelihood_le_iff {c : ℝ≥0∞} :
    maxRpowLikelihood T v ≤ c ↔ ∀ P ∈ T, ∏ a, P {a} ^ v a ≤ c :=
  iSup₂_le_iff

/-- The largest likelihood is monotone in the set of measures. -/
@[gcongr]
lemma maxRpowLikelihood_mono {S : Set (Measure ι)} (hST : S ⊆ T) :
    maxRpowLikelihood S v ≤ maxRpowLikelihood T v :=
  biSup_mono hST

@[simp]
lemma maxRpowLikelihood_empty (v : ι → ℝ) : maxRpowLikelihood ∅ v = 0 := by
  simp [maxRpowLikelihood_def]

@[simp]
lemma maxRpowLikelihood_singleton (P : Measure ι) (v : ι → ℝ) :
    maxRpowLikelihood {P} v = ∏ a, P {a} ^ v a := by
  simp [maxRpowLikelihood_def]

/-- The largest likelihood of the zero exponents under a nonempty set is one. -/
@[simp]
lemma maxRpowLikelihood_zero (hT : T.Nonempty) : maxRpowLikelihood T 0 = 1 := by
  simp [maxRpowLikelihood_def, biSup_const hT]

/-- The largest likelihood of the zero exponents under a nonempty set is one, with the exponents
written as a constant function, as they are for the counts of the letters in the empty word. -/
@[simp]
lemma maxRpowLikelihood_fun_zero (hT : T.Nonempty) : maxRpowLikelihood T (fun _ ↦ 0) = 1 :=
  maxRpowLikelihood_zero hT

/-- For natural exponents, the largest likelihood is a supremum of products of powers. -/
lemma maxRpowLikelihood_natCast (T : Set (Measure ι)) (c : ι → ℕ) :
    maxRpowLikelihood T (fun a ↦ (c a : ℝ)) = ⨆ P ∈ T, ∏ a, P {a} ^ c a := by
  simp [maxRpowLikelihood_def]

/-- The largest likelihood for the exponents `t * v a`, `t > 0`, is the power `t` of the largest
likelihood for the exponents `v`. -/
lemma maxRpowLikelihood_const_mul (T : Set (Measure ι)) (v : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    maxRpowLikelihood T (fun a ↦ t * v a) = maxRpowLikelihood T v ^ t := by
  simp_rw [maxRpowLikelihood_def, ENNReal.iSup_rpow_of_pos ht]
  refine iSup_congr fun P ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.prod_rpow_of_nonneg ht.le]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [mul_comm, ENNReal.rpow_mul]

/-- For measures of mass at most one, the largest likelihood is antitone in the exponents. -/
@[gcongr]
lemma maxRpowLikelihood_anti (hT : ∀ P ∈ T, P univ ≤ 1) (hvw : v ≤ w) :
    maxRpowLikelihood T w ≤ maxRpowLikelihood T v :=
  iSup₂_mono fun P hP ↦ Finset.prod_le_prod fun a _ ↦
    ENNReal.rpow_le_rpow_of_exponent_ge ((measure_mono (subset_univ _)).trans (hT P hP)) (hvw a)

/-- For measures of mass at most one and nonnegative exponents, the largest likelihood is at most
one. -/
lemma maxRpowLikelihood_le_one (hT : ∀ P ∈ T, P univ ≤ 1) (hv : 0 ≤ v) :
    maxRpowLikelihood T v ≤ 1 :=
  maxRpowLikelihood_le_iff.2 fun P hP ↦ Finset.prod_le_one fun a _ ↦
    ENNReal.rpow_le_one ((measure_mono (subset_univ _)).trans (hT P hP)) (hv a)

/-- **Continuity of the largest likelihood** in the exponents. For measures of mass at most one, if
exponents `w i` tend to `v ≥ 0` along a filter and vanish eventually where `v` vanishes, the largest
likelihood for `w i` tends to the one for `v`, which may be `0`. -/
theorem tendsto_maxRpowLikelihood (hT : ∀ P ∈ T, P univ ≤ 1) {κ : Type*} {l : Filter κ}
    {w : κ → ι → ℝ} (hv : 0 ≤ v) (hw0 : ∀ a, v a = 0 → ∀ᶠ i in l, w i a = 0)
    (hw : ∀ a, Tendsto (fun i ↦ w i a) l (𝓝 (v a))) :
    Tendsto (fun i ↦ maxRpowLikelihood T (w i)) l (𝓝 (maxRpowLikelihood T v)) := by
  -- the exponents are eventually between `(1 - ε) * v` and `(1 + ε) * v`
  have hmem {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ a, (1 - ε) * v a ≤ w i a ∧ w i a ≤ (1 + ε) * v a := by
    refine eventually_all.2 fun a ↦ ?_
    rcases (hv a).eq_or_lt with ha | ha
    · filter_upwards [hw0 a ha.symm] with i hi
      simp [hi, ← ha]
    · have ha' : 0 < v a := ha
      filter_upwards [(hw a).eventually_const_lt (by nlinarith : (1 - ε) * v a < v a),
        (hw a).eventually_lt_const (by nlinarith : v a < (1 + ε) * v a)] with i h1 h2
      exact ⟨h1.le, h2.le⟩
  set L := maxRpowLikelihood T v with hL
  have hbounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
      ∀ᶠ i in l, L ^ (1 + ε) ≤ maxRpowLikelihood T (w i) ∧
        maxRpowLikelihood T (w i) ≤ L ^ (1 - ε) := by
    filter_upwards [hmem hε] with i hi
    rw [hL, ← maxRpowLikelihood_const_mul T v (by linarith),
      ← maxRpowLikelihood_const_mul T v (by linarith)]
    exact ⟨maxRpowLikelihood_anti hT fun a ↦ (hi a).2, maxRpowLikelihood_anti hT fun a ↦ (hi a).1⟩
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := Ioo_mem_nhdsGT one_pos
  have hcont : Tendsto (fun t : ℝ ↦ L ^ t) (𝓝 1) (𝓝 L) := by
    simpa using (ENNReal.continuousAt_const_rpow (x := L) one_ne_zero).tendsto
  have hadd : Tendsto (fun ε : ℝ ↦ L ^ (1 + ε)) (𝓝[>] 0) (𝓝 L) :=
    hcont.comp (((continuous_const_add (1 : ℝ)).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds)
  have hsub : Tendsto (fun ε : ℝ ↦ L ^ (1 - ε)) (𝓝[>] 0) (𝓝 L) :=
    hcont.comp (((continuous_const.sub continuous_id).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds)
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε, hbε, hε0, hε1⟩ := ((hadd.eventually_const_lt hb).and hε).exists
    filter_upwards [hbounds hε0 hε1] with i hi using hbε.trans_le hi.1
  · obtain ⟨ε, hbε, hε0, hε1⟩ := ((hsub.eventually_lt_const hb).and hε).exists
    filter_upwards [hbounds hε0 hε1] with i hi using hi.2.trans_lt hbε

end LMLExplore
