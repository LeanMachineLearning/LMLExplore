/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.Utility.Log
import Statlib.ForMathlib.MeasureTheory.Komlos

/-!
# The largest e-power along increasing nulls

The largest e-power `maxEPower Q S` decreases when the null `S` grows. For an increasing sequence of
nulls `S n`, with no measurability, topology or domination, it is continuous: the largest e-power of
`⋃ n, S n` is the infimum of those of the `S n`, as soon as a positive multiple of `Q` is in the
effective set of `S 0`, so that the e-variables have bounded means under `Q`. This is the continuity
of a capacity along increasing sets, for the opposite of the largest e-power.

## Main statements

* `ProbabilityTheory.maxEPower_iUnion_eq_iInf`: continuity along increasing nulls, and
  `ProbabilityTheory.maxEPower_iUnion_eq_iInf_of_forall_smul_le`: the case of nulls whose measures
  are all at least `c • Q`.
* `ProbabilityTheory.maxEPower_image_iUnion_eq_iInf`: continuity along increasing sets of
  parameters, for a family of measures that are all at least `c • Q`.

## Implementation notes

Near-optimal e-variables `E n` of the nulls `S n` have convex combinations `F n` of
`E n, E (n + 1), …` that converge almost surely under `Q`, by a lemma of Komlós type. The limit
inferior of the `F n`, at every point and not only almost surely, is an e-variable of the union by
Fatou's lemma. The lower bounds on the expected logarithms pass to this limit inferior by
`ProbabilityTheory.le_eintegral_log_liminf_of_mem_convexHull`, because the means of the `E n` under
`Q` are bounded.

The hypothesis on `Q` cannot be dropped: on `ℕ`, with `S n` the set of the point masses at
`0, …, n` and `Q` a probability measure that charges every point, the e-variables of `S n` can be
infinite after `n`, so that every `maxEPower Q (S n)` is `⊤`, while those of the union are at most
`1`.

Adapted from `EValuesResearch/ForLMLExplore/EValues/EffectiveSet/IncreasingNull.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for a probability measure `Q`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The largest e-power is continuous along increasing nulls**
[EVR26, Note 72, proof of Theorem 3, Step 2]. Let `S n` be an increasing sequence of sets of
measures and `Q` a finite measure such that `c • Q`, for some `c > 0`, is in the effective set of
`S 0`. The largest e-power under `Q` of the union of the `S n` is the infimum of those of the
`S n`. -/
theorem maxEPower_iUnion_eq_iInf {S : ℕ → Set (Measure Ω)} (hS : Monotone S) {Q : Measure Ω}
    [IsFiniteMeasure Q] {c : ℝ≥0∞} (hc : c ≠ 0) (hcQ : c • Q ∈ effectiveSet (S 0)) :
    maxEPower Q (⋃ n, S n) = ⨅ n, maxEPower Q (S n) := by
  refine le_antisymm (le_iInf fun n ↦ maxEPower_anti (subset_iUnion S n))
    (EReal.ge_of_forall_gt_iff_ge.1 fun a ha ↦ ?_)
  -- e-variables of the nulls `S n` with expected logarithms above `a`
  have hEex (n : ℕ) : ∃ E, IsEVar E (S n) ∧ (a : EReal) < ∫ᵉ ω, ENNReal.log (E ω) ∂Q :=
    lt_maxEPower_iff.1 (ha.trans_le (iInf_le _ n))
  choose E hE hEa using hEex
  -- their means under `Q` are bounded
  have hEc (n : ℕ) : ∫⁻ ω, E n ω ∂Q ≤ c⁻¹ := by
    have h := hcQ (E n) ((hE n).anti_set (hS n.zero_le))
    rw [lintegral_smul_measure, smul_eq_mul, mul_comm] at h
    exact ENNReal.le_inv_iff_mul_le.2 h
  -- convex combinations that converge almost everywhere, and their limit inferior
  obtain ⟨F, Flim, hF_mem, -, hF_tendsto⟩ := komlos_ennreal (fun n ↦ (hE n).measurable) Q
  have hF (n : ℕ) : IsEVar (F n) (S n) :=
    convexHull_min (by
      rintro _ ⟨m, rfl⟩
      exact (hE (n + m)).anti_set (hS (Nat.le_add_right n m))) (convex_isEVar (S n)) (hF_mem n)
  have hG_evar : IsEVar (fun ω ↦ liminf (fun n ↦ F n ω) atTop) (⋃ n, S n) := by
    refine ⟨Measurable.liminf fun n ↦ (hF n).measurable, fun P hP ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hP
    refine (lintegral_liminf_le fun n ↦ (hF n).measurable).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (hF n).lintegral_le_one (hS hn hn₀)
  exact (le_eintegral_log_liminf_of_mem_convexHull (fun n ↦ (hE n).measurable)
    (ENNReal.inv_ne_top.2 hc) hEc (fun n ↦ (hEa n).le) hF_mem hF_tendsto).trans
    (hG_evar.eintegral_log_le_maxEPower Q)

/-- **The largest e-power is continuous along increasing nulls whose measures are all at least
`c • Q`** for some `c > 0`. The nulls can be empty. -/
theorem maxEPower_iUnion_eq_iInf_of_forall_smul_le {S : ℕ → Set (Measure Ω)} (hS : Monotone S)
    {Q : Measure Ω} [IsFiniteMeasure Q] {c : ℝ≥0∞} (hc : c ≠ 0)
    (hcQ : ∀ n, ∀ P ∈ S n, c • Q ≤ P) : maxEPower Q (⋃ n, S n) = ⨅ n, maxEPower Q (S n) := by
  by_cases h : ∃ n, (S n).Nonempty
  · obtain ⟨n₀, P, hP⟩ := h
    have h1 : ⋃ n, S n = ⋃ n, S (n + n₀) := (hS.iSup_nat_add n₀).symm
    have hanti : Antitone fun n ↦ maxEPower Q (S n) := fun _ _ h ↦ maxEPower_anti (hS h)
    rw [h1, ← hanti.iInf_nat_add n₀]
    refine maxEPower_iUnion_eq_iInf (fun _ _ h ↦ hS (by lia)) hc ?_
    exact mem_effectiveSet_of_le (subset_effectiveSet (by simpa using hP)) (hcQ n₀ P hP)
  · push Not at h
    simp [h]

/-- **The largest e-power is continuous along increasing sets of parameters**, for a family of
measures `P y` that are all at least `c • Q` for some `c > 0`. The sets can be empty. -/
theorem maxEPower_image_iUnion_eq_iInf {Y : Type*} {P : Y → Measure Ω} {Q : Measure Ω}
    [IsFiniteMeasure Q] {c : ℝ≥0∞} (hc : c ≠ 0) (hcQ : ∀ y, c • Q ≤ P y) {A : ℕ → Set Y}
    (hA : Monotone A) : maxEPower Q (P '' ⋃ n, A n) = ⨅ n, maxEPower Q (P '' A n) := by
  rw [image_iUnion]
  exact maxEPower_iUnion_eq_iInf_of_forall_smul_le (fun _ _ h ↦ image_mono (hA h)) hc
    fun _ ↦ forall_mem_image.2 fun y _ ↦ hcQ y

end ProbabilityTheory
