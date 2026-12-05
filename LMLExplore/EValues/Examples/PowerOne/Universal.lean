/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.PowerOne.FiniteBlock
import LMLExplore.MeasureTheory.Integral.Pi
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Universal power-one tests: goodness of fit, two samples and independence

Observations are i.i.d., the coordinates of `ℕ → 𝓧` with the filtration `Filtration.piLT`, with
values in countably generated measurable spaces. Against each of three classical nulls, for every
`α ≠ 0`, one level-`α` sequential test is finite almost surely under the i.i.d. law of every
alternative [Ram26, Examples 5.1–5.3]:

* **goodness of fit**: the simple null `{P₀}` against every probability measure `Q ≠ P₀`;
* **two samples**: for pairs in `𝓧 × 𝓧`, the laws with equal marginals against the laws whose two
  marginals differ, and in particular the laws `R ⊗ R` against the laws `P ⊗ Q` with `P ≠ Q`;
* **independence**: for pairs in `𝓧 × 𝓨`, the product laws `P ⊗ Q` against the laws that are not
  the product of their marginals.

The tests come from countably many bounded scores with mean zero under the null
(`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero`, from [Ram26,
Theorem 3.1]). Let `A j` and `B k` be countably many measurable sets of `𝓧` and of `𝓨` that form
π-systems generating the σ-algebras and containing the whole spaces, and write `𝟙_A` for the
indicator of `A`, `R_X` and `R_Y` for the marginals of a law `R` on a product. The scores are:

* `𝟙_{A j} (x) - P₀ (A j)`, of one observation, of mean `Q (A j) - P₀ (A j)` under `Q`;
* `𝟙_{A j} (x) - 𝟙_{A j} (y)`, of one pair `(x, y)`, of mean `R_X (A j) - R_Y (A j)` under `R`;
* `(𝟙_{A j} (x₁) - 𝟙_{A j} (x₂)) * (𝟙_{B k} (y₁) - 𝟙_{B k} (y₂))`, of two pairs, of mean
  `2 * (R (A j ×ˢ B k) - R_X (A j) * R_Y (B k))` under `R ⊗ R`
  (`ProbabilityTheory.integral_indicator_sub_mul_indicator_sub_pi_fin_two`).

These means vanish under the null, and a probability measure under which all of them vanish agrees
with a member of the null on a generating π-system, hence belongs to the null.

## Main statements

* `ProbabilityTheory.exists_isLevelStoppingTime_singleton_ae_lt_top_of_ne`: universal sequential
  goodness of fit [Ram26, Example 5.1].
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_map_fst_ne_map_snd`: sequential
  two-sample testing for the null of equal marginals, a generalization of [Ram26, Example 5.2].
* `ProbabilityTheory.exists_isLevelStoppingTime_prod_self_ae_lt_top_of_ne`: sequential two-sample
  testing [Ram26, Example 5.2].
* `ProbabilityTheory.integral_indicator_sub_mul_indicator_sub_pi_fin_two`: the mean of the
  independence score [Ram26, Example 5.3].
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_ne_map_fst_prod_map_snd`: sequential
  independence testing [Ram26, Example 5.3].

## Implementation notes

[Ram26] states the examples as the existence of finite-block certificates, condition (iv) of its
Theorem 3.1, and assumes in Example 5.2 countably many sets that determine the probability
measures; here the conclusions are the power-one tests of condition (ii), equivalent by that
theorem, on countably generated spaces. The statements and proofs are adapted from
`Ram2026/Example5_1.lean`, `Ram2026/Example5_2.lean` and `Ram2026/Example5_3.lean` (commit
`8f331f5`) in the paper project `RemyDegenne/Ramdas2026Complete`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- The indicator of a set, with value `1`, takes its values in `[0, 1]`. -/
private lemma indicator_one_mem_Icc {β : Type*} (A : Set β) (y : β) :
    A.indicator (1 : β → ℝ) y ∈ Icc 0 1 :=
  ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) y,
    indicator_apply_le' (fun _ ↦ (Pi.one_apply y).le) fun _ ↦ zero_le_one⟩

/-- The values of the indicators of two sets, with value `1`, at two points are at distance at most
`1`. -/
private lemma abs_indicator_one_sub_indicator_one_le {β : Type*} (A A' : Set β) (y y' : β) :
    |A.indicator (1 : β → ℝ) y - A'.indicator 1 y'| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (indicator_one_mem_Icc A y).1 (indicator_one_mem_Icc A y).2
    (indicator_one_mem_Icc A' y').1 (indicator_one_mem_Icc A' y').2

/-- **Universal sequential goodness of fit** [Ram26, Example 5.1]. On a countably generated space,
for a probability measure `P₀` and `α ≠ 0`, some level-`α` sequential test for the i.i.d. null of
`P₀`, in the filtration `Filtration.piLT`, is finite almost surely under the i.i.d. law of every
probability measure `Q ≠ P₀`. -/
theorem exists_isLevelStoppingTime_singleton_ae_lt_top_of_ne
    [MeasurableSpace.CountablyGenerated 𝓧] (P₀ : Measure 𝓧) [IsProbabilityMeasure P₀]
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull {P₀}) α ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ≠ P₀ →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤ := by
  obtain ⟨A, hA, hext⟩ := exists_seq_measurableSet_ext (α := 𝓧)
  -- the scores `𝟙_{A j} - P₀ (A j)` of one observation, of mean `μ (A j) - P₀ (A j)` under `μ`
  have hmean (μ : Measure 𝓧) [IsProbabilityMeasure μ] (j : ℕ) :
      ∫ x : Fin 1 → 𝓧, ((A j).indicator (1 : 𝓧 → ℝ) (x 0) - P₀.real (A j))
        ∂Measure.pi (fun _ ↦ μ) = μ.real (A j) - P₀.real (A j) := by
    rw [integral_comp_eval (μ := fun _ : Fin 1 ↦ μ) (i := 0)
      (f := fun y ↦ (A j).indicator (1 : 𝓧 → ℝ) y - P₀.real (A j))
      ((measurable_one.indicator (hA j)).sub measurable_const).aestronglyMeasurable,
      integral_sub _ (integrable_const _), integral_indicator_one (hA j)]
    · simp
    · exact (integrable_const (1 : ℝ)).indicator (hA j)
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero
    (S₁ := {P₀}) (fun P hP ↦ by rw [mem_singleton_iff.1 hP]; infer_instance) (n := fun _ ↦ 1)
    (h := fun j x ↦ (A j).indicator (1 : 𝓧 → ℝ) (x 0) - P₀.real (A j))
    (fun j ↦ ((measurable_one.indicator (hA j)).comp (measurable_pi_apply 0)).sub
      measurable_const)
    (fun j ↦ ⟨1, fun x ↦ abs_sub_le_of_nonneg_of_le (indicator_one_mem_Icc _ _).1
      (indicator_one_mem_Icc _ _).2 measureReal_nonneg measureReal_le_one⟩)
    (fun j P hP ↦ by rw [mem_singleton_iff.1 hP, hmean, sub_self]) hα
  refine ⟨τ, hτ, fun Q _ hQ ↦ hτQ Q ?_⟩
  by_contra! h
  refine hQ (hext Q P₀ fun j ↦ ?_)
  rw [← measureReal_eq_measureReal_iff, ← sub_eq_zero, ← hmean Q j, h j]

/-- **Sequential two-sample testing for equal marginals**, a generalization of [Ram26,
Example 5.2]. On a countably generated space `𝓧` and for `α ≠ 0`, some level-`α` sequential test
for the i.i.d. null of the probability measures on `𝓧 × 𝓧` with equal marginals, in the filtration
`Filtration.piLT`, is finite almost surely under the i.i.d. law of every probability measure on
`𝓧 × 𝓧` whose two marginals differ. -/
theorem exists_isLevelStoppingTime_ae_lt_top_of_map_fst_ne_map_snd
    [MeasurableSpace.CountablyGenerated 𝓧] {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧 × 𝓧))
        (iidNull {R | IsProbabilityMeasure R ∧ R.map Prod.fst = R.map Prod.snd}) α ∧
      ∀ (R : Measure (𝓧 × 𝓧)) [IsProbabilityMeasure R], R.map Prod.fst ≠ R.map Prod.snd →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ R), τ ω < ⊤ := by
  obtain ⟨A, hA, hext⟩ := exists_seq_measurableSet_ext (α := 𝓧)
  have h₁ (j : ℕ) : MeasurableSet (Prod.fst ⁻¹' A j : Set (𝓧 × 𝓧)) := measurable_fst (hA j)
  have h₂ (j : ℕ) : MeasurableSet (Prod.snd ⁻¹' A j : Set (𝓧 × 𝓧)) := measurable_snd (hA j)
  -- the scores `𝟙_{A j} (x) - 𝟙_{A j} (y)` of one pair `(x, y)`, of mean `R_X (A j) - R_Y (A j)`
  -- under `R`
  have hmean (R : Measure (𝓧 × 𝓧)) [IsProbabilityMeasure R] (j : ℕ) :
      ∫ z : Fin 1 → 𝓧 × 𝓧, ((Prod.fst ⁻¹' A j).indicator (1 : 𝓧 × 𝓧 → ℝ) (z 0) -
          (Prod.snd ⁻¹' A j).indicator 1 (z 0)) ∂Measure.pi (fun _ ↦ R) =
        (R.map Prod.fst).real (A j) - (R.map Prod.snd).real (A j) := by
    rw [integral_comp_eval (μ := fun _ : Fin 1 ↦ R) (i := 0)
      (f := fun w ↦ (Prod.fst ⁻¹' A j).indicator (1 : 𝓧 × 𝓧 → ℝ) w -
        (Prod.snd ⁻¹' A j).indicator 1 w)
      ((measurable_one.indicator (h₁ j)).sub
        (measurable_one.indicator (h₂ j))).aestronglyMeasurable,
      integral_sub _ _, integral_indicator_one (h₁ j), integral_indicator_one (h₂ j),
      map_measureReal_apply measurable_fst (hA j), map_measureReal_apply measurable_snd (hA j)]
    · exact (integrable_const (1 : ℝ)).indicator (h₁ j)
    · exact (integrable_const (1 : ℝ)).indicator (h₂ j)
  obtain ⟨τ, hτ, hτR⟩ := exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero
    (S₁ := {R | IsProbabilityMeasure R ∧ R.map Prod.fst = R.map Prod.snd}) (fun R hR ↦ hR.1)
    (n := fun _ ↦ 1)
    (h := fun j z ↦ (Prod.fst ⁻¹' A j).indicator (1 : 𝓧 × 𝓧 → ℝ) (z 0) -
      (Prod.snd ⁻¹' A j).indicator 1 (z 0))
    (fun j ↦ ((measurable_one.indicator (h₁ j)).sub (measurable_one.indicator (h₂ j))).comp
      (measurable_pi_apply 0))
    (fun j ↦ ⟨1, fun z ↦ abs_indicator_one_sub_indicator_one_le _ _ _ _⟩)
    (fun j R hR ↦ by
      have := hR.1
      rw [hmean, hR.2, sub_self]) hα
  refine ⟨τ, hτ, fun R _ hR ↦ hτR R ?_⟩
  by_contra! h
  refine hR (hext _ _ fun j ↦ ?_)
  rw [← measureReal_eq_measureReal_iff, ← sub_eq_zero, ← hmean R j, h j]

/-- **Sequential two-sample testing** [Ram26, Example 5.2]. On a countably generated space `𝓧`
and for `α ≠ 0`, some level-`α` sequential test for the i.i.d. null of the laws `R ⊗ R` of the
pairs of independent observations with a common law, in the filtration `Filtration.piLT`, is finite
almost surely under the i.i.d. law of every `P ⊗ Q` with `P ≠ Q` probability measures. -/
theorem exists_isLevelStoppingTime_prod_self_ae_lt_top_of_ne
    [MeasurableSpace.CountablyGenerated 𝓧] {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧 × 𝓧))
        (iidNull {R' | ∃ R : Measure 𝓧, IsProbabilityMeasure R ∧ R' = R.prod R}) α ∧
      ∀ (P Q : Measure 𝓧) [IsProbabilityMeasure P] [IsProbabilityMeasure Q], P ≠ Q →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P.prod Q), τ ω < ⊤ := by
  obtain ⟨τ, hτ, hτR⟩ := exists_isLevelStoppingTime_ae_lt_top_of_map_fst_ne_map_snd (𝓧 := 𝓧) hα
  refine ⟨τ, hτ.anti_set (iidNull_mono ?_), fun P Q _ _ hPQ ↦ hτR _ (by simpa using hPQ)⟩
  rintro _ ⟨R, hR, rfl⟩
  exact ⟨inferInstance, by simp⟩

/-- **The mean of the independence score** [Ram26, Example 5.3]. For a probability measure `R` on
`𝓧 × 𝓨` and measurable sets `A ⊆ 𝓧` and `B ⊆ 𝓨`, the score
`(𝟙_A (x₁) - 𝟙_A (x₂)) * (𝟙_B (y₁) - 𝟙_B (y₂))` of two pairs `z₀ = (x₁, y₁)` and `z₁ = (x₂, y₂)`
has mean `2 * (R (A ×ˢ B) - R_X (A) * R_Y (B))` under `R ⊗ R`, where `R_X` and `R_Y` are the
marginals of `R`. -/
theorem integral_indicator_sub_mul_indicator_sub_pi_fin_two (R : Measure (𝓧 × 𝓨))
    [IsProbabilityMeasure R] {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫ z : Fin 2 → 𝓧 × 𝓨,
        ((Prod.fst ⁻¹' A).indicator (1 : 𝓧 × 𝓨 → ℝ) (z 0) - (Prod.fst ⁻¹' A).indicator 1 (z 1)) *
          ((Prod.snd ⁻¹' B).indicator 1 (z 0) - (Prod.snd ⁻¹' B).indicator 1 (z 1))
        ∂Measure.pi (fun _ ↦ R) =
      2 * (R.real (A ×ˢ B) - (R.map Prod.fst).real A * (R.map Prod.snd).real B) := by
  have hfg : (fun w ↦ (Prod.fst ⁻¹' A).indicator (1 : 𝓧 × 𝓨 → ℝ) w *
      (Prod.snd ⁻¹' B).indicator 1 w) = (A ×ˢ B).indicator 1 := by
    ext w
    simp only [prod_eq, inter_indicator_one, Pi.mul_apply]
  have hfgi : Integrable (fun w ↦ (Prod.fst ⁻¹' A).indicator (1 : 𝓧 × 𝓨 → ℝ) w *
      (Prod.snd ⁻¹' B).indicator 1 w) R := by
    rw [hfg]
    exact (integrable_const (1 : ℝ)).indicator (hA.prod hB)
  have hfi : Integrable ((Prod.fst ⁻¹' A).indicator (1 : 𝓧 × 𝓨 → ℝ)) R :=
    (integrable_const (1 : ℝ)).indicator (measurable_fst hA)
  have hgi : Integrable ((Prod.snd ⁻¹' B).indicator (1 : 𝓧 × 𝓨 → ℝ)) R :=
    (integrable_const (1 : ℝ)).indicator (measurable_snd hB)
  rw [integral_sub_mul_sub_pi_fin_two R hfi hgi hfgi, hfg,
    integral_indicator_one (hA.prod hB), integral_indicator_one (measurable_fst hA),
    integral_indicator_one (measurable_snd hB), map_measureReal_apply measurable_fst hA,
    map_measureReal_apply measurable_snd hB]

/-- **Sequential independence testing** [Ram26, Example 5.3]. On countably generated spaces `𝓧`
and `𝓨` and for `α ≠ 0`, some level-`α` sequential test for the i.i.d. null of the product laws
`P ⊗ Q` on `𝓧 × 𝓨`, in the filtration `Filtration.piLT`, is finite almost surely under the i.i.d.
law of every probability measure on `𝓧 × 𝓨` that is not the product of its marginals. -/
theorem exists_isLevelStoppingTime_ae_lt_top_of_ne_map_fst_prod_map_snd
    [MeasurableSpace.CountablyGenerated 𝓧] [MeasurableSpace.CountablyGenerated 𝓨] {α : ℝ≥0∞}
    (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧 × 𝓨))
        (iidNull {R | ∃ (P : Measure 𝓧) (Q : Measure 𝓨), IsProbabilityMeasure P ∧
          IsProbabilityMeasure Q ∧ R = P.prod Q}) α ∧
      ∀ (R : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure R],
        R ≠ (R.map Prod.fst).prod (R.map Prod.snd) →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ R), τ ω < ⊤ := by
  -- countable generating π-systems `range A` and `range B` containing the whole spaces
  obtain ⟨C, hCc, hCpi, hCuniv, hCgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := 𝓧)
  obtain ⟨D, hDc, hDpi, hDuniv, hDgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := 𝓨)
  obtain ⟨A, rfl⟩ := hCc.exists_eq_range ⟨_, hCuniv⟩
  obtain ⟨B, rfl⟩ := hDc.exists_eq_range ⟨_, hDuniv⟩
  have hA (j : ℕ) : MeasurableSet (A j) := by
    rw [hCgen]
    exact MeasurableSpace.measurableSet_generateFrom (mem_range_self j)
  have hB (k : ℕ) : MeasurableSet (B k) := by
    rw [hDgen]
    exact MeasurableSpace.measurableSet_generateFrom (mem_range_self k)
  -- the scores of `integral_indicator_sub_mul_indicator_sub_pi_fin_two` for `A j` and `B k`
  obtain ⟨τ, hτ, hτR⟩ := exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero
    (S₁ := {R | ∃ (P : Measure 𝓧) (Q : Measure 𝓨), IsProbabilityMeasure P ∧
      IsProbabilityMeasure Q ∧ R = P.prod Q})
    (by rintro _ ⟨P, Q, _, _, rfl⟩; infer_instance) (n := fun _ ↦ 2)
    (h := fun m z ↦ ((Prod.fst ⁻¹' A m.unpair.1).indicator (1 : 𝓧 × 𝓨 → ℝ) (z 0) -
        (Prod.fst ⁻¹' A m.unpair.1).indicator 1 (z 1)) *
      ((Prod.snd ⁻¹' B m.unpair.2).indicator 1 (z 0) -
        (Prod.snd ⁻¹' B m.unpair.2).indicator 1 (z 1)))
    (fun m ↦ by fun_prop (disch := measurability))
    (fun m ↦ ⟨1, fun z ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_indicator_one_sub_indicator_one_le _ _ _ _)
        (abs_indicator_one_sub_indicator_one_le _ _ _ _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)⟩)
    (by
      rintro m _ ⟨P, Q, _, _, rfl⟩
      simp [integral_indicator_sub_mul_indicator_sub_pi_fin_two _ (hA _) (hB _),
        measureReal_prod_prod]) hα
  refine ⟨τ, hτ, fun R _ hR ↦ hτR R ?_⟩
  by_contra! h
  -- `R` agrees with the product of its marginals on the π-system of the rectangles `A j ×ˢ B k`
  refine hR (ext_of_generate_finite (image2 (· ×ˢ ·) (range A) (range B))
    (generateFrom_eq_prod hCgen.symm hDgen.symm ⟨fun _ ↦ univ, fun _ ↦ hCuniv, iUnion_const _⟩
      ⟨fun _ ↦ univ, fun _ ↦ hDuniv, iUnion_const _⟩).symm (hCpi.prod hDpi) ?_ (by simp))
  rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
  have hjk := h (Nat.pair j k)
  simp only [Nat.unpair_pair] at hjk
  rw [integral_indicator_sub_mul_indicator_sub_pi_fin_two R (hA j) (hB k), mul_eq_zero,
    sub_eq_zero] at hjk
  rw [← measureReal_eq_measureReal_iff, measureReal_prod_prod]
  exact hjk.resolve_left two_ne_zero

end ProbabilityTheory
