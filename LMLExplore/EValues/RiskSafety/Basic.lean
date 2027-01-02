/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.PVariable
public import LMLExplore.Topology.Order.Gap
import LMLExplore.MeasureTheory.Function.EssSup.Family
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add

/-!
# Type-I risk safety: post-hoc tests with general losses

The scenarios of a testing problem are the elements `b` of a type `𝓑`, and `L b : ℝ≥0∞` is the loss
of a rejection of a true null in the scenario `b`. A family of tests `δ : 𝓑 → Ω → ℝ≥0∞`, with values
in `[0, 1]`, is **type-I risk safe** for a null `S` when `∫⁻ ω, ⨆ b, L b * δ b ω ∂P ≤ 1` for every
`P ∈ S`: the expected loss is at most one even if the scenario is chosen after seeing the data.
Post-hoc validity (`ProbabilityTheory.IsPostHocValid`, in `LMLExplore/EValues/PostHoc.lean`) is the
case of the scenarios `α ∈ (0, 1)` with the losses `α⁻¹`.

As for post-hoc validity, the e-variables describe the risk safe families. A statistic `E` defines
the family of tests `min 1 (E / L b)`, which is risk safe when `E` is an e-variable. Conversely, for
losses in `(0, ∞)` and an s-finite measure `Q`, each test of a risk safe family is `Q`-almost surely
below the test of one e-variable. Hence the admissibility of a risk safe family for its powers
against `Q`, scenario by scenario, is a comparison with e-variables only. The type `𝓑` is arbitrary,
and the supremum over `𝓑` is not assumed to be measurable: its integral `∫⁻` is a lower integral.

## Main definitions

* `ProbabilityTheory.postHocStatistic L δ`: the statistic `⨆ b, L b * δ b` of a family of tests.
* `ProbabilityTheory.postHocTest L E`: the family of tests `min 1 (E / L b)` of a statistic `E`.
* `ProbabilityTheory.IsRiskSafe δ S L`: type-I risk safety.
* `ProbabilityTheory.IsConstAdmissible δ S Q L`: admissibility against the constant adversaries, for
  the null `S` and the simple alternative `Q`.

## Main statements

* `ProbabilityTheory.IsEVar.isRiskSafe_postHocTest`: the family of tests of an e-variable is risk
  safe, for all losses.
* `ProbabilityTheory.isRiskSafe_iff_exists_isEVar`: for losses in `(0, ∞)`, a family of measurable
  tests with values at most `1` whose statistic is measurable, for instance a countable family
  (`ProbabilityTheory.measurable_postHocStatistic`), is risk safe if and only if it is pointwise
  below the family of tests of an e-variable.
* `ProbabilityTheory.IsRiskSafe.exists_isEVar`: for losses in `(0, ∞)`, every null and every
  s-finite measure `Q`, each test of a risk safe family is `Q`-almost surely below the test of one
  e-variable, whether the statistic of the family is measurable or not.
* `ProbabilityTheory.IsRiskSafe.isConstAdmissible_iff_forall_isEVar`,
  `ProbabilityTheory.isConstAdmissible_postHocTest_iff_forall_isEVar`: for losses in `(0, ∞)` and an
  s-finite alternative `Q`, the admissibility of a risk safe family, and of the family of tests of
  an e-variable `E`, is a comparison with the families of tests of the other e-variables. In the
  second case the comparison is between the integrals `∫⁻ min E (L b) ∂Q`.
* `ProbabilityTheory.IsConstAdmissible.exists_isEVar_ae_eq`: for losses in `(0, ∞)` and a finite
  alternative `Q`, an admissible family is `Q`-almost surely the family of tests of an e-variable.
  It follows from `ProbabilityTheory.IsConstAdmissible.ae_eq_of_ae_le`: for a finite `Q`, a risk
  safe family whose tests are `Q`-almost surely at least those of an admissible family is
  `Q`-almost surely equal to it.
* `ProbabilityTheory.IsConstAdmissible.lintegral_le_of_transfer`: for losses in `(0, ∞)`, a finite
  alternative `Q` and an e-variable `E` whose family of tests is admissible, a transfer
  `E - u + v` that keeps an e-variable, with `u ≤ E`, does not increase the power, if each loss is
  `Q`-almost surely at most `E - u` where `u ≠ 0` or at least `E + v` where `v ≠ 0`, with one loss
  of the second kind.
* `ProbabilityTheory.isGreatest_closure_insert_zero_range`: the supremum of the losses is the
  greatest element of the closure of the set of the losses and of `0`.
* `ProbabilityTheory.isGap_insert_zero_range_iff`: the gaps (`Set.IsGap`) of the set of the losses
  and of `0` are the connected components `Ioo l u`, `l < u`, of `Ioo 0 (⨆ b, L b)` deprived of the
  closure of the set of losses.

## Implementation notes

Adapted from the files `Defs.lean`, `Reduction.lean` and `Necessity.lean` of
`EValuesResearch/Results/PostHocAdmissibility/` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [CLRG26] B. Chugg, T. Lardy, A. Ramdas and P. Grünwald, *On admissibility in post-hoc hypothesis
  testing*, arXiv:2508.00770v3.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 65, Section 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓑 : Type*} {mΩ : MeasurableSpace Ω} {S T : Set (Measure Ω)} {Q : Measure Ω}
  {L : 𝓑 → ℝ≥0∞} {δ φ : 𝓑 → Ω → ℝ≥0∞} {E F : Ω → ℝ≥0∞} {b : 𝓑} {ω : Ω}

/-! ### The statistic of a family of tests and the family of tests of a statistic -/

/-- The statistic `⨆ b, L b * δ b` of a family of tests `δ` for the losses `L` [CLRG26, (2.4)]: the
largest expected loss, over the scenarios `b`, of the decision at an observation of the null. -/
noncomputable def postHocStatistic (L : 𝓑 → ℝ≥0∞) (δ : 𝓑 → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ⨆ b, L b * δ b ω

/-- The family of tests `min 1 (E / L b)` of a statistic `E` for the losses `L`
[CLRG26, (4.3)]. -/
noncomputable def postHocTest (L : 𝓑 → ℝ≥0∞) (E : Ω → ℝ≥0∞) (b : 𝓑) (ω : Ω) : ℝ≥0∞ :=
  min 1 (E ω / L b)

/-- The defining equation of `postHocStatistic`. -/
theorem postHocStatistic_def (L : 𝓑 → ℝ≥0∞) (δ : 𝓑 → Ω → ℝ≥0∞) (ω : Ω) :
    postHocStatistic L δ ω = ⨆ b, L b * δ b ω := (rfl)

/-- The defining equation of `postHocTest`. -/
theorem postHocTest_def (L : 𝓑 → ℝ≥0∞) (E : Ω → ℝ≥0∞) (b : 𝓑) (ω : Ω) :
    postHocTest L E b ω = min 1 (E ω / L b) := (rfl)

/-- The weighted value `L b * δ b` of each test is at most the statistic of the family. -/
theorem le_postHocStatistic (L : 𝓑 → ℝ≥0∞) (δ : 𝓑 → Ω → ℝ≥0∞) (b : 𝓑) (ω : Ω) :
    L b * δ b ω ≤ postHocStatistic L δ ω := le_iSup (fun b ↦ L b * δ b ω) b

/-- The statistic of a family of tests is at most `t` if and only if `L b * δ b` is at most `t` for
every scenario `b`. -/
theorem postHocStatistic_le_iff {t : ℝ≥0∞} :
    postHocStatistic L δ ω ≤ t ↔ ∀ b, L b * δ b ω ≤ t := iSup_le_iff

/-- The statistic of a countable family of measurable tests is measurable. -/
@[fun_prop]
theorem measurable_postHocStatistic [Countable 𝓑] (hδ : ∀ b, Measurable (δ b)) :
    Measurable (postHocStatistic L δ) :=
  Measurable.iSup fun b ↦ (hδ b).const_mul (L b)

/-- The tests of a measurable statistic are measurable. -/
@[fun_prop]
theorem measurable_postHocTest (hE : Measurable E) (b : 𝓑) : Measurable (postHocTest L E b) :=
  measurable_const.min (hE.div_const _)

/-- The statistic of a family of tests is monotone in the values of the tests at the same point. -/
@[gcongr only]
theorem postHocStatistic_mono (h : ∀ b, φ b ω ≤ δ b ω) :
    postHocStatistic L φ ω ≤ postHocStatistic L δ ω :=
  iSup_mono fun b ↦ mul_le_mul_right (h b) (L b)

/-- The tests of a statistic are monotone in the value of the statistic at the same point. -/
@[gcongr only]
theorem postHocTest_mono (h : E ω ≤ F ω) : postHocTest L E b ω ≤ postHocTest L F b ω :=
  min_le_min le_rfl (ENNReal.div_le_div_right h _)

/-- The tests of a statistic have values at most `1`. -/
@[simp]
theorem postHocTest_le_one (L : 𝓑 → ℝ≥0∞) (E : Ω → ℝ≥0∞) (b : 𝓑) (ω : Ω) :
    postHocTest L E b ω ≤ 1 := min_le_left _ _

/-- For a loss `L b ∈ (0, ∞)`, a number is at most `min 1 (E / L b)` if and only if it is at most
`1` and its product with the loss is at most `E`. -/
theorem le_postHocTest_iff (hb₀ : L b ≠ 0) (hb : L b ≠ ∞) {t : ℝ≥0∞} :
    t ≤ postHocTest L E b ω ↔ t ≤ 1 ∧ L b * t ≤ E ω := by
  rw [postHocTest_def, le_min_iff, ENNReal.le_div_iff_mul_le (.inl hb₀) (.inl hb), mul_comm t]

/-- For a loss `L b ∈ (0, ∞)`, the test `min 1 (E / L b)` is equal to `1` exactly where `E` is at
least the loss. -/
@[simp]
theorem postHocTest_eq_one_iff (hb₀ : L b ≠ 0) (hb : L b ≠ ∞) :
    postHocTest L E b ω = 1 ↔ L b ≤ E ω := by
  rw [← (postHocTest_le_one L E b ω).ge_iff_eq, le_postHocTest_iff hb₀ hb]
  simp

/-- For losses in `(0, ∞)` and tests with values at most `1`, the statistic of the family is at most
`E` if and only if the family is below the family of tests of `E`. -/
theorem postHocStatistic_le_iff_le_postHocTest (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞)
    (hδ : ∀ b, δ b ω ≤ 1) :
    postHocStatistic L δ ω ≤ E ω ↔ ∀ b, δ b ω ≤ postHocTest L E b ω := by
  simp [postHocStatistic_le_iff, le_postHocTest_iff, hL₀, hL, hδ]

/-- For a finite loss, the product of the loss and of the test `min 1 (E / L b)` is `E` truncated at
the loss. -/
@[simp]
theorem mul_postHocTest (hb : L b ≠ ∞) : L b * postHocTest L E b ω = min (E ω) (L b) := by
  rcases eq_or_ne (L b) 0 with hb₀ | hb₀
  · simp [hb₀]
  · rw [postHocTest_def, mul_min, mul_one, ENNReal.mul_div_cancel hb₀ hb, min_comm]

/-- The statistic of the family of tests of `E` is at most `E`. -/
theorem postHocStatistic_postHocTest_le (L : 𝓑 → ℝ≥0∞) (E : Ω → ℝ≥0∞) (ω : Ω) :
    postHocStatistic L (postHocTest L E) ω ≤ E ω :=
  postHocStatistic_le_iff.2 fun _ ↦ (mul_le_mul_right (min_le_right _ _) _).trans ENNReal.mul_div_le

/-- For finite losses, the statistic of the family of tests of `E` is `E` truncated at the supremum
of the losses [CLRG26, (4.4)]. -/
@[simp]
theorem postHocStatistic_postHocTest (hL : ∀ b, L b ≠ ∞) (E : Ω → ℝ≥0∞) (ω : Ω) :
    postHocStatistic L (postHocTest L E) ω = min (E ω) (⨆ b, L b) := by
  simp_rw [postHocStatistic_def, mul_postHocTest (hL _)]
  exact (inf_iSup_eq _ _).symm

/-- For the scenarios `α ∈ (0, 1)` and the losses `α⁻¹`, the statistic of a family of tests `φ α` is
`⨆ α ∈ Ioo 0 1, φ α / α`. -/
theorem postHocStatistic_inv (φ : ℝ≥0∞ → Ω → ℝ≥0∞) (ω : Ω) :
    postHocStatistic (fun α : Ioo (0 : ℝ≥0∞) 1 ↦ (α : ℝ≥0∞)⁻¹) (fun α ↦ φ α) ω =
      ⨆ α ∈ Ioo (0 : ℝ≥0∞) 1, φ α ω / α := by
  simp_rw [postHocStatistic_def, iSup_subtype', ENNReal.div_eq_inv_mul]

/-- For the losses `(a b)⁻¹`, the tests of a statistic `E` are `min (a b * E) 1`. -/
theorem postHocTest_inv (a : 𝓑 → ℝ≥0∞) (E : Ω → ℝ≥0∞) (b : 𝓑) (ω : Ω) :
    postHocTest (fun b ↦ (a b)⁻¹) E b ω = min (a b * E ω) 1 := by
  rw [postHocTest_def, ENNReal.div_eq_inv_mul, inv_inv, min_comm]

/-! ### Type-I risk safety -/

/-- A family `δ` of tests, indexed by any type of scenarios, is **type-I risk safe** for the null
`S` and the losses `L` [CLRG26, Definition 2.3] when each `δ b` is measurable with values in
`[0, 1]` and `∫⁻ ω, ⨆ b, L b * δ b ω ∂P ≤ 1` for every `P ∈ S`. The supremum is not assumed to be
measurable, and the integral is the lower integral. -/
structure IsRiskSafe (δ : 𝓑 → Ω → ℝ≥0∞) (S : Set (Measure Ω)) (L : 𝓑 → ℝ≥0∞) : Prop where
  measurable : ∀ b, Measurable (δ b)
  le_one : ∀ b ω, δ b ω ≤ 1
  lintegral_postHocStatistic_le_one : ∀ P ∈ S, ∫⁻ ω, postHocStatistic L δ ω ∂P ≤ 1

/-- A family that is risk safe for a null is risk safe for every smaller null. -/
theorem IsRiskSafe.anti_set (hST : S ⊆ T) (h : IsRiskSafe δ T L) : IsRiskSafe δ S L where
  measurable := h.measurable
  le_one := h.le_one
  lintegral_postHocStatistic_le_one P hP := h.lintegral_postHocStatistic_le_one P (hST hP)

/-- A family of measurable tests with values at most `1` that is almost surely below a risk safe
family, under every member of the null, is risk safe. -/
theorem IsRiskSafe.mono (h : IsRiskSafe δ S L) (hφ : ∀ b, Measurable (φ b))
    (hφ1 : ∀ b ω, φ b ω ≤ 1) (hφδ : ∀ P ∈ S, ∀ᵐ ω ∂P, ∀ b, φ b ω ≤ δ b ω) :
    IsRiskSafe φ S L where
  measurable := hφ
  le_one := hφ1
  lintegral_postHocStatistic_le_one P hP :=
    (lintegral_mono_ae ((hφδ P hP).mono fun _ hω ↦ postHocStatistic_mono hω)).trans
      (h.lintegral_postHocStatistic_le_one P hP)

/-- Each test `δ b` of a risk safe family is a test of level `(L b)⁻¹` for the null. -/
theorem IsRiskSafe.isTest (h : IsRiskSafe δ S L) (b : 𝓑) : IsTest (δ b) S (L b)⁻¹ where
  measurable := h.measurable b
  le_one := h.le_one b
  lintegral_le P hP := by
    rw [ENNReal.le_inv_iff_mul_le, mul_comm, ← lintegral_const_mul _ (h.measurable b)]
    exact (lintegral_mono (le_postHocStatistic L δ b)).trans
      (h.lintegral_postHocStatistic_le_one P hP)

/-! ### Risk safety and e-variables -/

/-- The family of tests `min 1 (E / L b)` of an e-variable `E` is risk safe, for all losses. -/
theorem IsEVar.isRiskSafe_postHocTest (hE : IsEVar E S) (L : 𝓑 → ℝ≥0∞) :
    IsRiskSafe (postHocTest L E) S L where
  measurable := measurable_postHocTest hE.measurable
  le_one := postHocTest_le_one L E
  lintegral_postHocStatistic_le_one _ hP :=
    (lintegral_mono (postHocStatistic_postHocTest_le L E)).trans (hE.lintegral_le_one hP)

/-- A family of measurable tests with values at most `1` whose statistic `⨆ b, L b * δ b` is
measurable is risk safe if and only if its statistic is an e-variable. -/
theorem isRiskSafe_iff_isEVar_postHocStatistic (hδ : ∀ b, Measurable (δ b))
    (hδ1 : ∀ b ω, δ b ω ≤ 1) (hm : Measurable (postHocStatistic L δ)) :
    IsRiskSafe δ S L ↔ IsEVar (postHocStatistic L δ) S :=
  ⟨fun h ↦ isEVar_iff_lintegral_le_one.2 ⟨hm, h.lintegral_postHocStatistic_le_one⟩,
    fun h ↦ ⟨hδ, hδ1, fun _ hP ↦ h.lintegral_le_one hP⟩⟩

/-- **Risk safety is testing with an e-variable.** For losses in `(0, ∞)`, a family of measurable
tests with values at most `1` whose statistic `⨆ b, L b * δ b` is measurable is risk safe if and
only if it is below the family of tests `min 1 (E / L b)` of an e-variable `E`. -/
theorem isRiskSafe_iff_exists_isEVar (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞)
    (hδ : ∀ b, Measurable (δ b)) (hδ1 : ∀ b ω, δ b ω ≤ 1)
    (hm : Measurable (postHocStatistic L δ)) :
    IsRiskSafe δ S L ↔ ∃ E, IsEVar E S ∧ δ ≤ postHocTest L E := by
  refine ⟨fun h ↦ ⟨_, (isRiskSafe_iff_isEVar_postHocStatistic hδ hδ1 hm).1 h, fun b ω ↦ ?_⟩,
    fun ⟨E, hE, hle⟩ ↦ (hE.isRiskSafe_postHocTest L).mono hδ hδ1 fun _ _ ↦
      .of_forall fun ω b ↦ hle b ω⟩
  exact (postHocStatistic_le_iff_le_postHocTest hL₀ hL fun b ↦ hδ1 b ω).1 le_rfl b

/-- For losses in `(0, ∞)`, let `δ` be a family that is risk safe for a null `S`, whose statistic
does not have to be measurable, and let `Q` be an s-finite measure. There is an e-variable `E` for
`S`, at most the statistic `⨆ b, L b * δ b`, such that for every `b` the test `δ b` is `Q`-almost
surely at most `min 1 (E / L b)`. -/
theorem IsRiskSafe.exists_isEVar (h : IsRiskSafe δ S L) (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞)
    (Q : Measure Ω) [SFinite Q] :
    ∃ E, IsEVar E S ∧ E ≤ postHocStatistic L δ ∧ ∀ b, δ b ≤ᵐ[Q] postHocTest L E b := by
  have hm (b : 𝓑) : Measurable fun ω ↦ L b * δ b ω := (h.measurable b).const_mul (L b)
  -- the essential supremum under `Q` is measurable, and it is below the supremum everywhere, not
  -- only `Q`-almost surely: its integral is at most one under every member of the null
  have hle : essSupFamily (fun b ω ↦ L b * δ b ω) Q ≤ postHocStatistic L δ :=
    essSupFamily_le_iSup _ Q
  refine ⟨essSupFamily (fun b ω ↦ L b * δ b ω) Q, isEVar_iff_lintegral_le_one.2
    ⟨measurable_essSupFamily hm, fun P hP ↦ ?_⟩, hle, fun b ↦ ?_⟩
  · exact (lintegral_mono hle).trans (h.lintegral_postHocStatistic_le_one P hP)
  · filter_upwards [ae_le_essSupFamily (fun b ↦ (hm b).aemeasurable) b] with ω hω
    exact (le_postHocTest_iff (hL₀ b) (hL b)).2 ⟨h.le_one b ω, hω⟩

/-! ### Admissibility against the constant adversaries -/

/-- **Admissibility against the constant adversaries**, or `const`-admissibility, of a family of
tests `δ` for the null `S`, the simple alternative `Q` and the losses `L`: `δ` is type-I risk safe,
and its powers `b ↦ ∫⁻ δ b ∂Q` are maximal among those of the type-I risk safe families, for the
order scenario by scenario. It is a special case of [CLRG26, Definition 2.4], for adversaries that
choose the scenario before seeing the data, stated as in Section 5.3 there with the powers in place
of the expected losses of the type-II errors. -/
abbrev IsConstAdmissible (δ : 𝓑 → Ω → ℝ≥0∞) (S : Set (Measure Ω)) (Q : Measure Ω)
    (L : 𝓑 → ℝ≥0∞) : Prop :=
  MaximalFor (IsRiskSafe · S L) (fun φ b ↦ ∫⁻ ω, φ b ω ∂Q) δ

/-- A risk safe family whose powers are at least those of a `const`-admissible family has the same
powers. -/
theorem IsConstAdmissible.lintegral_eq_of_le (hδ : IsConstAdmissible δ S Q L)
    (hφ : IsRiskSafe φ S L) (h : ∀ b, ∫⁻ ω, δ b ω ∂Q ≤ ∫⁻ ω, φ b ω ∂Q) (b : 𝓑) :
    ∫⁻ ω, φ b ω ∂Q = ∫⁻ ω, δ b ω ∂Q :=
  (hδ.2 hφ h b).antisymm (h b)

/-- A risk safe family whose powers are at least those of a `const`-admissible family is
`const`-admissible. -/
theorem IsConstAdmissible.of_lintegral_le (hδ : IsConstAdmissible δ S Q L)
    (hφ : IsRiskSafe φ S L) (h : ∀ b, ∫⁻ ω, δ b ω ∂Q ≤ ∫⁻ ω, φ b ω ∂Q) :
    IsConstAdmissible φ S Q L :=
  ⟨hφ, fun _ hψ hle ↦ le_trans (hδ.2 hψ (le_trans h hle)) h⟩

/-- For a finite alternative `Q`, if the tests of a risk safe family are `Q`-almost surely at least
those of a `const`-admissible family, then they are `Q`-almost surely equal to them. -/
theorem IsConstAdmissible.ae_eq_of_ae_le [IsFiniteMeasure Q] (hδ : IsConstAdmissible δ S Q L)
    (hφ : IsRiskSafe φ S L) (h : ∀ b, δ b ≤ᵐ[Q] φ b) (b : 𝓑) : δ b =ᵐ[Q] φ b := by
  refine ae_eq_of_ae_le_of_lintegral_le (h b) ?_ (hφ.measurable b).aemeasurable
    (hδ.lintegral_eq_of_le hφ (fun b ↦ lintegral_mono_ae (h b)) b).le
  exact ne_top_of_le_ne_top (measure_ne_top Q univ)
    ((lintegral_mono (hδ.prop.le_one b)).trans_eq lintegral_one)

/-- For losses in `(0, ∞)` and an s-finite alternative `Q`, a risk safe family `δ` is
`const`-admissible if and only if every e-variable whose family of tests has powers at least those
of `δ` has a family of tests with the powers of `δ`. -/
theorem IsRiskSafe.isConstAdmissible_iff_forall_isEVar [SFinite Q] (hδ : IsRiskSafe δ S L)
    (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞) :
    IsConstAdmissible δ S Q L ↔ ∀ F, IsEVar F S →
      (∀ b, ∫⁻ ω, δ b ω ∂Q ≤ ∫⁻ ω, postHocTest L F b ω ∂Q) →
      ∀ b, ∫⁻ ω, postHocTest L F b ω ∂Q = ∫⁻ ω, δ b ω ∂Q := by
  refine ⟨fun h F hF ↦ h.lintegral_eq_of_le (hF.isRiskSafe_postHocTest L),
    fun h ↦ ⟨hδ, fun φ hφ hle b ↦ ?_⟩⟩
  obtain ⟨F, hF, -, hφF⟩ := hφ.exists_isEVar hL₀ hL Q
  have hpow (b : 𝓑) : ∫⁻ ω, φ b ω ∂Q ≤ ∫⁻ ω, postHocTest L F b ω ∂Q := lintegral_mono_ae (hφF b)
  exact (hpow b).trans (h F hF (fun b ↦ (hle b).trans (hpow b)) b).le

/-- For losses in `(0, ∞)` and a finite alternative `Q`, a `const`-admissible family is the family
of tests `min 1 (E / L b)` of an e-variable `E`, `Q`-almost surely for every `b`. It is a form, for
the constant adversaries, of the canonical representation of [CLRG26, Lemma 4.5]. -/
theorem IsConstAdmissible.exists_isEVar_ae_eq [IsFiniteMeasure Q] (h : IsConstAdmissible δ S Q L)
    (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞) :
    ∃ E, IsEVar E S ∧ ∀ b, δ b =ᵐ[Q] postHocTest L E b := by
  obtain ⟨E, hE, -, hδE⟩ := h.prop.exists_isEVar hL₀ hL Q
  exact ⟨E, hE, h.ae_eq_of_ae_le (hE.isRiskSafe_postHocTest L) hδE⟩

/-- For a loss `L b ≠ 0`, the power of the test `min 1 (E / L b)` under `Q` is the integral of `E`
truncated at the loss, divided by the loss. -/
theorem lintegral_postHocTest (hb₀ : L b ≠ 0) (E : Ω → ℝ≥0∞) (Q : Measure Ω) :
    ∫⁻ ω, postHocTest L E b ω ∂Q = (∫⁻ ω, min (E ω) (L b) ∂Q) / L b := by
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hb₀)]
  refine lintegral_congr fun ω ↦ ?_
  rcases eq_or_ne (L b) ∞ with hb | hb
  · simp [postHocTest_def, hb]
  · rw [← div_eq_mul_inv, ← mul_postHocTest hb, mul_comm, ENNReal.mul_div_cancel_right hb₀ hb]

/-- For losses in `(0, ∞)` and an s-finite alternative `Q`, the family of tests `min 1 (E / L b)` of
an e-variable `E` is `const`-admissible if and only if every e-variable `F` such that
`∫⁻ min F (L b) ∂Q` is at least `∫⁻ min E (L b) ∂Q` for every `b` has the same integrals as `E`. -/
theorem isConstAdmissible_postHocTest_iff_forall_isEVar [SFinite Q] (hE : IsEVar E S)
    (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞) :
    IsConstAdmissible (postHocTest L E) S Q L ↔ ∀ F, IsEVar F S →
      (∀ b, ∫⁻ ω, min (E ω) (L b) ∂Q ≤ ∫⁻ ω, min (F ω) (L b) ∂Q) →
      ∀ b, ∫⁻ ω, min (F ω) (L b) ∂Q = ∫⁻ ω, min (E ω) (L b) ∂Q := by
  rw [(hE.isRiskSafe_postHocTest L).isConstAdmissible_iff_forall_isEVar hL₀ hL]
  simp only [lintegral_postHocTest (hL₀ _), div_eq_mul_inv,
    ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.2 (hL _)) (ENNReal.inv_ne_top.2 (hL₀ _)),
    ENNReal.mul_left_inj (ENNReal.inv_ne_zero.2 (hL _)) (ENNReal.inv_ne_top.2 (hL₀ _))]

/-- For losses in `(0, ∞)` and a finite alternative `Q`, let `E` be a statistic whose family of
tests is `const`-admissible, and let `F` be an e-variable which is `Q`-almost surely at least `E`
truncated at the supremum of the losses. Then the truncations of `E` and `F` at the supremum of the
losses are `Q`-almost surely equal. -/
theorem IsConstAdmissible.min_iSup_ae_eq [IsFiniteMeasure Q]
    (h : IsConstAdmissible (postHocTest L E) S Q L) (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞)
    (hF : IsEVar F S) (hEF : ∀ᵐ ω ∂Q, min (E ω) (⨆ b, L b) ≤ F ω) :
    ∀ᵐ ω ∂Q, min (E ω) (⨆ b, L b) = min (F ω) (⨆ b, L b) := by
  have hb (b : 𝓑) : ∀ᵐ ω ∂Q, min (E ω) (L b) = min (F ω) (L b) := by
    have h1 := h.ae_eq_of_ae_le (hF.isRiskSafe_postHocTest L) (fun b ↦ hEF.mono fun ω hω ↦
      (le_postHocTest_iff (hL₀ b) (hL b)).2 ⟨postHocTest_le_one _ _ _ _, ?_⟩) b
    · filter_upwards [h1] with ω hω
      rw [← mul_postHocTest (hL b), hω, mul_postHocTest (hL b)]
    · rw [mul_postHocTest (hL b)]
      exact (min_le_min le_rfl (le_iSup L b)).trans hω
  rcases isEmpty_or_nonempty 𝓑 with h𝓑 | h𝓑
  · simp
  -- the supremum of the losses is the limit of a sequence of losses
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sSup (range_nonempty L) (OrderTop.bddAbove _)
  choose s hs using hmem
  filter_upwards [ae_all_iff.2 fun n ↦ hb (s n)] with ω hω
  refine tendsto_nhds_unique (tendsto_const_nhds.min hu) ((tendsto_const_nhds.min hu).congr
    fun n ↦ ?_)
  rw [← hs n, hω n]

/-- **A transfer does not increase the power.** For losses in `(0, ∞)` and a finite alternative `Q`,
let `E` be an e-variable whose family of tests is `const`-admissible. Let `u ≤ E` and `v` be
measurable, with `∫⁻ v ∂P ≤ ∫⁻ u ∂P` for every member `P` of the null, so that `E - u + v` is an
e-variable. Suppose that each loss is `Q`-almost surely at most `E - u` where `u ≠ 0`, or `Q`-almost
surely at least `E + v` where `v ≠ 0`, and that one loss is of the second kind. Then
`∫⁻ v ∂Q ≤ ∫⁻ u ∂Q`. -/
theorem IsConstAdmissible.lintegral_le_of_transfer [IsFiniteMeasure Q]
    (h : IsConstAdmissible (postHocTest L E) S Q L) (hE : IsEVar E S) (hL₀ : ∀ b, L b ≠ 0)
    (hL : ∀ b, L b ≠ ∞) {u v : Ω → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) (huE : u ≤ E)
    (huv : ∀ P ∈ S, ∫⁻ ω, v ω ∂P ≤ ∫⁻ ω, u ω ∂P)
    (hLuv : ∀ b, (∀ᵐ ω ∂Q, u ω ≠ 0 → L b ≤ E ω - u ω) ∨ ∀ᵐ ω ∂Q, v ω ≠ 0 → E ω + v ω ≤ L b)
    (hLv : ∃ b, ∀ᵐ ω ∂Q, v ω ≠ 0 → E ω + v ω ≤ L b) :
    ∫⁻ ω, v ω ∂Q ≤ ∫⁻ ω, u ω ∂Q := by
  let F (ω : Ω) : ℝ≥0∞ := E ω - u ω + v ω
  have hFE (ω : Ω) : F ω + u ω = E ω + v ω := by
    simp only [F]
    rw [add_right_comm, tsub_add_cancel_of_le (huE ω)]
  have hF : IsEVar F S := by
    refine isEVar_iff_lintegral_le_one.2 ⟨(hE.measurable.sub hu).add hv, fun P hP ↦ ?_⟩
    have huP : ∫⁻ ω, u ω ∂P ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono huE).trans (hE.lintegral_le_one hP))
    refine (ENNReal.add_le_add_iff_right huP).1 ?_
    rw [← lintegral_add_right _ hu, lintegral_congr hFE, lintegral_add_right _ hv]
    exact add_le_add (hE.lintegral_le_one hP) (huv P hP)
  by_contra! hlt
  -- the powers increase at the losses above the values of `E + v`
  have hgain (b : 𝓑) (hb : ∀ᵐ ω ∂Q, v ω ≠ 0 → E ω + v ω ≤ L b) :
      ∫⁻ ω, min (E ω) (L b) ∂Q < ∫⁻ ω, min (F ω) (L b) ∂Q := by
    refine lintegral_min_const_lt_of_add_eq hu.aemeasurable (ae_of_all _ hFE) ?_ hb hlt
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ min_le_right _ _)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (hL b) (measure_ne_top _ _)
  obtain ⟨b₀, hb₀⟩ := hLv
  refine (hgain b₀ hb₀).ne' ((isConstAdmissible_postHocTest_iff_forall_isEVar hE hL₀ hL).1 h F hF
    (fun b ↦ ?_) b₀)
  rcases hLuv b with hb | hb
  · refine lintegral_mono_ae (hb.mono fun ω hω ↦ ?_)
    rcases eq_or_ne (u ω) 0 with h0 | h0
    · refine min_le_min ?_ le_rfl
      simp [F, h0]
    · exact (min_le_right _ _).trans (le_min ((hω h0).trans le_self_add) le_rfl)
  · exact (hgain b hb).le

/-! ### The gaps of the set of losses -/

/-- The supremum of the losses is the greatest element of the closure of the set of the losses and
of `0`. -/
theorem isGreatest_closure_insert_zero_range (L : 𝓑 → ℝ≥0∞) :
    IsGreatest (closure (insert 0 (range L))) (⨆ b, L b) := by
  have h : IsLUB (insert 0 (range L)) (⨆ b, L b) := by simpa using (isLUB_iSup (f := L)).insert 0
  exact ⟨h.mem_closure (insert_nonempty _ _), (upperBounds_closure _).ge h.1⟩

/-- For `x ∈ Ioo l u`, the interval `Ioo l u` is a gap of the set of the losses and of `0` if and
only if it is the connected component of `x` in `Ioo 0 (⨆ b, L b)` deprived of the closure of the
set of losses [EVR26, Note 65, Section 2]. -/
theorem isGap_insert_zero_range_iff {l u x : ℝ≥0∞} (hx : x ∈ Ioo l u) :
    (insert 0 (range L)).IsGap l u ↔
      connectedComponentIn (Ioo 0 (⨆ b, L b) \ closure (range L)) x = Ioo l u := by
  have hm : IsGLB (insert 0 (range L)) 0 := by simpa using (isGLB_iInf (f := L)).insert 0
  have hM : IsLUB (insert 0 (range L)) (⨆ b, L b) :=
    (isLUB_congr (upperBounds_closure _)).1 (isGreatest_closure_insert_zero_range L).isLUB
  have h : Ioo 0 (⨆ b, L b) \ closure (insert 0 (range L)) =
      Ioo 0 (⨆ b, L b) \ closure (range L) := by
    rw [insert_eq, closure_union, closure_singleton, ← sdiff_sdiff]
    simp
  rw [isGap_iff_connectedComponentIn_eq hm hM hx, h]

end ProbabilityTheory
