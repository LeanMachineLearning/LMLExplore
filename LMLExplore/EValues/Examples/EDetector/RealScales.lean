/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.SureCertificate
import LMLExplore.MeasureTheory.Measure.Card
import LMLExplore.MeasureTheory.Measure.MutuallySingular
import Mathlib.Analysis.Real.Cardinality

/-!
# Bounded delays along real scales that depend on the alternative

Let `T k`, for `k ≥ 1` an integer, be alarms that satisfy the fixed-horizon bounds at the scale `k`
under the laws of a null `S₁`. If the lower limit of their robust Lorden delays under `Q` is finite
for every alternative `Q`, then countably many events of finitely many observations are null under
every law of `S₁` and detect every alternative
(`ProbabilityTheory.hasSureCertificate_of_isFixedHorizonARLValid_natCast`). The scales at which the
delays under `Q` are bounded may depend on `Q`.

This file proves that this fails for the real scales `γ ≥ 1`. The reason is that there are at most
as many probability measures on a countably generated space as real numbers in `[0, 1)`. The alarm
of the scale `γ` can then be made for the alternative whose code is the fractional part of `γ`: it
is raised at the first observation in a set that is null under the laws of `S₁` and that carries
this alternative, or after `⌈γ⌉` observations. Every alternative that has such a set is thus
detected with a delay of one observation at arbitrarily large scales. For the null `{P}`, these
alternatives are all the probability measures singular to `P`.

If `P` has no atoms, on a standard Borel space, the pair of `{P}` and of this class has no sure
certificate: for countably many events of finitely many observations that are null under `P`, there
is a probability measure singular to `P` under which they are all null
(`MeasureTheory.exists_mutuallySingular_forall_pi_eq_zero`).

## Main statements

* `ProbabilityTheory.exists_isOptionallyARLValid_frequently_lordenDelay_eq_one`: on a countably
  generated space, for a nonempty null of probability measures, there are alarms, optional-horizon
  ARL-valid at every real scale `γ ≥ 1`, with a robust Lorden delay equal to `1` at arbitrarily
  large scales under every probability measure carried by a set that is null under the laws of the
  null.
* `ProbabilityTheory.not_hasSureCertificate_singleton_mutuallySingular`: for a probability measure
  `P` without atoms on a standard Borel space, the null `{P}` and the class of the probability
  measures singular to `P` have no sure certificate.
* `ProbabilityTheory.exists_frequently_lordenDelay_eq_one_and_not_hasSureCertificate`: both facts
  for such a measure `P`, for instance the uniform law on `[0, 1]`
  [EVR26, Note 65, Proposition 1.3 (ii)].

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DelayCertificates.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the null is the uniform law on `[0, 1]`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65.
-/

public section

open Cardinal Filter MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- Let `M` be a set that is null under every law of a nonempty set `S₁` of probability measures.
For every `γ ≥ 1`, some alarm is optional-horizon ARL-valid at the scale `γ` and has the robust
Lorden delay `1` under every probability measure carried by `M`: the first time of an observation in
`M`, or `⌈γ⌉`. -/
private lemma exists_isOptionallyARLValid_lordenDelay_eq_one (hne : S₁.Nonempty)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {M : Set 𝓧} (hM : MeasurableSet M)
    (hM0 : ∀ P ∈ S₁, P M = 0) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ T : (ℕ → 𝓧) → WithTop ℕ,
      IsOptionallyARLValid T Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q Mᶜ = 0 → lordenDelay T S₁ Q = 1 := by
  let B (_ : Unit) : Set (Fin 1 → 𝓧) := Function.eval 0 ⁻¹' M
  have hB (i : Unit) : MeasurableSet (B i) := measurable_pi_apply 0 hM
  have hBR (R : Measure 𝓧) [IsProbabilityMeasure R] (i : Unit) :
      Measure.pi (fun _ : Fin 1 ↦ R) (B i) = R M :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ R) 0).measure_preimage hM.nullMeasurableSet
  have hT : IsOptionallyARLValid (fun ω ↦ min (blockAlarm B ω) ⌈γ⌉₊) Filtration.piLT (iidNull S₁)
      (ENNReal.ofReal γ) := by
    refine (isAlarm_blockAlarm hB).isOptionallyARLValid_min_natCast
      (forall_mem_iidNull.2 fun P hP ↦ ?_) (Nat.ceil_pos.2 (by linarith)).ne'
      (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil γ))
    have := hS₁ P hP
    exact infinitePi_blockAlarm_lt_top_eq_zero fun i ↦ (hBR P i).trans (hM0 P hP)
  refine ⟨_, hT, fun Q _ hQ ↦ le_antisymm ?_ ?_⟩
  · -- after a change to `Q`, the first observation raises the alarm
    refine (lordenDelay_mono fun ω ↦ min_le_left _ _).trans
      ((lordenDelay_blockAlarm_le (B := B) (i := ()) one_ne_zero (hB ()) S₁ Q).trans_eq ?_)
    rw [hBR Q (), (prob_compl_eq_zero_iff hM).1 hQ]
    simp
  · -- an alarm is raised at the first observation at the earliest
    obtain ⟨P, hP⟩ := hne
    refine le_trans ?_ (lintegral_le_lordenDelay hP)
    calc (1 : ℝ≥0∞)
    _ = ∫⁻ _, 1 ∂Measure.infinitePi fun _ : ℕ ↦ Q := by simp
    _ ≤ _ := lintegral_mono fun ω ↦ by simpa using ENat.toENNReal_le.2 (hT.isAlarm.one_le ω)

/-- On a countably generated space, let `p` be a property of sets that the empty set has. Some
family `M γ`, `γ : ℝ`, of sets with this property is such that every finite measure that is carried
by a set with this property is carried by `M γ` for arbitrarily large `γ`. -/
private lemma exists_forall_frequently_measure_compl_eq_zero [MeasurableSpace.CountablyGenerated 𝓧]
    {p : Set 𝓧 → Prop} (hp : p ∅) :
    ∃ M : ℝ → Set 𝓧, (∀ γ, p (M γ)) ∧ ∀ (Q : Measure 𝓧) [IsFiniteMeasure Q] (N : Set 𝓧),
      p N → Q Nᶜ = 0 → ∃ᶠ γ in atTop, Q (M γ)ᶜ = 0 := by
  -- a set `N Q` with the property, that carries `Q` if some such set does
  have hN (Q : Measure 𝓧) : ∃ N, p N ∧ ∀ N', p N' → Q N'ᶜ = 0 → Q Nᶜ = 0 := by
    by_cases! h : ∃ N', p N' ∧ Q N'ᶜ = 0
    · exact h.imp fun N' hN' ↦ ⟨hN'.1, fun _ _ _ ↦ hN'.2⟩
    · exact ⟨∅, hp, fun N' hN' hQ ↦ absurd hQ (h N' hN')⟩
  choose N hNp hNQ using hN
  -- a code of the finite measures by the numbers of `[0, 1)`
  obtain ⟨c⟩ : Nonempty ({Q : Measure 𝓧 | IsFiniteMeasure Q} ↪ Ico (0 : ℝ) 1) := by
    refine lift_mk_le'.1 ?_
    simpa [mk_Ico_real] using mk_setOf_isFiniteMeasure_le_continuum (α := 𝓧)
  have hc : Function.Injective fun Q ↦ (c Q : ℝ) := Subtype.val_injective.comp c.injective
  -- the set `M γ` is the one of the measure whose code is the fractional part of `γ`
  refine ⟨fun γ ↦ Function.extend (fun Q ↦ (c Q : ℝ)) (fun Q ↦ N Q) (fun _ ↦ ∅) (Int.fract γ),
    fun γ ↦ ?_, fun Q hQ N' hN' hQN' ↦ frequently_atTop.2 fun a ↦ ?_⟩
  · classical
    beta_reduce
    rw [Function.extend_def]
    split_ifs
    exacts [hNp _, hp]
  · obtain ⟨m, hm⟩ := exists_nat_ge a
    refine ⟨m + c ⟨Q, hQ⟩, hm.trans (le_add_of_nonneg_right (c ⟨Q, hQ⟩).property.1), ?_⟩
    beta_reduce
    rw [Int.fract_natCast_add, Int.fract_eq_self.2 (c ⟨Q, hQ⟩).property,
      hc.extend_apply (fun Q ↦ N Q) (fun _ ↦ ∅) ⟨Q, hQ⟩]
    exact hNQ Q N' hN' hQN'

/-- **Delay one at arbitrarily large real scales.** Let `S₁` be a nonempty set of probability
measures on a countably generated space. There are alarms `T γ`, functions of the observations and
optional-horizon ARL-valid at the scale `γ` for every real `γ ≥ 1`, such that for every probability
measure `Q` carried by a measurable set that is null under every law of `S₁`, the robust Lorden
delay of `T γ` under `Q` is `1` for arbitrarily large `γ`. -/
theorem exists_isOptionallyARLValid_frequently_lordenDelay_eq_one
    [MeasurableSpace.CountablyGenerated 𝓧] (hne : S₁.Nonempty)
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ γ, 1 ≤ γ →
        IsOptionallyARLValid (T γ) Filtration.piLT (iidNull S₁) (ENNReal.ofReal γ)) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (N : Set 𝓧), MeasurableSet N →
        (∀ P ∈ S₁, P N = 0) → Q Nᶜ = 0 → ∃ᶠ γ in atTop, lordenDelay (T γ) S₁ Q = 1 := by
  obtain ⟨M, hM, hMQ⟩ := exists_forall_frequently_measure_compl_eq_zero
    (p := fun N : Set 𝓧 ↦ MeasurableSet N ∧ ∀ P ∈ S₁, P N = 0) ⟨.empty, fun _ _ ↦ measure_empty⟩
  choose! T hT hTQ using fun γ (hγ : (1 : ℝ) ≤ γ) ↦
    exists_isOptionallyARLValid_lordenDelay_eq_one hne hS₁ (hM γ).1 (hM γ).2 hγ
  refine ⟨T, hT, fun Q _ N hNm hN0 hQN ↦ ?_⟩
  exact ((hMQ Q N ⟨hNm, hN0⟩ hQN).and_eventually (eventually_ge_atTop 1)).mono
    fun γ hγ ↦ hTQ γ hγ.2 Q hγ.1

/-- **No sure certificate for all the singular laws.** Let `P` be a probability measure without
atoms on a standard Borel space. Then the null `{P}` and the class of all the probability measures
singular to `P` have no sure certificate: for countably many events of finitely many observations
that are null under `P`, some probability measure singular to `P` charges none of them. -/
theorem not_hasSureCertificate_singleton_mutuallySingular [StandardBorelSpace 𝓧] (P : Measure 𝓧)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    ¬ HasSureCertificate {P} {Q | IsProbabilityMeasure Q ∧ Q ⟂ₘ P} := by
  intro h
  obtain ⟨B, -, hB0, hBQ⟩ := hasSureCertificate_def.1 h
  obtain ⟨Q, hQ, -, hQP, -, hQB⟩ := exists_mutuallySingular_forall_pi_eq_zero (μ := P)
    (A := univ) .univ (by simp) fun n ↦ hB0 n P rfl
  obtain ⟨n, hn⟩ := hBQ Q ⟨hQ, hQP⟩
  exact hn (hQB n)

/-- **Real scales that depend on the alternative are not enough**
[EVR26, Note 65, Proposition 1.3 (ii)]. Let `P` be a probability measure without atoms on a
standard Borel space, for instance the uniform law on `[0, 1]`. There are alarms `T γ`, functions
of the observations and optional-horizon ARL-valid for `{P}` at every real scale `γ ≥ 1`, whose
robust Lorden delay under every probability measure singular to `P` is `1` for arbitrarily large
`γ`. But the null `{P}` and the class of these probability measures have no sure certificate. -/
theorem exists_frequently_lordenDelay_eq_one_and_not_hasSureCertificate [StandardBorelSpace 𝓧]
    (P : Measure 𝓧) [IsProbabilityMeasure P] [NullSingletonClass P] :
    (∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ γ, 1 ≤ γ →
        IsOptionallyARLValid (T γ) Filtration.piLT (iidNull {P}) (ENNReal.ofReal γ)) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ⟂ₘ P →
        ∃ᶠ γ in atTop, lordenDelay (T γ) {P} Q = 1) ∧
    ¬ HasSureCertificate {P} {Q | IsProbabilityMeasure Q ∧ Q ⟂ₘ P} := by
  refine ⟨?_, not_hasSureCertificate_singleton_mutuallySingular P⟩
  obtain ⟨T, hT, hTQ⟩ := exists_isOptionallyARLValid_frequently_lordenDelay_eq_one
    (singleton_nonempty P) (by rintro _ rfl; infer_instance)
  refine ⟨T, hT, fun Q _ hQ ↦ ?_⟩
  obtain ⟨s, hs, hQs, hPs⟩ := hQ
  exact hTQ Q sᶜ hs.compl (by rintro _ rfl; exact hPs) (by rwa [compl_compl])

end ProbabilityTheory
