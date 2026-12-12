/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.HasCondDistrib

/-!
# Conditional laws given a σ-algebra

A family `κ : Ω → Measure 𝓧` is a *conditional law* of a random variable `X : Ω → 𝓧` given a
sub-σ-algebra `m` under `P` (`ProbabilityTheory.HasCondLaw`) when, for every function
`g : Ω → 𝓧 → ℝ≥0∞` measurable for `m` and the σ-algebra of `𝓧` jointly,
`∫⁻ ω, g ω (X ω) ∂P = ∫⁻ ω, ∫⁻ x, g ω x ∂(κ ω) ∂P`: integrating `X` against a function that may
also depend on the information in `m` amounts to integrating it out against `κ` with that
information frozen. This is the form in which sequential statements use the conditional law of
an observation given the past: no measurability of `κ` in `ω`, no regularity of `𝓧` and no
integrability are assumed. For a sub-σ-algebra `m ≤ mΩ`, an a.e.-measurable `X`, an s-finite
measure `P` and an s-finite kernel `κ` from `(Ω, m)`, it is Mathlib's `HasCondDistrib X id κ P`,
with `id` the identity of `Ω` into `(Ω, m)`.

## Main statements

* `ProbabilityTheory.HasCondLaw.setLIntegral_comp`: the identity on every `m`-measurable set.
* `ProbabilityTheory.HasCondLaw.congr`: conditional laws are invariant under almost everywhere
  equality of the random variable.
* `ProbabilityTheory.HasCondLaw.finsetSum_smul`: a family that agrees `Q i`-almost surely with a
  conditional law under `Q i`, for every `i ∈ s`, is a conditional law under the mixture
  `∑ i ∈ s, p i • Q i`.
* `ProbabilityTheory.HasCondLaw.setLIntegral_measure_univ`: the total masses integrate to `P` on
  `m`-measurable sets, `∫⁻ ω in s, κ ω univ ∂P = P s`.
* `ProbabilityTheory.HasCondLaw.measure_inter_preimage`: the identity on `m`-measurable
  rectangles, `P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, κ ω t ∂P`.
* `ProbabilityTheory.HasCondDistrib.hasCondLaw`,
  `ProbabilityTheory.hasCondDistrib_id_iff_hasCondLaw`: under an s-finite measure, a conditional
  distribution given the identity of `Ω` into `(Ω, m)` is a conditional law given `m`, and
  conversely for s-finite kernels, `m ≤ mΩ` and an a.e.-measurable `X`.
* `ProbabilityTheory.hasCondLaw_of_measure_inter_preimage`: an `m`-measurable s-finite kernel
  satisfying the identity on rectangles is a conditional law of `X` given `m`.
* `ProbabilityTheory.hasCondLaw_of_indep`: a random variable independent of `m`, of law `ν`, has
  the constant conditional law `ν` given `m`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓧 : Type*} {m mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {P : Measure Ω}
  {X : Ω → 𝓧} {κ : Ω → Measure 𝓧}

/-- `κ` is a conditional law of `X` given the σ-algebra `m` under `P`: for every
`g : Ω → 𝓧 → ℝ≥0∞` measurable for `m` and the σ-algebra of `𝓧` jointly,
`∫⁻ ω, g ω (X ω) ∂P = ∫⁻ ω, ∫⁻ x, g ω x ∂(κ ω) ∂P`. -/
structure HasCondLaw (X : Ω → 𝓧) (κ : Ω → Measure 𝓧) (m : MeasurableSpace Ω)
    (P : @Measure Ω mΩ) : Prop where
  lintegral_comp : ∀ g : Ω → 𝓧 → ℝ≥0∞, Measurable[m.prod m𝓧] (Function.uncurry g) →
    ∫⁻ ω, g ω (X ω) ∂P = ∫⁻ ω, ∫⁻ x, g ω x ∂(κ ω) ∂P

/-- The identity defining a conditional law given `m`, on an `m`-measurable set `s`:
`∫⁻ ω in s, g ω (X ω) ∂P = ∫⁻ ω in s, ∫⁻ x, g ω x ∂(κ ω) ∂P`. -/
theorem HasCondLaw.setLIntegral_comp (h : HasCondLaw X κ m P) (hm : m ≤ mΩ)
    {g : Ω → 𝓧 → ℝ≥0∞} (hg : Measurable[m.prod m𝓧] (Function.uncurry g)) {s : Set Ω}
    (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, g ω (X ω) ∂P = ∫⁻ ω in s, ∫⁻ x, g ω x ∂(κ ω) ∂P := by
  classical
  have hg' : Measurable[m.prod m𝓧]
      (Function.uncurry fun ω x ↦ s.indicator (fun ω' ↦ g ω' x) ω) := by
    have : (Function.uncurry fun ω x ↦ s.indicator (fun ω' ↦ g ω' x) ω) =
        (s ×ˢ univ).indicator (Function.uncurry g) := by
      ext ⟨ω, x⟩
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [this]
    exact hg.indicator (hs.prod MeasurableSet.univ)
  calc ∫⁻ ω in s, g ω (X ω) ∂P
      = ∫⁻ ω, s.indicator (fun ω' ↦ g ω' (X ω)) ω ∂P := by
        rw [← lintegral_indicator (hm s hs)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ s <;> simp [hω]
    _ = ∫⁻ ω, ∫⁻ x, s.indicator (fun ω' ↦ g ω' x) ω ∂(κ ω) ∂P := h.lintegral_comp _ hg'
    _ = ∫⁻ ω in s, ∫⁻ x, g ω x ∂(κ ω) ∂P := by
        rw [← lintegral_indicator (hm s hs)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ s <;> simp [hω]

/-- A conditional law of `X` given `m` is a conditional law of every random variable that agrees
with `X` almost everywhere. -/
theorem HasCondLaw.congr (h : HasCondLaw X κ m P) {Y : Ω → 𝓧} (hXY : X =ᵐ[P] Y) :
    HasCondLaw Y κ m P where
  lintegral_comp g hg := by
    rw [← h.lintegral_comp g hg]
    exact lintegral_congr_ae (hXY.mono fun ω hω ↦ by simp only [hω])

/-- **Conditional laws under a finite mixture.** If `κ` agrees `Q i`-almost surely with a
conditional law `η i` of `X` given `m` under `Q i`, for every `i ∈ s`, then it is a conditional law
of `X` given `m` under the mixture `∑ i ∈ s, p i • Q i`. -/
theorem HasCondLaw.finsetSum_smul {ι : Type*} {s : Finset ι} {Q : ι → Measure Ω}
    {η : ι → Ω → Measure 𝓧} (h : ∀ i ∈ s, HasCondLaw X (η i) m (Q i))
    (hκ : ∀ i ∈ s, κ =ᵐ[Q i] η i) (p : ι → ℝ≥0∞) :
    HasCondLaw X κ m (∑ i ∈ s, p i • Q i) where
  lintegral_comp g hg := by
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(h i hi).lintegral_comp g hg]
    congr 1
    exact lintegral_congr_ae ((hκ i hi).mono fun ω hω ↦ by simp only [hω])

/-- **Total mass of a conditional law.** If `κ` is a conditional law of `X` given `m` under `P`,
then on every `m`-measurable set `s`, `∫⁻ ω in s, κ ω univ ∂P = P s`. No measurability of `X` is
needed. -/
theorem HasCondLaw.setLIntegral_measure_univ (h : HasCondLaw X κ m P) (hm : m ≤ mΩ) {s : Set Ω}
    (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, κ ω univ ∂P = P s := by
  simpa only [lintegral_one, Measure.restrict_apply_univ] using
    (h.setLIntegral_comp hm (g := fun _ _ ↦ 1) measurable_const hs).symm

/-- The identity defining a conditional law given `m`, on `m`-measurable rectangles:
`P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, κ ω t ∂P`. -/
theorem HasCondLaw.measure_inter_preimage (h : HasCondLaw X κ m P) (hm : m ≤ mΩ)
    (hX : AEMeasurable X P) {s : Set Ω} (hs : MeasurableSet[m] s) {t : Set 𝓧}
    (ht : MeasurableSet t) :
    P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, κ ω t ∂P := by
  have hg : Measurable[m.prod m𝓧]
      (Function.uncurry fun (_ : Ω) x ↦ t.indicator (1 : 𝓧 → ℝ≥0∞) x) :=
    (measurable_one.indicator ht).comp measurable_snd
  have h' := h.setLIntegral_comp hm hg hs
  simp_rw [lintegral_indicator_one ht] at h'
  rw [← h', inter_comm, ← Measure.restrict_apply' (hm s hs),
    ← lintegral_indicator_one₀ (hX.restrict.nullMeasurableSet_preimage ht)]
  simp only [← indicator_comp_right, Pi.one_comp]

/-- **Conditional distributions given a σ-algebra are conditional laws.** If a kernel `κ` from
`(Ω, m)` is a conditional distribution of `X` given `m` (Mathlib's `HasCondDistrib`, given the
identity of `Ω` into `(Ω, m)`), then it is a conditional law of `X` given `m`. -/
theorem HasCondDistrib.hasCondLaw [SFinite P] {κ : Kernel[m] Ω 𝓧}
    (h : HasCondDistrib (m𝓧 := m) X id κ P) :
    HasCondLaw X κ m P := by
  rcases eq_zero_or_neZero P with rfl | _
  · exact ⟨fun g _ ↦ by simp⟩
  -- under a nonzero measure, the conditional distribution `κ` is s-finite
  have := h.isSFiniteKernel
  refine ⟨fun g hg ↦ ?_⟩
  simpa only [Function.uncurry_apply_pair, id] using
    h.lintegral_comp_prodMk_eq_lintegral_lintegral hg

/-- **Conditional laws and conditional distributions given a σ-algebra.** For an s-finite kernel
`κ` from `(Ω, m)` and an almost everywhere measurable `X`, `κ` is a conditional law of `X` given
`m` exactly when it is a conditional distribution of `X` given the identity of `Ω` into
`(Ω, m)`. -/
theorem hasCondDistrib_id_iff_hasCondLaw [SFinite P] (hm : m ≤ mΩ) (hX : AEMeasurable X P)
    {κ : Kernel[m] Ω 𝓧} [IsSFiniteKernel κ] :
    HasCondDistrib (m𝓧 := m) X id κ P ↔ HasCondLaw X κ m P := by
  refine ⟨HasCondDistrib.hasCondLaw, fun h ↦ ?_⟩
  refine (hasCondDistrib_iff_forall_lintegral_eq (m𝓧 := m) ⟨id, measurable_id'' hm, .rfl⟩
    hX).2 fun g hg ↦ ?_
  rw [← Function.uncurry_curry g] at hg
  simpa only [Function.curry_apply, id] using h.lintegral_comp (Function.curry g) hg

/-- **A conditional law from its values on rectangles.** If `η` is an `m`-measurable s-finite
kernel and `P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, η ω t ∂P` for every `m`-measurable `s` and measurable
`t`, then `η` is a conditional law of `X` given `m` under the finite measure `P`. -/
theorem hasCondLaw_of_measure_inter_preimage [IsFiniteMeasure P] (hm : m ≤ mΩ)
    (hX : AEMeasurable X P) {η : Kernel[m] Ω 𝓧} [IsSFiniteKernel η]
    (h : ∀ s t, MeasurableSet[m] s → MeasurableSet t → P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, η ω t ∂P) :
    HasCondLaw X η m P :=
  (hasCondDistrib_id_of_measure_inter_preimage hm hX h).hasCondLaw

/-- **A random variable independent of `m` has its law as conditional law given `m`.** If `X` is
independent of the sub-σ-algebra `m` under a finite measure `P` and has law `ν`, then the constant
family `ν` is a conditional law of `X` given `m`. -/
theorem hasCondLaw_of_indep [IsFiniteMeasure P] (hm : m ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap X m𝓧) m P) {ν : Measure 𝓧} (hlaw : HasLaw X ν P) :
    HasCondLaw X (fun _ ↦ ν) m P :=
  (hasCondDistrib_id_const_of_indep hm hind hlaw).hasCondLaw

end ProbabilityTheory
