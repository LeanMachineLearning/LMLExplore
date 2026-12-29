/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.HasCondDistrib
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.Trim
import Mathlib.Probability.Kernel.WithDensity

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

* `ProbabilityTheory.HasCondLaw.setLIntegral_comp`: the identity on every `m`-measurable set, and
  `ProbabilityTheory.HasCondLaw.cond`: a conditional law given `m` is one under the measure
  conditioned on an `m`-measurable set.
* `ProbabilityTheory.HasCondLaw.congr`, `ProbabilityTheory.HasCondLaw.congr_law`: conditional laws
  are invariant under almost everywhere equality of the random variable and of the conditional law.
* `ProbabilityTheory.HasCondLaw.map`: the conditional law of the image `f ω (X ω)` of `X` by a map
  that depends on the information in `m` is the image of the conditional law.
* `ProbabilityTheory.HasCondLaw.of_le`: the defining identity given `m'` implies the one given a
  coarser σ-algebra `m ≤ m'`.
* `ProbabilityTheory.hasCondLaw_dirac`: the Dirac mass at the value of `X` satisfies the defining
  identity given every σ-algebra.
* `ProbabilityTheory.HasCondLaw.piecewise`: the conditional law of a variable equal to `X` on an
  `m`-measurable set and to `Y` elsewhere.
* `ProbabilityTheory.HasCondLaw.finsetSum_smul`: a family that agrees `Q i`-almost surely with a
  conditional law under `Q i`, for every `i ∈ s`, is a conditional law under the mixture
  `∑ i ∈ s, p i • Q i`.
* `ProbabilityTheory.HasCondLaw.withDensity`: conditional laws given `m` are invariant under a
  change of measure with an `m`-measurable density.
* `ProbabilityTheory.HasCondLaw.of_trim_eq`: they are the same under two measures that agree on a
  σ-algebra containing `m` for which `X` is measurable.
* `ProbabilityTheory.HasCondLaw.add_measure`: a conditional law under the sum of two measures is
  the mixture of the two conditional laws, weighted by the densities of the two measures on `m`.
* `ProbabilityTheory.HasCondLaw.exists_kernel_add_measure_mem`: if the conditional laws under two
  finite measures lie in convex sets that depend measurably on the past, there is a conditional law
  under their sum that does.
* `ProbabilityTheory.HasCondLaw.setLIntegral_measure_univ`: the total masses integrate to `P` on
  `m`-measurable sets, `∫⁻ ω in s, κ ω univ ∂P = P s`.
* `ProbabilityTheory.HasCondLaw.ae_trim_isProbabilityMeasure`: a kernel from `(Ω, m)` that is a
  conditional law given `m` consists almost everywhere of probability measures, if `P` is σ-finite
  on `m`.
* `ProbabilityTheory.HasCondLaw.measure_inter_preimage`: the identity on `m`-measurable
  rectangles, `P (s ∩ X ⁻¹' t) = ∫⁻ ω in s, κ ω t ∂P`.
* `ProbabilityTheory.HasCondLaw.map_restrict_eq_smul`: on an event `s` of `m` where the conditional
  law is almost everywhere equal to a measure `ν`, the law of `X` is `P s • ν`.
* `ProbabilityTheory.HasCondDistrib.hasCondLaw`,
  `ProbabilityTheory.hasCondDistrib_id_iff_hasCondLaw`: under an s-finite measure, a conditional
  distribution given the identity of `Ω` into `(Ω, m)` is a conditional law given `m`, and
  conversely for s-finite kernels, `m ≤ mΩ` and an a.e.-measurable `X`.
* `ProbabilityTheory.HasCondLaw.exists_isMarkovKernel_hasCondDistrib`: under a nonzero finite
  measure, a kernel from `(Ω, m)` that is a conditional law given `m` is almost everywhere equal to
  a Markov kernel that is a conditional distribution given the identity of `Ω` into `(Ω, m)`.
* `ProbabilityTheory.hasCondLaw_of_measure_inter_preimage`: an `m`-measurable s-finite kernel
  satisfying the identity on rectangles is a conditional law of `X` given `m`.
* `ProbabilityTheory.hasCondLaw_of_indep`: a random variable independent of `m`, of law `ν`, has
  the constant conditional law `ν` given `m`.
* `ProbabilityTheory.HasCondLaw.hasLaw_of_const`, `ProbabilityTheory.HasCondLaw.indep_of_const`:
  conversely, under a probability measure, a random variable with a constant conditional law `ν`
  given `m` has law `ν` and is independent of `m`.

## Implementation notes

`ProbabilityTheory.HasCondLaw.congr_law` and
`ProbabilityTheory.HasCondLaw.ae_trim_isProbabilityMeasure` are adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/ConditionalLaws.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. `ProbabilityTheory.hasCondLaw_dirac`,
`ProbabilityTheory.HasCondLaw.piecewise`, `ProbabilityTheory.HasCondLaw.hasLaw_of_const` and
`ProbabilityTheory.HasCondLaw.indep_of_const` are adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/SwitchedSequence.lean` there.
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

/-- **Conditioning on an event of `m`** does not change a conditional law given `m`: a conditional
law `κ` of `X` given `m` under `P` is one under `P` conditioned on an `m`-measurable set `s`. -/
theorem HasCondLaw.cond (h : HasCondLaw X κ m P) (hm : m ≤ mΩ) {s : Set Ω}
    (hs : MeasurableSet[m] s) : HasCondLaw X κ m P[|s] where
  lintegral_comp g hg := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_smul_measure,
      h.setLIntegral_comp hm hg hs]

/-- A conditional law of `X` given `m` is a conditional law of every random variable that agrees
with `X` almost everywhere. -/
theorem HasCondLaw.congr (h : HasCondLaw X κ m P) {Y : Ω → 𝓧} (hXY : X =ᵐ[P] Y) :
    HasCondLaw Y κ m P where
  lintegral_comp g hg := by
    rw [← h.lintegral_comp g hg]
    exact lintegral_congr_ae (hXY.mono fun ω hω ↦ by simp only [hω])

/-- A conditional law of `X` given `m` can be changed on a `P`-null set. -/
theorem HasCondLaw.congr_law (h : HasCondLaw X κ m P) {η : Ω → Measure 𝓧} (hκη : κ =ᵐ[P] η) :
    HasCondLaw X η m P where
  lintegral_comp g hg := (h.lintegral_comp g hg).trans <| lintegral_congr_ae <|
    hκη.mono fun ω hω ↦ by simp only [hω]

/-- **Images of a conditional law.** If `κ` is a conditional law of `X` given `m`, and `f` is
measurable for `m` and the σ-algebra of `𝓧` jointly, then the image of `κ ω` by `f ω` is a
conditional law of `f ω (X ω)` given `m`. -/
theorem HasCondLaw.map {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} (h : HasCondLaw X κ m P)
    {f : Ω → 𝓧 → 𝓨} (hf : Measurable[m.prod m𝓧] (Function.uncurry f)) :
    HasCondLaw (fun ω ↦ f ω (X ω)) (fun ω ↦ (κ ω).map (f ω)) m P where
  lintegral_comp g hg := by
    refine (h.lintegral_comp (fun ω x ↦ g ω (f ω x)) (hg.comp (measurable_fst.prodMk hf))).trans
      (lintegral_congr fun ω ↦ ?_)
    exact (lintegral_map (hg.comp measurable_prodMk_left) (hf.comp measurable_prodMk_left)).symm

/-- A conditional law of `X` given `m'` satisfies the defining identity of a conditional law given
every coarser σ-algebra `m ≤ m'`, for which it need not be measurable. -/
theorem HasCondLaw.of_le {m' : MeasurableSpace Ω} (h : HasCondLaw X κ m' P) (hmm' : m ≤ m') :
    HasCondLaw X κ m P where
  lintegral_comp g hg :=
    h.lintegral_comp g (hg.mono (sup_le_sup (MeasurableSpace.comap_mono hmm') le_rfl) le_rfl)

/-- The Dirac mass at the value of `X` satisfies the defining identity of a conditional law of `X`
given every σ-algebra `m`, for which it need not be measurable. If `X` is `m`-measurable, it is the
conditional law of a variable that is known given `m`. -/
theorem hasCondLaw_dirac : HasCondLaw X (fun ω ↦ Measure.dirac (X ω)) m P where
  lintegral_comp _ hg :=
    lintegral_congr fun _ ↦ (lintegral_dirac' _ (hg.comp measurable_prodMk_left)).symm

/-- **Conditional laws of a variable defined piecewise.** On an `m`-measurable set `s`, take `X` and
its conditional law `κ`, and elsewhere take `Y` and its conditional law `η`: the result is a
variable and a conditional law of it given `m`. -/
theorem HasCondLaw.piecewise {Y : Ω → 𝓧} {η : Ω → Measure 𝓧} (hX : HasCondLaw X κ m P)
    (hY : HasCondLaw Y η m P) (hm : m ≤ mΩ) {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet[m] s) : HasCondLaw (s.piecewise X Y) (s.piecewise κ η) m P where
  lintegral_comp g hg := by
    have hs' := (hm s hs).nullMeasurableSet (μ := P)
    simp only [apply_piecewise _ _ _ fun ω x ↦ g ω x,
      apply_piecewise _ _ _ fun ω (ν : Measure 𝓧) ↦ ∫⁻ x, g ω x ∂ν]
    rw [lintegral_piecewise hs', lintegral_piecewise hs', hX.setLIntegral_comp hm hg hs,
      hY.setLIntegral_comp hm hg hs.compl]

/-- **Conditional laws under a finite mixture.** If `κ` agrees `Q i`-almost surely with a
conditional law `η i` of `X` given `m` under `Q i`, for every `i ∈ s`, then it is a conditional law
of `X` given `m` under the mixture `∑ i ∈ s, p i • Q i`. -/
theorem HasCondLaw.finsetSum_smul {ι : Type*} {s : Finset ι} {Q : ι → Measure Ω}
    {η : ι → Ω → Measure 𝓧} (h : ∀ i ∈ s, HasCondLaw X (η i) m (Q i))
    (hκ : ∀ i ∈ s, κ =ᵐ[Q i] η i) (p : ι → ℝ≥0∞) :
    HasCondLaw X κ m (∑ i ∈ s, p i • Q i) where
  lintegral_comp g hg := by
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [((h i hi).congr_law (hκ i hi).symm).lintegral_comp g hg]

/-- **Conditional laws under a change of measure known at the σ-algebra.** A conditional law of `X`
given `m` under `P` is one under `P.withDensity g`, for every `m`-measurable density `g` that is
finite `P`-almost everywhere. -/
theorem HasCondLaw.withDensity (h : HasCondLaw X κ m P) (hm : m ≤ mΩ) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) (hg_top : ∀ᵐ ω ∂P, g ω < ∞) : HasCondLaw X κ m (P.withDensity g) where
  lintegral_comp f hf := by
    have hg' := hg.mono hm le_rfl
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hg' hg_top,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hg' hg_top]
    have hgf : Measurable[m.prod m𝓧] (Function.uncurry fun ω x ↦ g ω * f ω x) :=
      (hg.comp measurable_fst).mul hf
    refine (h.lintegral_comp _ hgf).trans (lintegral_congr fun ω ↦ ?_)
    exact lintegral_const_mul _ (hf.comp measurable_prodMk_left)

/-- **Conditional laws only depend on the σ-algebra of the past and the observation.** Let the
s-finite kernel `κ` from `(Ω, m)` be a conditional law of `X` given `m` under `P`. If `Q` agrees
with `P` on a σ-algebra `m'` that contains `m` and for which `X` is measurable, then `κ` is a
conditional law of `X` given `m` under `Q`. -/
theorem HasCondLaw.of_trim_eq {Q : Measure Ω} {m' : MeasurableSpace Ω} {κ : Kernel[m] Ω 𝓧}
    [IsSFiniteKernel κ] (h : HasCondLaw X κ m P) (hmm' : m ≤ m') (hm' : m' ≤ mΩ)
    (hX : Measurable[m'] X) (hQ : Q.trim hm' = P.trim hm') : HasCondLaw X κ m Q where
  lintegral_comp f hf := by
    have h₁ : Measurable[m'] fun ω ↦ f ω (X ω) :=
      hf.comp ((measurable_id'' hmm').prodMk hX)
    have h₂ : Measurable[m'] fun ω ↦ ∫⁻ x, f ω x ∂κ ω :=
      (Measurable.lintegral_kernel_prod_right hf).mono hmm' le_rfl
    rw [lintegral_eq_of_trim_eq hQ h₁, lintegral_eq_of_trim_eq hQ h₂]
    exact h.lintegral_comp f hf

/-- **Conditional laws under a sum of measures.** Let the s-finite kernels `κ` and `κ'` from
`(Ω, m)` be conditional laws of `X` given `m` under `P` and `Q`, and let `w` and `w'` be
`m`-measurable densities on `m` of `P` and `Q` with respect to `P + Q`. Then
`w ω • κ ω + w' ω • κ' ω` is a conditional law of `X` given `m` under `P + Q`. -/
theorem HasCondLaw.add_measure {Q : Measure Ω} {κ κ' : Kernel[m] Ω 𝓧} [IsSFiniteKernel κ]
    [IsSFiniteKernel κ'] (h : HasCondLaw X κ m P) (h' : HasCondLaw X κ' m Q) (hm : m ≤ mΩ)
    {w w' : Ω → ℝ≥0∞} (hw : Measurable[m] w) (hw' : Measurable[m] w')
    (hP : P.trim hm = ((P + Q).trim hm).withDensity w)
    (hQ : Q.trim hm = ((P + Q).trim hm).withDensity w') :
    HasCondLaw X (fun ω ↦ w ω • κ ω + w' ω • κ' ω) m (P + Q) where
  lintegral_comp f hf := by
    have key {R : Measure Ω} {η : Kernel[m] Ω 𝓧} [IsSFiniteKernel η] {v : Ω → ℝ≥0∞}
        (hv : Measurable[m] v) (hR : R.trim hm = ((P + Q).trim hm).withDensity v) :
        ∫⁻ ω, ∫⁻ x, f ω x ∂η ω ∂R = ∫⁻ ω, v ω * ∫⁻ x, f ω x ∂η ω ∂(P + Q) := by
      have hη : Measurable[m] fun ω ↦ ∫⁻ x, f ω x ∂η ω := Measurable.lintegral_kernel_prod_right hf
      rw [← lintegral_trim hm hη, hR, lintegral_withDensity_eq_lintegral_mul _ hv hη,
        lintegral_trim hm (hv.mul hη)]
      simp only [Pi.mul_apply]
    have hm₁ : Measurable fun ω ↦ w ω * ∫⁻ x, f ω x ∂κ ω :=
      (hw.mul (Measurable.lintegral_kernel_prod_right hf)).mono hm le_rfl
    rw [lintegral_add_measure, h.lintegral_comp f hf, h'.lintegral_comp f hf, key hw hP,
      key hw' hQ, ← lintegral_add_left hm₁]
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

/-- A property of `ω` that holds almost everywhere for `P`, on an `m`-measurable set, holds almost
everywhere for a measure `μ` on `m` where the density `w` of `P` with respect to `μ` does not
vanish. -/
private lemma ae_ne_zero_imp_of_trim_eq_withDensity (hm : m ≤ mΩ) {μ : Measure[m] Ω}
    {w : Ω → ℝ≥0∞} (hw : Measurable[m] w) (hP : P.trim hm = μ.withDensity w) {p : Ω → Prop}
    (hp : MeasurableSet[m] {ω | p ω}) (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂μ, w ω ≠ 0 → p ω := by
  rw [← ae_withDensity_iff hw, ← hP]
  exact (ae_trim_iff hm hp).2 h

/-- **Conditional laws in a convex set, under a sum of measures.** Let `C ω` be convex sets of
measures on `𝓧` that depend measurably on `ω` for `m`: the set `{(ω, μ) | μ ∈ C ω}` is measurable
for `m` and the σ-algebra of the measures on `𝓧`. If `X` has under each of the finite
measures `P` and `Q` a conditional law given `m`, an s-finite kernel, that lies in `C ω` almost
surely, then it has such a conditional law under `P + Q`. -/
theorem HasCondLaw.exists_kernel_add_measure_mem {Q : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {κ κ' : Kernel[m] Ω 𝓧} [IsSFiniteKernel κ] [IsSFiniteKernel κ']
    (h : HasCondLaw X κ m P) (h' : HasCondLaw X κ' m Q) (hm : m ≤ mΩ)
    {C : Ω → Set (Measure 𝓧)} (hC : MeasurableSet[m.prod inferInstance] {p | p.2 ∈ C p.1})
    (hconv : ∀ ω, Convex ℝ≥0∞ (C ω)) (hκ : ∀ᵐ ω ∂P, κ ω ∈ C ω) (hκ' : ∀ᵐ ω ∂Q, κ' ω ∈ C ω) :
    ∃ η : Kernel[m] Ω 𝓧, IsSFiniteKernel η ∧ HasCondLaw X η m (P + Q) ∧
      ∀ᵐ ω ∂(P + Q), η ω ∈ C ω := by
  have hfin : IsFiniteMeasure (P.trim hm + Q.trim hm) := inferInstance
  obtain ⟨w, hw, hw1, hP, hQ⟩ :=
    Measure.exists_withDensity_eq_and_withDensity_one_sub_eq (P.trim hm) (Q.trim hm)
  rw [← trim_add hm] at hP hQ
  have hw' : Measurable[m] (1 - w) := (measurable_const (a := (1 : ℝ≥0∞))).sub hw
  have hw_top (ω : Ω) : w ω ≠ ∞ := ((hw1 ω).trans_lt ENNReal.one_lt_top).ne
  have hw_top' (ω : Ω) : (1 - w) ω ≠ ∞ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  -- the weighted sum of the two kernels
  have := Kernel.IsSFiniteKernel.withDensity κ fun ω (_ : 𝓧) ↦ hw_top ω
  have := Kernel.IsSFiniteKernel.withDensity κ' fun ω (_ : 𝓧) ↦ hw_top' ω
  have hη : ⇑(κ.withDensity (fun ω _ ↦ w ω) + κ'.withDensity fun ω _ ↦ (1 - w) ω) =
      fun ω ↦ w ω • κ ω + (1 - w) ω • κ' ω := by
    ext ω : 1
    have h₁ : Measurable[m.prod m𝓧] (Function.uncurry fun ω (_ : 𝓧) ↦ w ω) :=
      hw.comp measurable_fst
    have h₂ : Measurable[m.prod m𝓧] (Function.uncurry fun ω (_ : 𝓧) ↦ (1 - w) ω) :=
      hw'.comp measurable_fst
    rw [add_apply, Kernel.withDensity_apply _ h₁, Kernel.withDensity_apply _ h₂,
      withDensity_const, withDensity_const]
  refine ⟨κ.withDensity (fun ω _ ↦ w ω) + κ'.withDensity fun ω _ ↦ (1 - w) ω, inferInstance,
    hη ▸ h.add_measure h' hm hw hw' hP.symm hQ.symm, ?_⟩
  -- a kernel lies in `C` where its weight does not vanish
  have h_mem (ξ : Kernel[m] Ω 𝓧) : MeasurableSet[m] {ω | ξ ω ∈ C ω} :=
    ((measurable_id'' le_rfl).prodMk ξ.measurable) hC
  filter_upwards [
    ae_of_ae_trim hm (ae_ne_zero_imp_of_trim_eq_withDensity hm hw hP.symm (h_mem κ) hκ),
    ae_of_ae_trim hm (ae_ne_zero_imp_of_trim_eq_withDensity hm hw' hQ.symm (h_mem κ') hκ')]
    with ω h₁ h₂
  have h_add : w ω + (1 - w) ω = 1 := add_tsub_cancel_of_le (hw1 ω)
  simp only [hη]
  rcases eq_or_ne (w ω) 0 with h0 | h0
  · rw [h0, zero_add] at h_add
    rw [h0, h_add, zero_smul, one_smul, zero_add]
    exact h₂ (h_add.trans_ne one_ne_zero)
  rcases eq_or_ne ((1 - w) ω) 0 with h0' | h0'
  · rw [h0', add_zero] at h_add
    rw [h0', h_add, zero_smul, one_smul, add_zero]
    exact h₁ h0
  exact hconv ω (h₁ h0) (h₂ h0') zero_le zero_le h_add

/-- **Total mass of a conditional law.** If `κ` is a conditional law of `X` given `m` under `P`,
then on every `m`-measurable set `s`, `∫⁻ ω in s, κ ω univ ∂P = P s`. No measurability of `X` is
needed. -/
theorem HasCondLaw.setLIntegral_measure_univ (h : HasCondLaw X κ m P) (hm : m ≤ mΩ) {s : Set Ω}
    (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, κ ω univ ∂P = P s := by
  simpa only [lintegral_one, Measure.restrict_apply_univ] using
    (h.setLIntegral_comp hm (g := fun _ _ ↦ 1) measurable_const hs).symm

/-- **Conditional laws are probability measures.** If a kernel `κ` from `(Ω, m)` is a conditional
law of `X` given `m` under `P`, and `P` is σ-finite on `m`, then `κ ω` is a probability measure for
almost every `ω` for the restriction `P.trim hm` of `P` to `m`. -/
theorem HasCondLaw.ae_trim_isProbabilityMeasure (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    {κ : Kernel[m] Ω 𝓧} (h : HasCondLaw X κ m P) :
    ∀ᵐ ω ∂(P.trim hm), IsProbabilityMeasure (κ ω) := by
  have h1 : Measurable[m] fun _ : Ω ↦ (1 : ℝ≥0∞) := measurable_const
  have hκ : (fun ω ↦ κ ω univ) =ᵐ[P.trim hm] fun _ ↦ 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe .univ) h1
      fun s hs _ ↦ ?_
    rw [setLIntegral_trim hm (κ.measurable_coe .univ) hs, setLIntegral_trim hm h1 hs,
      h.setLIntegral_measure_univ hm hs, setLIntegral_one]
  exact hκ.mono fun ω hω ↦ ⟨hω⟩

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

/-- **The law of a random variable on an event where its conditional law is constant.** If `κ` is a
conditional law of `X` given `m` and is almost everywhere equal to the measure `ν` on an event `s`
of `m`, then the law of `X` under the restriction of `P` to `s` is `P s • ν`. -/
theorem HasCondLaw.map_restrict_eq_smul (h : HasCondLaw X κ m P) (hm : m ≤ mΩ)
    (hX : AEMeasurable X P) {s : Set Ω} (hs : MeasurableSet[m] s) {ν : Measure 𝓧}
    (hκ : ∀ᵐ ω ∂P, ω ∈ s → κ ω = ν) :
    (P.restrict s).map X = P s • ν := by
  ext t ht
  rw [Measure.map_apply_of_aemeasurable hX.restrict ht, Measure.restrict_apply' (hm s hs),
    inter_comm, h.measure_inter_preimage hm hX hs ht,
    setLIntegral_congr_fun_ae (hm s hs) (hκ.mono fun ω hω hωs ↦ congrArg (· t) (hω hωs)),
    setLIntegral_const, smul_apply, smul_eq_mul, mul_comm]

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

/-- **A Markov version of a conditional law.** Let the kernel `κ` from `(Ω, m)` be a conditional law
given `m`, under a nonzero finite measure `P`, of an almost everywhere measurable `X`. Then there is
a Markov kernel from `(Ω, m)` that is almost everywhere equal to `κ` and is a conditional
distribution of `X` given the identity of `Ω` into `(Ω, m)`. -/
theorem HasCondLaw.exists_isMarkovKernel_hasCondDistrib [IsFiniteMeasure P] [NeZero P]
    (hm : m ≤ mΩ) (hX : AEMeasurable X P) {κ : Kernel[m] Ω 𝓧} (h : HasCondLaw X κ m P) :
    ∃ η : Kernel[m] Ω 𝓧, IsMarkovKernel η ∧ HasCondDistrib (m𝓧 := m) X id η P ∧ η =ᵐ[P] κ := by
  have hP : P.trim hm ≠ 0 := fun h0 ↦ NeZero.ne P
    (Measure.measure_univ_eq_zero.1 (measure_eq_zero_of_trim_eq_zero hm (by simp [h0])))
  obtain ⟨η, hη, _⟩ := Kernel.exists_ae_eq_isMarkovKernel (h.ae_trim_isProbabilityMeasure hm) hP
  have hη' := ae_eq_of_ae_eq_trim hη
  exact ⟨η, inferInstance, (hasCondDistrib_id_iff_hasCondLaw hm hX).2 (h.congr_law hη'), hη'.symm⟩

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

/-- If the conditional law of `X` given `m` under a probability measure is a constant `ν`, then `ν`
is the law of `X`. -/
theorem HasCondLaw.hasLaw_of_const [IsProbabilityMeasure P] {ν : Measure 𝓧}
    (h : HasCondLaw X (fun _ ↦ ν) m P) (hX : AEMeasurable X P) : HasLaw X ν P where
  aemeasurable := hX
  map_eq := by
    simpa using (h.of_le bot_le).map_restrict_eq_smul bot_le hX .univ (.of_forall fun _ _ ↦ rfl)

/-- If the conditional law of `X` given the sub-σ-algebra `m` under a probability measure is a
constant `ν`, then `X` is independent of `m`. -/
theorem HasCondLaw.indep_of_const [IsProbabilityMeasure P] {ν : Measure 𝓧}
    (h : HasCondLaw X (fun _ ↦ ν) m P) (hm : m ≤ mΩ) (hX : AEMeasurable X P) :
    Indep (m𝓧.comap X) m P := by
  refine Indep.symm ((Indep_iff _ _ _).2 ?_)
  rintro s _ hs ⟨t, ht, rfl⟩
  rw [h.measure_inter_preimage hm hX hs ht, setLIntegral_const, mul_comm,
    ← (h.hasLaw_of_const hX).map_eq, Measure.map_apply_of_aemeasurable hX ht]

end ProbabilityTheory
