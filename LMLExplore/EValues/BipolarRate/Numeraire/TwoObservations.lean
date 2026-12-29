/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Numeraire.AnytimeOptimality
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Compact
import LMLExplore.EValues.BipolarRate.Numeraire.Product
import LMLExplore.EValues.EffectiveSet.Compact
import LMLExplore.EValues.KLInf.Basic
import LMLExplore.EValues.Numeraire
import LMLExplore.EValues.Numeraire.LogOptimal
import LMLExplore.MeasureTheory.Integral.Pi.Basic

/-!
# Two observations decide whether the numeraires are products

Let `S` be a set of probability measures on `𝓧` (the null) and `Q` a probability measure (the
alternative). The observations are i.i.d. The file
`LMLExplore/EValues/BipolarRate/Numeraire/AnytimeOptimality.lean` compares several properties of `Q`
and `S` that say that one observation decides, or that one process is optimal at all times. This
file shows that two observations are enough to test them, when `S` is compact in total variation and
the numeraire of one observation is `Q`-almost surely finite [EVR26, e-values atlas]: if the
numeraire of two observations is almost surely the product of the values of the numeraire of one,
then the numeraire of one observation is the likelihood ratio of `Q` to a null law `P`, and the
reverse information projection `ripr Q S` is the part of `P` that is absolutely continuous with
respect to `Q`. It follows that the numeraires of `n` observations are products for every `n`.

If moreover every null law dominates `Q`, it is enough that the numeraires of one and of two
observations have versions that are valid together, at the stopping times with values in `{1, 2}`.

## Main statements

* `MeasureTheory.IsTVCompact.numeraireEqRnDeriv_of_numeraire_sampleNull_two_ae_eq_prod`: for a null
  of probability measures that is compact in total variation, and a numeraire of one observation
  that is `Q`-almost surely finite, if the numeraire of two observations is a product, then that of
  one observation is the likelihood ratio of `Q` to a null law that dominates it.
* `MeasureTheory.IsTVCompact.numeraireEqRnDeriv_tfae`: **two observations decide**. For a nonempty
  null of probability measures that is compact in total variation and whose members dominate `Q`,
  seven properties are equivalent: the numeraires have versions that form an e-process; those of one
  and of two observations have versions valid at the stopping times with values in `{1, 2}`; the
  numeraire of two observations is a product; all the numeraires are products; the numeraire of one
  observation is the likelihood ratio of `Q` to a null law; the projection of `Q` is the absolutely
  continuous part of a null law; one e-process is optimal at every bounded stopping time.
* `MeasureTheory.IsTVCompact.numeraireEqRnDeriv_maxLogGrowth_tfae`: for a null of probability
  measures that is compact in total variation, with `klInf Q S` finite, the numeraire of one
  observation is the likelihood ratio of `Q` to a null law if and only if
  `maxLogGrowth Q S 1 = klInf Q S`, and if and only if
  `maxLogGrowth Q S 2 = 2 * maxLogGrowth Q S 1`.

When the null laws are also absolutely continuous with respect to `Q`, the sixth property says that
the projection of `Q` is a null law (`ProbabilityTheory.numeraireEqRnDeriv_iff_ripr_mem`).

## Implementation notes

Let `N` be the numeraire of one observation and `m = ripr Q S`. If the numeraire of two observations
is a product, the projection of `Q ⊗ Q` is `m ⊗ m`
(`ProbabilityTheory.ripr_pi_sampleNull_eq_pi_iff`), which is in the effective null of two
observations. As `N` has mean `1` under `m`, some null law agrees with `m` where `N` does not vanish
(`MeasureTheory.IsTVCompact.exists_restrict_support_eq_of_pi_mem_effectiveSet`), so
`Q`-almost everywhere.

For the stopping times with values in `{1, 2}`, let `N₂ (x, y)` be the numeraire of two
observations. For a null law `P`, stopping at the time two when the first observation `x` satisfies
`N x < ∫⁻ N₂ (x, y) ∂P(y)` shows that the larger of these two functions of `x` has mean at most `1`
under `P`. The projection `m` is below a mixture of null laws, under almost all of which `N` has
mean `1`, so that `∫⁻ N₂ (x, y) ∂P(y) ≤ N x` for `P`-almost every `x`, hence for `m`-almost every
`x` when `P` dominates `Q`. So `N₂` has mean at most `1` under `m ⊗ m`: the ratio of `N₂` to the
product has mean at most `1` under `Q ⊗ Q`, which characterizes the numeraire
(`ProbabilityTheory.IsNumeraire.ae_eq_of_lintegral_div_le`).

The statements and proofs are adapted from `EValuesResearch/Results/Atlas/CompactNull.lean` and
`EValuesResearch/Results/Atlas/TwoObservations.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`. There, the first theorem asks for a null law that dominates `Q` instead of a finite
numeraire.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {S : Set (Measure 𝓧)}

/-! ### The numeraire of two observations -/

/-- **If the numeraire of two observations is a product, that of one observation is a likelihood
ratio to a null law**, for a probability measure `Q`, a null `S` of probability measures that is
compact in total variation, and a numeraire of one observation that is `Q`-almost surely finite:
some `P ∈ S` dominates `Q` and the numeraire is `Q`-almost surely `dQ / dP`. By
`ProbabilityTheory.numeraireEqRnDeriv_iff_exists_ripr_eq`, the projection `ripr Q S` is then the
part of `P` that is absolutely continuous with respect to `Q`. -/
theorem _root_.MeasureTheory.IsTVCompact.numeraireEqRnDeriv_of_numeraire_sampleNull_two_ae_eq_prod
    [IsProbabilityMeasure Q] (hSc : IsTVCompact S) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hQ : ∀ᵐ x ∂Q, numeraire Q S x ≠ ∞)
    (h : numeraire (Measure.pi fun _ : Fin 2 ↦ Q) (sampleNull S 2)
      =ᵐ[Measure.pi fun _ : Fin 2 ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k)) :
    NumeraireEqRnDeriv Q S := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hN := isNumeraire_numeraire Q hS1
  have hNQ : ∀ᵐ x ∂Q, x ∈ support (numeraire Q S) := hN.ae_ne_zero hS1
  have hmQ : ripr Q S ≪ Q := hN.ripr_eq hS1 ▸ withDensity_absolutelyContinuous _ _
  -- some null law agrees with the projection where the numeraire does not vanish
  obtain ⟨P, hPS, hP⟩ := hSc.exists_restrict_support_eq_of_pi_mem_effectiveSet hS hN.isEVar
    (hN.lintegral_ripr_eq_one hS1 hQ) ((ripr_pi_sampleNull_eq_pi_iff hS1).2 h ▸
      ripr_mem_effectiveSet _ (measure_univ_le_one_of_mem_sampleNull hS1 2))
  rw [Measure.restrict_eq_self_of_ae_mem (hmQ.ae_le hNQ)] at hP
  have := hS P hPS
  refine (numeraireEqRnDeriv_iff_exists_ripr_eq hS1).2 ⟨P, hPS,
    (absolutelyContinuous_ripr_of_ae_ne_top hQ).trans
      (hP ▸ Measure.absolutelyContinuous_of_le Measure.restrict_le_self), ?_⟩
  -- that set has full measure under `Q`, so the two densities with respect to `Q` are equal
  rw [← Measure.withDensity_rnDeriv_eq _ Q hmQ, ← hP]
  refine withDensity_congr_ae ?_
  filter_upwards [P.rnDeriv_restrict Q (measurableSet_support hN.measurable), hNQ] with x hx h0
  rw [hx, indicator_of_mem h0]

/-! ### Validity at the times one and two -/

/-- Let `E` be a process that is an e-variable at the stopping times with values in `{1, 2}`, with
`E 1 = f₁ x` and `E 2 = F₂ (x, y)` for the first two observations `x` and `y`. Under a null law `P`,
the larger of `f₁ x` and of the mean of `F₂ (x, y)` given `x` has mean at most `1`. -/
private lemma lintegral_max_le_one (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : ∀ τ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ →
      (∀ ω, τ ω = 1 ∨ τ ω = 2) → IsEVar (stoppedValue E τ) (iidNull S))
    {f₁ : 𝓧 → ℝ≥0∞} {F₂ : (Fin 2 → 𝓧) → ℝ≥0∞} (hf₁ : Measurable f₁) (hF₂ : Measurable F₂)
    (h₁ : ∀ ω, E 1 ω = f₁ (ω 0)) (h₂ : ∀ ω, E 2 ω = F₂ (initSeg 2 ω)) {P : Measure 𝓧}
    (hP : P ∈ S) :
    ∫⁻ x, max (f₁ x) (∫⁻ y, F₂ ![x, y] ∂P) ∂P ≤ 1 := by
  classical
  have := hS P hP
  set f₂ : 𝓧 → ℝ≥0∞ := fun x ↦ ∫⁻ y, F₂ ![x, y] ∂P
  have hf₂ : Measurable f₂ := Measurable.lintegral_prod_right' (f := fun p ↦ F₂ ![p.1, p.2])
    (hF₂.comp MeasurableEquiv.finTwoArrow.symm.measurable)
  -- stop at the time two when the first observation `x` satisfies `f₁ x < f₂ x`
  set T : (Fin 1 → 𝓧) → ℕ := fun x ↦ if f₁ (x 0) < f₂ (x 0) then 2 else 1
  have hT : Measurable T := Measurable.ite
    (measurableSet_lt (hf₁.comp (measurable_pi_apply 0)) (hf₂.comp (measurable_pi_apply 0)))
    measurable_const measurable_const
  set G : (Fin 2 → 𝓧) → ℝ≥0∞ := fun z ↦ if f₁ (z 0) < f₂ (z 0) then F₂ z else f₁ (z 0)
  have hG : Measurable G := Measurable.ite
    (measurableSet_lt (hf₁.comp (measurable_pi_apply 0)) (hf₂.comp (measurable_pi_apply 0)))
    hF₂ (hf₁.comp (measurable_pi_apply 0))
  have hval : stoppedValue E (fun ω ↦ (T (initSeg 1 ω) : WithTop ℕ)) = G ∘ initSeg 2 := by
    rw [stoppedValue_natCast]
    funext ω
    by_cases hω : f₁ (ω 0) < f₂ (ω 0)
    · simp [T, G, hω, h₂]
    · simp [T, G, hω, h₁]
  have hT1 (x : Fin 1 → 𝓧) : T x = 1 ∨ T x = 2 := by simp only [T]; split_ifs <;> simp
  have h := (hE _ (Filtration.isStoppingTime_piLT_comp_initSeg hT fun x ↦ by have := hT1 x; omega)
    fun ω ↦ by exact_mod_cast hT1 (initSeg 1 ω)).lintegral_le_one (infinitePi_mem_iidNull hP)
  rw [hval] at h
  simp only [Function.comp_apply] at h
  rw [(measurePreserving_initSeg (fun _ ↦ P) 2).lintegral_comp hG,
    lintegral_pi_fin_two _ hG.aemeasurable] at h
  refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_) h
  by_cases hx : f₁ x < f₂ x
  · simp [G, hx, hx.le, f₂]
  · simpa [G, hx] using not_lt.1 hx

/-- Let `f₁` be a version of the numeraire of one observation, and `F₂` a function of two
observations such that, under every null law `P`, the larger of `f₁ x` and of the mean of
`F₂ (x, y)` given `x` has mean at most `1`. If the null is compact in total variation and its
members dominate `Q`, then `F₂` has mean at most `1` under two observations of law `ripr Q S`. -/
private lemma lintegral_pi_ripr_le_one [IsProbabilityMeasure Q]
    (hSc : IsTVCompact S) (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : ∀ P ∈ S, Q ≪ P)
    (hQ : ∀ᵐ x ∂Q, numeraire Q S x ≠ ∞) {f₁ : 𝓧 → ℝ≥0∞} {F₂ : (Fin 2 → 𝓧) → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hF₂ : Measurable F₂) (hf₁N : f₁ =ᵐ[Q] numeraire Q S)
    (h : ∀ P ∈ S, ∫⁻ x, max (f₁ x) (∫⁻ y, F₂ ![x, y] ∂P) ∂P ≤ 1) :
    ∫⁻ z, F₂ z ∂(Measure.pi fun _ : Fin 2 ↦ ripr Q S) ≤ 1 := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hN := isNumeraire_numeraire Q hS1
  have hmQ : ripr Q S ≪ Q := hN.ripr_eq hS1 ▸ withDensity_absolutelyContinuous _ _
  have hf₁m : ∫⁻ x, f₁ x ∂ripr Q S = 1 :=
    (lintegral_congr_ae (hmQ.ae_le hf₁N)).trans (hN.lintegral_ripr_eq_one hS1 hQ)
  set m := ripr Q S
  have hF : Measurable fun p : 𝓧 × 𝓧 ↦ F₂ ![p.1, p.2] :=
    hF₂.comp MeasurableEquiv.finTwoArrow.symm.measurable
  -- the projection is below a mixture of null laws
  obtain ⟨π, hπ⟩ := (hSc.mem_effectiveSet_iff_exists_le_bind
    (hN.nonempty_of_ae_ne_top hQ)).1 (ripr_mem_effectiveSet Q hS1)
  have hbind {f : 𝓧 → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ x, f x ∂m ≤ ∫⁻ P : S, ∫⁻ x, f x ∂(P : Measure 𝓧) ∂(π : Measure S) :=
    (lintegral_mono' hπ le_rfl).trans_eq
      (Measure.lintegral_bind measurable_subtypeVal.aemeasurable hf.aemeasurable)
  -- so `f₁` has mean `1` under almost every null law
  have h1 : (fun P : S ↦ ∫⁻ x, f₁ x ∂(P : Measure 𝓧)) =ᵐ[(π : Measure S)] fun _ ↦ 1 := by
    have hle (P : S) : ∫⁻ x, f₁ x ∂(P : Measure 𝓧) ≤ 1 :=
      (lintegral_mono fun x ↦ le_max_left _ _).trans (h P P.property)
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle) ?_ aemeasurable_const ?_
    · exact ne_top_of_le_ne_top (by simp) (lintegral_mono hle)
    · simpa [hf₁m] using hbind hf₁
  -- and there `F₂` does not exceed it on average
  have h2 : ∀ᵐ P : S ∂(π : Measure S), ∫⁻ y, ∫⁻ x, F₂ ![x, y] ∂m ∂(P : Measure 𝓧) ≤ 1 := by
    filter_upwards [h1] with ⟨P, hP⟩ hP1
    have := hS P hP
    have hmax : f₁ =ᵐ[P] fun x ↦ max (f₁ x) (∫⁻ y, F₂ ![x, y] ∂P) :=
      ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun x ↦ le_max_left _ _)
        (hP1.trans_ne ENNReal.one_ne_top)
        (hf₁.max hF.lintegral_prod_right').aemeasurable ((h P hP).trans_eq hP1.symm)
    rw [lintegral_lintegral_swap (f := fun y x ↦ F₂ ![x, y])
      (hF.comp measurable_swap).aemeasurable, ← hf₁m]
    refine lintegral_mono_ae ?_
    filter_upwards [(hmQ.trans (hQS P hP)).ae_le hmax] with x hx
      using (le_max_right _ _).trans_eq hx.symm
  rw [lintegral_pi_fin_two _ hF₂.aemeasurable,
    lintegral_lintegral_swap (f := fun x y ↦ F₂ ![x, y]) hF.aemeasurable]
  refine (hbind (hF.comp measurable_swap).lintegral_prod_right').trans ?_
  exact (lintegral_mono_ae h2).trans_eq (by simp)

/-- **Validity at the times one and two makes the numeraire of two observations a product**: this is
the implication from the second to the third property of
`MeasureTheory.IsTVCompact.numeraireEqRnDeriv_tfae`. -/
private lemma numeraire_sampleNull_two_ae_eq_prod_of_isEVar_stoppedValue
    [IsProbabilityMeasure Q] (hSc : IsTVCompact S) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hQS : ∀ P ∈ S, Q ≪ P) (hQ : ∀ᵐ x ∂Q, numeraire Q S x ≠ ∞) {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hEa : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) E)
    (h1 : E 1 =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S 1)
    (h2 : E 2 =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S 2)
    (hE : ∀ τ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ →
      (∀ ω, τ ω = 1 ∨ τ ω = 2) → IsEVar (stoppedValue E τ) (iidNull S)) :
    numeraire (Measure.pi fun _ : Fin 2 ↦ Q) (sampleNull S 2)
      =ᵐ[Measure.pi fun _ : Fin 2 ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k) := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hN := isNumeraire_numeraire Q hS1
  have hN2 := isNumeraire_numeraire (Measure.pi fun _ : Fin 2 ↦ Q)
    (measure_univ_le_one_of_mem_sampleNull hS1 2)
  -- the two values are functions of the first and of the first two observations
  obtain ⟨F₁, hF₁, hE₁⟩ := (hEa 1).exists_eq_comp_initSeg_of_piLT
  obtain ⟨F₂, hF₂, hE₂⟩ := (hEa 2).exists_eq_comp_initSeg_of_piLT
  set f₁ : 𝓧 → ℝ≥0∞ := fun x ↦ F₁ fun _ ↦ x
  have hf₁ : Measurable f₁ := hF₁.comp (.of_eval fun _ ↦ measurable_id)
  have hEf₁ (ω : ℕ → 𝓧) : E 1 ω = f₁ (ω 0) := by
    rw [hE₁, Function.comp_apply]
    exact congrArg F₁ (funext fun i ↦ by rw [initSeg_apply, Subsingleton.elim i 0, Fin.val_zero])
  have hf₁N : f₁ =ᵐ[Q] numeraire Q S := by
    refine ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).hasLaw.ae_iff
      (measurableSet_setOfPred.1 (measurableSet_eq_fun hf₁ hN.measurable))).1 ?_
    filter_upwards [h1, seqNumeraire_one_ae_eq hS1] with ω hω hω'
    rw [eval_apply, ← hEf₁, hω, hω']
  have hF₂N : F₂ =ᵐ[Measure.pi fun _ : Fin 2 ↦ Q]
      numeraire (Measure.pi fun _ : Fin 2 ↦ Q) (sampleNull S 2) := by
    refine ((measurePreserving_initSeg (fun _ ↦ Q) 2).hasLaw.ae_iff
      (measurableSet_setOfPred.1 (measurableSet_eq_fun hF₂ hN2.measurable))).1 ?_
    filter_upwards [h2] with ω hω
    rw [← seqNumeraire_apply, ← hω, hE₂, Function.comp_apply]
  have hmean := lintegral_pi_ripr_le_one hSc hS hQS hQ hf₁ hF₂ hf₁N fun P hP ↦
    lintegral_max_le_one hS hE hf₁ hF₂ hEf₁ (fun ω ↦ by rw [hE₂, Function.comp_apply]) hP
  -- so the ratio of the numeraire to the product has mean at most one
  have hprod := hN.isEVar.prod_sampleNull (fun P hP ↦ have := hS P hP; inferInstance) 2
  have h0 : ∀ᵐ x ∂Measure.pi fun _ : Fin 2 ↦ Q, ∀ k, numeraire Q S (x k) ≠ 0 :=
    ae_all_iff.2 fun _ ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 ↦ Q)).eventually (hN.ae_ne_zero hS1)
  have ht : ∀ᵐ x ∂Measure.pi fun _ : Fin 2 ↦ Q, ∀ k, numeraire Q S (x k) ≠ ∞ :=
    ae_all_iff.2 fun _ ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 ↦ Q)).eventually hQ
  refine (hN2.ae_eq_of_lintegral_div_le hprod ?_).symm
  rw [measure_fsupport_eq_measure_univ (ht.mono fun x hx ↦ ENNReal.prod_ne_top fun k _ ↦ hx k)
      (h0.mono fun x hx ↦ Finset.prod_ne_zero_iff.2 fun k _ ↦ hx k), measure_univ,
    ← lintegral_withDensity_inv_eq_lintegral_div hprod.measurable.aemeasurable
      hN2.measurable.aemeasurable, ← pi_ripr_eq_withDensity Q hS1]
  refine (lintegral_congr_ae ?_).trans_le hmean
  rw [pi_ripr_eq_withDensity Q hS1]
  exact (withDensity_absolutelyContinuous _ _).ae_le hF₂N.symm

/-! ### Two observations decide -/

/-- **Two observations decide** [EVR26, e-values atlas]. Let `Q` be a probability measure and `S` a
nonempty null of probability measures that is compact in total variation, with `Q ≪ P` for every
`P ∈ S`. The following properties are equivalent:

1. the numeraires of `n` observations have versions that form an e-process;
2. the numeraires of one and of two observations have versions, given by an adapted process, that
  are valid at every stopping time with values in `{1, 2}`;
3. the numeraire of two observations is almost surely the product of the values of the numeraire of
  one observation;
4. for every `n`, the numeraire of `n` observations is almost surely this product;
5. the numeraire of one observation is almost surely the likelihood ratio of `Q` to a null law;
6. the reverse information projection of `Q` is the part of a null law that is absolutely continuous
  with respect to `Q`;
7. some e-process is a numeraire at every bounded stopping time. -/
theorem _root_.MeasureTheory.IsTVCompact.numeraireEqRnDeriv_tfae [IsProbabilityMeasure Q]
    (hSc : IsTVCompact S) (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hne : S.Nonempty)
    (hQS : ∀ P ∈ S, Q ≪ P) :
    [HasNumeraireEProcess Q S,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) E ∧
        E 1 =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S 1 ∧
        E 2 =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S 2 ∧
        ∀ τ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ →
          (∀ ω, τ ω = 1 ∨ τ ω = 2) → IsEVar (stoppedValue E τ) (iidNull S),
      numeraire (Measure.pi fun _ : Fin 2 ↦ Q) (sampleNull S 2)
        =ᵐ[Measure.pi fun _ : Fin 2 ↦ Q] fun x ↦ ∏ k, numeraire Q S (x k),
      NumeraireEqProd Q S,
      NumeraireEqRnDeriv Q S,
      ∃ P ∈ S, ripr Q S = Q.withDensity (P.rnDeriv Q),
      HasAnytimeNumeraire Q S].TFAE := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  obtain ⟨P₀, hP₀⟩ := hne
  have hQ : ∀ᵐ x ∂Q, numeraire Q S x ≠ ∞ :=
    ((hQS P₀ hP₀).absolutelyContinuousSet hP₀).ae_ne_top (isEVar_numeraire Q hS1)
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨E, hE, h⟩ := hasNumeraireEProcess_iff.1 h
    refine ⟨E, hE.adapted, h 1, h 2, fun τ hτ hτ' ↦
      hE.isEVar_stoppedValue_of_le hτ (N := 2) fun ω ↦ ?_⟩
    rcases hτ' ω with h | h <;> rw [h] <;> norm_num
  tfae_have 2 → 3 := fun ⟨E, hEa, h1, h2, hE⟩ ↦
    numeraire_sampleNull_two_ae_eq_prod_of_isEVar_stoppedValue hSc hS hQS hQ hEa h1 h2 hE
  tfae_have 3 → 5 := hSc.numeraireEqRnDeriv_of_numeraire_sampleNull_two_ae_eq_prod hS hQ
  tfae_have 5 → 4 := fun h ↦ h.numeraireEqProd hS1
  tfae_have 4 → 7 := fun h ↦
    hasAnytimeNumeraire_iff.2 ⟨_, fun τ hτ ⟨_, hτN⟩ ↦ h.isNumeraireAt hS hQ hτ hτN⟩
  tfae_have 7 → 1 := fun h ↦ h.hasNumeraireEProcess hS
  tfae_have 5 ↔ 6 := (numeraireEqRnDeriv_iff_exists_ripr_eq hS1).trans
    (exists_congr fun P ↦ and_congr_right fun hP ↦ and_iff_right (hQS P hP))
  tfae_finish

/-- **Two observations decide, on the expected logarithms** [EVR26, e-values atlas]. Let `Q` be a
probability measure and `S` a null of probability measures that is compact in total variation, with
`klInf Q S` finite. The numeraire of one observation is the likelihood ratio of `Q` to a null law if
and only if one observation attains the smallest relative entropy to the null, and if and only if
the largest expected logarithm of two observations is twice that of one. -/
theorem _root_.MeasureTheory.IsTVCompact.numeraireEqRnDeriv_maxLogGrowth_tfae
    [IsProbabilityMeasure Q] (hSc : IsTVCompact S) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hd : klInf Q S ≠ ⊤) :
    [NumeraireEqRnDeriv Q S,
      maxLogGrowth Q S 1 = klInf Q S,
      maxLogGrowth Q S 2 = 2 * maxLogGrowth Q S 1].TFAE := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hN := isEVar_numeraire Q hS1
  have hb : bipolarRate Q S ≠ ⊤ := ne_top_of_le_ne_top hd (bipolarRate_le_klInf Q hS)
  tfae_have 1 → 2 := fun h ↦ h.maxLogGrowth_one_eq_klInf hS1
  tfae_have 2 → 1 := fun h ↦ by
    have hne : S.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hd (by rw [h, klInf_empty])
    obtain ⟨P, hP, hPd⟩ := hSc.exists_klIntegral_eq_klInf (Q := Q) hne
    exact (numeraireEqRnDeriv_iff_exists_klIntegral_le hS1 (h ▸ hd)).2
      ⟨P, hP, (hPd.trans h.symm).le⟩
  tfae_have 1 → 3 := fun h ↦ (h.numeraireEqProd hS1).maxLogGrowth_eq_mul hS1 2
  tfae_have 3 → 1 := fun h ↦ by
    refine hSc.numeraireEqRnDeriv_of_numeraire_sampleNull_two_ae_eq_prod hS
      ((absolutelyContinuousSet_of_klInf_ne_top hd).ae_ne_top hN)
      (numeraire_sampleNull_ae_eq_prod_of_maxLogGrowth_le Q hS1 hN ?_
        (maxLogGrowth_ne_top_of_bipolarRate_ne_top hS1 hb 2))
    rw [h, maxLogGrowth_one, maxEPower_eq_eintegral_numeraire hS1, Nat.cast_ofNat]
  tfae_finish

end ProbabilityTheory
