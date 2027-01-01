/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import LMLExplore.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import LMLExplore.Probability.HasLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Integrals against product measures

An integral against a product of two σ-finite measures indexed by `Fin 2` is an iterated
integral. So is an integral against a product indexed by `Fin (n + 1)`, over the first coordinate
and the `n` others. Against a product of finitely many σ-finite measures, the integral of a function
of one coordinate is its integral against that factor, times the masses of the others, and the
integral of a function of the images of the coordinates under maps to finite types is a sum over the
masses of the fibres. Against a product of probability measures, the extended integral of a sum of
functions of one coordinate each is the sum of their extended integrals against the factors, when
none of these is `⊥`.

Under a product of probability measures, the Bochner integral of a function of the coordinates
selected by an embedding of index types (a permutation, or the first `n` of `n + 1` coordinates) is
its integral under the product of the selected factors, by Tau Ceti's
`TauCeti.measurePreserving_pi_comp_embedding`. In particular, averaging a bounded measurable
function over the permutations of the coordinates gives a symmetric function with the same
integral under every product of copies of one probability measure. The coordinates indexed by the
two summands of a sum type are independent, so the integral of the inner product of a function of
the former and of a function of the latter is the inner product of the integrals. Under two copies
of a probability measure `μ`, `(f (x 0) - f (x 1)) * (g (x 0) - g (x 1))` has mean
`2 * (∫ f * g ∂μ - ∫ f ∂μ * ∫ g ∂μ)`, twice the covariance of `f` and `g`. For the indicators of
`Prod.fst ⁻¹' A` and `Prod.snd ⁻¹' B` under a probability measure `R` on a product, this is the mean
`2 * (R (A ×ˢ B) - R_X (A) * R_Y (B))` of the independence score of [Ram26, Example 5.3], where
`R_X` and `R_Y` are the marginals of `R`.

For functions `φ k` with values in `[0, 1]`, the product of the `φ k (x i)` over `m` independent
coordinates `x i` of law `μ` has mean `(∫⁻ φ k ∂μ) ^ m`. When the sum over `k` of these powers is
finite, these products tend to `0` almost surely. One event of `m` coordinates, that these products
do not tend to `0`, is thus null for all such `μ`, and its mass for every finite measure `μ` is at
least the upper limit of the powers.

## Main statements

* `MeasureTheory.lintegral_pi_fin_two`:
  `∫⁻ e, F e ∂Measure.pi μ = ∫⁻ x, ∫⁻ y, F ![x, y] ∂μ 1 ∂μ 0` for `μ : Fin 2 → Measure α`.
* `MeasureTheory.lintegral_pi_fin_succ`: for σ-finite measures `μ i` on spaces `X i`,
  `i : Fin (n + 1)`, the integral of `F` is the iterated integral of `F (Fin.cons x y)`, first in
  `x` and then in `y`.
* `MeasureTheory.lintegral_pi_fin_two_mul`: the integral of `u (e 0) * v (e 1)` is the product of
  the integrals of `u` and `v`.
* `MeasureTheory.lintegral_pi_comp_eval`: the integral of a function of one coordinate `i` is its
  integral against the factor `μ i`, times the masses of the other factors.
* `MeasureTheory.lintegral_pi_comp_eq_sum`: the integral of `g fun i ↦ φ i (e i)`, for maps `φ i`
  to finite types, is `∑ k, g k * ∏ i, μ i (φ i ⁻¹' {k i})`.
* `MeasureTheory.eintegral_pi_finsetSum`: under a product of probability measures, the extended
  integral of `∑ i, g i (x i)` is the sum of those of `g i` under the factors, when none of them is
  `⊥`.
* `MeasureTheory.eintegral_pi_const_log_prod`: under the law of `card ι` independent copies of a
  variable of law `μ`, the expected logarithm of `∏ i, f (x i)` is `card ι` times that of `f`, when
  the latter is not `⊥`.
* `MeasureTheory.exists_measurableSet_pi_eq_zero_and_limsup_lintegral_pow_le`: for measurable
  `φ k ≤ 1`, one measurable set of points of `ι → α` is null under the product of copies of every
  σ-finite `μ` with `∑' k, (∫⁻ φ k ∂μ) ^ card ι < ∞`, and has mass at least the upper limit of
  `(∫⁻ φ k ∂μ) ^ card ι` under the product of copies of every finite `μ`.
* `MeasureTheory.integral_pi_comp_embedding`: under a product of probability measures, a function
  of the coordinates selected by an embedding `e` has the integral it has under the product of the
  selected factors.
* `MeasureTheory.integral_inner_comp_inl_comp_inr`: against a product of σ-finite measures indexed
  by `ι ⊕ ι'`, the integral of the inner product of an integrable function of the coordinates in `ι`
  and of an integrable function of the coordinates in `ι'`, with values in a real Hilbert space, is
  the inner product of their integrals.
* `MeasureTheory.exists_symmetric_integral_pi_eq`: a measurable function of finitely many
  coordinates bounded by `C` has a measurable symmetric version bounded by `C` with the same
  integral under every product of copies of one probability measure.
* `MeasureTheory.integral_sub_mul_sub_pi_fin_two`: the mean of
  `(f (x 0) - f (x 1)) * (g (x 0) - g (x 1))` under two copies of `μ` is
  `2 * (∫ f * g ∂μ - ∫ f ∂μ * ∫ g ∂μ)`.
* `MeasureTheory.integral_indicator_sub_mul_indicator_sub_pi_fin_two`: the mean of the
  independence score [Ram26, Example 5.3].

## Implementation notes

`integral_sub_mul_sub_pi_fin_two` and `integral_indicator_sub_mul_indicator_sub_pi_fin_two` are
adapted from `integral_independenceScore` in `Ram2026/Example5_3.lean` (commit `8f331f5`) in the
paper project `RemyDegenne/Ramdas2026Complete`.
`exists_measurableSet_pi_eq_zero_and_limsup_lintegral_pow_le` is adapted from
`EValuesResearch/Results/DelayCertificates/IntegerScales.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where it is a step of a proof for two coordinates.
`lintegral_pi_fin_succ` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in the same
repository, at the same commit. `eintegral_pi_finsetSum` is adapted from a step of the proof in
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Numeraire.lean` in the same repository, which
has it for the logarithms of copies of one function.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α}

/-- The integral against a product of two σ-finite measures, indexed by `Fin 2`, is an iterated
integral. -/
lemma lintegral_pi_fin_two (μ : Fin 2 → Measure α) [∀ i, SigmaFinite (μ i)]
    {F : (Fin 2 → α) → ℝ≥0∞} (hF : AEMeasurable F (Measure.pi μ)) :
    ∫⁻ e, F e ∂Measure.pi μ = ∫⁻ x, ∫⁻ y, F ![x, y] ∂μ 1 ∂μ 0 := by
  have h := (measurePreserving_piFinTwo μ).symm
  rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), lintegral_prod]
  · refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ congrArg F ?_
    ext i
    fin_cases i <;> simp [MeasurableEquiv.piFinTwo_symm_apply]
  · exact (h.aemeasurable_comp_iff (MeasurableEquiv.measurableEmbedding _)).2 hF

/-- The integral against a product of `n + 1` σ-finite measures, indexed by `Fin (n + 1)`, is an
iterated integral, over the coordinate `0` first and then over the `n` others. -/
lemma lintegral_pi_fin_succ {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] {F : (∀ i, X i) → ℝ≥0∞}
    (hF : AEMeasurable F (Measure.pi μ)) :
    ∫⁻ e, F e ∂Measure.pi μ =
      ∫⁻ y, ∫⁻ x, F (Fin.cons x y) ∂μ 0 ∂Measure.pi fun i : Fin n ↦ μ i.succ := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), lintegral_prod_symm]
  · refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ congrArg F ?_
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
    -- `y` has type `∀ j, X (Fin.succAbove 0 j)`, which unfolds to `∀ j, X j.succ`
    exact Fin.consEquiv_apply X (x, y)
  · exact (h.aemeasurable_comp_iff (MeasurableEquiv.measurableEmbedding _)).2 hF

/-- The integral of `u (e 0) * v (e 1)` against a product of two σ-finite measures is the
product of the integrals. -/
lemma lintegral_pi_fin_two_mul (μ : Fin 2 → Measure α) [∀ i, SigmaFinite (μ i)]
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u (μ 0)) (hv : AEMeasurable v (μ 1)) :
    ∫⁻ e, u (e 0) * v (e 1) ∂Measure.pi μ = (∫⁻ x, u x ∂μ 0) * ∫⁻ y, v y ∂μ 1 := by
  simpa [Fin.prod_univ_two] using
    TauCeti.lintegral_fintype_prod_eq_prod₀ μ (f := ![u, v]) (Fin.forall_fin_two.2 ⟨hu, hv⟩)

/-- The integral of a function of the coordinate `i` against a product of finitely many σ-finite
measures is its integral against the factor `μ i`, times the masses of the other factors. -/
lemma lintegral_pi_comp_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)] {i : ι}
    {f : Ω i → ℝ≥0∞} (hf : AEMeasurable f (μ i)) :
    ∫⁻ x, f (x i) ∂Measure.pi μ = (∏ j ∈ Finset.univ.erase i, μ j Set.univ) * ∫⁻ x, f x ∂μ i := by
  have hmap := Measure.pi_map_eval μ i
  have hf' : AEMeasurable f ((Measure.pi μ).map (Function.eval i)) := by
    rw [hmap]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap,
    lintegral_map' hf' (measurable_pi_apply i).aemeasurable]

/-- The integral of `g fun i ↦ φ i (e i)` against a product of finitely many σ-finite measures,
where the maps `φ i` take values in finite types, in terms of the masses of the fibres of the
`φ i`. -/
lemma lintegral_pi_comp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω κ : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    {φ : ∀ i, Ω i → κ i} (hφ : ∀ i, Measurable (φ i)) (g : (∀ i, κ i) → ℝ≥0∞) :
    ∫⁻ e, g (fun i ↦ φ i (e i)) ∂Measure.pi μ = ∑ k, g k * ∏ i, μ i (φ i ⁻¹' {k i}) := by
  have hΦ : Measurable fun (e : ∀ i, Ω i) i ↦ φ i (e i) :=
    .of_eval fun i ↦ (hφ i).comp (measurable_pi_apply i)
  rw [lintegral_comp_eq_sum_measure_preimage_singleton hΦ.aemeasurable g]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpre : (fun (e : ∀ i, Ω i) i ↦ φ i (e i)) ⁻¹' {k} = Set.univ.pi fun i ↦ φ i ⁻¹' {k i} := by
    ext e
    simp [funext_iff]
  rw [hpre, Measure.pi_pi]

/-- Under a product of probability measures `μ i`, the extended integral of `∑ i, g i (x i)` is the
sum of the extended integrals of `g i` under `μ i`, for almost everywhere measurable functions `g i`
with values in `EReal`, when none of these integrals is `⊥`. -/
theorem eintegral_pi_finsetSum {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] {g : ∀ i, Ω i → EReal}
    (hg : ∀ i, AEMeasurable (g i) (μ i)) (h : ∀ i, ∫ᵉ x, g i x ∂μ i ≠ ⊥) :
    ∫ᵉ x, ∑ i, g i (x i) ∂Measure.pi μ = ∑ i, ∫ᵉ x, g i x ∂μ i := by
  have hmp (i : ι) := measurePreserving_eval μ i
  have h_eval (i : ι) : ∫ᵉ x, g i (x i) ∂Measure.pi μ = ∫ᵉ x, g i x ∂μ i :=
    (hmp i).hasLaw.eintegral_comp (hg i)
  rw [eintegral_finsetSum (f := fun i (x : ∀ i, Ω i) ↦ g i (x i)) _
    (fun i _ ↦ (hg i).comp_quasiMeasurePreserving (hmp i).quasiMeasurePreserving)
    fun i _ ↦ (h_eval i).trans_ne (h i)]
  exact Finset.sum_congr rfl fun i _ ↦ h_eval i

/-- Under a product of copies of a probability measure `μ`, the expected logarithm of the product
`∏ i, f (x i)` is the number of coordinates times the expected logarithm of `f` under `μ`, for an
almost everywhere measurable function `f` with values in `[0, ∞]` whose expected logarithm is not
`⊥`. -/
theorem eintegral_pi_const_log_prod (ι : Type*) [Fintype ι] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (h : ∫ᵉ x, ENNReal.log (f x) ∂μ ≠ ⊥) :
    ∫ᵉ x, ENNReal.log (∏ i, f (x i)) ∂Measure.pi (fun _ : ι ↦ μ) =
      Fintype.card ι * ∫ᵉ x, ENNReal.log (f x) ∂μ := by
  simp_rw [ENNReal.log_prod]
  rw [eintegral_pi_finsetSum (g := fun _ x ↦ ENNReal.log (f x)) _
    (fun _ ↦ ENNReal.measurable_log.comp_aemeasurable hf) fun _ ↦ h]
  simp [EReal.nsmul_eq_mul]

open Filter in
/-- **One event of several independent coordinates from functions with summable powers of the
means.** Let `φ k` be measurable functions on `α` with values in `[0, 1]`, and `ι` a finite type.
There is a measurable set `B` of points of `ι → α` that is null under the product of copies of every
σ-finite measure `μ` for which the sum of the powers `(∫⁻ φ k ∂μ) ^ card ι` is finite, and whose
mass under the product of copies of every finite measure `μ` is at least the upper limit of these
powers. The set does not depend on `μ`. -/
theorem exists_measurableSet_pi_eq_zero_and_limsup_lintegral_pow_le {φ : ℕ → α → ℝ≥0∞}
    (hφ : ∀ k, Measurable (φ k)) (hφ1 : ∀ k, φ k ≤ 1) (ι : Type*) [Fintype ι] :
    ∃ B : Set (ι → α), MeasurableSet B ∧
      (∀ (μ : Measure α) [SigmaFinite μ], ∑' k, (∫⁻ x, φ k x ∂μ) ^ Fintype.card ι ≠ ∞ →
        Measure.pi (fun _ : ι ↦ μ) B = 0) ∧
      ∀ (μ : Measure α) [IsFiniteMeasure μ],
        limsup (fun k ↦ (∫⁻ x, φ k x ∂μ) ^ Fintype.card ι) atTop ≤
          Measure.pi (fun _ : ι ↦ μ) B := by
  have h (μ : Measure α) [SigmaFinite μ] (k : ℕ) :
      ∫⁻ z, ∏ i : ι, φ k (z i) ∂Measure.pi (fun _ : ι ↦ μ) = (∫⁻ x, φ k x ∂μ) ^ Fintype.card ι := by
    simpa using TauCeti.lintegral_fintype_prod_eq_prod (fun _ : ι ↦ μ) fun _ ↦ hφ k
  obtain ⟨B, hB, hB0, hBlim⟩ := exists_measurableSet_measure_eq_zero_and_limsup_lintegral_le
    (φ := fun k (z : ι → α) ↦ ∏ i, φ k (z i)) (fun k ↦ by fun_prop)
    fun k z ↦ Finset.prod_le_one fun i _ ↦ hφ1 k (z i)
  refine ⟨B, hB, fun μ _ hμ ↦ hB0 _ (by simpa only [h μ] using hμ), fun μ _ ↦ ?_⟩
  simpa only [h μ] using hBlim (Measure.pi fun _ : ι ↦ μ)

/-- Under a product of probability measures, the integral of a function of the coordinates selected
by an embedding `e` of index types is its integral under the product of the selected factors. -/
theorem integral_pi_comp_embedding {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : κ → Measure α) [∀ j, IsProbabilityMeasure (μ j)]
    (e : ι ↪ κ) {g : (ι → α) → E} (hg : AEStronglyMeasurable g (Measure.pi fun i ↦ μ (e i))) :
    ∫ x, g (fun i ↦ x (e i)) ∂Measure.pi μ = ∫ x, g x ∂Measure.pi fun i ↦ μ (e i) := by
  have hmp := TauCeti.measurePreserving_pi_comp_embedding μ e
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg)]

/-- Against a product of σ-finite measures indexed by a sum type `ι ⊕ ι'`, the integral of the inner
product of an integrable function of the coordinates in `ι` and of an integrable function of the
coordinates in `ι'`, with values in a real Hilbert space, is the inner product of the integrals of
the two functions. -/
theorem integral_inner_comp_inl_comp_inr {ι ι' F : Type*} [Fintype ι] [Fintype ι']
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (μ : ι ⊕ ι' → Measure α)
    [∀ i, SigmaFinite (μ i)] {f : (ι → α) → F} {g : (ι' → α) → F}
    (hf : Integrable f (Measure.pi fun i ↦ μ (.inl i)))
    (hg : Integrable g (Measure.pi fun i ↦ μ (.inr i))) :
    ∫ x, ⟪f (x ∘ Sum.inl), g (x ∘ Sum.inr)⟫ ∂Measure.pi μ =
      ⟪∫ x, f x ∂Measure.pi (fun i ↦ μ (.inl i)), ∫ x, g x ∂Measure.pi (fun i ↦ μ (.inr i))⟫ :=
  ((measurePreserving_sumPiEquivProdPi μ).integral_comp'
    fun p : (ι → α) × (ι' → α) ↦ ⟪f p.1, g p.2⟫).trans (integral_prod_bilin (innerSL ℝ) hf hg)

/-- **The symmetrization of a kernel.** A measurable function `h` of finitely many coordinates
bounded by `C` has a symmetric measurable version bounded by `C`, its average
`(1 / card (Perm ι)) ∑ σ, h (x ∘ σ)` over the permutations of the coordinates, with the same
integral under every product of copies of a probability measure. -/
theorem exists_symmetric_integral_pi_eq {ι : Type*} [Fintype ι]
    {h : (ι → α) → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∃ h' : (ι → α) → ℝ, Measurable h' ∧ (∀ x, |h' x| ≤ C) ∧
      (∀ (σ : Equiv.Perm ι) (x : ι → α), h' (x ∘ σ) = h' x) ∧
      ∀ (R : Measure α) [IsProbabilityMeasure R],
        ∫ x, h' x ∂Measure.pi (fun _ : ι ↦ R) = ∫ x, h x ∂Measure.pi (fun _ : ι ↦ R) := by
  classical
  set c : ℝ := (Fintype.card (Equiv.Perm ι) : ℝ)
  have hc : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have hperm (σ : Equiv.Perm ι) : Measurable fun x : ι → α ↦ x ∘ σ :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
  have hsum (b : ℝ) : ∑ _σ : Equiv.Perm ι, b = c * b := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨fun x ↦ c⁻¹ * ∑ σ : Equiv.Perm ι, h (x ∘ σ),
    (Finset.measurable_sum _ fun σ _ ↦ hh.comp (hperm σ)).const_mul _, fun x ↦ ?_,
    fun τ x ↦ ?_, fun R _ ↦ ?_⟩
  · rw [abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, ← hsum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ hC _)
  · -- permuting `x` permutes the terms of `∑ σ, h (x ∘ σ)`
    refine congrArg (c⁻¹ * ·) (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_)
    rw [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc]
  · have hσ (σ : Equiv.Perm ι) : ∫ x, h (x ∘ σ) ∂Measure.pi (fun _ : ι ↦ R) =
        ∫ x, h x ∂Measure.pi (fun _ : ι ↦ R) :=
      integral_pi_comp_embedding (fun _ ↦ R) σ.toEmbedding hh.aestronglyMeasurable
    have hint (σ : Equiv.Perm ι) :
        Integrable (fun x ↦ h (x ∘ σ)) (Measure.pi fun _ : ι ↦ R) :=
      Integrable.of_bound (hh.comp (hperm σ)).aestronglyMeasurable C (ae_of_all _ fun x ↦ hC _)
    rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint σ]
    simp_rw [hσ]
    rw [hsum, inv_mul_cancel_left₀ hc.ne']

/-- **Covariance from two independent copies.** Under the product of two copies of a probability
measure `μ`, the integral of `(f (x 0) - f (x 1)) * (g (x 0) - g (x 1))` is
`2 * (∫ f * g ∂μ - ∫ f ∂μ * ∫ g ∂μ)`, for integrable `f`, `g` and `f * g`. -/
theorem integral_sub_mul_sub_pi_fin_two (μ : Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, (f (x 0) - f (x 1)) * (g (x 0) - g (x 1)) ∂Measure.pi (fun _ : Fin 2 ↦ μ) =
      2 * (∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * ∫ x, g x ∂μ) := by
  -- the two coordinates are the two factors of `μ.prod μ`
  rw [← (measurePreserving_finTwoArrow μ).symm.integral_comp']
  simp only [MeasurableEquiv.finTwoArrow_symm_apply, Fin.cons_zero, Fin.cons_one]
  have hexp (a b : α) : (f a - f b) * (g a - g b) =
      (f a * g a + f b * g b) - (f a * g b + g a * f b) := by ring
  simp_rw [hexp]
  rw [integral_sub, integral_add, integral_add, integral_fun_fst (fun x ↦ f x * g x),
    integral_fun_snd (fun x ↦ f x * g x), integral_prod_mul f g, integral_prod_mul g f]
  · simp only [probReal_univ, one_smul]
    ring
  · exact hf.mul_prod hg
  · exact hg.mul_prod hf
  · exact hfg.comp_fst μ
  · exact hfg.comp_snd μ
  · exact (hfg.comp_fst μ).add (hfg.comp_snd μ)
  · exact (hf.mul_prod hg).add (hg.mul_prod hf)

/-- **The mean of the independence score** [Ram26, Example 5.3]. For a probability measure `R` on
`𝓧 × 𝓨` and measurable sets `A ⊆ 𝓧` and `B ⊆ 𝓨`, the score
`(𝟙_A (x₁) - 𝟙_A (x₂)) * (𝟙_B (y₁) - 𝟙_B (y₂))` of two pairs `z₀ = (x₁, y₁)` and `z₁ = (x₂, y₂)`
has mean `2 * (R (A ×ˢ B) - R_X (A) * R_Y (B))` under `R ⊗ R`, where `R_X` and `R_Y` are the
marginals of `R`. -/
theorem integral_indicator_sub_mul_indicator_sub_pi_fin_two {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] (R : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure R] {A : Set 𝓧} {B : Set 𝓨}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ z : Fin 2 → 𝓧 × 𝓨,
        ((Prod.fst ⁻¹' A).indicator (1 : 𝓧 × 𝓨 → ℝ) (z 0) - (Prod.fst ⁻¹' A).indicator 1 (z 1)) *
          ((Prod.snd ⁻¹' B).indicator 1 (z 0) - (Prod.snd ⁻¹' B).indicator 1 (z 1))
        ∂Measure.pi (fun _ ↦ R) =
      2 * (R.real (A ×ˢ B) - (R.map Prod.fst).real A * (R.map Prod.snd).real B) := by
  have hfg : (fun w ↦ (Prod.fst ⁻¹' A).indicator (1 : 𝓧 × 𝓨 → ℝ) w *
      (Prod.snd ⁻¹' B).indicator 1 w) = (A ×ˢ B).indicator 1 := by
    ext w
    simp only [Set.prod_eq, Set.inter_indicator_one, Pi.mul_apply]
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

end MeasureTheory
