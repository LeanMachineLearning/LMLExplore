/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.Gaussian.Extension
public import TauCeti.Probability.Process.EmpiricalMeasure
import LMLExplore.Probability.Distributions.Gaussian.Polar
import LMLExplore.Probability.Independence.LinearIndependent
import LMLExplore.Probability.Process.EmpiricalMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# Laws with two hidden classes

Let `b i` be finitely many vectors of a Euclidean space `V`, at least one. The law
`hiddenClassLaw b` on `V` hides two classes: with probability `1/2` a vector of this law is one of
the `b i`, chosen uniformly, and with probability `1/2` it is a standard Gaussian vector of the
orthogonal complement of the span of the `b i`. Two vectors of different classes are orthogonal.
Hence, given a vector of this law, an independent one is not orthogonal to it with probability at
most `1/2`.

For `V = ℝ ^ n` with `n ≠ 0`, the Gaussian extension of this law
(`MeasureTheory.Measure.gaussianExtension`) is a law of sequences of real numbers. The relation
`ProbabilityTheory.NeverOrthogonal` between two sequences, which depends neither on `n` nor on the
`b i`, fails for two sequences of different classes, since their first `n` terms are orthogonal.
Hence, given almost every sequence of this law, an independent one is never orthogonal to it with
probability at most `1/2`. For two independent sequences of independent standard Gaussian variables,
this probability is almost surely `1`. For `b i` in general position it is equal to `1/2`, and fewer
than `n` independent standard Gaussian vectors `b i` are almost surely in general position.

These laws are used in [EVR26, e-values atlas], with linearly independent `b i`, as laws of null
hypotheses. The alternative is the law of a sequence of independent standard Gaussian variables.

## Main definitions

* `ProbabilityTheory.hiddenClassLaw b`: the law with two hidden classes given by the vectors `b i`.

## Main statements

* `ProbabilityTheory.ae_hiddenClassLaw_iff`: a property holds almost surely under this law exactly
  when it holds for all the `b i` and for almost every standard Gaussian vector of the orthogonal
  complement of their span.
* `ProbabilityTheory.hiddenClassLaw_inner_ne_zero_le`: for `y` in the span of the `b i` or
  orthogonal to all of them, the probability of the vectors that are not orthogonal to `y` is at
  most `1/2`.
* `ProbabilityTheory.hiddenClassLaw_mutuallySingular_stdGaussian`: the law is singular with respect
  to the standard Gaussian law, if the `b i` are not all zero.
* `ProbabilityTheory.ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_le`: for `n ≠ 0`, given
  almost every sequence of the Gaussian extension, an independent one is never orthogonal to it with
  probability at most `1/2`.
* `ProbabilityTheory.ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_eq`: this probability is
  `1/2` if the `b i`, continued by zeros, are never orthogonal to each other and to themselves, and
  if the first coordinate of some vector orthogonal to all the `b i` is not zero.
* `ProbabilityTheory.ae_ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_eq`: this probability is
  `1/2` for almost every family of independent standard Gaussian vectors `b i` of `ℝ ^ n`, in number
  at least one and less than `n`.

## Implementation notes

The vectors `b i` need not be linearly independent. Independent standard Gaussian vectors of
`ℝ ^ n`, in number at most `n`, are almost surely linearly independent by
`ProbabilityTheory.iIndepFun.ae_linearIndependent_of_hasLaw_stdGaussian`.

Adapted from `EValuesResearch/Results/Atlas/HiddenClasses/Defs.lean` and
`EValuesResearch/Results/Atlas/HiddenClasses/Letters.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open MeasureTheory Module Set TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Vectors with two hidden classes -/

section Vector

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [Fintype ι] [Nonempty ι]

/-- The **law with two hidden classes** given by a finite nonempty family `b` of vectors of a
finite-dimensional real inner product space `V`: with probability `1/2` a vector `b i`, for a
uniform index `i`, and with probability `1/2` a standard Gaussian vector of the orthogonal
complement of the span of the `b i`. -/
noncomputable def hiddenClassLaw (b : ι → V) : Measure V :=
  (2⁻¹ : ℝ≥0∞) • (empiricalMeasureOfFintype b : Measure V) +
    (2⁻¹ : ℝ≥0∞) • (stdGaussian (Submodule.span ℝ (range b))ᗮ).map (↑)

/-- The definition of `ProbabilityTheory.hiddenClassLaw`. -/
lemma hiddenClassLaw_def (b : ι → V) :
    hiddenClassLaw b = (2⁻¹ : ℝ≥0∞) • (empiricalMeasureOfFintype b : Measure V) +
      (2⁻¹ : ℝ≥0∞) • (stdGaussian (Submodule.span ℝ (range b))ᗮ).map (↑) := (rfl)

variable [BorelSpace V]

instance (b : ι → V) : IsProbabilityMeasure (hiddenClassLaw b) := by
  rw [hiddenClassLaw_def]
  exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two _ _

/-- A property holds almost surely under the law with two hidden classes given by the `b i` exactly
when it holds for all the `b i` and for almost every standard Gaussian vector of the orthogonal
complement of their span. -/
lemma ae_hiddenClassLaw_iff {b : ι → V} {p : V → Prop} :
    (∀ᵐ x ∂hiddenClassLaw b, p x) ↔
      (∀ i, p (b i)) ∧ ∀ᵐ w : (Submodule.span ℝ (range b))ᗮ ∂stdGaussian _, p w := by
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  rw [hiddenClassLaw_def, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff h2,
    Measure.ae_ennreal_smul_measure_iff h2, ae_empiricalMeasureOfFintype_iff]
  exact and_congr_right' (MeasurableEmbedding.subtypeVal
    (Submodule.isClosed_of_finiteDimensional _).measurableSet).ae_map_iff

/-- Under the law with two hidden classes given by the `b i`, a vector is almost surely one of the
`b i` or orthogonal to all of them. -/
lemma ae_mem_range_or_mem_orthogonal_hiddenClassLaw (b : ι → V) :
    ∀ᵐ x ∂hiddenClassLaw b, x ∈ range b ∨ x ∈ (Submodule.span ℝ (range b))ᗮ :=
  ae_hiddenClassLaw_iff.2 ⟨fun i ↦ .inl (mem_range_self i), ae_of_all _ fun w ↦ .inr w.property⟩

/-- **The two classes are orthogonal.** If `y` is in the span of the `b i` or orthogonal to all of
them, then under the law with two hidden classes given by the `b i`, a vector is not orthogonal to
`y` with probability at most `1/2`. -/
theorem hiddenClassLaw_inner_ne_zero_le (b : ι → V) {y : V}
    (hy : y ∈ Submodule.span ℝ (range b) ∨ y ∈ (Submodule.span ℝ (range b))ᗮ) :
    hiddenClassLaw b {x | ⟪x, y⟫ ≠ 0} ≤ 2⁻¹ := by
  rw [hiddenClassLaw_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rcases hy with hy | hy
  · have h : (stdGaussian (Submodule.span ℝ (range b))ᗮ).map (↑) {x : V | ⟪x, y⟫ ≠ 0} = 0 :=
      ae_iff.1 ((ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2
        (ae_of_all _ fun w ↦ Submodule.inner_left_of_mem_orthogonal hy w.property))
    rw [h, mul_zero, add_zero]
    exact mul_le_of_le_one_right' prob_le_one
  · have h : (empiricalMeasureOfFintype b : Measure V) {x | ⟪x, y⟫ ≠ 0} = 0 :=
      ae_iff.1 (ae_empiricalMeasureOfFintype_iff.2 fun i ↦
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) hy)
    rw [h, mul_zero, zero_add]
    exact mul_le_of_le_one_right' prob_le_one

/-- The law with two hidden classes given by vectors that are not all zero is singular with respect
to the standard Gaussian law. -/
theorem hiddenClassLaw_mutuallySingular_stdGaussian {b : ι → V} (hb : b ≠ 0) :
    hiddenClassLaw b ⟂ₘ stdGaussian V := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
  have : Nontrivial V := nontrivial_of_ne _ _ hi
  have hW : (Submodule.span ℝ (range b))ᗮ ≠ ⊤ := by
    rw [Ne, Submodule.orthogonal_eq_top_iff, Submodule.span_eq_bot]
    exact fun h ↦ hi (h _ (mem_range_self i))
  have h0 : stdGaussian V (range b ∪ (Submodule.span ℝ (range b))ᗮ) = 0 :=
    measure_union_null ((finite_range b).measure_zero _)
      (stdGaussian_absolutelyContinuous_volume (Measure.addHaar_submodule volume _ hW))
  exact .mk (ae_mem_range_or_mem_orthogonal_hiddenClassLaw b) h0 fun x _ ↦ (em _).symm

end Vector

/-! ### Sequences with two hidden classes -/

section Sequence

variable {ι : Type*} [Fintype ι] {n : ℕ} {b : ι → EuclideanSpace ℝ (Fin n)}

/-- **Two hidden classes**, given one sequence. Let `n ≠ 0`, and let `y` be a sequence whose first
`n` terms are a vector in the span of the `b i` or orthogonal to all of them. Under the Gaussian
extension of the law with two hidden classes given by the `b i`, a sequence is never orthogonal to
`y` with probability at most `1/2`. -/
theorem gaussianExtension_hiddenClassLaw_neverOrthogonal_le [Nonempty ι] (hn : n ≠ 0)
    (b : ι → EuclideanSpace ℝ (Fin n)) {y : ℕ → ℝ}
    (hy : WithLp.toLp 2 (initSeg n y) ∈ Submodule.span ℝ (range b) ∨
      WithLp.toLp 2 (initSeg n y) ∈ (Submodule.span ℝ (range b))ᗮ) :
    (hiddenClassLaw b).gaussianExtension {x | NeverOrthogonal x y} ≤ 2⁻¹ := by
  have hset : MeasurableSet {v : EuclideanSpace ℝ (Fin n) | ⟪v, WithLp.toLp 2 (initSeg n y)⟫ ≠ 0} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  refine le_trans (measure_mono fun x hx ↦ ?_)
    (((Measure.measurePreserving_initSeg_gaussianExtension (hiddenClassLaw b)).measure_preimage
      hset.nullMeasurableSet).trans_le (hiddenClassLaw_inner_ne_zero_le b hy))
  have h := neverOrthogonal_iff.1 hx n hn
  rw [Finset.sum_range] at h
  simpa [PiLp.inner_apply, mul_comm] using h

/-- **Two hidden classes.** Let `n ≠ 0`, and let `P` be the Gaussian extension of the law with two
hidden classes given by the `b i`. For `P`-almost every sequence `y`, a sequence of law `P` is never
orthogonal to `y` with probability at most `1/2`. -/
theorem ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_le [Nonempty ι] (hn : n ≠ 0)
    (b : ι → EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ y ∂(hiddenClassLaw b).gaussianExtension,
      (hiddenClassLaw b).gaussianExtension {x | NeverOrthogonal x y} ≤ 2⁻¹ := by
  filter_upwards [(Measure.measurePreserving_initSeg_gaussianExtension _).quasiMeasurePreserving.ae
    (ae_mem_range_or_mem_orthogonal_hiddenClassLaw b)] with y hy
  exact gaussianExtension_hiddenClassLaw_neverOrthogonal_le hn b
    (hy.imp_left fun h ↦ Submodule.subset_span h)

/-- **Two hidden classes, for a family in general position.** Suppose that the vectors `b i`,
continued by zeros, are never orthogonal to each other and to themselves, and that the first
coordinate of some vector orthogonal to all the `b i` is not zero. Let `P` be the Gaussian extension
of the law with two hidden classes given by the `b i`. For `P`-almost every sequence `y`, a sequence
of law `P` is never orthogonal to `y` with probability `1/2`. -/
theorem ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_eq [Nonempty ι]
    (hb : ∀ i j, NeverOrthogonal (padSeq 0 (b i).ofLp) (padSeq 0 (b j).ofLp))
    (hb' : ∃ u ∈ (Submodule.span ℝ (range b))ᗮ, padSeq 0 u.ofLp 0 ≠ 0) :
    ∀ᵐ y ∂(hiddenClassLaw b).gaussianExtension,
      (hiddenClassLaw b).gaussianExtension {x | NeverOrthogonal x y} = 2⁻¹ := by
  obtain ⟨u, hu, hu0⟩ := hb'
  have hn : n ≠ 0 := by
    rintro rfl
    exact hu0 (padSeq_of_le _ _ le_rfl)
  set W := (Submodule.span ℝ (range b))ᗮ
  set P := (hiddenClassLaw b).gaussianExtension with hP_def
  have hP : (2⁻¹ : ℝ≥0∞) • (empiricalMeasureOfFintype b).toMeasure.gaussianExtension +
      (2⁻¹ : ℝ≥0∞) • ((stdGaussian W).map Subtype.val).gaussianExtension = P := by
    simp only [hP_def, hiddenClassLaw_def, Measure.gaussianExtension_add,
      Measure.gaussianExtension_smul, W]
  -- two sequences of the same class are almost surely never orthogonal
  have hge {ρ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ρ]
      (hρ : (2⁻¹ : ℝ≥0∞) • ρ.gaussianExtension ≤ P)
      (h : ∀ᵐ w ∂ρ, ∀ᵐ v ∂ρ, NeverOrthogonal (padSeq 0 v.ofLp) (padSeq 0 w.ofLp)) :
      ∀ᵐ y ∂ρ.gaussianExtension, 2⁻¹ ≤ P {x | NeverOrthogonal x y} := by
    filter_upwards [ae_ae_neverOrthogonal_gaussianExtension h] with y hy
    refine le_trans ?_ (hρ _)
    rw [smul_apply, (mem_ae_iff_prob_eq_one (measurableSet_setOf_neverOrthogonal_left y)).1 hy,
      smul_eq_mul, mul_one]
  have hemb : MeasurableEmbedding (Subtype.val : W → EuclideanSpace ℝ (Fin n)) :=
    .subtypeVal W.isClosed_of_finiteDimensional.measurableSet
  have hW : ∀ᵐ w ∂(stdGaussian W).map Subtype.val, ∀ᵐ v ∂(stdGaussian W).map Subtype.val,
      NeverOrthogonal (padSeq 0 v.ofLp) (padSeq 0 w.ofLp) := by
    simp only [hemb.ae_map_iff]
    exact ae_ae_neverOrthogonal_padSeq_stdGaussian W.subtype ⟨⟨u, hu⟩, hu0⟩
  have hA := hge (hP ▸ Measure.le_add_right le_rfl)
    (ae_empiricalMeasureOfFintype_iff.2 fun j ↦ ae_empiricalMeasureOfFintype_iff.2 fun i ↦ hb i j)
  have hO := hge (hP ▸ Measure.le_add_left le_rfl) hW
  have h := ae_add_measure_iff.2 ⟨Measure.ae_smul_measure hA (2⁻¹ : ℝ≥0∞),
    Measure.ae_smul_measure hO (2⁻¹ : ℝ≥0∞)⟩
  rw [hP] at h
  filter_upwards [ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_le hn b, h] with y h1 h2
  exact le_antisymm h1 h2

/-! ### Random families -/

/-- If their number is less than `n`, independent standard Gaussian vectors of `ℝ ^ n` are almost
surely such that the first coordinate of some vector orthogonal to all of them is not zero. -/
lemma ae_exists_mem_orthogonal_padSeq_ne_zero_pi_stdGaussian (hn : Fintype.card ι < n) :
    ∀ᵐ b ∂Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∃ u ∈ (Submodule.span ℝ (range b))ᗮ, padSeq 0 u.ofLp 0 ≠ 0 := by
  have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn0⟩ 1
  have he : e ≠ 0 := by simp [e]
  -- the first vector `e` of the canonical basis is not in the span of the vectors
  have h := iIndepFun.ae_linearIndependent_sumElim (𝕜 := ℝ) (e := fun _ : Unit ↦ e)
    (P := Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) (X := fun i b ↦ b i)
    (.of_subsingleton () he) (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) fun i W _ hW ↦
      (measurePreserving_eval _ i).quasiMeasurePreserving.ae <| measure_eq_zero_iff_ae_notMem.1 <|
        stdGaussian_absolutelyContinuous_volume <|
          Measure.addHaar_submodule volume W
            (Submodule.lt_top_of_finrank_lt_finrank (hW.trans_le (by simp; lia))).ne
  filter_upwards [h] with b hb
  by_contra! hu
  have hmem : e ∈ Submodule.span ℝ (range b) := by
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ (range b)), Submodule.mem_orthogonal]
    intro u hu'
    simpa [e, EuclideanSpace.inner_single_right, padSeq_of_lt _ _ hn0] using hu u hu'
  exact he (Submodule.disjoint_def.1 (linearIndependent_sum.1 hb).2.2 e
    (Submodule.subset_span ⟨(), rfl⟩) hmem)

/-- **Two hidden classes, for a random family.** Let `b i` be independent standard Gaussian vectors
of `ℝ ^ n`, in number at least one and less than `n`, and let `P` be the Gaussian extension of the
law with two hidden classes given by the `b i`. Almost surely in the `b i`, for `P`-almost every
sequence `y`, a sequence of law `P` is never orthogonal to `y` with probability `1/2`. -/
theorem ae_ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_eq [Nonempty ι]
    (hn : Fintype.card ι < n) :
    ∀ᵐ b ∂Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ᵐ y ∂(hiddenClassLaw b).gaussianExtension,
        (hiddenClassLaw b).gaussianExtension {x | NeverOrthogonal x y} = 2⁻¹ := by
  filter_upwards [ae_forall_neverOrthogonal_padSeq_pi_stdGaussian (Nat.ne_zero_of_lt hn),
    ae_exists_mem_orthogonal_padSeq_ne_zero_pi_stdGaussian hn] with b hb hb'
  exact ae_gaussianExtension_hiddenClassLaw_neverOrthogonal_eq hb hb'

end Sequence

end ProbabilityTheory
