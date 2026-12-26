/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import LMLExplore.Analysis.Calculus.BumpFunction.Normed
import LMLExplore.MeasureTheory.Covering.Besicovitch
import LMLExplore.Probability.Process.EmpiricalMeasure
import LMLExplore.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Laws with smooth densities on small sets, whose products converge on countably many sets

Let `Q` be a probability measure on a finite-dimensional real normed space `E` of positive
dimension, with a density with respect to a Haar measure `μ`. Let `A i` be countably many measurable
sets of tuples of points of `E`, where the length of the tuples may depend on `i`. This file
constructs laws `P N`, `N ∈ ℕ`, with densities `C^∞` of compact support, such that
* all the laws `P N` are carried by one open set `O` with `Q O < ε`, for an `ε > 0` given in
  advance;
* for every `i`, the mass of `A i` under the product of copies of `P N` tends to its mass under the
  product of copies of `Q`.

So the sets `A i` do not separate `Q` from the laws `P N`, while the set `O` does, for one
observation. The open set `O` depends on the sets `A i`.

## Main statements

* `ProbabilityTheory.exists_seq_contDiff_tendsto_measure_pi_withDensity`: the existence of the laws
  `P N`, with densities whose supports are in any given open set that carries `Q`.

## Implementation notes

Let `x` be an i.i.d. sample of law `Q`. The powers of the empirical measures of its first terms have
the right limits on the sets `A i` almost surely, by the strong law of large numbers for
V-statistics (`TauCeti.Probability.ae_tendsto_measureReal_pi_empiricalMeasure`), and the empirical
measures are carried by the countable set of the terms of `x`, which is `Q`-null. The law `P N` is
the average of laws with smooth densities on small balls around the first `N + 1` terms. Almost
surely, every tuple of distinct terms of `x` that is in `A i` is a density point of `A i`, so the
products of the laws on these balls give a small mass to the complement of `A i` if the balls are
small enough (`MeasureTheory.ae_tendsto_measure_pi_compl_of_le_smul_cond`), and the powers of `P N`
are compared to those of the empirical measure with
`TauCeti.Probability.liminf_pi_empiricalMeasureOfFintype_le_liminf_pi_sum_smul`. The radii are
chosen for the first `N` sets at the step `N`.

The statement is adapted from the proof of
`exists_countable_smooth_null_forall_blockCellRate_eq_zero` in
`EValuesResearch/Results/ExplicitEProcesses/Blocks.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, which is for the uniform law on `[0, 1]` and the cells of finite partitions, and is a
part of [EVR26, Note 71, Proposition 4].

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti.Probability
open scoped ContDiff ENNReal Topology

namespace ProbabilityTheory

/-! ### Smooth laws on small balls -/

/-- The bump function of center `c` and radii `1 / (2 (r + 1))` and `1 / (r + 1)`. -/
private noncomputable def smallBump {E : Type*} (c : E) (r : ℕ) : ContDiffBump c where
  rIn := ((r : ℝ) + 1)⁻¹ / 2
  rOut := ((r : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The outer radius of `smallBump c r` tends to `0` as `r` tends to infinity. -/
private lemma tendsto_rOut_smallBump {E : Type*} (c : E) :
    Tendsto (fun r ↦ (smallBump c r).rOut) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨by
    simpa [smallBump] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
    .of_forall fun r ↦ (smallBump c r).rOut_pos⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ Q : Measure E} {κ : Type*} {ι : κ → Type*} [∀ i, Fintype (ι i)]
  {A : ∀ i, Set (ι i → E)}

/-- The law with the smooth density `(smallBump c r).normed μ` with respect to `μ`. -/
private noncomputable def bumpLaw (μ : Measure E) (c : E) (r : ℕ) : Measure E :=
  μ.withDensity fun z ↦ ENNReal.ofReal ((smallBump c r).normed μ z)

/-- The average of the densities of the smooth laws around the first `N + 1` terms of a sequence
`x`, on balls whose radius depends on `N` through `r`. -/
private noncomputable def smoothDensity (μ : Measure E) (x : ℕ → E) (r : ℕ → ℕ) (N : ℕ) (z : E) :
    ℝ :=
  ∑ j : Fin (N + 1), ((N : ℝ) + 1)⁻¹ * (smallBump (x j) (r N)).normed μ z

/-- **One radius for each step.** Let `x j` be points of an open set `O` and `A i` countably many
sets of tuples such that, for every tuple of distinct terms of `x` in `A i`, the products of the
smooth laws around its points give to the complement of `A i` a mass that tends to `0` with the
radius. There are radii, indexed by `r N`, such that the balls around the first `N + 1` points are
in `O` and that, for every `i` and `N` large enough, this mass is at most `1 / N` for all the tuples
of distinct terms among the first `N + 1` that are in `A i`. -/
private lemma exists_radius [Countable κ] {x : ℕ → E} {O : Set E} (hO : IsOpen O)
    (hxO : ∀ j, x j ∈ O)
    (hx : ∀ i (e : ι i → ℕ), Function.Injective e → x ∘ e ∈ A i →
      Tendsto (fun r ↦ Measure.pi (fun l ↦ bumpLaw μ (x (e l)) r) (A i)ᶜ) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, (∀ N (j : Fin (N + 1)), closedBall (x j) (smallBump (x j) (r N)).rOut ⊆ O) ∧
      ∀ i, ∀ᶠ N : ℕ in atTop, ∀ e : ι i → Fin (N + 1), Function.Injective e →
        (fun j : Fin (N + 1) ↦ x j) ∘ e ∈ A i →
          Measure.pi (fun l ↦ bumpLaw μ (x (e l)) (r N)) (A i)ᶜ ≤ (N : ℝ≥0∞)⁻¹ := by
  have := Encodable.ofCountable κ
  have h1 (N : ℕ) : ∀ᶠ r in atTop, ∀ j : Fin (N + 1),
      closedBall (x j) (smallBump (x j) r).rOut ⊆ O :=
    eventually_all.2 fun j ↦ ((tendsto_rOut_smallBump (x j)).mono_right nhdsWithin_le_nhds)
      |>.eventually (eventually_closedBall_subset (hO.mem_nhds (hxO j)))
  have h2 (N : ℕ) : ∀ᶠ r in atTop, ∀ i ∈ {i : κ | Encodable.encode i ≤ N},
      ∀ e : ι i → Fin (N + 1), Function.Injective e →
        (fun j : Fin (N + 1) ↦ x j) ∘ e ∈ A i →
          Measure.pi (fun l ↦ bumpLaw μ (x (e l)) r) (A i)ᶜ ≤ (N : ℝ≥0∞)⁻¹ := by
    refine (eventually_all_finite ((finite_le_nat N).preimage
      Encodable.encode_injective.injOn)).2 fun i _ ↦ eventually_all.2 fun e ↦ ?_
    simp only [eventually_imp_distrib_left]
    exact fun he heA ↦ (hx i _ (Fin.val_injective.comp he) heA).eventually_le_const (by simp)
  choose r hr using fun N ↦ ((h1 N).and (h2 N)).exists
  exact ⟨r, fun N ↦ (hr N).1, fun i ↦
    (eventually_ge_atTop (Encodable.encode i)).mono fun N hN ↦ (hr N).2 i hN⟩

variable [BorelSpace E]

/-- The law of density `smoothDensity μ x r N` is the average of the laws around the first `N + 1`
terms of `x`. -/
private lemma withDensity_smoothDensity (x : ℕ → E) (r : ℕ → ℕ) (N : ℕ) :
    μ.withDensity (fun z ↦ ENNReal.ofReal (smoothDensity μ x r N z)) =
      ∑ j : Fin (N + 1), (Fintype.card (Fin (N + 1)) : ℝ≥0∞)⁻¹ • bumpLaw μ (x j) (r N) := by
  have hw : ENNReal.ofReal ((N : ℝ) + 1)⁻¹ = (Fintype.card (Fin (N + 1)) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), Fintype.card_fin]
    norm_cast
  have hm (j : Fin (N + 1)) :
      Measurable fun z ↦ ENNReal.ofReal ((smallBump (x j) (r N)).normed μ z) :=
    (smallBump (x j) (r N)).continuous_normed.measurable.ennreal_ofReal
  have hsum : (fun z ↦ ENNReal.ofReal (smoothDensity μ x r N z)) =
      ∑' j : Fin (N + 1), (Fintype.card (Fin (N + 1)) : ℝ≥0∞)⁻¹ •
        fun z ↦ ENNReal.ofReal ((smallBump (x j) (r N)).normed μ z) := by
    ext z
    have h0 (j : Fin (N + 1)) := (smallBump (x j) (r N)).nonneg_normed (μ := μ) z
    simp only [smoothDensity, tsum_fintype, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hw]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (by positivity) (h0 j)]
    exact Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_mul (by positivity)
  rw [hsum, withDensity_tsum fun j ↦ (hm j).const_smul _, Measure.sum_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ withDensity_smul _ (hm j)

variable [μ.IsAddHaarMeasure]

private instance (c : E) (r : ℕ) : IsProbabilityMeasure (bumpLaw μ c r) :=
  (smallBump c r).isProbabilityMeasure_withDensity_normed μ

/-- The law `bumpLaw μ c r` is at most `2 ^ d` times the uniform law on its ball, with `d` the
dimension of the space. -/
private lemma bumpLaw_le_smul_cond (c : E) (r : ℕ) :
    bumpLaw μ c r ≤ ENNReal.ofReal (2 ^ finrank ℝ E) • μ[|closedBall c ((r : ℝ) + 1)⁻¹] :=
  (smallBump c r).withDensity_normed_le_smul_cond μ (K := 2) (mul_div_cancel₀ _ two_ne_zero).ge

/-- The density `smoothDensity μ x r N` is the density of a probability measure. -/
private lemma isProbabilityMeasure_withDensity_smoothDensity (x : ℕ → E) (r : ℕ → ℕ) (N : ℕ) :
    IsProbabilityMeasure (μ.withDensity fun z ↦ ENNReal.ofReal (smoothDensity μ x r N z)) := by
  refine ⟨?_⟩
  rw [withDensity_smoothDensity]
  simp [ENNReal.mul_inv_cancel]

/-- The support of `smoothDensity μ x r N` is in the union of the balls around the first `N + 1`
terms of `x`. -/
private lemma tsupport_smoothDensity_subset (x : ℕ → E) (r : ℕ → ℕ) (N : ℕ) :
    tsupport (smoothDensity μ x r N) ⊆
      ⋃ j : Fin (N + 1), closedBall (x j) (smallBump (x j) (r N)).rOut := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall)
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hz)
  refine mem_iUnion.2 ⟨j, ?_⟩
  rw [← (smallBump (x j) (r N)).tsupport_normed_eq (μ := μ)]
  exact subset_tsupport _ (right_ne_zero_of_mul hj)

/-! ### The sample and the theorem -/

/-- There is a sequence `x` of points of a set that carries `Q ≪ μ` such that, for countably many
measurable sets `A i` of tuples, the powers of the empirical measures of its first terms converge on
`A i` to those of `Q`, and the products of the smooth laws around the points of a tuple of distinct
terms of `x` that is in `A i` give to the complement of `A i` a mass that tends to `0`. -/
private lemma exists_sample [Countable κ] [IsProbabilityMeasure Q] (hQμ : Q ≪ μ) {U : Set E}
    (hQU : Q Uᶜ = 0) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ x : ℕ → E, (∀ j, x j ∈ U) ∧
      (∀ i, Tendsto (fun N ↦ Measure.pi (fun _ ↦ (empiricalMeasure x N : Measure E)) (A i)) atTop
        (𝓝 (Measure.pi (fun _ ↦ Q) (A i)))) ∧
      ∀ i (e : ι i → ℕ), Function.Injective e → x ∘ e ∈ A i →
        Tendsto (fun r ↦ Measure.pi (fun l ↦ bumpLaw μ (x (e l)) r) (A i)ᶜ) atTop (𝓝 0) := by
  have h1 : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ j, x j ∈ U :=
    Measure.ae_forall_apply_infinitePi _ fun _ ↦ hQU
  have h2 : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ i, Tendsto (fun N ↦
      (Measure.pi (fun _ ↦ (empiricalMeasure x N : Measure E))).real (A i)) atTop
        (𝓝 ((Measure.pi (fun _ ↦ Q)).real (A i))) :=
    ae_all_iff.2 fun i ↦ ae_tendsto_measureReal_pi_empiricalMeasure
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
      (hasLaw_eval_infinitePi fun _ ↦ Q) (hA i)
  have h3 : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ i (e : ι i → ℕ),
      Function.Injective e → x ∘ e ∈ A i →
        Tendsto (fun r ↦ Measure.pi (fun l ↦ bumpLaw μ (x (e l)) r) (A i)ᶜ) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun e ↦ ae_all_iff.2 fun he ↦ ?_
    -- the law of a tuple of distinct terms is absolutely continuous with respect to a power of `μ`
    have hmap : (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun x l ↦ x (e l)) ≪
        Measure.pi fun _ : ι i ↦ μ := by
      rw [Measure.map_infinitePi_infinitePi_of_inj he, Measure.infinitePi_eq_pi]
      exact Measure.AbsolutelyContinuous.pi fun _ ↦ hQμ
    exact ae_of_ae_map (Measurable.of_eval fun l ↦ measurable_pi_apply (e l)).aemeasurable
      (hmap.ae_le (ae_tendsto_measure_pi_compl_of_le_smul_cond (tendsto_rOut_smallBump (0 : E))
        ENNReal.ofReal_ne_top bumpLaw_le_smul_cond (hA i)))
  obtain ⟨x, hxU, hx2, hx3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨x, hxU, fun i ↦ (ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)).1 (hx2 i),
    hx3⟩

variable (μ) in
/-- **Smooth laws on a small open set, whose products converge on countably many sets.** On a
finite-dimensional real normed space of positive dimension, let `Q` be a probability measure
absolutely continuous with respect to a Haar measure `μ`, `U` an open set with `Q Uᶜ = 0`, and `A i`
countably many measurable sets of tuples, indexed by finite types that may depend on `i`. For every
`ε > 0`, there are probability measures `P N`, `N ∈ ℕ`, with densities with respect to `μ` that are
`C^∞` of compact support, such that all the supports are in one open set `O ⊆ U` with `Q O < ε`,
and such that, for every `i`, the mass of `A i` under the product of copies of `P N` tends to its
mass under the product of copies of `Q`. -/
theorem exists_seq_contDiff_tendsto_measure_pi_withDensity [Nontrivial E] [Countable κ]
    [IsProbabilityMeasure Q] (hQμ : Q ≪ μ) {U : Set E} (hU : IsOpen U) (hQU : Q Uᶜ = 0)
    (hA : ∀ i, MeasurableSet (A i)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ p : ℕ → E → ℝ,
      (∀ N, ContDiff ℝ ∞ (p N) ∧ HasCompactSupport (p N) ∧ 0 ≤ p N ∧
        IsProbabilityMeasure (μ.withDensity fun z ↦ ENNReal.ofReal (p N z))) ∧
      (∃ O ⊆ U, IsOpen O ∧ Q O < ε ∧ ∀ N, tsupport (p N) ⊆ O) ∧
      ∀ i, Tendsto (fun N ↦ Measure.pi (fun _ ↦ μ.withDensity fun z ↦ ENNReal.ofReal (p N z)) (A i))
        atTop (𝓝 (Measure.pi (fun _ ↦ Q) (A i))) := by
  -- the sets `A i` and their complements
  set B : ∀ q : κ × Bool, Set (ι q.1 → E) := fun q ↦ if q.2 then A q.1 else (A q.1)ᶜ
  have hB (q : κ × Bool) : MeasurableSet (B q) := by
    rcases q with ⟨i, _ | _⟩
    · exact (hA i).compl
    · exact hA i
  obtain ⟨x, hxU, hx, hxB⟩ := exists_sample hQμ hQU hB
  -- an open set of small measure that contains the terms of `x`, and the radii of the balls
  have : NullSingletonClass Q := ⟨fun x ↦ hQμ (measure_singleton x)⟩
  obtain ⟨V, hxV, hV, hQV⟩ := (range x).exists_isOpen_lt_of_lt (μ := Q) ε
    (by rw [(countable_range x).measure_zero]; exact pos_iff_ne_zero.2 hε)
  obtain ⟨r, hrO, hr⟩ := exists_radius (hU.inter hV)
    (fun j ↦ ⟨hxU j, hxV (mem_range_self j)⟩) hxB
  have hprob := isProbabilityMeasure_withDensity_smoothDensity (μ := μ) x r
  refine ⟨smoothDensity μ x r, fun N ↦ ⟨?_, ?_, ?_, hprob N⟩, ⟨U ∩ V, inter_subset_left,
    hU.inter hV, (measure_mono inter_subset_right).trans_lt hQV, fun N ↦
      (tsupport_smoothDensity_subset x r N).trans (iUnion_subset (hrO N))⟩, fun i ↦ ?_⟩
  · exact ContDiff.sum fun j _ ↦ contDiff_const.mul (smallBump (x j) (r N)).contDiff_normed
  · exact (isCompact_iUnion fun _ ↦ isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_smoothDensity_subset x r N)
  · exact fun z ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by positivity) ((smallBump (x j) (r N)).nonneg_normed z)
  · -- the masses of `A i` and of its complement are asymptotically at least those under `Q`
    have key (q : κ × Bool) : Measure.pi (fun _ ↦ Q) (B q) ≤ liminf (fun N ↦ Measure.pi
        (fun _ ↦ μ.withDensity fun z ↦ ENNReal.ofReal (smoothDensity μ x r N z)) (B q)) atTop := by
      rw [← (hx q).liminf_eq]
      simp only [withDensity_smoothDensity, empiricalMeasure_eq_empiricalMeasureOfFintype]
      exact liminf_pi_empiricalMeasureOfFintype_le_liminf_pi_sum_smul
        (by simpa using tendsto_add_atTop_nat 1) _ (hB q) ENNReal.tendsto_inv_nat_nhds_zero (hr q)
    exact tendsto_of_le_liminf_of_limsup_le (key (i, true))
      (limsup_measure_le_of_le_liminf_measure_compl (hA i) (key (i, false)))

end ProbabilityTheory
