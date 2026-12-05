/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.PowerOne.BlockHull
public import LMLExplore.MeasureTheory.Measure.TotalVariation.SetFunction
public import Mathlib.Probability.ProductMeasure
import LMLExplore.EValues.PowerOne.FiniteBlock
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion

/-!
# The fixed-block minimax identity

Observations are i.i.d. on a measurable space `𝓧`, under a null `S₁` of probability measures, and
`𝒜` is a set of probability measures, the alternatives. A test of `n` observations is a measurable
function `φ` on `Fin n → 𝓧` with values in `[0, 1]`; its uniform gap is
`⨅ Q ∈ 𝒜, ∫⁻ φ ∂Q ^ n - ⨆ P ∈ S₁, ∫⁻ φ ∂P ^ n`, by how much its smallest power against `𝒜` exceeds
its size. The block hulls `blockHull S₁ n` and `blockHull 𝒜 n` are the closures of the convex hulls
of the laws `P ^ n` and `Q ^ n` among the set functions on `Fin n → 𝓧`, for the convergence on
every set (`EValues/PowerOne/BlockHull.lean`).

The **fixed-block minimax identity** [Ram26, Proposition 3.8]: for a nonempty null and nonempty
alternatives, the best uniform gap of a test of `n` observations is the total-variation distance
`tvDistSets (blockHull S₁ n) (blockHull 𝒜 n)` between the two block hulls, and this distance is
attained by a pair of members of the hulls.

Two consequences follow:

* some test of `n` observations separates `𝒬` uniformly from the null, with a level `q` and a
  margin `δ > 0`, exactly when the two block hulls are at a positive distance
  [Ram26, Proposition 3.10, (i) ⇔ (ii)];
* level-`α` sequential tests of power one against every alternative of `𝒬` exist for every
  `α ≠ 0` exactly when the probability measures of `𝒬` form a countable union of classes `𝒜 m` whose
  block hulls, for some block length `n m` each, are at a positive distance from the block hull of
  the null [Ram26, Corollary 3.9].

## Main statements

* `ProbabilityTheory.iSup_testGap_eq_tvDistSets_blockHull`: the fixed-block minimax identity,
  with the attainment of the distance [Ram26, Proposition 3.8].
* `ProbabilityTheory.exists_add_le_integral_iff_tvDistSets_blockHull_pos`: a uniformly separating
  test of `n` observations exists exactly when the block hulls are at a positive distance
  [Ram26, Proposition 3.10, (i) ⇔ (ii)].
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_iff_exists_tvDistSets_blockHull_pos`:
  the geometric characterization of power-one sequential testing [Ram26, Corollary 3.9].

## Implementation notes

The best gap is at most the distance (weak duality) because the levels `{j < k φ}`, `j < k`, of a
test `φ` are finitely many events: their total probability is within `1` of `k ∫⁻ φ`, under every
law `P ^ n` (`MeasureTheory.mul_lintegral_le_sum_measure_lt`,
`MeasureTheory.sum_measure_lt_le_mul_lintegral_add`), and these bounds pass to the block hulls. For
the converse, the block hulls are compact by Tychonoff's theorem, and the finite intersection
property reduces the attainment to finitely many events `A i` at a time. On the real values
`i ↦ (P ^ n (A i)).toReal`, Sion's minimax theorem (`Sion.exists_isSaddlePointOn`) applied to the
payoff `∑ i, l i * (ν (A i) - μ (A i))`, on the product of the closed convex hulls of these values
and on the simplex of the weights `l`, gives a pair whose differences on every `A i` are at most the
gap of the test `∑ i, l i 𝟙_{A i}`; the pair is lifted back to the block hulls
(`ProbabilityTheory.closure_convexHull_subset_image_blockHull`).

[Ram26, Corollary 3.9] asks for nonempty classes and block lengths `n m ≥ 1`. Here a class may be
empty, its block hull then being at distance `∞`, so that no alternative is needed; and when the
null and a class are nonempty, a positive distance already forces `n m ≥ 1`, since the laws of a
block of no observation all coincide. The direct implication goes through the events of condition
5 of [Ram26, Theorem 3.1] (`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae`), the
converse through its tests of condition 6. [Ram26, Proposition 3.10] states condition (i) as
`⨆ P ∈ S₁, ∫ φ ∂P ^ n < ⨅ Q ∈ 𝒬, ∫ φ ∂Q ^ n`; the level `q` and the margin `δ` say the same without
asking the null and the alternatives to be nonempty.

The statements and proofs are adapted from `Ram2026/Proposition3_8.lean`,
`Ram2026/Proposition3_10.lean` and `Ram2026/Corollary3_9.lean` (commit `b6ae991`) in the paper
project `RemyDegenne/Ramdas2026Complete`, where the hulls are taken among the functionals on the
bounded measurable functions; here they are taken among the set functions.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒜 𝒬 : Set (Measure 𝓧)} {n : ℕ}

/-! ### Weak duality -/

/-- **Weak duality** [Ram26, proof of Proposition 3.8]: the uniform gap of a test of `n`
observations is at most the distance between the block hulls of the null and of the
alternatives. -/
private lemma iInf_lintegral_sub_iSup_lintegral_le_tvDistSets
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {φ : (Fin n → 𝓧) → ℝ≥0∞} (hφ : Measurable φ)
    (hφ1 : φ ≤ 1) :
    (⨅ Q ∈ 𝒜, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q) -
        (⨆ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P) ≤
      tvDistSets (blockHull S₁ n) (blockHull 𝒜 n) := by
  refine le_tvDistSets_iff.2 fun μ hμ ν hν ↦ tsub_le_iff_right.2 ?_
  set a := ⨅ Q ∈ 𝒜, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q
  set b := ⨆ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P
  set D := tvDistSets {μ} {ν} with hD_def
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := ε) (by simpa using hε.ne')
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by
    rintro h
    simp [h] at hk
  -- the levels `{j < k φ}` of the test, `j < k`
  set A : ℕ → Set (Fin n → 𝓧) := fun j ↦ {x | (j : ℝ≥0∞) < k * φ x}
  have hν' : k * a ≤ ∑ j ∈ Finset.range k, ν (A j) :=
    le_sum_apply_of_mem_blockHull _ A (fun Q hQ ↦ (mul_le_mul_of_nonneg_left (iInf₂_le Q hQ)
      zero_le).trans (mul_lintegral_le_sum_measure_lt hφ.aemeasurable hφ1 k)) hν
  have hμ' : ∑ j ∈ Finset.range k, μ (A j) ≤ k * b + 1 := by
    refine sum_apply_le_of_mem_blockHull _ A (fun P hP ↦ ?_) hμ
    have := hS₁ P hP
    refine (sum_measure_lt_le_mul_lintegral_add hφ.aemeasurable k).trans ?_
    rw [measure_univ]
    gcongr
    exact le_iSup₂ (f := fun P _ ↦ ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P) P hP
  have hD (j : ℕ) : ν (A j) ≤ D + μ (A j) := by
    refine le_tsub_add.trans (add_le_add_left ?_ _)
    rw [hD_def, tvDistSets_singleton_singleton]
    exact le_iSup₂ (f := fun s (_ : MeasurableSet s) ↦ ν s - μ s) (A j)
      (measurableSet_lt measurable_const (hφ.const_mul _))
  refine (ENNReal.mul_le_mul_iff_right hk0 (ENNReal.natCast_ne_top k)).1 ?_
  calc k * a ≤ ∑ j ∈ Finset.range k, (D + μ (A j)) := hν'.trans (Finset.sum_le_sum fun j _ ↦ hD j)
    _ = k * D + ∑ j ∈ Finset.range k, μ (A j) := by simp [Finset.sum_add_distrib]
    _ ≤ k * D + (k * b + k * ε) := by
      gcongr
      refine hμ'.trans ?_
      gcongr
      exact (ENNReal.mul_inv_cancel hk0 (ENNReal.natCast_ne_top k)).symm.trans_le
        (mul_le_mul_of_nonneg_left hk.le zero_le)
    _ = k * (D + b + ε) := by ring

/-! ### Attainment of the distance -/

/-- The closed convex hull of the real values of the laws `P ^ n`, `P ∈ S`, on finitely many sets is
compact, for a set `S` of probability measures. -/
private lemma isCompact_closure_convexHull_toReal {S : Set (Measure 𝓧)}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {ι : Type*} (A : ι → Set (Fin n → 𝓧)) :
    IsCompact (closure (convexHull ℝ
      ((fun P i ↦ (Measure.pi (fun _ : Fin n ↦ P) (A i)).toReal) '' S))) := by
  have hsub : (fun P i ↦ (Measure.pi (fun _ : Fin n ↦ P) (A i)).toReal) '' S ⊆
      univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
    rintro _ ⟨P, hP, rfl⟩ i -
    have := hS P hP
    exact ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min hsub (convex_pi fun _ _ ↦ convex_Icc _ _))
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc))

/-- The test `∑ i, l i 𝟙_{A i}` of nonnegative weights `l` of sum one: if its real gap between every
pair of a null law and an alternative is at least `d`, then `d` is at most the best uniform gap of
a test. -/
private lemma ofReal_le_iSup_of_le_sum (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒜 : ∀ Q ∈ 𝒜, IsProbabilityMeasure Q) (hS₁_ne : S₁.Nonempty) {ι : Type*} [Fintype ι]
    {A : ι → Set (Fin n → 𝓧)} (hA : ∀ i, MeasurableSet (A i)) {l : ι → ℝ}
    (hl : (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1) {d : ℝ}
    (hd : ∀ P ∈ S₁, ∀ Q ∈ 𝒜, d ≤ ∑ i, l i * ((Measure.pi (fun _ : Fin n ↦ Q) (A i)).toReal -
      (Measure.pi (fun _ : Fin n ↦ P) (A i)).toReal)) :
    ENNReal.ofReal d ≤ ⨆ (φ : (Fin n → 𝓧) → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
      ((⨅ Q ∈ 𝒜, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q) -
        ⨆ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P) := by
  rcases le_or_gt d 0 with hd0 | hd0
  · simp [ENNReal.ofReal_of_nonpos hd0]
  obtain ⟨P₀, hP₀⟩ := hS₁_ne
  set ψ : (Fin n → 𝓧) → ℝ≥0∞ := fun x ↦ ∑ i, ENNReal.ofReal (l i) * (A i).indicator 1 x
  have hψm : Measurable ψ :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_one.indicator (hA i)).const_mul _
  have hψ1 : ψ ≤ 1 := fun x ↦ calc
    ψ x ≤ ∑ i, ENNReal.ofReal (l i) := Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_right zero_le (by by_cases hx : x ∈ A i <;> simp [hx])
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hl.1 i, hl.2, ENNReal.ofReal_one]
  -- the integral of the test is the weighted sum of the real values
  have hint (R : Measure 𝓧) [IsProbabilityMeasure R] : ∫⁻ x, ψ x ∂Measure.pi (fun _ : Fin n ↦ R) =
      ENNReal.ofReal (∑ i, l i * (Measure.pi (fun _ : Fin n ↦ R) (A i)).toReal) := by
    rw [lintegral_finsetSum _ fun i _ ↦ (measurable_one.indicator (hA i)).const_mul _,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hl.1 i) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hA i)), lintegral_indicator_one (hA i),
      ENNReal.ofReal_mul (hl.1 i), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hb : (⨆ P ∈ S₁, ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun P hP ↦
      (lintegral_mono hψ1).trans (by have := hS₁ P hP; simp))
  have hPQ : ∀ P ∈ S₁, ∀ Q ∈ 𝒜, ENNReal.ofReal d + ∫⁻ x, ψ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      ∫⁻ x, ψ x ∂Measure.pi (fun _ : Fin n ↦ Q) := fun P hP Q hQ ↦ by
    have := hS₁ P hP
    have := h𝒜 Q hQ
    rw [hint, hint, ← ENNReal.ofReal_add hd0.le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hl.1 i) ENNReal.toReal_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hd P hP Q hQ
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith
  refine le_trans ?_ (le_iSup₂_of_le ψ hψm (le_iSup_of_le hψ1 le_rfl))
  refine ENNReal.le_sub_of_add_le_left hb (le_iInf₂ fun Q hQ ↦ ?_)
  calc (⨆ P ∈ S₁, ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ P) + ENNReal.ofReal d
      ≤ (∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ Q) - ENNReal.ofReal d + ENNReal.ofReal d := by
        gcongr
        exact iSup₂_le fun P hP ↦ ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top
          (hPQ P hP Q hQ)
    _ = ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ Q :=
        tsub_add_cancel_of_le (le_self_add.trans (hPQ P₀ hP₀ Q hQ))

/-- **Sion's minimax theorem on finitely many events** [Ram26, proof of Proposition 3.8]. For
finitely many sets `A i`, with real values `T R = (i ↦ (R ^ n (A i)).toReal)`, some pair `z` of the
closed convex hulls of the values `T P`, `P ∈ S₁`, and `T Q`, `Q ∈ 𝒜`, and some nonnegative weights
`l` of sum one have `z.2 i - z.1 i ≤ ∑ j, l j * (T Q j - T P j)` for every `i`, `P ∈ S₁` and
`Q ∈ 𝒜`. -/
private lemma exists_mem_closure_convexHull_le_sum (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒜 : ∀ Q ∈ 𝒜, IsProbabilityMeasure Q) (hS₁_ne : S₁.Nonempty) (h𝒜_ne : 𝒜.Nonempty)
    {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → Set (Fin n → 𝓧)) :
    ∃ z ∈ closure (convexHull ℝ
        ((fun R i ↦ (Measure.pi (fun _ : Fin n ↦ R) (A i)).toReal) '' S₁)) ×ˢ
      closure (convexHull ℝ ((fun R i ↦ (Measure.pi (fun _ : Fin n ↦ R) (A i)).toReal) '' 𝒜)),
    ∃ l : ι → ℝ, ((∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1) ∧ ∀ P ∈ S₁, ∀ Q ∈ 𝒜, ∀ i,
      z.2 i - z.1 i ≤ ∑ j, l j * ((Measure.pi (fun _ : Fin n ↦ Q) (A j)).toReal -
        (Measure.pi (fun _ : Fin n ↦ P) (A j)).toReal) := by
  classical
  obtain ⟨P₀, hP₀⟩ := hS₁_ne
  obtain ⟨Q₀, hQ₀⟩ := h𝒜_ne
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set T : Measure 𝓧 → ι → ℝ := fun R i ↦ (Measure.pi (fun _ : Fin n ↦ R) (A i)).toReal
  set X := closure (convexHull ℝ (T '' S₁)) ×ˢ closure (convexHull ℝ (T '' 𝒜))
  have hTX : ∀ P ∈ S₁, ∀ Q ∈ 𝒜, (T P, T Q) ∈ X := fun P hP Q hQ ↦
    ⟨subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hP)),
      subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hQ))⟩
  have hXc : Convex ℝ X := (convex_convexHull ℝ _).closure.prod (convex_convexHull ℝ _).closure
  -- the simplex of the weights, the convex hull of the basis vectors
  set Y := convexHull ℝ (range fun i : ι ↦ (Pi.single i 1 : ι → ℝ))
  have hsingle (i : ι) : Pi.single i 1 ∈ Y := subset_convexHull ℝ _ (mem_range_self i)
  have hYw : Y ⊆ {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} := by
    refine convexHull_min ?_ fun l hl m hm a b ha hb hab ↦ ⟨fun i ↦ add_nonneg
      (mul_nonneg ha (hl.1 i)) (mul_nonneg hb (hm.1 i)), ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hl.2, hm.2, hab]
  -- the payoff `∑ i, l i * (z.2 i - z.1 i)` is linear in each variable
  set Φ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ := fun z l ↦ ∑ i, l i * (z.2 i - z.1 i)
  have hlinx (l : ι → ℝ) : ∃ L : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ, ⇑L = fun z ↦ Φ z l :=
    ⟨∑ i, l i • ((LinearMap.proj i).comp (LinearMap.snd ℝ _ _) -
      (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)), by ext z; simp [Φ]⟩
  have hlinl (z : (ι → ℝ) × (ι → ℝ)) : ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, ⇑L = fun l ↦ Φ z l :=
    ⟨∑ i, (z.2 i - z.1 i) • LinearMap.proj i, by ext l; simp [Φ, mul_comm]⟩
  obtain ⟨z, hz, l, hl, hsad⟩ := Sion.exists_isSaddlePointOn (f := Φ) ⟨_, hTX P₀ hP₀ Q₀ hQ₀⟩ hXc
    ((isCompact_closure_convexHull_toReal hS₁ A).prod (isCompact_closure_convexHull_toReal h𝒜 A))
    (fun l _ ↦ (by fun_prop : Continuous fun z ↦ Φ z l).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun l _ ↦ by
      obtain ⟨L, hL⟩ := hlinx l
      rw [← hL]
      exact (L.convexOn hXc).quasiconvexOn)
    (convex_convexHull ℝ _) ⟨_, hsingle i₀⟩ ((finite_range _).isCompact_convexHull (𝕜 := ℝ))
    (fun z _ ↦ (by fun_prop : Continuous fun l ↦ Φ z l).upperSemicontinuous.upperSemicontinuousOn _)
    (fun z _ ↦ by
      obtain ⟨L, hL⟩ := hlinl z
      rw [← hL]
      exact (L.concaveOn (convex_convexHull ℝ _)).quasiconcaveOn)
  -- the saddle point inequality at the basis vector of `i` and at `(T P, T Q)`
  exact ⟨z, hz, l, hYw hl, fun P hP Q hQ i ↦ by
    simpa [Φ, Pi.single_apply] using hsad _ (hTX P hP Q hQ) _ (hsingle i)⟩

/-- **The finite step of the attainment** [Ram26, proof of Proposition 3.8]: for finitely many
measurable sets `A i`, a member `μ` of the block hull of the null and a member `ν` of the block hull
of the alternatives have `ν (A i) ≤ μ (A i) + G` for every `i`, where `G` is the best uniform gap of
a test. -/
private lemma exists_mem_blockHull_forall_apply_le_add (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒜 : ∀ Q ∈ 𝒜, IsProbabilityMeasure Q) (hS₁_ne : S₁.Nonempty) (h𝒜_ne : 𝒜.Nonempty)
    {ι : Type*} [Finite ι] {A : ι → Set (Fin n → 𝓧)} (hA : ∀ i, MeasurableSet (A i)) :
    ∃ μ ∈ blockHull S₁ n, ∃ ν ∈ blockHull 𝒜 n, ∀ i, ν (A i) ≤ μ (A i) +
      ⨆ (φ : (Fin n → 𝓧) → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
        ((⨅ Q ∈ 𝒜, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q) -
          ⨆ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P) := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨P₀, hP₀⟩ := hS₁_ne
    obtain ⟨Q₀, hQ₀⟩ := h𝒜_ne
    exact ⟨_, coe_pi_mem_blockHull hP₀ n, _, coe_pi_mem_blockHull hQ₀ n, fun i ↦ isEmptyElim i⟩
  -- Step 1: a saddle point of Sion's minimax theorem on the real values on the sets `A i`
  obtain ⟨z, hz, l, hl, hsad⟩ := exists_mem_closure_convexHull_le_sum hS₁ h𝒜 hS₁_ne h𝒜_ne A
  -- Step 2: lift it to the block hulls
  obtain ⟨μ, hμ, hμz⟩ := closure_convexHull_subset_image_blockHull hS₁ A hz.1
  obtain ⟨ν, hν, hνz⟩ := closure_convexHull_subset_image_blockHull h𝒜 A hz.2
  refine ⟨μ, hμ, ν, hν, fun i ↦ ?_⟩
  -- Step 3: the difference on `A i` is at most the gap of the test `∑ j, l j 𝟙_{A j}`
  have hd := ofReal_le_iSup_of_le_sum hS₁ h𝒜 hS₁_ne hA hl fun P hP Q hQ ↦ hsad P hP Q hQ i
  have hval {ρ : Set (Fin n → 𝓧) → ℝ≥0∞} {S : Set (Measure 𝓧)}
      (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hρ : ρ ∈ blockHull S n) :
      ρ (A i) = ENNReal.ofReal (ρ (A i)).toReal :=
    (ENNReal.ofReal_toReal ((apply_le_one_of_mem_blockHull hS hρ _).trans_lt
      ENNReal.one_lt_top).ne).symm
  have hνi : (ν (A i)).toReal = z.2 i := congrFun hνz i
  have hμi : (μ (A i)).toReal = z.1 i := congrFun hμz i
  rw [hval h𝒜 hν, hval hS₁ hμ, hνi, hμi]
  calc ENNReal.ofReal (z.2 i) = ENNReal.ofReal (z.1 i + (z.2 i - z.1 i)) := by
        congr 1
        ring
    _ ≤ ENNReal.ofReal (z.1 i) + ENNReal.ofReal (z.2 i - z.1 i) := ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

/-- **The attainment of the distance** [Ram26, proof of Proposition 3.8]: a member `μ` of the
block hull of the null and a member `ν` of the block hull of the alternatives are at distance at
most the best uniform gap of a test. -/
private lemma exists_mem_blockHull_tvDistSets_le (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒜 : ∀ Q ∈ 𝒜, IsProbabilityMeasure Q) (hS₁_ne : S₁.Nonempty) (h𝒜_ne : 𝒜.Nonempty)
    (n : ℕ) :
    ∃ μ ∈ blockHull S₁ n, ∃ ν ∈ blockHull 𝒜 n, tvDistSets {μ} {ν} ≤
      ⨆ (φ : (Fin n → 𝓧) → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
        ((⨅ Q ∈ 𝒜, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q) -
          ⨆ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P) := by
  set G := ⨆ (φ : (Fin n → 𝓧) → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
    ((⨅ Q ∈ 𝒜, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q) -
      ⨆ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P)
  -- the finite intersection property in the compact product of the block hulls
  obtain ⟨p, hp, hpt⟩ :=
    ((isCompact_blockHull S₁ n).prod (isCompact_blockHull 𝒜 n)).inter_iInter_nonempty
    (fun s : {s : Set (Fin n → 𝓧) // MeasurableSet s} ↦ {p | p.2 s.val ≤ p.1 s.val + G})
    (fun s ↦ isClosed_le ((continuous_apply _).comp continuous_snd)
      (((continuous_apply _).comp continuous_fst).add continuous_const))
    fun u ↦ by
      obtain ⟨μ, hμ, ν, hν, h⟩ := exists_mem_blockHull_forall_apply_le_add hS₁ h𝒜 hS₁_ne h𝒜_ne
        (A := fun s : u ↦ s.val.val) fun s ↦ s.val.property
      exact ⟨(μ, ν), ⟨hμ, hν⟩, mem_iInter₂.2 fun s hs ↦ h ⟨s, hs⟩⟩
  refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
  rw [tvDistSets_singleton_singleton]
  exact iSup₂_le fun s hs ↦ tsub_le_iff_right.2 ((mem_iInter.1 hpt ⟨s, hs⟩).trans_eq (add_comm _ _))

/-! ### The minimax identity and its consequences -/

/-- **The fixed-block minimax identity** [Ram26, Proposition 3.8]. For a nonempty null `S₁` and
nonempty alternatives `𝒜`, both of probability measures, the best uniform gap
`⨅ Q ∈ 𝒜, ∫⁻ φ ∂Q ^ n - ⨆ P ∈ S₁, ∫⁻ φ ∂P ^ n` of a measurable test `φ ≤ 1` of `n` observations is
the total-variation distance between the block hulls of `S₁` and of `𝒜`, and some member of each
block hull attains this distance. -/
theorem iSup_testGap_eq_tvDistSets_blockHull (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒜 : ∀ Q ∈ 𝒜, IsProbabilityMeasure Q) (hS₁_ne : S₁.Nonempty) (h𝒜_ne : 𝒜.Nonempty)
    (n : ℕ) :
    ⨆ (φ : (Fin n → 𝓧) → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
        ((⨅ Q ∈ 𝒜, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ Q) -
          ⨆ P ∈ S₁, ∫⁻ x, φ x ∂Measure.pi fun _ : Fin n ↦ P) =
      tvDistSets (blockHull S₁ n) (blockHull 𝒜 n) ∧
    ∃ μ ∈ blockHull S₁ n, ∃ ν ∈ blockHull 𝒜 n,
      tvDistSets {μ} {ν} = tvDistSets (blockHull S₁ n) (blockHull 𝒜 n) := by
  obtain ⟨μ, hμ, ν, hν, hle⟩ := exists_mem_blockHull_tvDistSets_le hS₁ h𝒜 hS₁_ne h𝒜_ne n
  have hdist := tvDistSets_le hμ hν
  refine ⟨le_antisymm ?_ (hdist.trans hle), μ, hμ, ν, hν, le_antisymm (hle.trans ?_) hdist⟩
  all_goals exact iSup₂_le fun φ hφ ↦ iSup_le fun hφ1 ↦
    iInf_lintegral_sub_iSup_lintegral_le_tvDistSets hS₁ hφ hφ1

/-- A test `φ` of `n` observations with values in `[0, 1]`, with `∫ φ ∂P ^ n ≤ q` for every
`P ∈ S₁` and `q + δ ≤ ∫ φ ∂Q ^ n` for every `Q ∈ 𝒬`: the test `ofReal ∘ φ` has uniform gap at
least `δ`. -/
private lemma ofReal_le_iInf_lintegral_sub_iSup_lintegral (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (hS₁_ne : S₁.Nonempty) {φ : (Fin n → 𝓧) → ℝ}
    {q δ : ℝ} (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hφP : ∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q)
    (hφQ : ∀ Q ∈ 𝒬, q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q)) :
    ENNReal.ofReal δ ≤
      (⨅ Q ∈ 𝒬, ∫⁻ x, ENNReal.ofReal (φ x) ∂Measure.pi fun _ : Fin n ↦ Q) -
        ⨆ P ∈ S₁, ∫⁻ x, ENNReal.ofReal (φ x) ∂Measure.pi fun _ : Fin n ↦ P := by
  have hint (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫⁻ x, ENNReal.ofReal (φ x) ∂Measure.pi (fun _ : Fin n ↦ R) =
        ENNReal.ofReal (∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R)) :=
    (ofReal_integral_eq_lintegral_ofReal (LMLExplore.integrable_of_abs_le hφm
      (fun x ↦ abs_le.2 ⟨by linarith [(hφ x).1], (hφ x).2⟩) _)
      (ae_of_all _ fun x ↦ (hφ x).1)).symm
  obtain ⟨P₀, hP₀⟩ := hS₁_ne
  have hq : 0 ≤ q := by
    have := hS₁ P₀ hP₀
    exact (integral_nonneg fun x ↦ (hφ x).1).trans (hφP P₀ hP₀)
  have hb : (⨆ P ∈ S₁, ∫⁻ x, ENNReal.ofReal (φ x) ∂Measure.pi fun _ : Fin n ↦ P) ≤
      ENNReal.ofReal q := iSup₂_le fun P hP ↦ by
    have := hS₁ P hP
    rw [hint]
    exact ENNReal.ofReal_le_ofReal (hφP P hP)
  refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb) ?_
  calc (⨆ P ∈ S₁, ∫⁻ x, ENNReal.ofReal (φ x) ∂Measure.pi fun _ : Fin n ↦ P) + ENNReal.ofReal δ
      ≤ ENNReal.ofReal q + ENNReal.ofReal δ := by gcongr
    _ ≤ ⨅ Q ∈ 𝒬, ∫⁻ x, ENNReal.ofReal (φ x) ∂Measure.pi fun _ : Fin n ↦ Q := by
        rw [← ENNReal.ofReal_add hq hδ.le]
        refine le_iInf₂ fun Q hQ ↦ ?_
        have := h𝒬 Q hQ
        rw [hint]
        exact ENNReal.ofReal_le_ofReal (hφQ Q hQ)

/-- A measurable test `ψ ≤ 1` of `n` observations with
`⨆ P ∈ S₁, ∫⁻ ψ ∂P ^ n < ⨅ Q ∈ 𝒬, ∫⁻ ψ ∂Q ^ n` gives the real test `toReal ∘ ψ`, with a level `q`
and a margin `δ > 0`. -/
private lemma exists_add_le_integral_of_iSup_lt_iInf (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (h𝒬_ne : 𝒬.Nonempty) {ψ : (Fin n → 𝓧) → ℝ≥0∞}
    (hψm : Measurable ψ) (hψ1 : ψ ≤ 1)
    (hba : (⨆ P ∈ S₁, ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ P) <
      ⨅ Q ∈ 𝒬, ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ Q) :
    ∃ (φ : (Fin n → 𝓧) → ℝ) (q δ : ℝ), Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ 0 < δ ∧
      (∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q) ∧
      ∀ Q ∈ 𝒬, q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  set a := ⨅ Q ∈ 𝒬, ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ Q
  set b := ⨆ P ∈ S₁, ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ P
  have hle (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫⁻ x, ψ x ∂Measure.pi (fun _ : Fin n ↦ R) ≤ 1 :=
    (lintegral_mono hψ1).trans (by simp)
  have hint (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ x, (ψ x).toReal ∂Measure.pi (fun _ : Fin n ↦ R) =
        (∫⁻ x, ψ x ∂Measure.pi (fun _ : Fin n ↦ R)).toReal :=
    integral_toReal hψm.aemeasurable (ae_of_all _ fun x ↦ (hψ1 x).trans_lt ENNReal.one_lt_top)
  obtain ⟨Q₀, hQ₀⟩ := h𝒬_ne
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((iInf₂_le Q₀ hQ₀).trans (have := h𝒬 Q₀ hQ₀; hle Q₀))
  refine ⟨fun x ↦ (ψ x).toReal, b.toReal, (a - b).toReal, hψm.ennreal_toReal,
    fun x ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using hψ1 x)⟩, ENNReal.toReal_pos (tsub_pos_of_lt hba).ne'
      (ne_top_of_le_ne_top ha tsub_le_self), fun P hP ↦ ?_, fun Q hQ ↦ ?_⟩
  · have := hS₁ P hP
    rw [hint]
    exact ENNReal.toReal_mono (hba.trans_le le_top).ne
      (le_iSup₂ (f := fun P _ ↦ ∫⁻ x, ψ x ∂Measure.pi fun _ : Fin n ↦ P) P hP)
  · have := h𝒬 Q hQ
    rw [hint, ← ENNReal.toReal_add (hba.trans_le le_top).ne
      (ne_top_of_le_ne_top ha tsub_le_self), add_tsub_cancel_of_le hba.le]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hle Q)) (iInf₂_le Q hQ)

/-- **Uniform separation by one test** [Ram26, Proposition 3.10, (i) ⇔ (ii)]. For a null `S₁` and
alternatives `𝒬` of probability measures, a measurable test `φ` of `n` observations with values in
`[0, 1]`, a level `q` and a margin `δ > 0` have `∫ φ ∂P ^ n ≤ q` for every `P ∈ S₁` and
`q + δ ≤ ∫ φ ∂Q ^ n` for every `Q ∈ 𝒬` exactly when the block hulls of `S₁` and of `𝒬` are at a
positive total-variation distance. -/
theorem exists_add_le_integral_iff_tvDistSets_blockHull_pos
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h𝒬 : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (n : ℕ) :
    (∃ (φ : (Fin n → 𝓧) → ℝ) (q δ : ℝ), Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ 0 < δ ∧
        (∀ P ∈ S₁, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ q) ∧
        ∀ Q ∈ 𝒬, q + δ ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q)) ↔
      0 < tvDistSets (blockHull S₁ n) (blockHull 𝒬 n) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁_ne
  · -- against the empty null, the constant test `1` separates
    simp only [blockHull_empty, tvDistSets_empty_left, ENNReal.zero_lt_top, iff_true]
    exact ⟨fun _ ↦ 1, 0, 1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, one_pos, by simp,
      fun Q hQ ↦ by have := h𝒬 Q hQ; simp⟩
  rcases 𝒬.eq_empty_or_nonempty with rfl | h𝒬_ne
  · simp only [blockHull_empty, tvDistSets_empty_right, ENNReal.zero_lt_top, iff_true]
    exact ⟨fun _ ↦ 0, 0, 1, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, one_pos, by simp,
      by simp⟩
  rw [← (iSup_testGap_eq_tvDistSets_blockHull hS₁ h𝒬 hS₁_ne h𝒬_ne n).1]
  constructor
  · rintro ⟨φ, q, δ, hφm, hφ, hδ, hφP, hφQ⟩
    exact (ENNReal.ofReal_pos.2 hδ).trans_le
      ((ofReal_le_iInf_lintegral_sub_iSup_lintegral hS₁ h𝒬 hS₁_ne hφm hφ hδ hφP hφQ).trans
        (le_iSup₂_of_le _ hφm.ennreal_ofReal
          (le_iSup_of_le (fun x ↦ ENNReal.ofReal_le_one.2 (hφ x).2) le_rfl)))
  · intro hpos
    obtain ⟨ψ, hψ⟩ := lt_iSup_iff.1 hpos
    obtain ⟨hψm, hψ⟩ := lt_iSup_iff.1 hψ
    obtain ⟨hψ1, hgap⟩ := lt_iSup_iff.1 hψ
    exact exists_add_le_integral_of_iSup_lt_iInf hS₁ h𝒬 h𝒬_ne hψm hψ1 (tsub_pos_iff_lt.1 hgap)

/-- **The geometric characterization of power-one testing** [Ram26, Corollary 3.9]. For a null
`S₁` of probability measures, level-`α` sequential tests with power one against every probability
measure of `𝒬` exist for every `α ≠ 0` exactly when the probability measures of `𝒬` form a
countable union of classes `𝒜 m` whose block hulls, for some block length `n m` each, are at a
positive total-variation distance from the block hull of the null. -/
theorem exists_isLevelStoppingTime_ae_lt_top_iff_exists_tvDistSets_blockHull_pos
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (𝒬 : Set (Measure 𝓧)) :
    (∀ α : ℝ≥0∞, α ≠ 0 →
      ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤) ↔
    ∃ (𝒜 : ℕ → Set (Measure 𝓧)) (n : ℕ → ℕ), {Q ∈ 𝒬 | IsProbabilityMeasure Q} = ⋃ m, 𝒜 m ∧
      ∀ m, 0 < tvDistSets (blockHull S₁ (n m)) (blockHull (𝒜 m) (n m)) := by
  have h := exists_isLevelStoppingTime_ae_lt_top_tfae hS₁ 𝒬
  constructor
  · intro h2
    -- Step 1: the events `B m` of condition 5 of [Ram26, Theorem 3.1]
    have h25 := h.out 2 5
    obtain ⟨n, B, hB, hBQ⟩ := h25.1 h2
    -- Step 2: the class of the alternatives that give `B m` a probability above the rational `r`,
    -- itself above the size of `B m`
    set C : ℕ × ℚ → Set (Measure 𝓧) := fun p ↦ {Q ∈ 𝒬 | IsProbabilityMeasure Q ∧
      (⨆ P ∈ S₁, Measure.pi (fun _ : Fin (n p.1) ↦ P) (B p.1)) < (Real.toNNReal p.2 : ℝ≥0∞) ∧
      (Real.toNNReal p.2 : ℝ≥0∞) < Measure.pi (fun _ : Fin (n p.1) ↦ Q) (B p.1)}
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℚ)
    refine ⟨fun k ↦ C (e k), fun k ↦ n (e k).1, ?_, fun k ↦ ?_⟩
    · rw [he.iUnion_comp C]
      ext Q
      simp only [mem_iUnion]
      refine ⟨fun ⟨hQ, hQp⟩ ↦ ?_, fun ⟨_, hQ, hQp, _⟩ ↦ ⟨hQ, hQp⟩⟩
      obtain ⟨m, hm⟩ := hBQ Q hQ
      obtain ⟨r, -, hr⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hm
      exact ⟨(m, r), hQ, hQp, hr⟩
    -- Step 3: the block hulls of a nonempty class are at distance at least `r - size`
    rcases (C (e k)).eq_empty_or_nonempty with h0 | ⟨Q₀, hQ₀⟩
    · simp [h0]
    refine (tsub_pos_of_lt hQ₀.2.2.1).trans_le (le_tvDistSets_iff.2 fun μ hμ ν hν ↦ ?_)
    rw [tvDistSets_singleton_singleton]
    refine le_trans ?_ (le_iSup₂ (f := fun s (_ : MeasurableSet s) ↦ ν s - μ s) _ (hB (e k).1))
    exact tsub_le_tsub (le_apply_of_mem_blockHull (S := C (e k)) _ (fun Q hQ ↦ hQ.2.2.2.le) hν)
      (apply_le_of_mem_blockHull (S := S₁) _ (fun P hP ↦ le_iSup₂ (f := fun P _ ↦
        Measure.pi (fun _ : Fin (n (e k).1) ↦ P) (B (e k).1)) P hP) hμ)
  · rintro ⟨𝒜, n, hcover, hpos⟩
    -- each class has a uniformly separating test, which gives condition 6 of [Ram26, Theorem 3.1]
    have h𝒜 (m : ℕ) : ∀ Q ∈ 𝒜 m, IsProbabilityMeasure Q := fun Q hQ ↦
      (hcover.symm.subset (mem_iUnion_of_mem m hQ)).2
    choose φ q δ hφm hφ hδ hφP hφQ using fun m ↦
      (exists_add_le_integral_iff_tvDistSets_blockHull_pos hS₁ (h𝒜 m) (n m)).2 (hpos m)
    have h62 := h.out 6 2
    refine h62.1 ⟨n, φ, q, hφm, hφ, hφP, fun Q _ hQ ↦ ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hcover.subset ⟨hQ, ‹_›⟩)
    exact ⟨m, (lt_add_of_pos_right _ (hδ m)).trans_le (hφQ m Q hm)⟩

end ProbabilityTheory
