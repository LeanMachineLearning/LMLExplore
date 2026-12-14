/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.TotalVariation.SetFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Analysis.Convex.Simplex
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Sion

/-!
# The minimax identity for tests between two sets of measures

Let `S` and `T` be two sets of measures of mass at most one on a measurable space `α`, for instance
of probability measures. A test is a measurable function `φ` on `α` with values in `[0, 1]`; its
uniform gap is `⨅ Q ∈ T, ∫⁻ φ ∂Q - ⨆ P ∈ S, ∫⁻ φ ∂P`, by how much its smallest integral under `T`
exceeds its largest integral under `S`. The closed convex hulls of `S` and `T` are the closures of
the convex hulls of their members among the set functions `Set α → ℝ≥0∞`, for the convergence on
every set; their members are finitely additive, in general not countably additive.

The **minimax identity**: for nonempty `S` and `T`, the best uniform gap of a test is the distance
`tvDistSets` from the closed convex hull of `S` to that of `T`, and this distance is attained by a
pair of members of the hulls. For probability measures, `tvDistSets` is the total-variation
distance, and this is the minimax identity of [LRR26b, Theorem 1.5], stated with the best uniform
gap rather than the minimax risk, one minus the gap. Consequently, some test separates `T` uniformly
from `S`, with a level `q` and a margin `δ > 0`, exactly when the two hulls are at a positive
distance.

## Main statements

* `MeasureTheory.iSup_testGap_eq_tvDistSets_closure_convexHull`: the minimax identity, with the
  attainment of the distance.
* `MeasureTheory.exists_add_le_integral_of_iSup_lt_iInf`: for a set `T` of finite measures, a
  measurable test `ψ ≤ 1` whose largest integral under `S` is below its smallest integral under `T`
  gives a measurable real test with values in `[0, 1]`, a level `q` and a margin `δ > 0`.
* `MeasureTheory.exists_add_le_integral_iff_tvDistSets_closure_convexHull_pos`: a uniformly
  separating test exists exactly when the closed convex hulls are at a positive distance.

## Implementation notes

The best gap is at most the distance (weak duality) because the levels `{j < k φ}`, `j < k`, of a
test `φ` are finitely many events: their total measure is within `1` of `k ∫⁻ φ`, under every
measure of `S` (`MeasureTheory.mul_lintegral_le_sum_measure_lt`,
`MeasureTheory.sum_measure_lt_le_mul_lintegral_add`), and these bounds pass to the closed convex
hulls. For the converse, the closed convex hulls are compact by Tychonoff's theorem, and the finite
intersection property reduces the attainment to finitely many events `A i` at a time. On the real
values `i ↦ (P (A i)).toReal`, Sion's minimax theorem (`Sion.exists_isSaddlePointOn`) applied to the
payoff `∑ i, l i * (ν (A i) - μ (A i))`, on the product of the closed convex hulls of these values
and on the simplex of the weights `l`, gives a pair whose differences on every `A i` are at most the
gap of the test `∑ i, l i 𝟙_{A i}`; the pair is lifted back to the closed convex hulls of the set
functions (`MeasureTheory.closure_convexHull_subset_image_closure_convexHull`).

For `ε = 0`, [LRR26b, Theorem 1.5] states the separation as
`⨆ P ∈ S, ∫ φ ∂P < ⨅ Q ∈ T, ∫ φ ∂Q`; the level `q` and the margin `δ` say the same without asking
`S` and `T` to be nonempty.

The statements and proofs are adapted from `Ram2026/Proposition3_8.lean` and
`Ram2026/Proposition3_10.lean` (commit `b6ae991`) in the paper project
`RemyDegenne/Ramdas2026Complete`, where they are stated for the laws of blocks of independent
observations [Ram26, Propositions 3.8 and 3.10] and the hulls are taken among the functionals on
the bounded measurable functions; here they are stated for any two sets of measures of mass at
most one and the hulls are taken among the set functions.

## References

* [LRR26b] M. Larsson, J. Ruf and A. Ramdas, *A complete characterization of testable hypotheses*,
  arXiv:2601.05217v3.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {S T : Set (Measure α)}

/-! ### Weak duality -/

/-- **Weak duality**: the uniform gap of a test is at most the distance between the closed convex
hulls of `S` and of `T`. -/
private lemma iInf_lintegral_sub_iSup_lintegral_le_tvDistSets (hS : ∀ P ∈ S, P univ ≤ 1)
    {φ : α → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : φ ≤ 1) :
    (⨅ Q ∈ T, ∫⁻ x, φ x ∂Q) - (⨆ P ∈ S, ∫⁻ x, φ x ∂P) ≤
      tvDistSets (closure (convexHull ℝ≥0∞ ((⇑) '' S))) (closure (convexHull ℝ≥0∞ ((⇑) '' T))) := by
  refine le_tvDistSets_iff.2 fun μ hμ ν hν ↦ tsub_le_iff_right.2 ?_
  set a := ⨅ Q ∈ T, ∫⁻ x, φ x ∂Q
  set b := ⨆ P ∈ S, ∫⁻ x, φ x ∂P
  set D := tvDistSets {μ} {ν} with hD_def
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := ε) (by simpa using hε.ne')
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by
    rintro h
    simp [h] at hk
  -- the levels `{j < k φ}` of the test, `j < k`
  set A : ℕ → Set α := fun j ↦ {x | (j : ℝ≥0∞) < k * φ x}
  have hν' : k * a ≤ ∑ j ∈ Finset.range k, ν (A j) :=
    le_sum_apply_of_mem_closure_convexHull _ A (forall_mem_image.2 fun Q hQ ↦
      (mul_le_mul_of_nonneg_left (iInf₂_le Q hQ) zero_le).trans
        (mul_lintegral_le_sum_measure_lt hφ.aemeasurable hφ1 k)) hν
  have hμ' : ∑ j ∈ Finset.range k, μ (A j) ≤ k * b + 1 := by
    refine sum_apply_le_of_mem_closure_convexHull _ A (forall_mem_image.2 fun P hP ↦ ?_) hμ
    refine (sum_measure_lt_le_mul_lintegral_add hφ.aemeasurable k).trans ?_
    gcongr
    · exact le_iSup₂ (f := fun P _ ↦ ∫⁻ x, φ x ∂P) P hP
    · exact hS P hP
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

/-- The closed convex hull of the real values of the measures of `S` on finitely many sets is
compact, for a set `S` of measures of mass at most one. -/
private lemma isCompact_closure_convexHull_toReal (hS : ∀ P ∈ S, P univ ≤ 1) {ι : Type*}
    (A : ι → Set α) :
    IsCompact (closure (convexHull ℝ ((fun P i ↦ (P (A i)).toReal) '' S))) := by
  have hsub : (fun P i ↦ (P (A i)).toReal) '' S ⊆ univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
    rintro _ ⟨P, hP, rfl⟩ i -
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (subset_univ (A i))).trans (hS P hP))⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min hsub (convex_pi fun _ _ ↦ convex_Icc _ _))
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc))

/-- The test `∑ i, l i 𝟙_{A i}` of nonnegative weights `l` of sum one: if its real gap between every
pair of a measure of `S` and a measure of `T` is at least `d`, then `d` is at most the best uniform
gap of a test. -/
private lemma ofReal_le_iSup_of_le_sum (hS : ∀ P ∈ S, P univ ≤ 1) (hT : ∀ Q ∈ T, Q univ ≤ 1)
    (hS_ne : S.Nonempty) {ι : Type*} [Fintype ι] {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i))
    {l : ι → ℝ} (hl : l ∈ LMLExplore.simplex ι) {d : ℝ}
    (hd : ∀ P ∈ S, ∀ Q ∈ T, d ≤ ∑ i, l i * ((Q (A i)).toReal - (P (A i)).toReal)) :
    ENNReal.ofReal d ≤ ⨆ (φ : α → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
      ((⨅ Q ∈ T, ∫⁻ x, φ x ∂Q) - ⨆ P ∈ S, ∫⁻ x, φ x ∂P) := by
  rcases le_or_gt d 0 with hd0 | hd0
  · simp [ENNReal.ofReal_of_nonpos hd0]
  obtain ⟨P₀, hP₀⟩ := hS_ne
  obtain ⟨hl0, hl1⟩ := LMLExplore.mem_simplex_iff.1 hl
  set ψ : α → ℝ≥0∞ := fun x ↦ ∑ i, ENNReal.ofReal (l i) * (A i).indicator 1 x
  have hψm : Measurable ψ :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_one.indicator (hA i)).const_mul _
  have hψ1 : ψ ≤ 1 := fun x ↦ calc
    ψ x ≤ ∑ i, ENNReal.ofReal (l i) := Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_right zero_le (by by_cases hx : x ∈ A i <;> simp [hx])
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hl0 i, hl1, ENNReal.ofReal_one]
  -- the integral of the test is the weighted sum of the real values
  have hint (R : Measure α) [IsFiniteMeasure R] :
      ∫⁻ x, ψ x ∂R = ENNReal.ofReal (∑ i, l i * (R (A i)).toReal) := by
    rw [lintegral_finsetSum _ fun i _ ↦ (measurable_one.indicator (hA i)).const_mul _,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hl0 i) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hA i)), lintegral_indicator_one (hA i),
      ENNReal.ofReal_mul (hl0 i), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hb : (⨆ P ∈ S, ∫⁻ x, ψ x ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun P hP ↦
      (lintegral_mono hψ1).trans (by simpa using hS P hP))
  have hPQ : ∀ P ∈ S, ∀ Q ∈ T, ENNReal.ofReal d + ∫⁻ x, ψ x ∂P ≤ ∫⁻ x, ψ x ∂Q :=
    fun P hP Q hQ ↦ by
    have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
    have : IsFiniteMeasure Q := ⟨(hT Q hQ).trans_lt ENNReal.one_lt_top⟩
    rw [hint, hint, ← ENNReal.ofReal_add hd0.le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hl0 i) ENNReal.toReal_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hd P hP Q hQ
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith
  refine le_trans ?_ (le_iSup₂_of_le ψ hψm (le_iSup_of_le hψ1 le_rfl))
  refine ENNReal.le_sub_of_add_le_left hb (le_iInf₂ fun Q hQ ↦ ?_)
  calc (⨆ P ∈ S, ∫⁻ x, ψ x ∂P) + ENNReal.ofReal d
      ≤ (∫⁻ x, ψ x ∂Q) - ENNReal.ofReal d + ENNReal.ofReal d := by
        gcongr
        exact iSup₂_le fun P hP ↦ ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top
          (hPQ P hP Q hQ)
    _ = ∫⁻ x, ψ x ∂Q := tsub_add_cancel_of_le (le_self_add.trans (hPQ P₀ hP₀ Q hQ))

/-- **Sion's minimax theorem on finitely many events**. For finitely many sets `A i`, with real
values `V R = (i ↦ (R (A i)).toReal)`, some pair `z` of the closed convex hulls of the values `V P`,
`P ∈ S`, and `V Q`, `Q ∈ T`, and some nonnegative weights `l` of sum one have
`z.2 i - z.1 i ≤ ∑ j, l j * (V Q j - V P j)` for every `i`, `P ∈ S` and `Q ∈ T`. -/
private lemma exists_mem_closure_convexHull_le_sum (hS : ∀ P ∈ S, P univ ≤ 1)
    (hT : ∀ Q ∈ T, Q univ ≤ 1) (hS_ne : S.Nonempty) (hT_ne : T.Nonempty)
    {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → Set α) :
    ∃ z ∈ closure (convexHull ℝ ((fun R i ↦ (R (A i)).toReal) '' S)) ×ˢ
      closure (convexHull ℝ ((fun R i ↦ (R (A i)).toReal) '' T)),
    ∃ l ∈ LMLExplore.simplex ι, ∀ P ∈ S, ∀ Q ∈ T, ∀ i,
      z.2 i - z.1 i ≤ ∑ j, l j * ((Q (A j)).toReal - (P (A j)).toReal) := by
  classical
  obtain ⟨P₀, hP₀⟩ := hS_ne
  obtain ⟨Q₀, hQ₀⟩ := hT_ne
  set V : Measure α → ι → ℝ := fun R i ↦ (R (A i)).toReal
  set X := closure (convexHull ℝ (V '' S)) ×ˢ closure (convexHull ℝ (V '' T))
  have hVX : ∀ P ∈ S, ∀ Q ∈ T, (V P, V Q) ∈ X := fun P hP Q hQ ↦
    ⟨subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hP)),
      subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hQ))⟩
  have hXc : Convex ℝ X := (convex_convexHull ℝ _).closure.prod (convex_convexHull ℝ _).closure
  -- the payoff `∑ i, l i * (z.2 i - z.1 i)` is linear in each variable
  set Φ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ := fun z l ↦ ∑ i, l i * (z.2 i - z.1 i)
  have hlinx (l : ι → ℝ) : ∃ L : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ, ⇑L = fun z ↦ Φ z l :=
    ⟨∑ i, l i • ((LinearMap.proj i).comp (LinearMap.snd ℝ _ _) -
      (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)), by ext z; simp [Φ]⟩
  have hlinl (z : (ι → ℝ) × (ι → ℝ)) : ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, ⇑L = fun l ↦ Φ z l :=
    ⟨∑ i, (z.2 i - z.1 i) • LinearMap.proj i, by ext l; simp [Φ, mul_comm]⟩
  obtain ⟨z, hz, l, hl, hsad⟩ := Sion.exists_isSaddlePointOn (f := Φ) ⟨_, hVX P₀ hP₀ Q₀ hQ₀⟩ hXc
    ((isCompact_closure_convexHull_toReal hS A).prod (isCompact_closure_convexHull_toReal hT A))
    (fun l _ ↦ (by fun_prop : Continuous fun z ↦ Φ z l).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun l _ ↦ by
      obtain ⟨L, hL⟩ := hlinx l
      rw [← hL]
      exact (L.convexOn hXc).quasiconvexOn)
    (LMLExplore.convex_simplex ι) (LMLExplore.simplex_nonempty ι) (LMLExplore.isCompact_simplex ι)
    (fun z _ ↦ (by fun_prop : Continuous fun l ↦ Φ z l).upperSemicontinuous.upperSemicontinuousOn _)
    (fun z _ ↦ by
      obtain ⟨L, hL⟩ := hlinl z
      rw [← hL]
      exact (L.concaveOn (LMLExplore.convex_simplex ι)).quasiconcaveOn)
  -- the saddle point inequality at the basis vector of `i` and at `(V P, V Q)`
  exact ⟨z, hz, l, hl, fun P hP Q hQ i ↦ by
    simpa [Φ, Pi.single_apply] using hsad _ (hVX P hP Q hQ) _ (LMLExplore.single_mem_simplex i)⟩

/-- **The finite step of the attainment**: for finitely many measurable sets `A i`, a member `μ` of
the closed convex hull of `S` and a member `ν` of the closed convex hull of `T` have
`ν (A i) ≤ μ (A i) + G` for every `i`, where `G` is the best uniform gap of a test. -/
private lemma exists_mem_closure_convexHull_forall_apply_le_add (hS : ∀ P ∈ S, P univ ≤ 1)
    (hT : ∀ Q ∈ T, Q univ ≤ 1) (hS_ne : S.Nonempty) (hT_ne : T.Nonempty)
    {ι : Type*} [Finite ι] {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) :
    ∃ μ ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S)), ∃ ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' T)),
      ∀ i, ν (A i) ≤ μ (A i) + ⨆ (φ : α → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
        ((⨅ Q ∈ T, ∫⁻ x, φ x ∂Q) - ⨆ P ∈ S, ∫⁻ x, φ x ∂P) := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨P₀, hP₀⟩ := hS_ne
    obtain ⟨Q₀, hQ₀⟩ := hT_ne
    exact ⟨_, subset_closure (subset_convexHull ℝ≥0∞ _ (mem_image_of_mem _ hP₀)),
      _, subset_closure (subset_convexHull ℝ≥0∞ _ (mem_image_of_mem _ hQ₀)), fun i ↦ isEmptyElim i⟩
  -- Step 1: a saddle point of Sion's minimax theorem on the real values on the sets `A i`
  obtain ⟨z, hz, l, hl, hsad⟩ := exists_mem_closure_convexHull_le_sum hS hT hS_ne hT_ne A
  -- Step 2: lift it to the closed convex hulls of the set functions
  have hS1 : ∀ f ∈ (⇑) '' S, ∀ s : Set α, f s ≤ 1 :=
    forall_mem_image.2 fun P hP s ↦ (measure_mono (subset_univ s)).trans (hS P hP)
  have hT1 : ∀ f ∈ (⇑) '' T, ∀ s : Set α, f s ≤ 1 :=
    forall_mem_image.2 fun Q hQ s ↦ (measure_mono (subset_univ s)).trans (hT Q hQ)
  obtain ⟨μ, hμ, hμz⟩ := closure_convexHull_subset_image_closure_convexHull ENNReal.one_ne_top
    (fun f hf i ↦ hS1 f hf (A i)) (by rw [image_image]; exact hz.1)
  obtain ⟨ν, hν, hνz⟩ := closure_convexHull_subset_image_closure_convexHull ENNReal.one_ne_top
    (fun f hf i ↦ hT1 f hf (A i)) (by rw [image_image]; exact hz.2)
  refine ⟨μ, hμ, ν, hν, fun i ↦ ?_⟩
  -- Step 3: the difference on `A i` is at most the gap of the test `∑ j, l j 𝟙_{A j}`
  have hd := ofReal_le_iSup_of_le_sum hS hT hS_ne hA hl fun P hP Q hQ ↦ hsad P hP Q hQ i
  have hνi : (ν (A i)).toReal = z.2 i := congrFun hνz i
  have hμi : (μ (A i)).toReal = z.1 i := congrFun hμz i
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (apply_le_of_mem_closure_convexHull _ (fun f hf ↦ hT1 f hf (A i)) hν)),
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (apply_le_of_mem_closure_convexHull _ (fun f hf ↦ hS1 f hf (A i)) hμ)), hνi, hμi]
  calc ENNReal.ofReal (z.2 i) = ENNReal.ofReal (z.1 i + (z.2 i - z.1 i)) := by
        congr 1
        ring
    _ ≤ ENNReal.ofReal (z.1 i) + ENNReal.ofReal (z.2 i - z.1 i) := ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

/-- **The attainment of the distance**: a member `μ` of the closed convex hull of `S` and a member
`ν` of the closed convex hull of `T` are at distance at most the best uniform gap of a test. -/
private lemma exists_mem_closure_convexHull_tvDistSets_le (hS : ∀ P ∈ S, P univ ≤ 1)
    (hT : ∀ Q ∈ T, Q univ ≤ 1) (hS_ne : S.Nonempty) (hT_ne : T.Nonempty) :
    ∃ μ ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S)), ∃ ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' T)),
      tvDistSets {μ} {ν} ≤ ⨆ (φ : α → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
        ((⨅ Q ∈ T, ∫⁻ x, φ x ∂Q) - ⨆ P ∈ S, ∫⁻ x, φ x ∂P) := by
  set G := ⨆ (φ : α → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
    ((⨅ Q ∈ T, ∫⁻ x, φ x ∂Q) - ⨆ P ∈ S, ∫⁻ x, φ x ∂P)
  -- the finite intersection property in the compact product of the closed convex hulls
  have hK : IsCompact (closure (convexHull ℝ≥0∞ ((⇑) '' S)) ×ˢ
      closure (convexHull ℝ≥0∞ ((⇑) '' T))) :=
    isClosed_closure.isCompact.prod isClosed_closure.isCompact
  obtain ⟨p, hp, hpt⟩ := hK.inter_iInter_nonempty
    (fun s : {s : Set α // MeasurableSet s} ↦ {p | p.2 s.val ≤ p.1 s.val + G})
    (fun s ↦ isClosed_le ((continuous_apply _).comp continuous_snd)
      (((continuous_apply _).comp continuous_fst).add continuous_const))
    fun u ↦ by
      obtain ⟨μ, hμ, ν, hν, h⟩ := exists_mem_closure_convexHull_forall_apply_le_add hS hT hS_ne
        hT_ne (A := fun s : u ↦ s.val.val) fun s ↦ s.val.property
      exact ⟨(μ, ν), ⟨hμ, hν⟩, mem_iInter₂.2 fun s hs ↦ h ⟨s, hs⟩⟩
  refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
  rw [tvDistSets_singleton_singleton]
  exact iSup₂_le fun s hs ↦ tsub_le_iff_right.2 ((mem_iInter.1 hpt ⟨s, hs⟩).trans_eq (add_comm _ _))

/-! ### The minimax identity and uniform separation -/

/-- **The minimax identity for tests between two sets of measures**. For nonempty sets `S` and `T`
of measures of mass at most one, the best uniform gap `⨅ Q ∈ T, ∫⁻ φ ∂Q - ⨆ P ∈ S, ∫⁻ φ ∂P` of a
measurable test `φ ≤ 1` is the distance `tvDistSets` between the closures of the convex hulls of `S`
and of `T` among the set functions, and some member of each closed convex hull attains this
distance. For probability measures, this is the minimax identity of [LRR26b, Theorem 1.5], stated
with the best uniform gap rather than the minimax risk. -/
theorem iSup_testGap_eq_tvDistSets_closure_convexHull (hS : ∀ P ∈ S, P univ ≤ 1)
    (hT : ∀ Q ∈ T, Q univ ≤ 1) (hS_ne : S.Nonempty) (hT_ne : T.Nonempty) :
    ⨆ (φ : α → ℝ≥0∞) (_ : Measurable φ) (_ : φ ≤ 1),
        ((⨅ Q ∈ T, ∫⁻ x, φ x ∂Q) - ⨆ P ∈ S, ∫⁻ x, φ x ∂P) =
      tvDistSets (closure (convexHull ℝ≥0∞ ((⇑) '' S))) (closure (convexHull ℝ≥0∞ ((⇑) '' T))) ∧
    ∃ μ ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S)), ∃ ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' T)),
      tvDistSets {μ} {ν} = tvDistSets (closure (convexHull ℝ≥0∞ ((⇑) '' S)))
        (closure (convexHull ℝ≥0∞ ((⇑) '' T))) := by
  obtain ⟨μ, hμ, ν, hν, hle⟩ := exists_mem_closure_convexHull_tvDistSets_le hS hT hS_ne hT_ne
  have hdist := tvDistSets_le hμ hν
  refine ⟨le_antisymm ?_ (hdist.trans hle), μ, hμ, ν, hν, le_antisymm (hle.trans ?_) hdist⟩
  all_goals exact iSup₂_le fun φ hφ ↦ iSup_le fun hφ1 ↦
    iInf_lintegral_sub_iSup_lintegral_le_tvDistSets hS hφ hφ1

/-- A test `φ` with values in `[0, 1]`, with `∫ φ ∂P ≤ q` for every `P ∈ S` and `q + δ ≤ ∫ φ ∂Q`
for every `Q ∈ T`: the test `ofReal ∘ φ` has uniform gap at least `δ`. -/
private lemma ofReal_le_iInf_lintegral_sub_iSup_lintegral (hS : ∀ P ∈ S, P univ ≤ 1)
    (hT : ∀ Q ∈ T, Q univ ≤ 1) (hS_ne : S.Nonempty) {φ : α → ℝ} {q δ : ℝ} (hφm : Measurable φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (hφP : ∀ P ∈ S, ∫ x, φ x ∂P ≤ q)
    (hφQ : ∀ Q ∈ T, q + δ ≤ ∫ x, φ x ∂Q) :
    ENNReal.ofReal δ ≤
      (⨅ Q ∈ T, ∫⁻ x, ENNReal.ofReal (φ x) ∂Q) - ⨆ P ∈ S, ∫⁻ x, ENNReal.ofReal (φ x) ∂P := by
  have hint (R : Measure α) [IsFiniteMeasure R] :
      ∫⁻ x, ENNReal.ofReal (φ x) ∂R = ENNReal.ofReal (∫ x, φ x ∂R) :=
    (ofReal_integral_eq_lintegral_ofReal (LMLExplore.integrable_of_abs_le hφm
      (fun x ↦ abs_le.2 ⟨by linarith [(hφ x).1], (hφ x).2⟩) _)
      (ae_of_all _ fun x ↦ (hφ x).1)).symm
  obtain ⟨P₀, hP₀⟩ := hS_ne
  have hq : 0 ≤ q := (integral_nonneg fun x ↦ (hφ x).1).trans (hφP P₀ hP₀)
  have hb : (⨆ P ∈ S, ∫⁻ x, ENNReal.ofReal (φ x) ∂P) ≤ ENNReal.ofReal q := iSup₂_le fun P hP ↦ by
    have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
    rw [hint]
    exact ENNReal.ofReal_le_ofReal (hφP P hP)
  refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb) ?_
  calc (⨆ P ∈ S, ∫⁻ x, ENNReal.ofReal (φ x) ∂P) + ENNReal.ofReal δ
      ≤ ENNReal.ofReal q + ENNReal.ofReal δ := by gcongr
    _ ≤ ⨅ Q ∈ T, ∫⁻ x, ENNReal.ofReal (φ x) ∂Q := by
        rw [← ENNReal.ofReal_add hq hδ.le]
        refine le_iInf₂ fun Q hQ ↦ ?_
        have : IsFiniteMeasure Q := ⟨(hT Q hQ).trans_lt ENNReal.one_lt_top⟩
        rw [hint]
        exact ENNReal.ofReal_le_ofReal (hφQ Q hQ)

/-- **A strict gap of a test gives a real test with a margin**. For a set `T` of finite measures,
if a measurable `ψ ≤ 1` has `⨆ P ∈ S, ∫⁻ ψ ∂P < ⨅ Q ∈ T, ∫⁻ ψ ∂Q`, then some measurable `φ` with
values in `[0, 1]`, a level `q` and a margin `δ > 0` have `∫ φ ∂P ≤ q` for every `P ∈ S` and
`q + δ ≤ ∫ φ ∂Q` for every `Q ∈ T`. -/
theorem exists_add_le_integral_of_iSup_lt_iInf (hT : ∀ Q ∈ T, IsFiniteMeasure Q)
    {ψ : α → ℝ≥0∞} (hψm : Measurable ψ) (hψ1 : ψ ≤ 1)
    (hba : (⨆ P ∈ S, ∫⁻ x, ψ x ∂P) < ⨅ Q ∈ T, ∫⁻ x, ψ x ∂Q) :
    ∃ (φ : α → ℝ) (q δ : ℝ), Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ 0 < δ ∧
      (∀ P ∈ S, ∫ x, φ x ∂P ≤ q) ∧ ∀ Q ∈ T, q + δ ≤ ∫ x, φ x ∂Q := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨Q₀, hQ₀⟩
  · -- against the empty set `T`, the test `0` with the level `0` separates
    exact ⟨fun _ ↦ 0, 0, 1, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, one_pos, by simp,
      by simp⟩
  -- otherwise the real test `toReal ∘ ψ`, with the level `b` and the margin `a - b`
  set a := ⨅ Q ∈ T, ∫⁻ x, ψ x ∂Q
  set b := ⨆ P ∈ S, ∫⁻ x, ψ x ∂P
  have hint (R : Measure α) : ∫ x, (ψ x).toReal ∂R = (∫⁻ x, ψ x ∂R).toReal :=
    integral_toReal hψm.aemeasurable (ae_of_all _ fun x ↦ (hψ1 x).trans_lt ENNReal.one_lt_top)
  have hfin : ∀ Q ∈ T, ∫⁻ x, ψ x ∂Q ≠ ∞ := fun Q hQ ↦ by
    have := hT Q hQ
    exact ne_top_of_le_ne_top (measure_ne_top Q univ) ((lintegral_mono hψ1).trans (by simp))
  have ha : a ≠ ∞ := ne_top_of_le_ne_top (hfin Q₀ hQ₀) (iInf₂_le Q₀ hQ₀)
  refine ⟨fun x ↦ (ψ x).toReal, b.toReal, (a - b).toReal, hψm.ennreal_toReal,
    fun x ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using hψ1 x)⟩, ENNReal.toReal_pos (tsub_pos_of_lt hba).ne'
      (ne_top_of_le_ne_top ha tsub_le_self), fun P hP ↦ ?_, fun Q hQ ↦ ?_⟩
  · rw [hint]
    exact ENNReal.toReal_mono (hba.trans_le le_top).ne
      (le_iSup₂ (f := fun P _ ↦ ∫⁻ x, ψ x ∂P) P hP)
  · rw [hint, ← ENNReal.toReal_add (hba.trans_le le_top).ne
      (ne_top_of_le_ne_top ha tsub_le_self), add_tsub_cancel_of_le hba.le]
    exact ENNReal.toReal_mono (hfin Q hQ) (iInf₂_le Q hQ)

/-- **Uniform separation by one test**. For sets `S` and `T` of measures of mass at most one, a
measurable test `φ` with values in `[0, 1]`, a level `q` and a margin `δ > 0` have `∫ φ ∂P ≤ q`
for every `P ∈ S` and `q + δ ≤ ∫ φ ∂Q` for every `Q ∈ T` exactly when the closures of the convex
hulls of `S` and of `T` among the set functions are at a positive distance `tvDistSets`. For
probability measures, this is the case `ε = 0` of [LRR26b, Theorem 1.5]. -/
theorem exists_add_le_integral_iff_tvDistSets_closure_convexHull_pos (hS : ∀ P ∈ S, P univ ≤ 1)
    (hT : ∀ Q ∈ T, Q univ ≤ 1) :
    (∃ (φ : α → ℝ) (q δ : ℝ), Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ 0 < δ ∧
        (∀ P ∈ S, ∫ x, φ x ∂P ≤ q) ∧ ∀ Q ∈ T, q + δ ≤ ∫ x, φ x ∂Q) ↔
      0 < tvDistSets (closure (convexHull ℝ≥0∞ ((⇑) '' S)))
        (closure (convexHull ℝ≥0∞ ((⇑) '' T))) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · -- against the empty set `S`, the test `0` with the level `-1` separates
    simp only [image_empty, convexHull_empty, closure_empty, tvDistSets_empty_left,
      ENNReal.zero_lt_top, iff_true]
    exact ⟨fun _ ↦ 0, -1, 1, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, one_pos, by simp,
      fun Q _ ↦ by simp⟩
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · simp only [image_empty, convexHull_empty, closure_empty, tvDistSets_empty_right,
      ENNReal.zero_lt_top, iff_true]
    exact exists_add_le_integral_of_iSup_lt_iInf (by simp) (ψ := 0) measurable_zero zero_le_one
      (by simp)
  rw [← (iSup_testGap_eq_tvDistSets_closure_convexHull hS hT hS_ne hT_ne).1]
  constructor
  · rintro ⟨φ, q, δ, hφm, hφ, hδ, hφP, hφQ⟩
    exact (ENNReal.ofReal_pos.2 hδ).trans_le
      ((ofReal_le_iInf_lintegral_sub_iSup_lintegral hS hT hS_ne hφm hφ hδ hφP hφQ).trans
        (le_iSup₂_of_le _ hφm.ennreal_ofReal
          (le_iSup_of_le (fun x ↦ ENNReal.ofReal_le_one.2 (hφ x).2) le_rfl)))
  · intro hpos
    obtain ⟨ψ, hψ⟩ := lt_iSup_iff.1 hpos
    obtain ⟨hψm, hψ⟩ := lt_iSup_iff.1 hψ
    obtain ⟨hψ1, hgap⟩ := lt_iSup_iff.1 hψ
    exact exists_add_le_integral_of_iSup_lt_iInf
      (fun Q hQ ↦ ⟨(hT Q hQ).trans_lt ENNReal.one_lt_top⟩) hψm hψ1 (tsub_pos_iff_lt.1 hgap)

end MeasureTheory
