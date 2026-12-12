/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.Null.BlockHull
public import LMLExplore.MeasureTheory.Measure.TotalVariation.SetFunction
public import Mathlib.Probability.ProductMeasure
import LMLExplore.EValues.PowerOne.FiniteBlock
import LMLExplore.MeasureTheory.Measure.TotalVariation.Minimax

/-!
# The fixed-block minimax identity

Observations are i.i.d. on a measurable space `𝓧`, under a null `S₁` of probability measures, and
`𝒜` is a set of probability measures, the alternatives. A test of `n` observations is a measurable
function `φ` on `Fin n → 𝓧` with values in `[0, 1]`; its uniform gap is
`⨅ Q ∈ 𝒜, ∫⁻ φ ∂Q ^ n - ⨆ P ∈ S₁, ∫⁻ φ ∂P ^ n`, by how much its smallest power against `𝒜` exceeds
its size. The block hulls `blockHull S₁ n` and `blockHull 𝒜 n` are the closures of the convex hulls
of the laws `P ^ n` and `Q ^ n` among the set functions on `Fin n → 𝓧`, for the convergence on
every set (`EValues/Null/BlockHull.lean`).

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

The block hull `blockHull S₁ n` is the closure of the convex hull of the set functions of the
members of the sample null `sampleNull S₁ n`, the laws `P ^ n`, `P ∈ S₁`. The minimax identity and
the uniform separation are therefore the cases of the sample nulls of the minimax identity for any
two sets of measures of mass at most one,
`MeasureTheory.iSup_testGap_eq_tvDistSets_closure_convexHull`, and of its consequence
`MeasureTheory.exists_add_le_integral_iff_tvDistSets_closure_convexHull_pos`
(`MeasureTheory/Measure/TotalVariation/Minimax.lean`), whose proofs use no product structure.

[Ram26, Corollary 3.9] asks for nonempty classes and block lengths `n m ≥ 1`. Here a class may be
empty, its block hull then being at distance `∞`, so that no alternative is needed; and when the
null and a class are nonempty, a positive distance already forces `n m ≥ 1`, since the laws of a
block of no observation all coincide. The direct implication goes through the events of condition
5 of [Ram26, Theorem 3.1] (`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae`), the
converse through its tests of condition 6. [Ram26, Proposition 3.10] states condition (i) as
`⨆ P ∈ S₁, ∫ φ ∂P ^ n < ⨅ Q ∈ 𝒬, ∫ φ ∂Q ^ n`; the level `q` and the margin `δ` say the same without
asking the null and the alternatives to be nonempty.

The statements, and the proof of [Ram26, Corollary 3.9], are adapted from
`Ram2026/Proposition3_8.lean`, `Ram2026/Proposition3_10.lean` and `Ram2026/Corollary3_9.lean`
(commit `b6ae991`) in the paper project `RemyDegenne/Ramdas2026Complete`, where the hulls are taken
among the functionals on the bounded measurable functions; here they are taken among the set
functions.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒜 𝒬 : Set (Measure 𝓧)} {n : ℕ}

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
  -- the minimax identity for the sample nulls, whose closed convex hulls are the block hulls
  have h := iSup_testGap_eq_tvDistSets_closure_convexHull
    (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hS₁ P hP).measure_univ.le) n)
    (measure_univ_le_one_of_mem_sampleNull (fun Q hQ ↦ (h𝒜 Q hQ).measure_univ.le) n)
    (by rw [sampleNull_def]; exact hS₁_ne.image _) (by rw [sampleNull_def]; exact h𝒜_ne.image _)
  simpa only [sampleNull_def, image_image, iInf_image, iSup_image, ← blockHull_def] using h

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
  -- uniform separation for the sample nulls, whose closed convex hulls are the block hulls
  have h := exists_add_le_integral_iff_tvDistSets_closure_convexHull_pos
    (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hS₁ P hP).measure_univ.le) n)
    (measure_univ_le_one_of_mem_sampleNull (fun Q hQ ↦ (h𝒬 Q hQ).measure_univ.le) n)
  simpa only [sampleNull_def, image_image, forall_mem_image, ← blockHull_def] using h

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
