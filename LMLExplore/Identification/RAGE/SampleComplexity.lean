/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.RAGE.Basic
public import LMLExplore.Identification.Task.Transductive.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LMLExplore.Analysis.SpecialFunctions.Log.Base
import LMLExplore.Probability.Distributions.Gaussian.Real

/-!
# The sample complexity of RAGE

RAGE [FJJR19, Algorithm 1] (`LMLExplore.Identification.rage`) identifies the best answer of a linear
model by phased elimination. The phase `r` with active set `S_r` has tolerance `ε_r = 2⁻¹ ^ (r + 1)`
and repeats each arm `a` in proportion to a design `w S_r`, for a total of about
`c_r = 2 σ² ρ(S_r) log (K (r + 1) (r + 2) / δ) / ε_r²` rounds, where
`ρ(S) = max_{i, j ∈ S} ‖z i - z j‖²_{V⁺}` is the XY-value of the design. This file bounds the number
of rounds for *XY-optimal* designs, which minimize `ρ(S)`.

Let `i` be the best answer of the model `θ` and `Δ_j = ⟪z i - z j, θ⟫` the gaps. The complexity of
the problem is `H_LB(θ) = inf_w max_{j ≠ i} ‖z i - z j‖²_{V_w⁻¹} / Δ_j²` (`transductiveComplexity`),
and the characteristic time of the Gaussian model of variance `σ²` is `T*(θ) = 2 σ² H_LB(θ)`.

* If the answers of `S` have gaps at most `g`, the design that attains `H_LB(θ)` up to a small error
  has `‖z i - z j‖² ≤ g² H_LB(θ)` for `j ∈ S`, hence `‖z j - z k‖² ≤ 4 g² H_LB(θ)` for `j, k ∈ S`:
  the XY-optimal design has `ρ(S) ≤ 4 g² H_LB(θ)`.
* With probability at least `1 - δ`, the estimates of all the phases are accurate, the best answer
  is never eliminated and the answers active in phase `r ≥ 1` have gaps less than `4 ε_r`. The
  factors `ε_r²` cancel, and phase `r` has at most
  `128 σ² H_LB(θ) log (K (r + 1) (r + 2) / δ)` rounds, plus the number of support points of the
  design, lost in the rounding.
* Phase `0` starts with all the answers, whose gaps the algorithm does not control. If they are at
  most `2 B`, the bound on the number of rounds of this phase is multiplied by `B²`. The analysis of
  [FJJR19] takes the gaps of the answers of the first phase to be at most `1 / 2`.
* If the gaps `Δ_j`, `j ≠ i`, are at least `2⁻¹ ^ R`, only `i` is active after phase `R`.

Summing over the phases `r ≤ R` gives the bound
`128 σ² H_LB(θ) (B² + R) log (K (R + 1) (R + 2) / δ) + (R + 1) m` on the number of rounds, for
designs with at most `m` support points. For `R = ⌈log₂ (1 / Δ)⌉` this is
`O (T*(θ) (B² + log (1 / Δ)) log (K log² (1 / Δ) / δ))` for `Δ ≤ 1 / 4`, plus the rounding term.

## Main definitions

* `LMLExplore.Identification.RAGE.xyOptimalDesign φ z S`: a design on the arms with the smallest
  XY-value on the answers `S`.

## Main statements

In the namespace `LMLExplore.Identification`:

* `RAGE.xyValue_xyOptimalDesign_le`, `RAGE.xyValue_ne_top_of_forall_le`: the XY-optimal design has
  the smallest XY-value, and the smallest XY-value is finite if the differences of the answers lie
  in the span of the features.
* `RAGE.xyValue_le_mul_transductiveComplexity`: `ρ(S) ≤ 4 g² H_LB(θ)` for an optimal design, if the
  answers of `S` have gaps at most `g`.
* `RAGE.length_pulls_le`: the number of rounds of a phase.
* `RAGE.phaseStart_succ_le`: the number of rounds of the phases `r ≤ R`, along histories on which
  the best answer stays active and the answers active in phase `r + 1` have gaps less than `2 ε_r`.
* `measureReal_ne_or_lt_stoppingTime_rage_le`: **the sample complexity of RAGE**
  [FJJR19, Theorem 2], for σ²-sub-Gaussian observations: with probability at least `1 - δ`, RAGE
  outputs the best answer and stops after at most the number of rounds above.
* `measureReal_ne_or_lt_stoppingTime_rage_xyOptimalDesign_le`: the bound with the characteristic
  time, for Gaussian observations and the designs `xyOptimalDesign`.

## Implementation notes

* The bounds are in probability: RAGE may never stop once the best answer has been eliminated.
* [FJJR19] rounds the designs with a procedure that needs a minimal number of samples per phase;
  the term `(R + 1) m` takes its place. For XY-optimal designs one can always take `m` to be the
  number of arms.
* The bounds are in `ℝ≥0∞`, like `H_LB(θ)`, which is finite when the directions `z i - z j` lie in
  the span of the features (`transductiveComplexity_ne_top_iff`).

## References

* [FJJR19] T. Fiez, L. Jain, K. Jamieson and L. Ratliff, *Sequential experimental design for
  transductive linear bandits*, NeurIPS 2019, Algorithm 1 and Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real Convexity
open LMLExplore.Bandits.PhasedElimination (width width_def width_pos width_succ scale scale_def
  allocation sum_allocation_le length_schedule)
open scoped ENNReal NNReal InnerProductSpace

namespace LMLExplore.Identification

namespace RAGE

variable {α ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : α → E} {z : ι → E}

/-! ### XY-optimal designs -/

section XYOptimal

variable [Finite α] [Nonempty α]

variable (φ z) in
/-- An **XY-optimal design** for the answers `S`: a design on the arms with the smallest XY-value
`max_{i, j ∈ S} ‖z i - z j‖²_{V(w)⁺}`. -/
noncomputable def xyOptimalDesign (S : Finset ι) : StdSimplex ℝ α :=
  (exists_forall_gValue_map_le φ ((fun p : ι × ι ↦ z p.1 - z p.2) '' ↑(S ×ˢ S))).choose

/-- The XY-optimal design has the smallest XY-value. -/
lemma xyValue_xyOptimalDesign_le (S : Finset ι) (w : StdSimplex ℝ α) :
    xyValue φ z (xyOptimalDesign φ z S) S ≤ xyValue φ z w S := by
  rw [xyValue_def, xyValue_def]
  exact (exists_forall_gValue_map_le φ _).choose_spec w

/-- A design of smallest XY-value on `S` has finite XY-value if the differences of the answers of
`S` lie in the span of the features. -/
lemma xyValue_ne_top_of_forall_le {S : Finset ι} {w : StdSimplex ℝ α}
    (hw : ∀ w', xyValue φ z w S ≤ xyValue φ z w' S)
    (hz : ∀ i ∈ S, ∀ j ∈ S, z i - z j ∈ Submodule.span ℝ (Set.range φ)) :
    xyValue φ z w S ≠ ∞ := by
  obtain ⟨w', hw'⟩ := exists_gValue_map_ne_top φ
    (𝒜 := (fun p : ι × ι ↦ z p.1 - z p.2) '' ↑(S ×ˢ S)) ((S ×ˢ S).finite_toSet.image _) (by
      rintro _ ⟨⟨i, j⟩, hij, rfl⟩
      rw [mem_coe, mem_product] at hij
      exact hz i hij.1 j hij.2)
  rw [← xyValue_def] at hw'
  exact ne_top_of_le_ne_top hw' (hw w')

end XYOptimal

variable [Fintype α]

omit [FiniteDimensional ℝ E] in
/-- Let `i` be the unique best answer of `θ` and let the answer `j` have a gap `⟪z i - z j, θ⟫` of
at most `g`. Then `‖z i - z j‖²_{V⁻¹} ≤ g² max_{k ≠ i} ‖z i - z k‖²_{V⁻¹} / ⟪z i - z k, θ⟫²` for
every positive `V`. -/
private lemma invNormSq_sub_le_mul_iSup {V : E →ₗ[ℝ] E} (hV : V.IsPositive) {θ : E} {i j : ι}
    {g : ℝ} (hi : ∀ j ≠ i, ⟪z j, θ⟫_ℝ < ⟪z i, θ⟫_ℝ) (hj : ⟪z i - z j, θ⟫_ℝ ≤ g) :
    invNormSq V (z i - z j) ≤ ENNReal.ofReal (g ^ 2) *
      ⨆ k : {k // k ≠ i}, invNormSq V (z i - z k) / ENNReal.ofReal (⟪z i - z k, θ⟫_ℝ ^ 2) := by
  rcases eq_or_ne j i with rfl | hji
  · rw [sub_self, invNormSq_zero hV.inner_nonneg_right]
    exact zero_le
  have hpos : 0 < ⟪z i - z j, θ⟫_ℝ := by rw [inner_sub_left, sub_pos]; exact hi j hji
  calc invNormSq V (z i - z j)
      = ENNReal.ofReal (⟪z i - z j, θ⟫_ℝ ^ 2) *
          (invNormSq V (z i - z j) / ENNReal.ofReal (⟪z i - z j, θ⟫_ℝ ^ 2)) :=
        (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne'
          ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
        gcongr
        exact le_iSup (fun k : {k // k ≠ i} ↦
          invNormSq V (z i - z k) / ENNReal.ofReal (⟪z i - z k, θ⟫_ℝ ^ 2)) ⟨j, hji⟩

/-- **The XY-value of an optimal design is at most the complexity times the squared gaps**
[FJJR19, proof of Theorem 2]. Let `i` be the unique best answer of `θ` and let the answers of `S`
have gaps `⟪z i - z j, θ⟫` at most `g`. Then a design of smallest XY-value on `S` has XY-value
at most `4 g² H_LB(θ)`, where `H_LB(θ)` is the complexity `transductiveComplexity`. -/
lemma xyValue_le_mul_transductiveComplexity {S : Finset ι} {w : StdSimplex ℝ α}
    (hw : ∀ w', xyValue φ z w S ≤ xyValue φ z w' S) {θ : E} {i : ι} {g : ℝ}
    (hi : ∀ j ≠ i, ⟪z j, θ⟫_ℝ < ⟪z i, θ⟫_ℝ) (hS : ∀ j ∈ S, ⟪z i - z j, θ⟫_ℝ ≤ g) :
    xyValue φ z w S ≤ ENNReal.ofReal (4 * g ^ 2) * transductiveComplexity φ z θ i := by
  have hV (w' : StdSimplex ℝ α) := (isPositive_designOperator (w'.map φ)).toLinearMap
  -- if `i` is the only answer of `S`, the XY-value is `0`; otherwise `g > 0`
  by_cases hSi : ∀ j ∈ S, j = i
  · refine (xyValue_le_iff.2 fun j hj k hk ↦ ?_).trans zero_le
    rw [hSi j hj, hSi k hk, sub_self, invNormSq_zero (hV w).inner_nonneg_right]
  push Not at hSi
  obtain ⟨j₀, hj₀, hj₀i⟩ := hSi
  have hg : 0 < g := by
    refine lt_of_lt_of_le ?_ (hS j₀ hj₀)
    rw [inner_sub_left, sub_pos]
    exact hi j₀ hj₀i
  rw [transductiveComplexity_eq_iInf_stdSimplex,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun w' ↦ (hw w').trans (xyValue_le_iff.2 fun j hj k hk ↦ ?_)
  set V : E →ₗ[ℝ] E := (designOperator (w'.map φ) : E →ₗ[ℝ] E)
  set s := ⨆ j : {j // j ≠ i}, invNormSq V (z i - z j) / ENNReal.ofReal (⟪z i - z j, θ⟫_ℝ ^ 2)
  calc invNormSq V (z j - z k)
      = invNormSq V ((z i - z k) - (z i - z j)) := by rw [sub_sub_sub_cancel_left]
    _ ≤ 2 * (ENNReal.ofReal (g ^ 2) * s + ENNReal.ofReal (g ^ 2) * s) :=
        (invNormSq_sub_le V _ _).trans (by
          gcongr <;> exact invNormSq_sub_le_mul_iSup (hV w') hi (hS _ ‹_›))
    _ = ENNReal.ofReal (4 * g ^ 2) * s := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-! ### The number of rounds of the phases -/

variable [Fintype ι] {w : Finset ι → StdSimplex ℝ α} {σ2 : ℝ≥0} {δ : ℝ}

/-- If the logarithm `log (K (r + 1) (r + 2) / δ)` of the sample scale is nonnegative and at most
`Λ`, the number of pulls of phase `r` with active set `S` is at most
`(2 σ² Λ / ε_r²) ρ(S) + #(support of w S)`, for the XY-value `ρ(S)` of the design `w S`. -/
lemma length_pulls_le {r : ℕ} (S : Finset ι) {Λ : ℝ}
    (hΛ0 : 0 ≤ log (Fintype.card ι * ((r + 1) * (r + 2)) / δ))
    (hΛ : log (Fintype.card ι * ((r + 1) * (r + 2)) / δ) ≤ Λ) :
    ((pulls φ z w σ2 δ r S).length : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * σ2 * Λ / width r ^ 2) * xyValue φ z (w S) S +
        #(w S).weights.support := by
  have hε := width_pos r
  have hc : 0 ≤ scale (xyValue φ z (w S) S).toReal (Fintype.card ι) σ2 δ r := by
    rw [scale_def]
    positivity
  have h := sum_allocation_le (w := w S) hc
  rw [← Nat.cast_sum, ← length_schedule, ← pulls_def] at h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans ?_)
  gcongr
  calc ENNReal.ofReal (scale (xyValue φ z (w S) S).toReal (Fintype.card ι) σ2 δ r)
      ≤ ENNReal.ofReal (2 * σ2 * Λ / width r ^ 2 * (xyValue φ z (w S) S).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [scale_def, div_mul_eq_mul_div, mul_right_comm]
        gcongr
    _ ≤ ENNReal.ofReal (2 * σ2 * Λ / width r ^ 2) * xyValue φ z (w S) S := by
        rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by positivity) (hΛ0.trans hΛ))
          (by positivity))]
        gcongr
        exact ENNReal.ofReal_toReal_le

open PhasedElimination

variable [Nonempty α] [DecidableEq ι] {H : ℕ → Σ m, Hist Unit α ℝ m} {R : ℕ} {θ : E} {i : ι}

/-- **The number of rounds of the first phases of RAGE** [FJJR19, proof of Theorem 2]. Let `i` be
the unique best answer of `θ`, with gaps at most `2 B`, let `0 < δ ≤ K`, and let the designs `w S`
of the sets `S ∋ i` have the smallest XY-value on `S`, with at most `m` support points. If the best
answer `i` is active in the phases `r ≤ R` and the answers active in the phases `r + 1 ≤ R` have
gaps less than `2 ε_r`, then the phases `r ≤ R` have at most
`128 σ² (B² + R) log (K (R + 1) (R + 2) / δ) H_LB(θ) + (R + 1) m` rounds, where `K` is the number of
answers and `H_LB(θ)` is the complexity `transductiveComplexity`. -/
theorem phaseStart_succ_le {m : ℕ} {B : ℝ}
    (hw : ∀ S, i ∈ S → ∀ w', xyValue φ z (w S) S ≤ xyValue φ z w' S)
    (hm : ∀ S, i ∈ S → #(w S).weights.support ≤ m) (hδ0 : 0 < δ)
    (hδK : δ ≤ Fintype.card ι) (hi : ∀ j ≠ i, ⟪z j, θ⟫_ℝ < ⟪z i, θ⟫_ℝ)
    (hB : ∀ j, ⟪z i - z j, θ⟫_ℝ ≤ 2 * B)
    (hmem : ∀ r ≤ R, i ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r)
    (hgap : ∀ r < R, ∀ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (r + 1),
      ⟪z i - z j, θ⟫_ℝ < 2 * width r) :
    (phaseStart univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H (R + 1) : ℝ≥0∞) ≤
      ENNReal.ofReal (128 * σ2 * (B ^ 2 + R) *
        log (Fintype.card ι * ((R + 1) * (R + 2)) / δ)) * transductiveComplexity φ z θ i +
        (R + 1) * m := by
  set Λ := log (Fintype.card ι * ((R + 1) * (R + 2)) / δ)
  set ψ := transductiveComplexity φ z θ i
  have hK : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hlog0 (r : ℕ) : 0 ≤ log (Fintype.card ι * ((r + 1) * (r + 2)) / δ) := by
    have hr : (0 : ℝ) ≤ r := r.cast_nonneg
    exact log_nonneg ((one_le_div hδ0).2 (hδK.trans (le_mul_of_one_le_right (by positivity)
      (by nlinarith))))
  have hΛ0 : 0 ≤ Λ := hlog0 R
  -- Step 1: a phase whose active answers have gaps at most `4 ε_r b`
  have h_phase (r : ℕ) (hr : r ≤ R) (b : ℝ)
      (hS : ∀ j ∈ activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r,
        ⟪z i - z j, θ⟫_ℝ ≤ 4 * width r * b) :
      ((pulls φ z w σ2 δ r (activeSet univ (pulls φ z w σ2 δ) (elim φ z w σ2 δ) H r)).length :
        ℝ≥0∞) ≤ ENNReal.ofReal (128 * σ2 * Λ * b ^ 2) * ψ + m := by
    have hε := width_pos r
    refine (length_pulls_le (Λ := Λ) _ (hlog0 r) (by unfold Λ; gcongr)).trans
      (add_le_add ?_ (Nat.cast_le.2 (hm _ (hmem r hr))))
    calc ENNReal.ofReal (2 * σ2 * Λ / width r ^ 2) * xyValue φ z (w _) _
        ≤ ENNReal.ofReal (2 * σ2 * Λ / width r ^ 2) *
            (ENNReal.ofReal (4 * (4 * width r * b) ^ 2) * ψ) := by
          gcongr
          exact xyValue_le_mul_transductiveComplexity (hw _ (hmem r hr)) hi hS
      _ = ENNReal.ofReal (128 * σ2 * Λ * b ^ 2) * ψ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
          ring
  have h_split : ENNReal.ofReal (128 * σ2 * (B ^ 2 + R) * Λ) =
      R * ENNReal.ofReal (128 * σ2 * Λ) + ENNReal.ofReal (128 * σ2 * Λ * B ^ 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  -- Step 2: `b = B` in phase `0`, and `b = 1` in the later phases
  rw [phaseStart_eq_sum, Nat.cast_sum, sum_range_succ']
  calc _ ≤ ∑ _r ∈ range R, (ENNReal.ofReal (128 * σ2 * Λ) * ψ + m) +
          (ENNReal.ofReal (128 * σ2 * Λ * B ^ 2) * ψ + m) := by
        gcongr with r hr
        · have h := h_phase (r + 1) (mem_range.1 hr) 1 fun j hj ↦ by
            rw [width_succ]
            linarith [hgap r (mem_range.1 hr) j hj]
          simpa only [one_pow, mul_one] using h
        · refine h_phase 0 R.zero_le B fun j _ ↦ (hB j).trans_eq ?_
          rw [width_def]
          ring
    _ = _ := by
        simp only [h_split, sum_const, card_range, nsmul_eq_mul]
        ring

end RAGE

/-! ### The sample complexity of RAGE -/

open PhasedElimination RAGE

variable {α ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
  [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {φ : α → E}
  {z : ι → E} {σ2 : ℝ≥0} {δ : ℝ} {θ : E} {i : ι} {B : ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {out : Ω → ι}

/-- **The sample complexity of RAGE** [FJJR19, Theorem 2]. Consider a run of RAGE against the
stochastic bandit `Environment.bandit ν` whose observations of each arm `a` are σ²-sub-Gaussian
around `⟪φ a, θ⟫`, with `σ² ≠ 0` and `δ > 0`. Let the answer `i` have gaps
`2⁻¹ ^ R ≤ ⟪z i - z j, θ⟫` to the answers `j ≠ i`, all of them at most `2 B`, and directions
`z i - z j` in the span of the features. Let the design `w S` of every set `S ∋ i` have the
smallest XY-value on `S`, with at most `m` support points. Then with probability at least `1 - δ`,
RAGE outputs `i` and stops after at most
`128 σ² (B² + R) log (K (R + 1) (R + 2) / δ) H_LB(θ) + (R + 1) m` rounds, where `K` is the number of
answers and `H_LB(θ)` is the complexity `transductiveComplexity`. -/
theorem measureReal_ne_or_lt_stoppingTime_rage_le {w : Finset ι → StdSimplex ℝ α} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] (h : (rage φ z w σ2 δ).IsRun (Environment.bandit ν) O X Y out P)
    (hν : ∀ a, HasSubgaussianMGF (fun y ↦ y - ⟪φ a, θ⟫_ℝ) σ2 (ν a)) (hσ2 : σ2 ≠ 0) (hδ : 0 < δ)
    (hz : ∀ j, z i - z j ∈ Submodule.span ℝ (Set.range φ))
    (hw : ∀ S, i ∈ S → ∀ w', xyValue φ z (w S) S ≤ xyValue φ z w' S)
    {m : ℕ} (hm : ∀ S, i ∈ S → #(w S).weights.support ≤ m)
    (hB : ∀ j, ⟪z i - z j, θ⟫_ℝ ≤ 2 * B) {R : ℕ} (hR : ∀ j ≠ i, 2⁻¹ ^ R ≤ ⟪z i - z j, θ⟫_ℝ) :
    P.real {ω | out ω ≠ i ∨ ENNReal.ofReal (128 * σ2 * (B ^ 2 + R) *
          log (Fintype.card ι * ((R + 1) * (R + 2)) / δ)) * transductiveComplexity φ z θ i +
        (R + 1) * m < ENat.toENNReal ((rage φ z w σ2 δ).stoppingTime O X Y ω)} ≤ δ := by
  rcases le_or_gt δ 1 with hδ1 | hδ1
  swap
  · exact measureReal_le_one.trans hδ1.le
  have hδK : δ ≤ Fintype.card ι := hδ1.trans (Nat.one_le_cast.2 Fintype.card_pos)
  have hi (j : ι) (hj : j ≠ i) : ⟪z j, θ⟫_ℝ < ⟪z i, θ⟫_ℝ := by
    have := (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) R).trans_le (hR j hj)
    rwa [inner_sub_left, sub_pos] at this
  have hR' (j : ι) (hj : j ≠ i) : 2 * width R ≤ ⟪z i - z j, θ⟫_ℝ := by
    refine le_of_eq_of_le ?_ (hR j hj)
    rw [width_def]
    ring
  have hseq := h.isAlgEnvSeq
  rw [alg_rage] at hseq
  have hfin (S : Finset ι) (hS : i ∈ S) : xyValue φ z (w S) S ≠ ∞ :=
    xyValue_ne_top_of_forall_le (hw S hS) fun j _ k _ ↦ by
      rw [← sub_sub_sub_cancel_left (z k) (z j) (z i)]
      exact Submodule.sub_mem _ (hz k) (hz j)
  refine ENNReal.toReal_le_of_le_ofReal hδ.le (le_trans (measure_mono_ae ?_)
    (measure_exists_mem_activeSet_and_width_le_inner_phaseEstimate_sub_le hseq hν hσ2 hδ hfin
      (R + 1)))
  rw [rage_def] at h ⊢
  filter_upwards [ae_eq_of_forall_mem_activeSet_of_isRun h fun _ hS ↦ roundRobinOn_mem hS 0]
    with ω h_out hω
  -- on the event where the estimates of the phases `r ≤ R` are accurate, only `i` is active from
  -- phase `R + 1` on, so RAGE stops by the start of this phase, with the answer `i`
  by_contra h_good
  simp only [not_exists, not_and, not_le] at h_good
  have h_acc (r : ℕ) (hr : r ≤ R) := h_good r (Nat.lt_succ_of_le hr)
  obtain ⟨h_single, h_act⟩ := activeSet_eq_singleton_and_mem_activeSet hR' h_acc
  have h_stop := stoppingTime_phasedElimination_le (helim := measurable_elim φ z w σ2 δ)
    (out := (roundRobinOn · 0)) (O := O) (X := X) (Y := Y) (ω := ω) (r := R + 1)
    (by rw [h_single _ le_rfl, card_singleton])
  refine hω.elim (fun h_ne ↦ h_ne (h_out (ne_top_of_le_ne_top WithTop.coe_ne_top h_stop) i h_act))
    fun h_lt ↦ h_lt.not_ge ((ENat.toENNReal_le.2 h_stop).trans ?_)
  exact phaseStart_succ_le hw hm hδ hδK hi hB (fun r _ ↦ h_act r) fun r hr j hj ↦
    inner_sub_lt_two_mul_width_of_mem_activeSet_succ (h_act r)
      (h_acc r hr.le (h_act r)) hj

/-- **The sample complexity of RAGE in terms of the characteristic time** [FJJR19, Theorem 2].
Consider a run of RAGE with XY-optimal designs against the linear model with Gaussian observations
`𝒩(⟪φ a, θ⟫, σ²)`, with `σ² ≠ 0` and `δ > 0`, for distinct answers. Let the answer `i` have gaps
`⟪z i - z j, θ⟫` between `Δ > 0` and `2 B` to the answers `j ≠ i`, and directions `z i - z j` in the
span of the features. Then with probability at least `1 - δ`, RAGE outputs `i` and stops after at
most `64 (B² + R) log (K (R + 1) (R + 2) / δ) T*(θ) + (R + 1) #α` rounds, for
`R = ⌈log₂ (1 / Δ)⌉`, the number `K` of answers and the characteristic time `T*(θ)` of the
transductive best-answer task. -/
theorem measureReal_ne_or_lt_stoppingTime_rage_xyOptimalDesign_le {ν : E → Kernel α ℝ}
    [∀ θ, IsMarkovKernel (ν θ)] (hν : ∀ θ a, ν θ a = gaussianReal ⟪φ a, θ⟫_ℝ σ2)
    (h : (rage φ z (xyOptimalDesign φ z) σ2 δ).IsRun (Environment.bandit (ν θ)) O X Y out P)
    (hσ2 : σ2 ≠ 0) (hδ : 0 < δ) (hz : Function.Injective z)
    (hspan : ∀ j, z i - z j ∈ Submodule.span ℝ (Set.range φ))
    (hB : ∀ j, ⟪z i - z j, θ⟫_ℝ ≤ 2 * B) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : ∀ j ≠ i, Δ ≤ ⟪z i - z j, θ⟫_ℝ) :
    P.real {ω | out ω ≠ i ∨ ENNReal.ofReal (64 * (B ^ 2 + ⌈logb 2 Δ⁻¹⌉₊) *
          log (Fintype.card ι * ((⌈logb 2 Δ⁻¹⌉₊ + 1) * (⌈logb 2 Δ⁻¹⌉₊ + 2)) / δ)) *
          (transductiveTask ν z).charTime θ + (⌈logb 2 Δ⁻¹⌉₊ + 1) * Fintype.card α <
        ENat.toENNReal ((rage φ z (xyOptimalDesign φ z) σ2 δ).stoppingTime O X Y ω)} ≤ δ := by
  set R := ⌈logb 2 Δ⁻¹⌉₊
  have hi (j : ι) (hj : j ≠ i) : ⟪z j, θ⟫_ℝ < ⟪z i, θ⟫_ℝ := by
    have := hΔ0.trans_le (hΔ j hj)
    rwa [inner_sub_left, sub_pos] at this
  have h_const : ENNReal.ofReal (64 * (B ^ 2 + R) *
        log (Fintype.card ι * ((R + 1) * (R + 2)) / δ)) * (transductiveTask ν z).charTime θ =
      ENNReal.ofReal (128 * σ2 * (B ^ 2 + R) *
        log (Fintype.card ι * ((R + 1) * (R + 2)) / δ)) * transductiveComplexity φ z θ i := by
    rw [charTime_transductiveTask_gaussianReal_const hz hσ2 hν hi, ← mul_assoc,
      ← ENNReal.ofReal_mul' (by positivity)]
    congr 2
    ring
  rw [h_const]
  exact measureReal_ne_or_lt_stoppingTime_rage_le h
    (fun a ↦ hasSubgaussianMGF_sub_of_hasLaw_gaussianReal ⟨aemeasurable_id, by simp [hν]⟩) hσ2 hδ
    hspan (fun S _ ↦ xyValue_xyOptimalDesign_le S) (fun S _ ↦ card_le_univ _) hB
    fun j hj ↦ (Real.inv_pow_natCeil_logb_inv_le one_lt_two hΔ0).trans (hΔ j hj)

end LMLExplore.Identification
