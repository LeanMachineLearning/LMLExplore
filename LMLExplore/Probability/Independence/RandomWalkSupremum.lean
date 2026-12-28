/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Analysis.SpecialFunctions.Pow.Deriv
import LMLExplore.Dynamics.BirkhoffSum.Maximal
import LMLExplore.MeasureTheory.Function.LpSeminorm.Clipping
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.DominatedConvergence
import LMLExplore.Probability.ProductMeasure
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

/-!
# The moments of the supremum of a random walk with negative drift

Let `X 0, X 1, …` be independent, identically distributed real random variables with a negative
drift, `𝔼[X⁺] < 𝔼[X⁻] ≤ ∞`, where the negative part may have an infinite mean. The supremum over
`n` of the partial sums `∑ i < n, X i`, which is nonnegative, has a finite moment of order `r` when
the positive part of the increments has a finite moment of order `r + 1` [KW56].

## Main statements

* `ProbabilityTheory.iIndepFun.lintegral_iSup_sum_rpow_ne_top`: for `r ≥ 0`, if
  `𝔼[(X⁺) ^ (r + 1)] < ∞`, then the supremum of the partial sums has a finite moment of order `r`.
* `ProbabilityTheory.iIndepFun.lintegral_iSup_sum_ne_top`: the case `r = 1`, an integrable supremum
  when the positive part is square integrable.
* `ProbabilityTheory.iIndepFun.lintegral_iSup_sum_ne_top_of_memLp`: the same for square integrable
  increments with a negative mean.

## Implementation notes

The increments are truncated from below, so that they have a finite absolute moment of order
`r + 1` and a mean `-m < 0`. The partial sums are then the Birkhoff sums of the first coordinate `g`
along the shift `f` of the sequences of increments, which preserves the i.i.d. law and is
independent of `g`. The largest partial sum `M n` of at most `n` increments, Mathlib's
`birkhoffMax`, satisfies Lindley's recursion `M n ≤ M (n + 1) = max 0 (g + M n ∘ f)`, where
`M n ∘ f` is independent of `g` and has the law of `M n`. By the first-order expansion of the
power `r + 1`, `Real.exists_forall_abs_abs_add_rpow_sub_sub_le`, for every `ε > 0` there is a
constant `C` with
`(M n) ^ (r + 1) ≤ (M n ∘ f) ^ (r + 1) + ((r + 1) g + ε |g|) (M n ∘ f) ^ r + C |g| ^ (r + 1)`.
The expectations of the powers `r + 1` cancel, and `ε = m / 𝔼|g|` gives
`r m 𝔼[(M n) ^ r] ≤ C 𝔼[|g| ^ (r + 1)]`, uniformly in `n`.

The file is adapted from
`EValuesResearch/ForLMLExplore/Probability/Independence/RandomWalkSupremum.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has the case `r = 1`, with the same
recursion and the expansion of the square.

## References

* [KW56] J. Kiefer and J. Wolfowitz, *On the characteristics of the general queueing process, with
  applications to random walk*, Ann. Math. Statist. 27 (1956), 147–161.
-/

public section

open MeasureTheory
open TauCeti.Probability (shift shift_iterate_apply)
open scoped ENNReal

namespace ProbabilityTheory

section BirkhoffMax

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → α} {g : α → ℝ} {r : ℝ}

/-- The powers of order at most `p` of the largest Birkhoff sum of `g` over at most `n` steps are
integrable when `g` has a finite absolute moment of order `p`. -/
private lemma integrable_birkhoffMax_rpow [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hg : MemLp g (ENNReal.ofReal p) μ) (n : ℕ) :
    Integrable (fun x ↦ birkhoffMax f g n x ^ q) μ := by
  have h := (hf.memLp_birkhoffMax hg n).mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  simpa only [ENNReal.toReal_ofReal hq, Real.norm_of_nonneg birkhoffMax_nonneg] using
    h.integrable_norm_rpow'

/-- Lindley's recursion for the power `r + 1` of the largest Birkhoff sums, when the first-order
expansion of this power has an error of at most `ε a ^ r |b| + C |b| ^ (r + 1)`. -/
private lemma birkhoffMax_rpow_add_one_le (hr : 0 < r) {C ε : ℝ}
    (hC : ∀ a b : ℝ, 0 ≤ a → |(|a + b| ^ (r + 1) - a ^ (r + 1) - (r + 1) * a ^ (r + 1 - 1) * b)| ≤
      ε * a ^ (r + 1 - 1) * |b| + C * |b| ^ (r + 1)) (n : ℕ) (x : α) :
    birkhoffMax f g n x ^ (r + 1) ≤ birkhoffMax f g n (f x) ^ (r + 1) +
      ((r + 1) * g x + ε * |g x|) * birkhoffMax f g n (f x) ^ r + C * |g x| ^ (r + 1) := by
  have h1 : birkhoffMax f g n x ≤ |birkhoffMax f g n (f x) + g x| :=
    calc birkhoffMax f g n x ≤ birkhoffMax f g (n + 1) x := birkhoffMax_apply_mono n.le_succ
      _ = max 0 (g x + birkhoffMax f g n (f x)) := birkhoffMax_succ
      _ ≤ |birkhoffMax f g n (f x) + g x| := by
        rw [add_comm]
        exact max_le (abs_nonneg _) (le_abs_self _)
  have h2 := (abs_le.1 (hC (birkhoffMax f g n (f x)) (g x) birkhoffMax_nonneg)).2
  rw [add_sub_cancel_right] at h2
  have h3 := Real.rpow_le_rpow birkhoffMax_nonneg h1 (by linarith : 0 ≤ r + 1)
  linarith

/-- The recursion `birkhoffMax_rpow_add_one_le` in expectation, for a measure-preserving `f`
independent of `g`: the expectations of the powers `r + 1` of the largest Birkhoff sums cancel. -/
private lemma neg_mul_integral_birkhoffMax_rpow_le [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : Measurable g) (hindep : IndepFun g f μ) (hr : 0 < r)
    (hgp : MemLp g (ENNReal.ofReal (r + 1)) μ) {C ε : ℝ}
    (hC : ∀ a b : ℝ, 0 ≤ a → |(|a + b| ^ (r + 1) - a ^ (r + 1) - (r + 1) * a ^ (r + 1 - 1) * b)| ≤
      ε * a ^ (r + 1 - 1) * |b| + C * |b| ^ (r + 1)) (n : ℕ) :
    -((r + 1) * ∫ x, g x ∂μ + ε * ∫ x, |g x| ∂μ) * ∫ x, birkhoffMax f g n x ^ r ∂μ ≤
      C * ∫ x, |g x| ^ (r + 1) ∂μ := by
  set M := birkhoffMax f g n
  have hMm : Measurable M := measurable_birkhoffMax hf.measurable hg
  -- the terms of the recursion are integrable
  have hgi : Integrable g μ := hgp.integrable (ENNReal.one_le_ofReal.2 (by linarith))
  have hG : Integrable (fun x ↦ (r + 1) * g x + ε * |g x|) μ :=
    (hgi.const_mul _).add (hgi.abs.const_mul _)
  have hgpi : Integrable (fun x ↦ |g x| ^ (r + 1)) μ := by
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ r + 1), Real.norm_eq_abs] using
      hgp.integrable_norm_rpow'
  have hMi : Integrable (fun x ↦ M x ^ (r + 1)) μ :=
    integrable_birkhoffMax_rpow hf (by linarith) le_rfl hgp n
  have hMfi : Integrable (fun x ↦ M (f x) ^ (r + 1)) μ := hf.integrable_comp_of_integrable hMi
  have hMfr : Integrable (fun x ↦ M (f x) ^ r) μ := hf.integrable_comp_of_integrable
    (integrable_birkhoffMax_rpow hf hr.le (by linarith) hgp n)
  have hind : IndepFun (fun x ↦ (r + 1) * g x + ε * |g x|) (fun x ↦ M (f x) ^ r) μ :=
    hindep.comp (φ := fun y : ℝ ↦ (r + 1) * y + ε * |y|) (ψ := fun x ↦ M x ^ r)
      (by fun_prop) (by fun_prop)
  have hGM : Integrable (fun x ↦ ((r + 1) * g x + ε * |g x|) * M (f x) ^ r) μ :=
    hind.integrable_mul hG hMfr
  -- `M ∘ f` has the law of `M` and is independent of `g`
  have hcomp (q : ℝ) : ∫ x, M (f x) ^ q ∂μ = ∫ x, M x ^ q ∂μ :=
    hf.hasLaw.integral_comp (hMm.pow_const q).aestronglyMeasurable
  have hprod : ∫ x, ((r + 1) * g x + ε * |g x|) * M (f x) ^ r ∂μ =
      ((r + 1) * ∫ x, g x ∂μ + ε * ∫ x, |g x| ∂μ) * ∫ x, M x ^ r ∂μ := by
    rw [hind.integral_fun_mul_eq_mul_integral hG.aestronglyMeasurable hMfr.aestronglyMeasurable,
      hcomp, integral_add (hgi.const_mul _) (hgi.abs.const_mul _)]
    simp only [integral_const_mul]
  have h := integral_mono hMi ((hMfi.fun_add hGM).fun_add (hgpi.const_mul C))
    (birkhoffMax_rpow_add_one_le hr hC n)
  rw [integral_add (hMfi.fun_add hGM) (hgpi.const_mul C), integral_add hMfi hGM, hprod] at h
  simp only [hcomp, integral_const_mul] at h
  linarith

/-- For a measure-preserving `f` independent of `g`, where `g` has a negative mean and a finite
absolute moment of order `r + 1`, the moments of order `r` of the largest Birkhoff sums of `g` over
at most `n` steps are bounded, uniformly in `n`. -/
private lemma exists_forall_integral_birkhoffMax_rpow_le [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : Measurable g) (hindep : IndepFun g f μ) (hr : 0 < r)
    (hgp : MemLp g (ENNReal.ofReal (r + 1)) μ) (hneg : ∫ x, g x ∂μ < 0) :
    ∃ C, ∀ n, ∫ x, birkhoffMax f g n x ^ r ∂μ ≤ C := by
  have hB : 0 < ∫ x, |g x| ∂μ := (abs_pos.2 hneg.ne).trans_le abs_integral_le_integral_abs
  -- the error `ε |b|` of the expansion takes one of the `r + 1` multiples of the mean of `g`
  obtain ⟨C, hC⟩ := Real.exists_forall_abs_abs_add_rpow_sub_sub_le (p := r + 1) (by linarith)
    (div_pos (neg_pos.2 hneg) hB)
  refine ⟨C * (∫ x, |g x| ^ (r + 1) ∂μ) / (r * -∫ x, g x ∂μ), fun n ↦ ?_⟩
  have h := neg_mul_integral_birkhoffMax_rpow_le hf hg hindep hr hgp hC n
  rw [div_mul_cancel₀ _ hB.ne'] at h
  rw [le_div_iff₀ (mul_pos hr (neg_pos.2 hneg))]
  linarith

/-- For a measure-preserving `f` independent of `g`, where `g` has a negative mean and a finite
absolute moment of order `r + 1`, the supremum of the Birkhoff sums of `g` has a finite moment of
order `r`. -/
private lemma lintegral_iSup_birkhoffSum_rpow_ne_top [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : Measurable g) (hindep : IndepFun g f μ) (hr : 0 < r)
    (hgp : MemLp g (ENNReal.ofReal (r + 1)) μ) (hneg : ∫ x, g x ∂μ < 0) :
    ∫⁻ x, (⨆ n, ENNReal.ofReal (birkhoffSum f g n x)) ^ r ∂μ ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_forall_integral_birkhoffMax_rpow_le hf hg hindep hr hgp hneg
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
  calc ∫⁻ x, (⨆ n, ENNReal.ofReal (birkhoffSum f g n x)) ^ r ∂μ
    _ ≤ ∫⁻ x, ⨆ n, ENNReal.ofReal (birkhoffMax f g n x ^ r) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      rw [ENNReal.iSup_rpow_of_pos hr]
      refine iSup_mono fun n ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg birkhoffMax_nonneg hr.le]
      gcongr
      rw [birkhoffMax]
      exact le_partialSups (birkhoffSum f g) n x
    _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (birkhoffMax f g n x ^ r) ∂μ :=
      lintegral_iSup
        (fun n ↦ ((measurable_birkhoffMax hf.measurable hg).pow_const r).ennreal_ofReal)
        fun n n' h x ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow birkhoffMax_nonneg (birkhoffMax_apply_mono h) hr.le)
    _ ≤ ENNReal.ofReal C := iSup_le fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_birkhoffMax_rpow hf hr.le (by linarith) hgp n)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg birkhoffMax_nonneg r)]
      exact ENNReal.ofReal_le_ofReal (hC n)

end BirkhoffMax

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The moments of the supremum of a random walk with negative drift** [KW56]. Let `X i` be
independent, identically distributed real random variables with a negative drift,
`𝔼[X⁺] < 𝔼[X⁻] ≤ ∞`. For `r ≥ 0`, if the positive part of `X 0` has a finite moment of order
`r + 1`, then the supremum over `n` of the partial sums `∑ i < n, X i` has a finite moment of order
`r`. The sum for `n = 0` is `0`, so that this supremum is also that of the positive parts of the
partial sums, which is the one in the statement. -/
theorem iIndepFun.lintegral_iSup_sum_rpow_ne_top (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hdrift : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (-X 0 ω) ∂P) {r : ℝ}
    (hr : 0 ≤ r) (hmom : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ^ (r + 1) ∂P ≠ ∞) :
    ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (∑ i ∈ Finset.range n, X i ω)) ^ r ∂P ≠ ∞ := by
  have := hindep.isProbabilityMeasure
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hXm (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  -- Step 1: the increments are truncated from below, at a level that keeps the drift negative
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∫ ω, max (X 0 ω) (-K) ∂P < 0 := by
    have h := tendsto_ofReal_integral_min (hXm 0).neg
    simp only [Pi.neg_apply, neg_neg] at h
    obtain ⟨K, hK⟩ := (h.eventually_const_lt (tsub_pos_of_lt hdrift)).exists
    refine ⟨K, ?_⟩
    have h1 (ω : Ω) : max (X 0 ω) (-K) = -min (-X 0 ω) K := by rw [← max_neg_neg, neg_neg]
    simp only [h1, integral_neg]
    exact neg_neg_of_pos (ENNReal.ofReal_pos.1 hK)
  have hT : Measurable fun x : ℝ ↦ max x (-K) := by fun_prop
  -- Step 2: the sequence of the truncated increments has the i.i.d. law of the first one
  set ρ := P.map fun ω ↦ max (X 0 ω) (-K)
  have hYm (i : ℕ) : AEMeasurable (fun ω ↦ max (X i ω) (-K)) P := hT.comp_aemeasurable (hXm i)
  have hlaw : HasLaw (fun ω i ↦ max (X i ω) (-K)) (Measure.infinitePi fun _ : ℕ ↦ ρ) P :=
    (hindep.comp (fun _ x ↦ max x (-K)) fun _ ↦ hT).hasLaw_infinitePi
      (fun i ↦ ⟨hYm i, ((hident i).comp hT).map_eq⟩) (aemeasurable_pi_iff.2 hYm)
  -- Step 3: the partial sums are Birkhoff sums of the shift
  have hsum (ω : ℕ → ℝ) (n : ℕ) :
      birkhoffSum (shift ℝ) (fun ω ↦ ω 0) n ω = ∑ i ∈ Finset.range n, ω i := by
    simp [birkhoffSum, shift_iterate_apply]
  have hind : IndepFun (fun ω : ℕ → ℝ ↦ ω 0) (shift ℝ) (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
    have h := indepFun_initSeg_shift_iterate ρ 1
    rw [Function.iterate_one, initSeg_def] at h
    simpa [Function.comp_def] using h.comp (measurable_pi_apply (0 : Fin 1)) measurable_id
  have h0 : Measurable fun ω : ℕ → ℝ ↦ ω 0 := measurable_pi_apply 0
  have hLp : MemLp (fun ω : ℕ → ℝ ↦ ω 0) (ENNReal.ofReal (r + 1))
      (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
    rw [← hlaw.map_eq, memLp_map_measure_iff h0.aestronglyMeasurable hlaw.aemeasurable]
    exact memLp_max_const_of_lintegral_ofReal_rpow_ne_top (hXm 0) hmom _
  have hmain := lintegral_iSup_birkhoffSum_rpow_ne_top (measurePreserving_shift ρ) h0 hind hr hLp
    ((hlaw.integral_comp h0.aestronglyMeasurable).symm.trans_lt hK)
  simp only [hsum] at hmain
  refine ne_top_of_le_ne_top hmain ?_
  rw [← hlaw.lintegral_comp (by fun_prop)]
  gcongr
  exact le_max_left _ _

/-- **The supremum of a random walk with negative drift is integrable** when the positive part of
the increments is square integrable, the case `r = 1` of [KW56]. The increments `X i` are
independent, identically distributed real random variables with `𝔼[X⁺] < 𝔼[X⁻] ≤ ∞`. -/
theorem iIndepFun.lintegral_iSup_sum_ne_top (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hdrift : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (-X 0 ω) ∂P)
    (hsq : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ^ 2 ∂P ≠ ∞) :
    ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (∑ i ∈ Finset.range n, X i ω) ∂P ≠ ∞ := by
  simpa using hindep.lintegral_iSup_sum_rpow_ne_top hident hdrift zero_le_one
    (by simpa [one_add_one_eq_two] using hsq)

/-- The supremum of the partial sums of independent, identically distributed and square integrable
real random variables with a negative mean is integrable. -/
theorem iIndepFun.lintegral_iSup_sum_ne_top_of_memLp (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P) (hneg : P[X 0] < 0) :
    ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (∑ i ∈ Finset.range n, X i ω) ∂P ≠ ∞ := by
  have := hindep.isProbabilityMeasure
  have hint : Integrable (X 0) P := hX.integrable one_le_two
  refine hindep.lintegral_iSup_sum_ne_top hident
    ((integral_neg_iff_lintegral_ofReal_lt hint).1 hneg)
    (ne_top_of_le_ne_top hX.integrable_sq.lintegral_lt_top.ne (lintegral_mono fun ω ↦ ?_))
  rcases le_total 0 (X 0 ω) with h | h
  · rw [ENNReal.ofReal_pow h]
  · simp [ENNReal.ofReal_of_nonpos h]

end ProbabilityTheory
