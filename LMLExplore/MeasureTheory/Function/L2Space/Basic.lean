/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Subspace
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Square-integrable functions: the distance to a point, and orthogonal series

For a random variable `X` in a normed space `E` that is only a.e.-measurable, with
`𝔼 ‖X‖² < ∞`, the squared distance `‖c - X‖²` to any point `c` is integrable. Without second
countability of `E`, `X` need not be a.e.-strongly measurable, so this does not follow from
`MeasureTheory.MemLp` of `X` itself; the hypotheses are stated on the real random variable
`‖X‖` instead.

Let `X i` be countably many square-integrable functions with values in a real Hilbert space,
pairwise orthogonal in `L²`, with `∑ i, 𝔼 ‖X i‖² < ∞`. If the series `∑ i, X i` converges almost
everywhere to `S`, it also converges to `S` in `L²`, so that `𝔼 ‖S‖² = ∑ i, 𝔼 ‖X i‖²` and,
under a finite measure, `𝔼 S = ∑ i, 𝔼 (X i)`.

## Main statements

* `MeasureTheory.integrable_norm_const_sub_sq`: `𝔼 ‖c - X‖² < ∞` for an a.e.-measurable `X`
  with `𝔼 ‖X‖² < ∞`, under a finite measure.
* `MeasureTheory.MemLp.lintegral_enorm_sq_ne_top`: the second moment in `[0, ∞]` of a
  square-integrable function is finite.
* `MeasureTheory.AEStronglyMeasurable.integral_norm_sq_eq_toReal_lintegral_enorm_sq`: the real
  second moment `𝔼 ‖f‖²` is the image under `ENNReal.toReal` of the second moment in `[0, ∞]`.
* `MeasureTheory.MemLp.lintegral_enorm_sq_eq_ofReal_norm_toLp_sq`: the second moment in
  `[0, ∞]` of a square-integrable function is the square of the norm of its class in `L²`.
* `MeasureTheory.pairwise_inner_toLp_eq_zero`: the classes in `L²` of pairwise orthogonal functions
  are pairwise orthogonal.
* `MeasureTheory.exists_hasSum_toLp_of_pairwise_integral_inner_eq_zero`: a series of pairwise
  orthogonal functions with summable second moments that converges almost everywhere converges to
  the same sum in `L²`.
* `MeasureTheory.lintegral_enorm_sq_eq_tsum_of_pairwise_integral_inner_eq_zero`: the second moment
  of its sum is the sum of the second moments.
* `MeasureTheory.hasSum_integral_of_pairwise_integral_inner_eq_zero`: under a finite measure, the
  integral of its sum is the sum of the integrals.
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section DistanceToPoint

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- **The squared distance to a point is integrable**: under a finite measure, if `X` is
a.e.-measurable and `‖X‖` is square-integrable, then `x ↦ ‖c - X x‖²` is integrable for every
point `c`. -/
theorem integrable_norm_const_sub_sq {X : Ω → E} (hX : AEMeasurable X μ)
    (hX' : MemLp (fun x ↦ ‖X x‖) 2 μ) (c : E) : Integrable (fun x ↦ ‖c - X x‖ ^ 2) μ :=
  ((memLp_const ‖c‖).add hX').of_le (hX.const_sub c).norm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply,
        Real.norm_of_nonneg (by positivity)]
      exact norm_sub_le _ _) |>.integrable_sq

end DistanceToPoint

/-- The second moment in `[0, ∞]` of a square-integrable function is finite. -/
theorem MemLp.lintegral_enorm_sq_ne_top {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ ≠ ∞ :=
  (hf.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 hf).ne

/-- For an a.e. strongly measurable `f`, the integral of `‖f‖ ^ 2` is the image under
`ENNReal.toReal` of the integral of `‖f‖ₑ ^ 2`. -/
theorem AEStronglyMeasurable.integral_norm_sq_eq_toReal_lintegral_enorm_sq {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) :
    ∫ ω, ‖f ω‖ ^ 2 ∂μ = (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hf.norm.pow 2)]
  simp [ENNReal.ofReal_pow]

section OrthogonalSeries

variable {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  {X : ι → Ω → E} {S : Ω → E}

/-- The second moment of a square-integrable function is the square of its `L²` norm. -/
theorem MemLp.lintegral_enorm_sq_eq_ofReal_norm_toLp_sq {f : Ω → E} (hf : MemLp f 2 μ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  rw [hf.norm_toLp_sq, hf.aestronglyMeasurable.integral_norm_sq_eq_toReal_lintegral_enorm_sq,
    ENNReal.ofReal_toReal hf.lintegral_enorm_sq_ne_top]

variable [InnerProductSpace ℝ E]

/-- The classes in `L²` of functions that are pairwise orthogonal in `L²` are pairwise
orthogonal. -/
theorem pairwise_inner_toLp_eq_zero (hX : ∀ i, MemLp (X i) 2 μ)
    (horth : Pairwise fun i j ↦ ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0) :
    Pairwise fun i j ↦ ⟪(hX i).toLp (X i), (hX j).toLp (X j)⟫ = 0 := by
  intro i j hij
  rw [L2.inner_toLp, ← horth hij]
  exact integral_congr_ae ((hX i).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

variable [CompleteSpace E] [Countable ι]

/-- **Almost everywhere convergent orthogonal series.** Let `X i`, for `i` in a countable type, be
square-integrable functions with values in a real Hilbert space, pairwise orthogonal in `L²`, with
`∑ i, 𝔼 ‖X i‖² < ∞`. If the family `X i ω` has the sum `S ω` for almost every `ω`, then `S` is
square integrable, and it is the sum of the `X i` in `L²`. -/
theorem exists_hasSum_toLp_of_pairwise_integral_inner_eq_zero (hX : ∀ i, MemLp (X i) 2 μ)
    (horth : Pairwise fun i j ↦ ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0)
    (hfin : ∑' i, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ∂μ ≠ ∞) (hS : ∀ᵐ ω ∂μ, HasSum (fun i ↦ X i ω) (S ω)) :
    ∃ hS2 : MemLp S 2 μ, HasSum (fun i ↦ (hX i).toLp (X i)) (hS2.toLp S) := by
  have hsq : Summable fun i ↦ ‖(hX i).toLp (X i)‖ ^ 2 := by
    simp_rw [(hX _).lintegral_enorm_sq_eq_ofReal_norm_toLp_sq] at hfin
    exact (ENNReal.summable_toReal hfin).congr fun i ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  -- The series converges in `L²`, to a limit that agrees almost everywhere with `S`.
  obtain ⟨v, hv⟩ : Summable fun i ↦ (hX i).toLp (X i) :=
    ((TauCeti.orthogonalFamily_span_singleton_iff.2
      (pairwise_inner_toLp_eq_zero hX horth)).summable_iff_norm_sq_summable
      fun i ↦ ⟨_, Submodule.mem_span_singleton_self _⟩).2 hsq
  have hvS : v =ᵐ[μ] S := by
    refine Lp.ae_eq_of_hasSum_of_ae_hasSum hv ?_
    filter_upwards [hS, ae_all_iff.2 fun i ↦ (hX i).coeFn_toLp] with ω hω hω'
    simpa only [hω'] using hω
  have hS2 : MemLp S 2 μ := (memLp_congr_ae hvS).1 (Lp.memLp v)
  refine ⟨hS2, ?_⟩
  rwa [← Lp.toLp_coeFn v (Lp.memLp v), (MemLp.toLp_eq_toLp_iff (Lp.memLp v) hS2).2 hvS] at hv

/-- **The second moment of an orthogonal series.** Let `X i`, for `i` in a countable type, be
square-integrable functions with values in a real Hilbert space, pairwise orthogonal in `L²`, with
`∑ i, 𝔼 ‖X i‖² < ∞`. If the family `X i ω` has the sum `S ω` for almost every `ω`, then
`𝔼 ‖S‖² = ∑ i, 𝔼 ‖X i‖²`. -/
theorem lintegral_enorm_sq_eq_tsum_of_pairwise_integral_inner_eq_zero (hX : ∀ i, MemLp (X i) 2 μ)
    (horth : Pairwise fun i j ↦ ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0)
    (hfin : ∑' i, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ∂μ ≠ ∞) (hS : ∀ᵐ ω ∂μ, HasSum (fun i ↦ X i ω) (S ω)) :
    ∫⁻ ω, ‖S ω‖ₑ ^ 2 ∂μ = ∑' i, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ∂μ := by
  obtain ⟨hS2, hsum⟩ := exists_hasSum_toLp_of_pairwise_integral_inner_eq_zero hX horth hfin hS
  have h := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
    (pairwise_inner_toLp_eq_zero hX horth) hsum
  simp_rw [(hX _).lintegral_enorm_sq_eq_ofReal_norm_toLp_sq,
    hS2.lintegral_enorm_sq_eq_ofReal_norm_toLp_sq]
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable]

/-- **The integral of an orthogonal series.** Under a finite measure, let `X i`, for `i` in a
countable type, be square-integrable functions with values in a real Hilbert space, pairwise
orthogonal in `L²`, with `∑ i, 𝔼 ‖X i‖² < ∞`. If the family `X i ω` has the sum `S ω` for almost
every `ω`, then the family of the integrals of the `X i` has the sum `𝔼 S`. -/
theorem hasSum_integral_of_pairwise_integral_inner_eq_zero [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (X i) 2 μ) (horth : Pairwise fun i j ↦ ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0)
    (hfin : ∑' i, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ∂μ ≠ ∞) (hS : ∀ᵐ ω ∂μ, HasSum (fun i ↦ X i ω) (S ω)) :
    HasSum (fun i ↦ ∫ ω, X i ω ∂μ) (∫ ω, S ω ∂μ) := by
  obtain ⟨hS2, hsum⟩ := exists_hasSum_toLp_of_pairwise_integral_inner_eq_zero hX horth hfin hS
  -- The integral is a continuous linear map on `L²`.
  have h := hsum.mapL (L1.integralCLM.comp (Lp.ofExponentLEL (ν := μ) ℝ E one_le_two))
  have hint {f : Ω → E} (hf : MemLp f 2 μ) :
      L1.integralCLM.comp (Lp.ofExponentLEL ℝ E one_le_two) (hf.toLp f) = ∫ ω, f ω ∂μ := by
    rw [ContinuousLinearMap.comp_apply, Lp.ofExponentLEL_toLp, ← L1.integral_eq,
      L1.integral_eq_integral]
    exact integral_congr_ae (MemLp.coeFn_toLp _)
  simpa only [hint] using h

end OrthogonalSeries

end MeasureTheory
