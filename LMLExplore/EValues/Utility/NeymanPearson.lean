/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
import LMLExplore.Basic.ENNReal.Real
import LMLExplore.EValues.EffectiveSet.Density
import LMLExplore.EValues.EVariable
import LMLExplore.EValues.Utility.Certificate
import LMLExplore.MeasureTheory.Function.L2Selector
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Composite Neyman–Pearson lemma

The null measures have mass at most one. For a finite alternative `Q` and a finite cap `c`,
we characterize the e-variables `X ≤ c` that maximize the capped power `∫⁻ min Y c ∂Q` over all
e-variables `Y` [Kon26, Corollary 6]. For `0 < α < 1` and `c = α⁻¹`, these capped e-variables
correspond to level-`α` randomized tests via `X ↦ α X`.

## Main statements

* `ProbabilityTheory.IsEVar.lintegral_min_le_of_threshold`: for a σ-finite alternative `Q`, an
  effective null measure `P ≪ Q` and a multiplier `λ` with complementary slackness, if `X` is
  `Q`-almost surely `c` where `λ dP/dQ < 1` and `0` where `λ dP/dQ > 1`, then `X` maximizes the
  capped power.
* `ProbabilityTheory.IsEVar.isMaxOn_lintegral_min_iff`: for a finite alternative `Q`, a capped
  e-variable maximizes the capped power if and only if such an effective null measure and
  multiplier exist.

## Implementation notes

Under the threshold condition and the complementary slackness, `P` and `λ` form a certificate
(`ProbabilityTheory.IsNeymanPearsonCertificate`) of `X` for the utility `z ↦ min z c` and the class
of the e-variables bounded by `c`, so the first statement is a case of the sufficiency of
certificates.

The converse direction perturbs a maximizer `X` towards each bounded e-variable, which by
dominated convergence gives a directional inequality, and selects one slope serving all of these
directions by a minimax argument in `L²`
(`MeasureTheory.exists_measurable_mem_Icc_integral_mul_nonpos`). Then
`ProbabilityTheory.exists_mem_effectiveSet_mul_rnDeriv_ae_eq_of_lintegral_mul_le` normalizes the
slope to an effective null measure and a multiplier.

The proofs are adapted from the paper project `nickwkoning/lean_utility_optimal`.

## References

* [Kon26] N. W. Koning, *How e-values generalize hypothesis testing: a Neyman–Pearson lemma for
  the e-value*, arXiv:2409.05654v10.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set (Measure Ω)}
  {Q P : Measure Ω} {X Y : Ω → ℝ≥0∞}

/-- At the price `d` per unit, a stake `x ≤ c` that is `c` if `d < 1` and `0` if `1 < d` is a best
finite stake for the capped utility `z ↦ min z c`. -/
private lemma isMaxOn_min_sub_mul_of_threshold {c d x : ℝ≥0∞} (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (hx : x ≤ c) (h_lt : d < 1 → x = c) (h_gt : 1 < d → x = 0) :
    IsMaxOn (fun z : ℝ≥0∞ ↦ ((min z c : ℝ≥0∞) : EReal) - (d * z : ℝ≥0∞)) {z | z ≠ ⊤} x := by
  refine isMaxOn_iff.2 fun z (hz : z ≠ ⊤) ↦ ?_
  lift c to ℝ≥0 using hc
  lift d to ℝ≥0 using hd
  lift x to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hx
  lift z to ℝ≥0 using hz
  norm_cast at hx h_lt h_gt ⊢
  rw [min_eq_left hx]
  simp only [EReal.coe_nnreal_eq_coe_real]
  norm_cast
  push_cast
  have hzc : min (z : ℝ) c ≤ z := min_le_left _ _
  have hcz : min (z : ℝ) c ≤ c := min_le_right _ _
  rcases lt_trichotomy d 1 with hd | rfl | hd
  · rw [h_lt hd]
    have hd : (d : ℝ) < 1 := mod_cast hd
    nlinarith only [hzc, hcz, hd, d.coe_nonneg]
  · simp
  · rw [h_gt hd]
    have hd : (1 : ℝ) < d := mod_cast hd
    simp only [NNReal.coe_zero, mul_zero, sub_zero]
    nlinarith only [hzc, hd, z.coe_nonneg]

/-- Let the null measures in `S` have mass at most one, `Q` be σ-finite and `X` be an e-variable
bounded by a finite cap `c`. Let `P ≪ Q` be an effective null measure and `λ` a nonnegative
multiplier with `λ = 0` or `∫⁻ X ∂P = 1`. If `Q`-almost surely `X = c` where `λ dP/dQ < 1` and
`X = 0` where `λ dP/dQ > 1`, then `∫⁻ min Y c ∂Q ≤ ∫⁻ X ∂Q` for every e-variable `Y`. -/
theorem IsEVar.lintegral_min_le_of_threshold [SigmaFinite Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hX : IsEVar X S) (hY : IsEVar Y S)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hcap : ∀ ω, X ω ≤ c)
    (hP : P ∈ effectiveSet S) (hPQ : P ≪ Q) (lam : ℝ≥0)
    (hslack : lam = 0 ∨ (∫⁻ ω, X ω ∂P) = 1)
    (hthreshold : ∀ᵐ ω ∂Q,
      ((lam : ℝ≥0∞) * P.rnDeriv Q ω < 1 → X ω = c) ∧
        (1 < (lam : ℝ≥0∞) * P.rnDeriv Q ω → X ω = 0)) :
    (∫⁻ ω, min (Y ω) c ∂Q) ≤ ∫⁻ ω, X ω ∂Q := by
  have := isFiniteMeasure_of_mem_effectiveSet hS hP
  -- The pair `(P, lam)` certifies `X` among the e-variables bounded by `c`, for the capped utility.
  have h_cert : IsNeymanPearsonCertificate (fun z ↦ (min z c : ℝ≥0∞)) X
      {Z | IsEVar Z S ∧ ∀ ω, Z ω ≤ c} Q P lam :=
    { isFiniteMeasure := this
      mem_polarNull := mem_polarNull_iff.2 fun Z hZ ↦ mem_effectiveSet_iff.mp hP Z hZ.1
      absolutelyContinuous := hPQ
      eq_zero_or_lintegral_eq_one := hslack
      ae_ne_top := ae_of_all _ fun ω ↦ ne_top_of_le_ne_top hc (hcap ω)
      ae_isMaxOn := by
        filter_upwards [hthreshold, P.rnDeriv_ne_top Q] with ω hω hdω
        exact isMaxOn_min_sub_mul_of_threshold hc (ENNReal.mul_ne_top ENNReal.coe_ne_top hdω)
          (hcap ω) hω.1 hω.2 }
  have h_opt := h_cert.isRelativeUtilityOptimal (fun Z hZ ↦ hZ.1.measurable.aemeasurable)
    (fun Z hZ ↦ ae_of_all _ fun ω ↦ ne_top_of_le_ne_top hc (hZ.2 ω)) ⟨hX, hcap⟩
    (ae_of_all _ fun ω ↦ by simp [hc])
  -- If `∫⁻ X ∂Q` is finite, the comparison with `min Y c` is a difference of integrals.
  rcases eq_or_ne (∫⁻ ω, X ω ∂Q) ⊤ with h_top | h_top
  · simp [h_top]
  have h_cmp := h_opt.eintegral_sub_nonneg (F := fun ω ↦ min (Y ω) c)
    ⟨hY.min_const c, fun _ ↦ min_le_right _ _⟩
  simp only [min_eq_left (hcap _), min_assoc, min_self] at h_cmp
  rwa [eintegral_coe_ennreal_sub hX.measurable.aemeasurable (hY.min_const c).measurable.aemeasurable
    (.inl h_top), EReal.sub_nonneg (by simp [h_top]) (by simp),
    EReal.coe_ennreal_le_coe_ennreal_iff] at h_cmp

/-- As `t ↓ 0`, the difference quotient `min (y - x) ((c - x) / t)` of the capped value
`min (x + t (y - x)) c` tends to `y - x` if `x < c`, and to `min (y - x) 0` if `x = c`. -/
private lemma tendsto_min_sub_div_nhdsGT_zero {x y c : ℝ≥0∞} (hc : c ≠ ⊤) (hx : x ≤ c) :
    Tendsto (fun t : ℝ ↦ min (y.toReal - x.toReal) ((c.toReal - x.toReal) / t)) (𝓝[>] 0)
      (𝓝 (if x < c then y.toReal - x.toReal else min (y.toReal - x.toReal) 0)) := by
  by_cases hxc : x < c
  · -- The quotient `(c - x) / t` tends to `∞`, so the minimum is eventually `y - x`.
    rw [ite_eq_left hxc]
    have hδ : 0 < c.toReal - x.toReal :=
      sub_pos.mpr ((ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hc hx) hc).mpr hxc)
    have hq : Tendsto (fun t : ℝ ↦ (c.toReal - x.toReal) / t) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
    exact tendsto_const_nhds.congr'
      ((tendsto_atTop.mp hq _).mono fun t ht ↦ (min_eq_left ht).symm)
  · rw [ite_eq_right hxc, hx.antisymm (not_lt.mp hxc), sub_self]
    simp only [zero_div]
    exact tendsto_const_nhds

/-- If `X`, below a finite cap `c`, maximizes the capped power under a finite `Q`, then for each
e-variable `Y` bounded by `n`, the integral of the right derivative of `min · c` at `X` in the
direction `Y - X` is nonpositive. -/
private lemma integral_direction_nonpos [IsFiniteMeasure Q]
    (hX : IsEVar X S) (hY : IsEVar Y S) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hcap : ∀ ω, X ω ≤ c) {n : ℕ} (hYcap : ∀ ω, Y ω ≤ n)
    (hOpt : ∀ Z, IsEVar Z S → (∫⁻ ω, min (Z ω) c ∂Q) ≤ ∫⁻ ω, X ω ∂Q) :
    (∫ ω, if X ω < c then (Y ω).toReal - (X ω).toReal
      else min ((Y ω).toReal - (X ω).toReal) 0 ∂Q) ≤ 0 := by
  -- Step 1: The capped difference quotients `f t` are bounded by `n + c` and converge to the
  -- integrand as `t ↓ 0`.
  let f (t : ℝ) (ω : Ω) : ℝ := min ((Y ω).toReal - (X ω).toReal) ((c.toReal - (X ω).toReal) / t)
  have hXfin (ω : Ω) : X ω ≠ ⊤ := ne_top_of_le_ne_top hc (hcap ω)
  have hYfin (ω : Ω) : Y ω ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hYcap ω)
  have hf (t : ℝ) : Measurable (f t) :=
    (hY.measurable.ennreal_toReal.sub hX.measurable.ennreal_toReal).min
      ((measurable_const.sub hX.measurable.ennreal_toReal).div_const t)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ ω ∂Q, ‖f t ω‖ ≤ (n : ℝ) + c.toReal := by
    filter_upwards [hpos] with t ht
    refine ae_of_all _ fun ω ↦ ?_
    have hd := ENNReal.abs_toReal_sub_toReal_le hc (ENNReal.natCast_ne_top n) (hcap ω) (hYcap ω)
    rw [ENNReal.toReal_natCast, abs_le] at hd
    have hq : 0 ≤ (c.toReal - (X ω).toReal) / t :=
      div_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hc (hcap ω))) ht.le
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min hd.1 ((neg_nonpos.mpr (by positivity)).trans hq),
      (min_le_left _ _).trans hd.2⟩
  -- Step 2: Exchange the right limit and the integral by dominated convergence.
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ := Q)
    (fun _ ↦ (n : ℝ) + c.toReal)
    (Eventually.of_forall fun t ↦ (hf t).aestronglyMeasurable) hdom
    (integrable_const _) (ae_of_all _ fun ω ↦ tendsto_min_sub_div_nhdsGT_zero hc (hcap ω))
  -- Step 3: Optimality against the convex combination `(1 - t) X + t Y` bounds the integrated
  -- quotient above by zero.
  have hCapInt : (∫⁻ _ : Ω, c ∂Q) ≠ ⊤ := (lintegral_const_lt_top hc).ne
  have hXInt := ne_top_of_le_ne_top hCapInt (lintegral_mono hcap)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ ω, f t ω ∂Q) ≤ 0 := by
    filter_upwards [hpos, (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds, hdom]
      with t ht ht1 hdom_t
    obtain ⟨Z, hZ, hZle, hZreal⟩ := hX.exists_isEVar_le_add_toReal_eq hY hXfin hYfin
      (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t)
    have hZfin (ω : Ω) : Z ω ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hXfin ω, hYfin ω⟩) (hZle ω)
    let W (ω : Ω) : ℝ≥0∞ := min (Z ω) c
    have hWm : Measurable W := hZ.measurable.min measurable_const
    have hWfin (ω : Ω) : W ω ≠ ⊤ := ne_top_of_le_ne_top hc (min_le_right _ _)
    have hWreal (ω : Ω) : (W ω).toReal = (X ω).toReal + t * f t ω := by
      rw [ENNReal.toReal_min (hZfin ω) hc, hZreal]
      dsimp only [f]
      rw [mul_min_of_nonneg _ _ ht.le, add_min, mul_div_cancel₀ _ ht.ne']
      congr 1 <;> ring
    have hXI : Integrable (fun ω ↦ (X ω).toReal) Q :=
      integrable_toReal_of_lintegral_ne_top hX.measurable.aemeasurable hXInt
    have hF : Integrable (f t) Q := Integrable.mono' (integrable_const ((n : ℝ) + c.toReal))
      (hf t).aestronglyMeasurable hdom_t
    have hWO : (∫ ω, (W ω).toReal ∂Q) ≤ ∫ ω, (X ω).toReal ∂Q := by
      rw [integral_toReal hWm.aemeasurable (ae_of_all _ fun ω ↦ (hWfin ω).lt_top),
        integral_toReal hX.measurable.aemeasurable (ae_of_all _ fun ω ↦ (hXfin ω).lt_top)]
      exact ENNReal.toReal_mono hXInt (hOpt Z hZ)
    have heq : (∫ ω, (W ω).toReal ∂Q) =
        (∫ ω, (X ω).toReal ∂Q) + t * ∫ ω, f t ω ∂Q := by
      simp_rw [hWreal]
      rw [integral_add hXI (hF.const_mul _), integral_const_mul]
    rw [heq] at hWO
    exact nonpos_of_mul_nonpos_right (by linarith only [hWO]) ht
  exact le_of_tendsto hconv hle

/-- Every capped directional inequality for bounded competitors can be satisfied by one
measurable slope between zero and one, equal to one where the proposed optimum is below
the cap. -/
private lemma exists_measurable_cappedSlope [IsFiniteMeasure Q]
    (hX : IsEVar X S) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hcap : ∀ ω, X ω ≤ c)
    (hDirection : ∀ Y, IsEVar Y S → (∃ n : ℕ, ∀ ω, Y ω ≤ n) →
      (∫ ω, if X ω < c then (Y ω).toReal - (X ω).toReal
        else min ((Y ω).toReal - (X ω).toReal) 0 ∂Q) ≤ 0) :
    ∃ r : Ω → ℝ, Measurable r ∧ (∀ ω, r ω ∈ Icc (0 : ℝ) 1) ∧
      (∀ ω, X ω < c → r ω = 1) ∧
      ∀ Y, IsEVar Y S → (∃ n : ℕ, ∀ ω, Y ω ≤ n) →
        (∫ ω, r ω * ((Y ω).toReal - (X ω).toReal) ∂Q) ≤ 0 := by
  -- Step 1: The directions `Z - X`, for bounded e-variables `Z`, form a convex subset of `L²`.
  let Δ (Z : Ω → ℝ≥0∞) (ω : Ω) := (Z ω).toReal - (X ω).toReal
  let D : Set (Lp ℝ 2 Q) :=
    {v | ∃ Z, IsEVar Z S ∧ (∃ n : ℕ, ∀ ω, Z ω ≤ n) ∧ v =ᵐ[Q] Δ Z}
  have hD : Convex ℝ D := by
    rintro u ⟨U, hU, ⟨m, hm⟩, hu⟩ v ⟨V, hV, ⟨n, hn⟩, hv⟩ a b ha hb hab
    obtain ⟨Z, hZ, hzBound, hz⟩ := hU.exists_isEVar_le_add_toReal_eq hV
      (fun ω ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (hm ω))
      (fun ω ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hn ω)) ha hb hab
    refine ⟨Z, hZ, ⟨m + n, fun ω ↦ (hzBound ω).trans ?_⟩, ?_⟩
    · rw [Nat.cast_add]
      exact add_le_add (hm ω) (hn ω)
    · filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v, hu, hv]
        with ω h₁ h₂ h₃ h₄ h₅
      simp only [h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₄, h₅, Δ, hz]
      nlinarith only [congrArg (· * (X ω).toReal) hab]
  -- Step 2: Each directional inequality is the pairing of the direction with its endpoint
  -- selector between `low`, the indicator of `{X < c}`, and `1`.
  let low (ω : Ω) : ℝ := if X ω < c then 1 else 0
  have hLow : Measurable low := measurable_const.ite
    (measurableSet_lt hX.measurable measurable_const) measurable_const
  have hLowBounds (ω : Ω) : low ω ∈ Icc (0 : ℝ) 1 := by
    unfold low
    split <;> simp
  have hInd (v : Lp ℝ 2 Q) (hv : v ∈ D) :
      (∫ ω, (if 0 ≤ v ω then low ω else 1) * v ω ∂Q) ≤ 0 := by
    obtain ⟨Z, hZ, hB, hEq⟩ := hv
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hDirection Z hZ hB)
    filter_upwards [hEq] with ω hw
    by_cases hlt : X ω < c
    · simp [hw, Δ, low, hlt]
    · by_cases hδ : 0 ≤ Δ Z ω
      · simp [hw, low, hlt, hδ, Δ]
      · simp [hw, low, hlt, hδ, min_eq_left (le_of_not_ge hδ), Δ]
  -- Step 3: One measurable selector serves every direction.
  obtain ⟨r, hrMeas, hrBounds, hrAll⟩ :=
    MeasureTheory.exists_measurable_mem_Icc_integral_mul_nonpos hLow measurable_const
      (memLp_of_bounded (ae_of_all _ hLowBounds) hLow.aestronglyMeasurable _) (memLp_const 1)
      (fun ω ↦ (hLowBounds ω).2) hD hInd
  refine ⟨r, hrMeas, fun ω ↦ ⟨(hLowBounds ω).1.trans (hrBounds ω).1, (hrBounds ω).2⟩, ?_, ?_⟩
  · intro ω hw
    exact (hrBounds ω).2.antisymm (by simpa [low, hw] using (hrBounds ω).1)
  · rintro Z hZ ⟨n, hn⟩
    have hLp : MemLp (Δ Z) 2 Q := memLp_of_bounded
      (ae_of_all _ fun ω ↦ mem_Icc.mpr (abs_le.mp
        (ENNReal.abs_toReal_sub_toReal_le hc (ENNReal.natCast_ne_top n) (hcap ω) (hn ω))))
      (hZ.measurable.ennreal_toReal.sub hX.measurable.ennreal_toReal).aestronglyMeasurable _
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hrAll _ ⟨Z, hZ, ⟨n, hn⟩, hLp.coeFn_toLp⟩)
    filter_upwards [hLp.coeFn_toLp] with ω hω
    exact congrArg (r ω * ·) hω.symm

/-- A measurable weight between zero and one supports a bounded e-variable against all e-variables
if its expected weighted gain is nonpositive against bounded e-variables. -/
private theorem lintegral_ofReal_mul_le_of_bounded_comparison
    {S : Set (Measure Ω)} {Q : Measure Ω} [IsFiniteMeasure Q]
    {X : Ω → ℝ≥0∞} (hX : IsEVar X S) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hcap : ∀ ω, X ω ≤ c) {r : Ω → ℝ} (hr : Measurable r)
    (hrRange : ∀ ω, r ω ∈ Icc 0 1)
    (hComparison : ∀ Y, IsEVar Y S → (∃ n : ℕ, ∀ ω, Y ω ≤ n) →
      (∫ ω, r ω * ((Y ω).toReal - (X ω).toReal) ∂Q) ≤ 0) :
    (∫⁻ ω, ENNReal.ofReal (r ω) * X ω ∂Q) ≠ ⊤ ∧
      ∀ Y, IsEVar Y S →
        (∫⁻ ω, ENNReal.ofReal (r ω) * Y ω ∂Q) ≤ ∫⁻ ω, ENNReal.ofReal (r ω) * X ω ∂Q := by
  have hs : Measurable fun ω ↦ ENNReal.ofReal (r ω) := ENNReal.measurable_ofReal.comp hr
  -- Step 1: Every bounded stake has finite weighted power.
  have hfin {W : Ω → ℝ≥0∞} {b : ℝ≥0∞} (hb : b ≠ ⊤) (hW : ∀ ω, W ω ≤ b) :
      (∫⁻ ω, ENNReal.ofReal (r ω) * W ω ∂Q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lintegral_const_lt_top hb).ne (lintegral_mono fun ω ↦ ?_)
    simpa only [one_mul] using mul_le_mul' (ENNReal.ofReal_le_one.2 (hrRange ω).2) (hW ω)
  refine ⟨hfin hc hcap, fun Y hY ↦ ?_⟩
  -- Step 2: Pass from the bounded e-variables `min Y n` to `Y` by monotone convergence.
  rw [lintegral_mul_eq_iSup_lintegral_mul_min_natCast hs.aemeasurable Y]
  refine iSup_le fun n ↦ ?_
  have hYn := hY.min_const n
  exact lintegral_ofReal_mul_le_of_integral_mul_sub_nonpos (ae_of_all Q fun ω ↦ (hrRange ω).1)
    (hs.mul hYn.measurable).aemeasurable (hs.mul hX.measurable).aemeasurable
    (hfin (ENNReal.natCast_ne_top n) (fun _ ↦ min_le_right _ _))
    (hComparison _ hYn ⟨n, fun _ ↦ min_le_right _ _⟩)

/-- Let the null measures in `S` have mass at most one, `Q` be finite and `X` be an e-variable
bounded by a finite cap `c`. Then `X` maximizes the capped power `∫⁻ min Y c ∂Q` over all
e-variables `Y` if and only if there are an effective null measure `P ≪ Q` and a nonnegative
multiplier `λ` with `λ = 0` or `∫⁻ X ∂P = 1` such that `Q`-almost surely `X = c` where
`λ dP/dQ < 1` and `X = 0` where `λ dP/dQ > 1` [Kon26, Corollary 6]. On the tie set `λ dP/dQ = 1`
the threshold imposes no further restriction beyond validity, the cap and slackness. -/
theorem IsEVar.isMaxOn_lintegral_min_iff [IsFiniteMeasure Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hX : IsEVar X S)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hcap : ∀ ω, X ω ≤ c) :
    IsMaxOn (fun Y ↦ ∫⁻ ω, min (Y ω) c ∂Q) {Y | IsEVar Y S} X ↔
      ∃ (P : Measure Ω) (lam : ℝ≥0), P ∈ effectiveSet S ∧ P ≪ Q ∧
        (lam = 0 ∨ (∫⁻ ω, X ω ∂P) = 1) ∧
        ∀ᵐ ω ∂Q, ((lam : ℝ≥0∞) * P.rnDeriv Q ω < 1 → X ω = c) ∧
          (1 < (lam : ℝ≥0∞) * P.rnDeriv Q ω → X ω = 0) := by
  constructor
  · intro hmax
    have hOpt (Y : Ω → ℝ≥0∞) (hY : IsEVar Y S) :
        (∫⁻ ω, min (Y ω) c ∂Q) ≤ ∫⁻ ω, X ω ∂Q := by
      simpa only [min_eq_left (hcap _)] using isMaxOn_iff.mp hmax Y hY
    -- Step 1: Choose one measurable slope that pairs nonpositively with every bounded direction.
    obtain ⟨r, hrMeas, hrBounds, hrBelow, hrOpt⟩ :=
      exists_measurable_cappedSlope hX hc hcap fun Y hY ⟨_, hBound⟩ ↦
        integral_direction_nonpos hX hY hc hcap hBound hOpt
    -- Step 2: Extend the slope budget to all e-variables and normalize it to a measure.
    obtain ⟨hFin, hBudget⟩ := lintegral_ofReal_mul_le_of_bounded_comparison
      hX hc hcap hrMeas hrBounds hrOpt
    obtain ⟨P, lam, hP, hPQ, hSlack, hEq⟩ :=
      exists_mem_effectiveSet_mul_rnDeriv_ae_eq_of_lintegral_mul_le hS hX.measurable
        (ENNReal.measurable_ofReal.comp hrMeas) hFin hBudget
    -- Step 3: Below the cap the slope is one. The slope never exceeds one.
    refine ⟨P, lam, hP, hPQ, hSlack, ?_⟩
    filter_upwards [hEq] with ω hω
    constructor
    · intro hlt
      refine (hcap ω).antisymm (le_of_not_gt fun h ↦ ?_)
      rw [hω, Function.comp_apply, hrBelow ω h, ENNReal.ofReal_one] at hlt
      exact (lt_irrefl _ hlt)
    · intro hgt
      rw [hω] at hgt
      exact ((not_lt_of_ge (ENNReal.ofReal_le_one.mpr (hrBounds ω).2)) hgt).elim
  · rintro ⟨P, lam, hP, hPQ, hSlack, hThreshold⟩
    apply isMaxOn_iff.mpr
    intro Y hY
    simpa only [min_eq_left (hcap _)] using
      hX.lintegral_min_le_of_threshold hS hY hc hcap hP hPQ lam hSlack hThreshold

end ProbabilityTheory
