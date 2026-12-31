/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.HarmonicWeight
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Convergence in measure of uniformly bounded functions, through `Lᵖ`

Under a finite measure, a sequence of uniformly bounded functions that converges in measure
converges in `Lᵖ` for `1 ≤ p < ∞`, by the convergence theorem of Vitali. Since `Lᵖ` is a normed
space, theorems on the convergent sequences of a normed space pass to convergence in measure. This
file does it for the averages with harmonic weights: if the averages `(1 / t) ∑ r < t, x r` of a
sequence `x` converge, so do the averages of `x r` weighted by `(p + q * h t r) ^ 2`, where
`h t r = ∑ s ∈ (r, t), 1 / s` is the harmonic weight `LMLExplore.harmonicWeight`. For a sequence in
a normed space this is `LMLExplore.tendsto_average_sq_add_mul_harmonicWeight_smul`.

## Main statements

* `MeasureTheory.TendstoInMeasure.exists_tendsto_toLp_of_norm_le`: under a finite measure, a
  sequence of functions of `Lᵖ`, `1 ≤ p < ∞`, bounded in norm by one constant, that converges in
  measure converges in `Lᵖ`.
* `MeasureTheory.TendstoInMeasure.average_sq_add_mul_harmonicWeight_smul`: under a finite measure,
  if the averages of almost everywhere strongly measurable functions `x r`, bounded in norm by one
  constant, converge in measure to `w`, their averages with the weights `(p + q * h t r) ^ 2`
  converge in measure to `(p ^ 2 + 2 p q + 2 q ^ 2) w`.
-/

public section

open Filter Finset LMLExplore

open scoped ENNReal Topology

namespace MeasureTheory

/-- Let a sequence of functions `f n`, bounded in norm by one constant `C` almost everywhere,
converge in measure to `g` under a finite measure. Then `g` is in `Lᵖ`, and `f n` converges to `g`
in `Lᵖ`, for every `1 ≤ p < ∞`. -/
theorem TendstoInMeasure.exists_tendsto_toLp_of_norm_le {α E : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {f : ℕ → α → E} {g : α → E} (hfg : TendstoInMeasure μ f atTop g)
    (hf : ∀ n, MemLp (f n) p μ) {C : ℝ} (hC : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ C) :
    ∃ hg : MemLp g p μ, Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hmeas (n : ℕ) := (hf n).aestronglyMeasurable
  have hC' (n : ℕ) : ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ ‖C‖ := (hC n).mono fun _ h ↦ h.trans (Real.le_norm_self C)
  have hg : MemLp g p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
      (eLpNorm_le_of_tendstoInMeasure (.of_forall fun n ↦ eLpNorm_mono_ae (hmeas n) (hC' n)) hfg
        hmeas).trans_lt (memLp_const C).eLpNorm_lt_top
  have hui : UnifIntegrable f p μ :=
    unifIntegrable_of Fact.out hp hmeas fun ε _ ↦ ⟨‖C‖₊ + 1, fun n ↦ ?_⟩
  · exact ⟨hg, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2
      (tendsto_Lp_finite_of_tendstoInMeasure Fact.out hp hmeas hg hui hfg)⟩
  -- the functions are smaller than `‖C‖ + 1`
  have h0 : {ω | ‖C‖₊ + 1 ≤ ‖f n ω‖₊}.indicator (f n) =ᵐ[μ] 0 := by
    filter_upwards [hC' n] with ω hω
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    rw [Set.mem_ofPred_eq, ← NNReal.coe_le_coe] at h
    push_cast at h
    linarith
  simp [eLpNorm_congr_ae h0]

/-- Let the functions `x r` be almost everywhere strongly measurable and bounded in norm by one
constant `C`, under a finite measure. If their averages `(1 / t) ∑ r < t, x r` converge in measure
to `w`, their averages with the weights `(p + q * h t r) ^ 2`, where `h t r` is the harmonic weight
`∑ s ∈ (r, t), 1 / s`, converge in measure to `(p ^ 2 + 2 p q + 2 q ^ 2) w`. -/
theorem TendstoInMeasure.average_sq_add_mul_harmonicWeight_smul {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℕ → Ω → E} {w : Ω → E} {C : ℝ}
    (hw : TendstoInMeasure μ (fun (t : ℕ) ω ↦ (t : ℝ)⁻¹ • ∑ r ∈ range t, x r ω) atTop w)
    (hx : ∀ r, AEStronglyMeasurable (x r) μ) (hC : ∀ r, ∀ᵐ ω ∂μ, ‖x r ω‖ ≤ C) (p q : ℝ) :
    TendstoInMeasure μ (fun (t : ℕ) ω ↦
      (t : ℝ)⁻¹ • ∑ r ∈ range t, (p + q * harmonicWeight t r) ^ 2 • x r ω) atTop
      fun ω ↦ (p ^ 2 + 2 * p * q + 2 * q ^ 2) • w ω := by
  have hx1 (r : ℕ) : MemLp (x r) 1 μ := .of_bound (hx r) C (hC r)
  -- the averages, as elements of `L¹`
  have hsum (c : ℕ → ℝ) (t : ℕ) :
      MemLp (fun ω ↦ (t : ℝ)⁻¹ • ∑ r ∈ range t, c r • x r ω) 1 μ :=
    (memLp_finsetSum _ fun r _ ↦ (hx1 r).const_smul (c r)).const_smul _
  have htoLp (c : ℕ → ℝ) (t : ℕ) : (hsum c t).toLp _ =
      (t : ℝ)⁻¹ • ∑ r ∈ range t, c r • (hx1 r).toLp (x r) := by
    simp_rw [← MemLp.toLp_const_smul]
    rw [← MemLp.toLp_finsetSum (memLp_finsetSum _ fun r _ ↦ (hx1 r).const_smul (c r))
      fun r ↦ (hx1 r).const_smul (c r), ← MemLp.toLp_const_smul]
    rfl -- the scalar multiple of a function, and its values
  have hsum1 (t : ℕ) : MemLp (fun ω ↦ (t : ℝ)⁻¹ • ∑ r ∈ range t, x r ω) 1 μ := by
    simpa only [Pi.one_apply, one_smul] using hsum 1 t
  have hbound (t : ℕ) : ∀ᵐ ω ∂μ, ‖(t : ℝ)⁻¹ • ∑ r ∈ range t, x r ω‖ ≤ C := by
    filter_upwards [ae_all_iff.2 hC] with ω hω
    rw [norm_smul, norm_inv, RCLike.norm_natCast]
    exact inv_mul_le_of_le_mul₀ (by positivity) ((norm_nonneg _).trans (hω 0))
      ((norm_sum_le_of_le _ fun r _ ↦ hω r).trans_eq (by simp))
  obtain ⟨hw1, hLp⟩ := hw.exists_tendsto_toLp_of_norm_le ENNReal.one_ne_top hsum1 hbound
  replace hLp : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ r ∈ range t, (hx1 r).toLp (x r)) atTop
      (𝓝 (hw1.toLp w)) :=
    hLp.congr fun t ↦ by simpa only [Pi.one_apply, one_smul] using htoLp 1 t
  have h := tendsto_average_sq_add_mul_harmonicWeight_smul hLp p q
  simp_rw [← htoLp, ← MemLp.toLp_const_smul] at h
  refine (tendstoInMeasure_of_tendsto_Lp h).congr (fun t ↦ ?_) ?_
  · exact MemLp.coeFn_toLp _
  · exact MemLp.coeFn_toLp _

end MeasureTheory
