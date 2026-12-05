/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.EValues.Utility.Log
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.Probability.ConditionalProbability

/-!
# Dual characterizations of the reverse information projection

Let `S` be a null of measures of mass at most one and `Q` a probability measure. The reverse
information projection `ripr Q S` minimizes the relative entropy from `Q` over the effective null
(Statlib's `ProbabilityTheory.maxUtility_eq_iInf_klIntegral_effectiveSet`). This file
characterizes it among the members of the effective null by first-order conditions, which need no
optimization: a member `R` of the effective null equivalent to `Q` is the reverse information
projection exactly when `∫⁻ dP/dR ∂Q ≤ 1` for every member `P` of the effective null, and exactly
when `∫ log (dP/dR) ∂Q ≤ 0` for every such `P` [LRR25, Theorem 3.6]. Here `dP/dR` is
`P.rnDeriv R`, the density of the part of `P` absolutely continuous with respect to `R`.

Without assuming `Q` equivalent to a member of the effective null, and for `Q` only a finite
measure, let `X` be the numeraire and `A = {X < ∞}`. A measure `R` in `Q(A) • effectiveSet S`,
absolutely continuous with respect to `Q` and with respect to which the restriction of `Q` to `A`
is absolutely continuous, is the reverse information projection exactly when
`∫⁻_A dP/dR ∂Q ≤ 1` for every member `P` of the effective null, and exactly when
`∫_A log (Q(A) · dP/dR) ∂Q ≤ 0` for every such `P` [LRR25, Theorem 3.13]. Under `Q` conditioned
on `A`, `X` is still the numeraire (`ProbabilityTheory.IsNumeraire.cond_ne_top`).

With densities with respect to a σ-finite reference measure, the conditions need only be checked
on the members of the null itself, in the linear form `∫⁻ p / r ∂Q ≤ 1` or in the logarithmic form
along segments `∫ log (((1 - t) r + t p) / r) ∂Q ≤ 0` [LRR25, Theorem 4.7]. The logarithmic form is
the condition through which [LRR25, Corollary 4.11] identifies the reverse information projection
as the limit of members of the null whose relative entropies from `Q` approach their infimum.

## Main statements

* `ProbabilityTheory.lintegral_rnDeriv_ripr_le_one`: for `Q` absolutely continuous with respect
  to `S`, every member `P` of the effective null has `∫⁻ dP/dP* ∂Q ≤ 1`, with `P*` the reverse
  information projection (one direction of [LRR25, Theorem 3.6]).
* `ProbabilityTheory.eq_ripr_of_lintegral_rnDeriv_ripr_left_le_one`: a member `R` of the
  effective null equivalent to `Q` with `∫⁻ dP*/dR ∂Q ≤ 1` is the reverse information projection
  `P*`.
* `ProbabilityTheory.tfae_eq_ripr`: **the dual characterizations of the reverse information
  projection** [LRR25, Theorem 3.6].
* `ProbabilityTheory.IsNumeraire.tfae_eq_ripr`: **the dual characterizations of the reverse
  information projection, for any alternative** [LRR25, Theorem 3.13]: for a finite measure `Q`
  with numeraire `X` and `A = {X < ∞}`, a measure `R ∈ Q(A) • effectiveSet S` with `R ≪ Q` and
  `Q.restrict A ≪ R` is the reverse information projection iff `∫⁻_A dP/dR ∂Q ≤ 1` for every
  member `P` of the effective null, iff `∫_A log (Q(A) · dP/dR) ∂Q ≤ 0` for every such `P`.
* `ProbabilityTheory.tfae_eq_ripr_of_dominated`: **the reverse information projection with a
  reference measure** [LRR25, Theorem 4.7]: with densities with respect to a reference measure,
  the dual conditions need only be checked on the members of the null.

## Implementation notes

As in the paper, the logarithmic condition gives `∫⁻ dP/dR ∂Q ≤ 1` by letting `t → 0` along
`(1 - t) R + t P`
(`ProbabilityTheory.lintegral_le_one_of_forall_eintegral_log_one_sub_add_mul_nonpos`). Applied to
`P = P*`, together with `∫⁻ dR/dP* ∂Q ≤ 1`, this gives `∫ (g + g⁻¹) ∂Q ≤ 2` for `g = dP*/dR`, while
`g + g⁻¹ ≥ 2` with equality only at `g = 1`, so that `R = P*`.

With a reference measure, the logarithmic condition along segments is concave in `p`, so that it
does not pass from the null to the effective null; it is equivalent to the linear condition
`∫⁻ p / r ∂Q ≤ 1`, which does.

This file is adapted from `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/Duality.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `ba7355f`. There, `R = P*` is derived from the
logarithmic condition through the midpoint of `R` and `P*`; here it goes through
`∫⁻ dP/dR ∂Q ≤ 1` and `eq_ripr_of_lintegral_rnDeriv_ripr_left_le_one`.
`ProbabilityTheory.IsNumeraire.tfae_eq_ripr` is adapted from the same file at commit
`d4a60a9b6c32b0d4cebc30cbf785ab6d74e772ef`; as in the paper, it reduces to
`ProbabilityTheory.tfae_eq_ripr` under `Q` conditioned on `{X < ∞}` when `Q(X < ∞) ≠ 0`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Set

open scoped ENNReal Pointwise

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q R μ : Measure Ω}

/-! ### Dual feasibility of the reverse information projection -/

/-- For a finite measure `Q` absolutely continuous with respect to a null `S` of measures of mass
at most one, the density of a σ-finite measure `μ` with respect to the reverse information
projection is, `Q`-almost surely, the numeraire times the density of `μ` with respect to `Q`. -/
lemma rnDeriv_ripr_eq_numeraire_mul_rnDeriv [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hQS : Q.AbsolutelyContinuousSet S) (μ : Measure Ω) [SigmaFinite μ] :
    μ.rnDeriv (ripr Q S) =ᵐ[Q] fun ω ↦ numeraire Q S ω * μ.rnDeriv Q ω := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv' (μ := μ) (absolutelyContinuous_ripr hS hQS),
    rnDeriv_ripr hS (hQS.ae_ne_top (isEVar_numeraire Q hS))] with ω h_chain h_num
  rw [← h_chain, Pi.mul_apply, h_num, mul_comm]

/-- For a finite measure `Q` absolutely continuous with respect to a null `S` of measures of mass
at most one, every member `μ` of the effective null has `∫⁻ dμ/dP* ∂Q ≤ 1`, with `P*` the reverse
information projection (one direction of [LRR25, Theorem 3.6]). -/
lemma lintegral_rnDeriv_ripr_le_one [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hQS : Q.AbsolutelyContinuousSet S) (hμ : μ ∈ effectiveSet S) :
    ∫⁻ ω, μ.rnDeriv (ripr Q S) ω ∂Q ≤ 1 := by
  have := isFiniteMeasure_of_mem_effectiveSet hS hμ
  rw [lintegral_congr_ae (rnDeriv_ripr_eq_numeraire_mul_rnDeriv hS hQS μ)]
  exact lintegral_mul_le_of_mem_effectiveSet hμ (isEVar_numeraire Q hS)

/-! ### The dual characterizations -/

/-- Let `S` be a null of measures of mass at most one and `R` a member of the effective null
equivalent to the probability measure `Q`. If `∫⁻ dP*/dR ∂Q ≤ 1` for the reverse information
projection `P*`, then `R = P*`. -/
lemma eq_ripr_of_lintegral_rnDeriv_ripr_left_le_one [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (hQR : Q ≪ R)
    (h : ∫⁻ ω, (ripr Q S).rnDeriv R ω ∂Q ≤ 1) :
    R = ripr Q S := by
  have hQS : Q.AbsolutelyContinuousSet S :=
    hQR.trans_absolutelyContinuousSet (absolutelyContinuousSet_of_mem_effectiveSet hR)
  have := isFiniteMeasure_of_mem_effectiveSet hS hR
  have := isFiniteMeasure_of_mem_effectiveSet hS (ripr_mem_effectiveSet Q hS)
  have hPQ : ripr Q S ≪ Q := withDensity_absolutelyContinuous _ _
  have hQP : Q ≪ ripr Q S := absolutelyContinuous_ripr hS hQS
  -- with `g = dP*/dR`, `g⁻¹ = dR/dP*` has mean at most `1` under `Q`, as `g` does
  have h_inv : ∫⁻ ω, ((ripr Q S).rnDeriv R ω)⁻¹ ∂Q ≤ 1 := by
    refine (lintegral_congr_ae ?_).trans_le (lintegral_rnDeriv_ripr_le_one hS hQS hR)
    filter_upwards [hQP.ae_le (Measure.inv_rnDeriv (hPQ.trans hQR))] with ω hω
    rw [← hω, Pi.inv_apply]
  -- so `g + g⁻¹`, which is at least `2`, has mean at most `2`: it is `2`, and `g = 1`
  have h_two : (fun _ ↦ 2) =ᵐ[Q] fun ω ↦ (ripr Q S).rnDeriv R ω + ((ripr Q S).rnDeriv R ω)⁻¹ := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω ↦ ENNReal.two_le_add_inv _)
      (by simp) (by fun_prop) ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one,
      ← one_add_one_eq_two]
    exact add_le_add h h_inv
  have h_one : (ripr Q S).rnDeriv R =ᵐ[R] 1 := by
    filter_upwards [hRQ.ae_le h_two] with ω hω using ENNReal.add_inv_eq_two_iff.mp hω.symm
  rw [← Measure.withDensity_rnDeriv_eq (ripr Q S) R (hPQ.trans hQR), withDensity_congr_ae h_one,
    withDensity_one]

/-- **The dual characterizations of the reverse information projection** [LRR25, Theorem 3.6].
Let `S` be a null of measures of mass at most one, `Q` a probability measure and `R` a member of
the effective null equivalent to `Q`. The following are equivalent: `R` is the reverse information
projection of `Q` on `S`; `∫⁻ dP/dR ∂Q ≤ 1` for every member `P` of the effective null;
`∫ log (dP/dR) ∂Q ≤ 0` for every member `P` of the effective null. Here `dP/dR` is
`P.rnDeriv R`, and `Q` is absolutely continuous with respect to `S`, as it is with respect to `R`.
-/
lemma tfae_eq_ripr [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (hQR : Q ≪ R) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ effectiveSet S, ∫⁻ ω, P.rnDeriv R ω ∂Q ≤ 1,
      ∀ P ∈ effectiveSet S, ∫ᵉ ω, ENNReal.log (P.rnDeriv R ω) ∂Q ≤ 0] := by
  have hQS : Q.AbsolutelyContinuousSet S :=
    hQR.trans_absolutelyContinuousSet (absolutelyContinuousSet_of_mem_effectiveSet hR)
  have := isFiniteMeasure_of_mem_effectiveSet hS hR
  tfae_have 1 → 2 := by
    rintro rfl P hP
    exact lintegral_rnDeriv_ripr_le_one hS hQS hP
  tfae_have 2 → 1 := fun h ↦
    eq_ripr_of_lintegral_rnDeriv_ripr_left_le_one hS hR hRQ hQR (h _ (ripr_mem_effectiveSet Q hS))
  tfae_have 2 → 3 := fun h P hP ↦
    eintegral_log_nonpos_of_lintegral_le_one (by fun_prop) (h P hP)
  -- the density of `(1 - t) R + t P` with respect to `R` is `1 - t + t dP/dR`
  tfae_have 3 → 2 := fun h P hP ↦ by
    have := isFiniteMeasure_of_mem_effectiveSet hS hP
    refine lintegral_le_one_of_forall_eintegral_log_one_sub_add_mul_nonpos (by fun_prop)
      fun t ht ↦ ?_
    refine (eintegral_congr_ae ?_).trans_le
      (h _ (convex_effectiveSet hR hP zero_le zero_le (tsub_add_cancel_of_le ht.2.le)))
    filter_upwards [hQR.ae_le (Measure.rnDeriv_smul_add_smul_self (μ := P) (ν := R)
      (a := 1 - t) (by simp) ht.2.ne_top)] with ω hω
    rw [hω]
  tfae_finish

/-! ### The dual characterizations for any alternative -/

/-- `ProbabilityTheory.IsNumeraire.tfae_eq_ripr` when `Q(X < ∞) ≠ 0`: the three conditions are
those of `ProbabilityTheory.tfae_eq_ripr` under the probability measure `Q[|X < ∞]`. -/
private lemma IsNumeraire.tfae_eq_ripr_of_ne_zero [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    {X : Ω → ℝ≥0∞} (hX : IsNumeraire X S Q) (hRQ : R ≪ Q)
    (hQR : Q.restrict {ω | X ω ≠ ∞} ≪ R) (hRS : R ∈ Q {ω | X ω ≠ ∞} • effectiveSet S)
    (h0 : Q {ω | X ω ≠ ∞} ≠ 0) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ effectiveSet S, ∫⁻ ω in {ω | X ω ≠ ∞}, P.rnDeriv R ω ∂Q ≤ 1,
      ∀ P ∈ effectiveSet S,
        ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Q {ω | X ω ≠ ∞} * P.rnDeriv R ω) ∂Q ≤ 0] := by
  set A := {ω | X ω ≠ ∞}
  obtain ⟨R₀, hR₀, rfl⟩ := Set.mem_smul_set.mp hRS
  have hA_top : Q A ≠ ∞ := measure_ne_top _ _
  have : IsProbabilityMeasure Q[|A] := cond_isProbabilityMeasure h0
  have : IsFiniteMeasure R₀ := isFiniteMeasure_of_mem_effectiveSet hS hR₀
  -- Step 1: `R₀` is equivalent to `Q[|A]`; it lives on `A`, as `X` is an e-variable for it.
  have hR₀A : R₀.restrict A = R₀ :=
    Measure.restrict_eq_self_of_ae_mem ((isEVar_effectiveSet_iff.mpr hX.isEVar).ae_ne_top hR₀)
  have hR₀Q : R₀ ≪ Q[|A] := by
    rw [← hR₀A]
    exact (((Measure.absolutelyContinuous_smul h0).trans hRQ).restrict A).trans
      (restrict_absolutelyContinuous_cond hA_top)
  have hQR₀ : Q[|A] ≪ R₀ := by
    -- `Q[|A]` is `(Q A)⁻¹ • Q.restrict A` by definition of `ProbabilityTheory.cond`
    rw [cond]
    exact Measure.smul_absolutelyContinuous.trans (hQR.trans Measure.smul_absolutelyContinuous)
  -- Step 2: the three conditions are those of `tfae_eq_ripr` for `R₀` under `Q[|A]`.
  have h1 : Q A • R₀ = ripr Q S ↔ R₀ = ripr Q[|A] S := by
    rw [hX.ripr_cond_ne_top hS]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, smul_smul, ENNReal.inv_mul_cancel h0 hA_top, one_smul]
    · rw [h, smul_smul, ENNReal.mul_inv_cancel h0 hA_top, one_smul]
  have h_rnDeriv (P : Measure Ω) (hP : P ∈ effectiveSet S) :
      P.rnDeriv (Q A • R₀) =ᵐ[Q.restrict A] fun ω ↦ (Q A)⁻¹ * P.rnDeriv R₀ ω := by
    have : IsFiniteMeasure P := isFiniteMeasure_of_mem_effectiveSet hS hP
    filter_upwards [(hQR.trans Measure.smul_absolutelyContinuous).ae_le
      (Measure.rnDeriv_smul_right_of_ne_top P R₀ h0 hA_top)] with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul]
  have h2 (P : Measure Ω) (hP : P ∈ effectiveSet S) :
      ∫⁻ ω in A, P.rnDeriv (Q A • R₀) ω ∂Q = ∫⁻ ω, P.rnDeriv R₀ ω ∂Q[|A] := by
    -- `Q[|A]` is `(Q A)⁻¹ • Q.restrict A` by definition of `ProbabilityTheory.cond`
    rw [lintegral_congr_ae (h_rnDeriv P hP), lintegral_const_mul _ (by fun_prop), cond]
    simp
  have h3 (P : Measure Ω) (hP : P ∈ effectiveSet S) :
      ∫ᵉ ω in A, ENNReal.log (Q A * P.rnDeriv (Q A • R₀) ω) ∂Q ≤ 0 ↔
        ∫ᵉ ω, ENNReal.log (P.rnDeriv R₀ ω) ∂Q[|A] ≤ 0 := by
    have h_eq : ∫ᵉ ω in A, ENNReal.log (Q A * P.rnDeriv (Q A • R₀) ω) ∂Q =
        ∫ᵉ ω in A, ENNReal.log (P.rnDeriv R₀ ω) ∂Q := by
      refine eintegral_congr_ae ?_
      filter_upwards [h_rnDeriv P hP] with ω hω
      rw [hω, ← mul_assoc, ENNReal.mul_inv_cancel h0 hA_top, one_mul]
    have h_pos : (0 : EReal) < ((Q A)⁻¹ : ℝ≥0∞) :=
      EReal.coe_ennreal_pos.mpr (ENNReal.inv_pos.mpr hA_top)
    -- `Q[|A]` is `(Q A)⁻¹ • Q.restrict A` by definition of `ProbabilityTheory.cond`
    rw [h_eq, cond, eintegral_smul_measure (ENNReal.inv_ne_top.mpr h0), EReal.mul_nonpos_iff]
    simp [h_pos.le, h_pos.not_ge]
  -- Step 3: conclude with `tfae_eq_ripr`.
  rw [h1, forall₂_congr fun P hP ↦ by rw [h2 P hP], forall₂_congr h3]
  exact tfae_eq_ripr hS hR₀ hR₀Q hQR₀

/-- **The dual characterizations of the reverse information projection, for any alternative**
[LRR25, Theorem 3.13]. Let `S` be a null of measures of mass at most one, `X` the numeraire under
a finite measure `Q`, `A = {X < ∞}`, and `R` a measure absolutely continuous with respect to `Q`,
with respect to which the restriction of `Q` to `A` is absolutely continuous, and that is `Q(A)`
times a member of the effective null. The following are equivalent: `R` is the reverse
information projection; `∫⁻_A dP/dR ∂Q ≤ 1` for every member `P` of the effective null;
`∫_A log (Q(A) dP/dR) ∂Q ≤ 0` for every member `P` of the effective null. Here `dP/dR` is
`P.rnDeriv R`. The reverse information projection satisfies the hypotheses on `R`
(`ProbabilityTheory.IsNumeraire.ripr_absolutelyContinuous_restrict`,
`ProbabilityTheory.IsNumeraire.restrict_absolutelyContinuous_ripr` and
`ProbabilityTheory.IsNumeraire.ripr_mem_smul_effectiveSet`). -/
lemma IsNumeraire.tfae_eq_ripr [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    {X : Ω → ℝ≥0∞} (hX : IsNumeraire X S Q) (hRQ : R ≪ Q)
    (hQR : Q.restrict {ω | X ω ≠ ∞} ≪ R) (hRS : R ∈ Q {ω | X ω ≠ ∞} • effectiveSet S) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ effectiveSet S, ∫⁻ ω in {ω | X ω ≠ ∞}, P.rnDeriv R ω ∂Q ≤ 1,
      ∀ P ∈ effectiveSet S,
        ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Q {ω | X ω ≠ ∞} * P.rnDeriv R ω) ∂Q ≤ 0] := by
  rcases eq_or_ne (Q {ω | X ω ≠ ∞}) 0 with h0 | h0
  · -- if `Q(X < ∞) = 0`, then `R = 0 = ripr Q S` and the integrals over `{X < ∞}` vanish
    have h_restrict : Q.restrict {ω | X ω ≠ ∞} = 0 := Measure.restrict_eq_zero.mpr h0
    obtain ⟨R₀, -, rfl⟩ := Set.mem_smul_set.mp hRS
    have h1 : Q {ω | X ω ≠ ∞} • R₀ = ripr Q S := by
      rw [hX.ripr_eq_restrict hS, h_restrict, withDensity_zero_left, h0, zero_smul]
    tfae_have 1 ↔ 2 := iff_of_true h1 (by simp [h_restrict])
    tfae_have 1 ↔ 3 := iff_of_true h1 (by simp [h_restrict])
    tfae_finish
  · exact hX.tfae_eq_ripr_of_ne_zero hS hRQ hQR hRS h0

/-! ### With a reference measure -/

/-- **The reverse information projection with a reference measure** [LRR25, Theorem 4.7]. Let the
members of a null `S` have mass at most one and be absolutely continuous with respect to a
σ-finite measure `μ`, and let `R` be a member of the effective null equivalent to the probability
measure `Q`. With `p` and `r` the densities of `P ∈ S` and `R` with respect to `μ`, the following
are equivalent: `R` is the reverse information projection; `∫⁻ p / r ∂Q ≤ 1` for every `P ∈ S`
[LRR25, (4.3)]; and `∫ log (((1 - t) r + t p) / r) ∂Q ≤ 0` for every `t ∈ (0, 1)` and every
`P ∈ S` [LRR25, (4.4)]. The conditions need only be checked on `S`, not on the effective null as
in `ProbabilityTheory.tfae_eq_ripr`. The paper's hypotheses that `Q ≪ μ` and that `Q` is
absolutely continuous with respect to `S` follow from `Q ≪ R`. -/
lemma tfae_eq_ripr_of_dominated [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q)
    (hQR : Q ≪ R) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ S, ∫⁻ ω, P.rnDeriv μ ω / R.rnDeriv μ ω ∂Q ≤ 1,
      ∀ P ∈ S, ∀ t ∈ Ioo (0 : ℝ≥0∞) 1,
        ∫ᵉ ω, ENNReal.log (((1 - t) * R.rnDeriv μ ω + t * P.rnDeriv μ ω) / R.rnDeriv μ ω) ∂Q
          ≤ 0] := by
  have := isFiniteMeasure_of_mem_effectiveSet hS hR
  have hRμ : R ≪ μ := absolutelyContinuous_of_mem_effectiveSet hR hSμ
  have hQμ : Q ≪ μ := hQR.trans hRμ
  have hQS : Q.AbsolutelyContinuousSet S :=
    hQR.trans_absolutelyContinuousSet (absolutelyContinuousSet_of_mem_effectiveSet hR)
  -- `p / r` is `Q`-almost surely the density `dP/dR`
  have h_div (P : Measure Ω) (hP : P ∈ S) :
      (fun ω ↦ P.rnDeriv μ ω / R.rnDeriv μ ω) =ᵐ[Q] P.rnDeriv R :=
    have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
    hQR.ae_le (Measure.rnDeriv_eq_div (hSμ P hP) hRμ).symm
  tfae_have 1 → 2 := by
    rintro rfl P hP
    rw [lintegral_congr_ae (h_div P hP)]
    exact lintegral_rnDeriv_ripr_le_one hS hQS (subset_effectiveSet hP)
  tfae_have 2 → 1 := fun h ↦ by
    have hX := (isNumeraire_div_rnDeriv_iff hS hSμ hQμ hR hQR).mpr h
    have h_eq : (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) =ᵐ[Q] Q.rnDeriv R :=
      hQR.ae_le (Measure.rnDeriv_eq_div hQμ hRμ).symm
    rw [hX.ripr_eq hS]
    calc R = Q.withDensity (R.rnDeriv Q) := (Measure.withDensity_rnDeriv_eq R Q hRQ).symm
    _ = Q.withDensity fun ω ↦ (Q.rnDeriv μ ω / R.rnDeriv μ ω)⁻¹ := by
      refine withDensity_congr_ae ?_
      filter_upwards [h_eq, Measure.inv_rnDeriv hQR] with ω hω h_inv
      rw [hω, ← h_inv, Pi.inv_apply]
  -- `((1 - t) r + t p) / r = 1 - t + t p / r` where `r` is positive and finite
  tfae_have 2 ↔ 3 := by
    have hr_pos : ∀ᵐ ω ∂Q, R.rnDeriv μ ω ≠ 0 := by
      filter_upwards [hQR.ae_le (Measure.rnDeriv_pos hRμ)] with ω hω using hω.ne'
    have hr_top : ∀ᵐ ω ∂Q, R.rnDeriv μ ω ≠ ∞ := hQμ.ae_le (Measure.rnDeriv_ne_top R μ)
    refine forall₂_congr fun P hP ↦ ?_
    rw [lintegral_le_one_iff_forall_eintegral_log_one_sub_add_mul_nonpos (by fun_prop)]
    refine forall₂_congr fun t ht ↦ ?_
    rw [eintegral_congr_ae ?_]
    filter_upwards [hr_pos, hr_top] with ω h0 htop
    rw [ENNReal.add_div, mul_div_assoc, ENNReal.div_self h0 htop, mul_one, mul_div_assoc]
  tfae_finish

end ProbabilityTheory
