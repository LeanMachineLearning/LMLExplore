/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.EProcess.LevelStoppingTime
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.PowerOne.FiniteBlock

/-!
# Power one against one alternative

Observations are i.i.d. on a measurable space `𝓧`, the coordinates of `ℕ → 𝓧` with the filtration
`Filtration.piLT`, under a null `S₁` of probability measures, and the alternative is the i.i.d. law
of one probability measure `Q`. Write `a k = maxLogGrowth Q S₁ k` for the maximal expected
logarithm under `Q ^ k` of an e-variable of `k` observations, and `d = bipolarRate Q S₁` for the
bipolar rate. Power-one sequential tests against `Q` exist exactly when `Q ^ k` lies outside the
effective null of the `k`-sample null for some `k`, exactly when `a k > 0` for some `k`, exactly
when `d > 0` [RR26, Theorem 3.14]: the alternatives against which the i.i.d. null can be tested
with power one are those against which evidence grows at a positive rate.

A level-`α` power-one test, `α < 1`, has rejection events of finitely many observations, one of
which has a probability under `Q ^ k` larger than its largest probability under the `k`-sample
null (`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae`), which no member of the
effective null has (`ProbabilityTheory.measure_le_iSup_of_mem_effectiveSet`). Conversely, a measure
outside the effective null is detected by a test of `k` observations with power larger than its
level (`ProbabilityTheory.exists_powered_test_iff`), and one such test gives power-one sequential
tests. The growth `a k` vanishes exactly when `Q ^ k` is in the effective null
(`ProbabilityTheory.maxLogGrowth_eq_zero_iff_pi_mem_effectiveSet_sampleNull`), and the bipolar
rate vanishes exactly when `Q` is in the i.i.d. saturation of `S₁`
(`ProbabilityTheory.bipolarRate_eq_zero_iff_mem_iidSaturation`). The last claim of
[RR26, Theorem 3.14], that `a n > 0` and `Q ^ n` lies outside the effective null for every
`n ≥ k` once this holds at `k`, is `ProbabilityTheory.monotone_maxLogGrowth`.

## Main statements

* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_bipolarRate_tfae`: the equivalent
  conditions for power one against one alternative [RR26, Theorem 3.14].

## Implementation notes

The paper's `k` ranges over the positive integers. Here `k = 0` is allowed: `Q ^ 0` lies outside
the effective null of the `0`-sample null, and `a 0 > 0`, only when the null is empty, and then
every condition holds. The level-`α` tests of the first condition are those of every level
`α ≠ 0`, as in `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae`; the paper states
them for `α ∈ (0, 1)`.

## References

* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- **Power one against one alternative** [RR26, Theorem 3.14]. Let `S₁` be a null of probability
measures and `Q` a probability measure on a measurable space `𝓧`; the observations are i.i.d.,
with the filtration `Filtration.piLT`. The following are equivalent:
1. for every `α ≠ 0`, a level-`α` sequential test for the i.i.d. null is finite almost surely
   under the i.i.d. law of `Q`;
2. the same for some `α < 1`;
3. for some `k`, `Q ^ k` is outside the effective null of the `k`-sample null;
4. for some `k`, the maximal expected logarithm `maxLogGrowth Q S₁ k` under `Q ^ k` of an
   e-variable of `k` observations is positive;
5. the bipolar rate `bipolarRate Q S₁` is positive;
6. `Q` is outside the i.i.d. saturation of `S₁`. -/
theorem exists_isLevelStoppingTime_ae_lt_top_bipolarRate_tfae
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    List.TFAE [
      ∀ α : ℝ≥0∞, α ≠ 0 →
        ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤,
      ∃ α : ℝ≥0∞, α < 1 ∧
        ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤,
      ∃ k, (Measure.pi fun _ : Fin k ↦ Q) ∉ effectiveSet (sampleNull S₁ k),
      ∃ k, 0 < maxLogGrowth Q S₁ k,
      0 < bipolarRate Q S₁,
      Q ∉ iidSaturation S₁] := by
  have hS₁' : ∀ P ∈ S₁, P univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  -- the conditions of `exists_isLevelStoppingTime_ae_lt_top_tfae` for the class `{Q}`
  have h := exists_isLevelStoppingTime_ae_lt_top_tfae hS₁ {Q}
  have hQ {p : Measure 𝓧 → Prop} :
      (∀ (Q' : Measure 𝓧) [IsProbabilityMeasure Q'], Q' ∈ ({Q} : Set (Measure 𝓧)) → p Q') ↔
        p Q :=
    ⟨fun hp ↦ hp Q (mem_singleton Q), fun hp Q' _ hQ' ↦ by rwa [mem_singleton_iff.1 hQ']⟩
  simp only [hQ] at h
  tfae_have 1 ↔ 2 := h.out 2 1
  tfae_have 2 → 3 := fun hpow ↦ by
    -- an event of `k` observations that is more likely under `Q ^ k` than under the null
    obtain ⟨n, B, hB, hBQ⟩ := (h.out 1 5).1 hpow
    obtain ⟨m, hm⟩ := hBQ
    refine ⟨n m, fun hQk ↦ hm.not_ge ?_⟩
    rw [← iSup_image (f := fun P ↦ Measure.pi fun _ : Fin (n m) ↦ P) (g := fun μ ↦ μ (B m)),
      ← sampleNull_def]
    exact measure_le_iSup_of_mem_effectiveSet hQk (hB m)
  tfae_have 3 → 2 := fun ⟨k, hk⟩ ↦ by
    -- a test of `k` observations with power larger than its level, with real values
    obtain ⟨α, -, hα1, φ, hφ, hφQ⟩ := (exists_powered_test_iff _).2 hk
    have hint (μ : Measure (Fin k → 𝓧)) : ∫ x, (φ x).toReal ∂μ = (∫⁻ x, φ x ∂μ).toReal :=
      integral_toReal hφ.measurable.aemeasurable
        (ae_of_all _ fun x ↦ (hφ.le_one x).trans_lt ENNReal.one_lt_top)
    have hαtop : α ≠ ∞ := hα1.ne_top
    have h16 := (h.out 1 6).2
    refine h16 ⟨fun _ ↦ k, fun _ x ↦ (φ x).toReal, fun _ ↦ α.toReal,
      fun _ ↦ hφ.measurable.ennreal_toReal, fun _ x ↦ ⟨ENNReal.toReal_nonneg,
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hφ.le_one x)⟩,
      fun _ P hP ↦ ?_, 0, ?_⟩
    · rw [hint]
      exact ENNReal.toReal_mono hαtop (hφ.lintegral_le _ (pi_mem_sampleNull hP))
    · rw [hint]
      refine (ENNReal.toReal_lt_toReal hαtop (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)).2 hφQ
      exact (lintegral_mono hφ.le_one).trans (by simp)
  tfae_have 3 → 4 := fun ⟨k, hk⟩ ↦ ⟨k, (maxLogGrowth_nonneg Q hS₁' k).lt_of_ne fun h0 ↦
    hk ((maxLogGrowth_eq_zero_iff_pi_mem_effectiveSet_sampleNull Q hS₁' k).1 h0.symm)⟩
  tfae_have 4 → 5 := fun ⟨k, hk⟩ ↦ (bipolarRate_nonneg Q hS₁').lt_of_ne fun hd ↦ by
    have h_le := (monotone_maxLogGrowth Q hS₁' k.le_succ).trans
      (maxLogGrowth_le_mul_bipolarRate Q S₁ k.succ_ne_zero)
    rw [← hd, mul_zero] at h_le
    exact hk.not_ge h_le
  tfae_have 5 → 6 := fun hd hQS ↦
    hd.ne' ((bipolarRate_eq_zero_iff_mem_iidSaturation Q hS₁').2 hQS)
  tfae_have 6 → 3 := fun hQS ↦ by
    simp only [mem_iidSaturation_iff, not_and, not_forall] at hQS
    obtain ⟨k, -, hk⟩ := hQS inferInstance
    exact ⟨k, hk⟩
  tfae_finish

end ProbabilityTheory
