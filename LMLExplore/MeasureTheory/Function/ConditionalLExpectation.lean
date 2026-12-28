/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Comparison, pasting, monotone limits and change of measure of conditional Lebesgue expectations

Four facts about Mathlib's conditional expectation `P⁻[X|m]` of an `ℝ≥0∞`-valued function, which
needs no integrability of `X`:
* it is almost everywhere below an `m`-measurable function `Y` exactly when the set integrals of
  `X` over `m`-measurable sets are below those of `Y`;
* it commutes with pasting two functions along an `m`-measurable set;
* it commutes with the supremum of a nondecreasing sequence of almost everywhere measurable
  functions, the conditional form of the monotone convergence theorem;
* when `P` is replaced by a measure with an `m`-measurable density with respect to `P`, it is
  unchanged almost everywhere for the new measure, if `X` is almost everywhere measurable.

The first two need no measurability of `X` either. The second fact makes the conditional
expectations of the values of a process at the stopping times after a given time a family directed
upward, the step behind the Snell envelope of optimal stopping. With the fourth, the Snell envelopes
under several laws can be compared.

## Main statements

* `MeasureTheory.condLExp_ae_le_iff_forall_setLIntegral_le`: comparison with an `m`-measurable
  function through set integrals.
* `MeasureTheory.condLExp_piecewise`: `P⁻[s.piecewise X Y|m] =ᵐ[P] s.piecewise P⁻[X|m] P⁻[Y|m]`
  for an `m`-measurable set `s`.
* `MeasureTheory.condLExp_iSup`: `P⁻[⨆ n, X n|m] =ᵐ[P] ⨆ n, P⁻[X n|m]` for almost everywhere
  measurable functions `X n` that are almost everywhere nondecreasing in `n`.
* `MeasureTheory.condLExp_withDensity_of_measurable`:
  `(P.withDensity g)⁻[X|m] =ᵐ[P.withDensity g] P⁻[X|m]` for an `m`-measurable density `g` and an
  almost everywhere measurable `X`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ≥0∞}

/-- For a sub-σ-algebra `m` on which `P` is σ-finite and an `m`-measurable `Y`, the conditional
expectation `P⁻[X|m]` is almost everywhere below `Y` exactly when the integral of `X` over every
`m`-measurable set is at most that of `Y`. -/
theorem condLExp_ae_le_iff_forall_setLIntegral_le (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    (hY : Measurable[m] Y) :
    P⁻[X|m] ≤ᵐ[P] Y ↔ ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · rw [← setLIntegral_condLExp hm P X hs]
    exact lintegral_mono_ae (ae_restrict_of_ae h)
  · refine ae_le_of_ae_le_trim (hm := hm) <| ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (μ := P.trim hm) (measurable_condLExp _ _ _) fun s hs _ ↦ ?_
    rw [setLIntegral_condLExp_trim hm _ _ hs, setLIntegral_trim hm hY hs]
    exact h s hs

/-- The conditional expectation given `m` of two functions pasted along an `m`-measurable set is
almost everywhere the pasting of their conditional expectations. No measurability or
integrability of the functions is needed. -/
theorem condLExp_piecewise (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)] {s : Set Ω}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet[m] s) (X Y : Ω → ℝ≥0∞) :
    P⁻[s.piecewise X Y|m] =ᵐ[P] s.piecewise P⁻[X|m] P⁻[Y|m] := by
  refine (ae_eq_condLExp hm P _
    ((measurable_condLExp m P X).piecewise hs (measurable_condLExp m P Y)) fun t ht ↦ ?_).symm
  have hs' : MeasurableSet s := hm s hs
  have ht' : MeasurableSet t := hm t ht
  -- Split `t` along `s`; on each part both sides reduce to one conditional expectation.
  rw [← lintegral_inter_add_sdiff _ t hs', ← lintegral_inter_add_sdiff (s.piecewise X Y) t hs']
  congr 1
  · calc ∫⁻ ω in t ∩ s, s.piecewise P⁻[X|m] P⁻[Y|m] ω ∂P = ∫⁻ ω in t ∩ s, P⁻[X|m] ω ∂P :=
          setLIntegral_congr_fun (ht'.inter hs') fun ω hω ↦ piecewise_eq_of_mem _ _ _ hω.2
      _ = ∫⁻ ω in t ∩ s, X ω ∂P := setLIntegral_condLExp hm P X (ht.inter hs)
      _ = ∫⁻ ω in t ∩ s, s.piecewise X Y ω ∂P :=
          (setLIntegral_congr_fun (ht'.inter hs') fun ω hω ↦ piecewise_eq_of_mem s X Y hω.2).symm
  · calc ∫⁻ ω in t \ s, s.piecewise P⁻[X|m] P⁻[Y|m] ω ∂P = ∫⁻ ω in t \ s, P⁻[Y|m] ω ∂P :=
          setLIntegral_congr_fun (ht'.diff hs') fun ω hω ↦ piecewise_eq_of_notMem _ _ _ hω.2
      _ = ∫⁻ ω in t \ s, Y ω ∂P := setLIntegral_condLExp hm P Y (ht.diff hs)
      _ = ∫⁻ ω in t \ s, s.piecewise X Y ω ∂P :=
          (setLIntegral_congr_fun (ht'.diff hs') fun ω hω ↦ piecewise_eq_of_notMem s X Y hω.2).symm

/-- **Conditional monotone convergence theorem.** For almost everywhere measurable functions `X n`
with values in `ℝ≥0∞`, almost everywhere nondecreasing in `n`, the conditional expectation given `m`
of their supremum is almost everywhere the supremum of their conditional expectations. -/
theorem condLExp_iSup {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P)
    (h_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ X n ω) :
    P⁻[fun ω ↦ ⨆ n, X n ω|m] =ᵐ[P] fun ω ↦ ⨆ n, P⁻[X n|m] ω := by
  by_cases hm : m ≤ mΩ
  swap; · simp [condLExp_of_not_le hm, Pi.zero_def]
  by_cases hσ : SigmaFinite (P.trim hm)
  swap; · simp [condLExp_of_not_sigmaFinite hm hσ, Pi.zero_def]
  have h_mono' : ∀ᵐ ω ∂P, Monotone fun n ↦ P⁻[X n|m] ω := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ condLExp_mono (mΩ := m)
      (h_mono.mono fun ω hω ↦ hω n.le_succ)] with ω hω using monotone_nat_of_le_succ hω
  refine (ae_eq_condLExp hm P _ (by fun_prop) fun s hs ↦ ?_).symm
  rw [lintegral_iSup' (fun n ↦ by fun_prop) (ae_restrict_of_ae h_mono'),
    lintegral_iSup' (fun n ↦ (hX n).restrict) (ae_restrict_of_ae h_mono)]
  simp_rw [setLIntegral_condLExp hm P _ hs]

/-- **Densities known at `m` do not change conditional expectations given `m`.** For an
`m`-measurable density `g`, the conditional expectations of `X` given `m` under `P.withDensity g`
and under `P` are equal almost everywhere for `P.withDensity g`. -/
theorem condLExp_withDensity_of_measurable (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)] {g : Ω → ℝ≥0∞}
    [SigmaFinite ((P.withDensity g).trim hm)] (hg : Measurable[m] g) (hX : AEMeasurable X P) :
    (P.withDensity g)⁻[X|m] =ᵐ[P.withDensity g] P⁻[X|m] := by
  refine (ae_eq_condLExp hm _ X (measurable_condLExp m P X) fun t ht ↦ ?_).symm
  have hg' : AEMeasurable g P := (hg.mono hm le_rfl).aemeasurable
  rw [setLIntegral_withDensity_eq_lintegral_mul₀ hg' (by fun_prop) (hm t ht),
    setLIntegral_withDensity_eq_lintegral_mul₀ hg' hX (hm t ht)]
  exact TauCeti.MeasureTheory.setLIntegral_mul_condLExp hm hX hg ht

end MeasureTheory
