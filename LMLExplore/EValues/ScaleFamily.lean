/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Kernel.Disintegration.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Domination
import LMLExplore.MeasureTheory.Group.Convolution
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.Probability.Distributions.Laplace
import LMLExplore.Probability.Kernel.Disintegration.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.WithDensity
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.ChainRule
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.EIntegral

/-!
# GROW e-variables for a scale family

A scale family is written in log-polar coordinates: the data are pairs `(u, m) ∈ ℝ × M` of a
log-radius `u` and a direction `m` in any measurable space `M`, and the group `ℝ` of log-scales acts
by `t • (u, m) = (u + t, m)`.
* The alternative at log-scale `t`, `scaleAlt Q t`, is the image of a fixed law `Q` of `(u, m)` by
  the shift of the log-radius by `t`. The direction has the same law `Q.snd` under every
  alternative, and the log-radius need not be independent of it.
* The null is the family `Set.range (scaleAlt Q₀)` of the shifts of a fixed law `Q₀`, the composite
  null of all scales. Its log-radius may depend on the direction: `κ₀` denotes a conditional law of
  the log-radius under `Q₀` given the direction, a Markov kernel with
  `(Q₀.map Prod.swap).IsCondKernel κ₀` (Mathlib's `Measure.condKernel` is one).
* The product null at log-scale `t`, `scaleNull ν π₀ t`, is the law under which the log-radius is
  `t` plus a variable of law `ν`, independent of the direction, which has law `π₀`. It is the shift
  `scaleAlt (ν.prod π₀) t` (`scaleNull_eq_scaleAlt`), with the constant conditional law `ν`.

The *GROW* criterion asks for an e-variable `X` for the composite null that maximizes the worst-case
growth `inf_t E_{Q_t} [log X]` over the alternatives [GdHK24]. Let `D = KL(Q.snd ‖ Q₀.snd)` be the
relative entropy of the laws of the direction. If the log-radius has a first moment under `Q`, and
under the null given the direction, averaged over the law `Q.snd` of the direction under the
alternative (`Integrable Prod.snd (Q.snd ⊗ₘ κ₀)`):
* every e-variable `X` satisfies `inf_t E_{Q_t} [log X] ≤ D`;
* the likelihood ratio of the direction, `T (u, m) = dQ.snd/dQ₀.snd (m)`, is an e-variable with
  `E_{Q_t} [log T] = D` for every `t`, when `Q.snd ≪ Q₀.snd`.
So `T` is GROW, and the GROW value is `D`. For the product null, the moment condition is a first
moment under `ν`. The t-test is the case of a product null with `(u, m) = (log ‖Y‖, Y / ‖Y‖)`,
`ν` the law of `log ‖Z‖` and `π₀` the law of `Z / ‖Z‖` for a standard Gaussian vector `Z`: there
`T` is the Bayes factor of the t-test with a prior on the effect size, and the moment condition
under `Q` asks for a logarithmic moment of the prior, where [GdHK24, Theorem 2] and
[PLdHG24, Theorem 2] assume a moment of positive order [EVR26, Note 29].

The proof bounds the relative entropy between mixtures over the log-scale. For a prior `ρ` whose
translates by `u` are at most `exp (b |u|) • ρ`, as the Laplace law of rate `b` is,
`KL(∫ Q_t ρ(dt) ‖ ∫ P_t ρ(dt)) ≤ D + b (E_Q |u| + E |u|)`, the second expectation being that of
the moment condition on the null. Every e-variable for the null is an e-variable for the mixture
of the nulls, so its expected logarithm under the mixture of the alternatives is at most that
relative entropy (`ProbabilityTheory.IsEVar.eintegral_eintegral_log_le_klDiv_bind`), and the worst
case over `t` is at most the average over `ρ`. Letting `b → 0` gives the bound `D`.

## Main definitions

* `ProbabilityTheory.scaleAlt Q t`: the alternative of the scale family at log-scale `t`, and the
  member of the null `Set.range (scaleAlt Q₀)` at log-scale `t`.
* `ProbabilityTheory.scaleNull ν π₀ t`: the product null of the scale family at log-scale `t`.

## Main statements

* `ProbabilityTheory.klDiv_bind_scaleAlt_le_of_isCondKernel`: for a prior `ρ` whose translates by
  `u` are at most `exp (b |u|) • ρ`, `KL(Q_ρ ‖ P_ρ) ≤ D + b (E_Q |u| + E |u|)`;
  `ProbabilityTheory.klDiv_bind_scaleAlt_le`: its case of a product null, with `E_ν |u|`.
* `ProbabilityTheory.exists_eintegral_eintegral_log_scaleAlt_le_of_isCondKernel`: for every
  `ε > 0` there is a prior `ρ` with `∫ E_{Q_t} [log X] ρ(dt) ≤ D + ε` for every e-variable `X`;
  `ProbabilityTheory.exists_eintegral_eintegral_log_scaleAlt_le`: its case of a product null.
* `ProbabilityTheory.iInf_eintegral_log_scaleAlt_le_of_isCondKernel`: the GROW bound,
  `inf_t E_{Q_t} [log X] ≤ D` for every e-variable `X`;
  `ProbabilityTheory.iInf_eintegral_log_scaleAlt_le`: its case of a product null.
* `ProbabilityTheory.isEVar_rnDeriv_snd_scaleAlt`, `ProbabilityTheory.isEVar_rnDeriv_snd_scaleNull`,
  `ProbabilityTheory.eintegral_log_rnDeriv_snd_scaleAlt`: the likelihood ratio `T` of the
  direction is an e-variable with `E_{Q_t} [log T] = D` for every `t`.
* `ProbabilityTheory.isGreatest_iInf_eintegral_log_scaleAlt_of_isCondKernel`: `D` is the largest
  worst-case growth of an e-variable for the null, attained by `T`;
  `ProbabilityTheory.isGreatest_iInf_eintegral_log_scaleAlt`: its case of a product null.

## Implementation notes

The proof follows [EVR26, Note 29], with one change that gives a better bound under weaker
hypotheses. The mixture of the alternatives is the law of `(u + t, m)` for `(u, m) ∼ Q` and
`t ∼ ρ` independent. Read with the direction first, the mixture of the nulls is `Q₀.snd ⊗ₘ η`,
where `η m = ρ ∗ κ₀ m` is the convolution of the prior with the conditional law of the
log-radius. The chain rule for a composition-product reference measure (Statlib's
`InformationTheory.klDiv_compProd_eq_klDiv_fst_add`) splits off `D`. The note then bounds the
remainder, given the direction, by the logarithm of the largest density ratio, which needs an
exponential moment of `u` under `Q`. Here the data-processing inequality first adds `u` itself to
the observation: the remainder is at most the relative entropy from the law of `((u, m), u + t)`
to `Q ⊗ₘ η`, whose log-likelihood ratio is at most `b |u| + b E_{κ₀ m} |u|`, because the
translate of `ρ` by `u` is at most `exp (b |u|) • ρ` and `η m ≥ exp (-b E_{κ₀ m} |u|) • ρ` by
Jensen's inequality (`MeasureTheory.Measure.ofReal_mul_exp_smul_le_conv_of_forall_map_add_le`).
Only first moments are needed.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 29, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801.
* [PLdHG24] M. F. Pérez-Ortiz, T. Lardy, R. de Heide and P. Grünwald, *E-statistics, group
  invariance and anytime-valid testing*, Ann. Statist. 52 (2024).
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

variable {M : Type*} {mM : MeasurableSpace M}

/-! ### The null and the alternatives -/

/-- The null of a scale family in log-polar coordinates, at log-scale `t`: the log-radius is `t`
plus an independent variable of law `ν`, and the direction has law `π₀`. The null hypothesis of
the scale family is `Set.range (scaleNull ν π₀)`. -/
noncomputable def scaleNull (ν : Measure ℝ) (π₀ : Measure M) (t : ℝ) : Measure (ℝ × M) :=
  (ν.map (· + t)).prod π₀

theorem scaleNull_def (ν : Measure ℝ) (π₀ : Measure M) (t : ℝ) :
    scaleNull ν π₀ t = (ν.map (· + t)).prod π₀ := (rfl)

/-- The alternative of a scale family in log-polar coordinates, at log-scale `t`: the image of
`Q` by the shift `(u, m) ↦ (u + t, m)` of the log-radius. -/
noncomputable def scaleAlt (Q : Measure (ℝ × M)) (t : ℝ) : Measure (ℝ × M) :=
  Q.map fun x ↦ (x.1 + t, x.2)

theorem scaleAlt_def (Q : Measure (ℝ × M)) (t : ℝ) :
    scaleAlt Q t = Q.map fun x ↦ (x.1 + t, x.2) := (rfl)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] (π₀ : Measure M) [IsProbabilityMeasure π₀]
    (t : ℝ) : IsProbabilityMeasure (scaleNull ν π₀ t) := by
  rw [scaleNull_def]
  infer_instance

instance (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q] (t : ℝ) :
    IsProbabilityMeasure (scaleAlt Q t) := by
  rw [scaleAlt_def]
  infer_instance

/-- The null of a scale family is the family of the shifts of the product law `ν.prod π₀`: under
`scaleNull ν π₀`, the log-radius is independent of the direction. -/
theorem scaleNull_eq_scaleAlt (ν : Measure ℝ) (π₀ : Measure M) [SFinite π₀] :
    scaleNull ν π₀ = scaleAlt (ν.prod π₀) := by
  ext1 t
  rw [scaleNull_def, scaleAlt_def, ← Measure.map_id (μ := π₀),
    Measure.map_prod_map _ _ (measurable_add_const t) measurable_id, Measure.map_id, Prod.map_def]
  simp only [id_eq]

/-- The direction has law `π₀` under every member of the null. -/
@[simp]
theorem snd_scaleNull (ν : Measure ℝ) [IsProbabilityMeasure ν] (π₀ : Measure M) [SFinite π₀]
    (t : ℝ) :
    (scaleNull ν π₀ t).snd = π₀ := by
  rw [scaleNull_def, Measure.snd_prod]

/-- The direction has the same law `Q.snd` under every alternative. -/
@[simp]
theorem snd_scaleAlt (Q : Measure (ℝ × M)) (t : ℝ) : (scaleAlt Q t).snd = Q.snd := by
  rw [scaleAlt_def, Measure.snd_map_prodMk (by fun_prop) measurable_snd, Measure.snd]

/-! ### Mixtures over the log-scale -/

/-- The alternative depends measurably on the log-scale. -/
@[fun_prop]
theorem measurable_scaleAlt (Q : Measure (ℝ × M)) [SFinite Q] : Measurable (scaleAlt Q) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hF : Measurable fun p : ℝ × (ℝ × M) ↦ (p.2.1 + p.1, p.2.2) := by fun_prop
  convert measurable_measure_prodMk_left (ν := Q) (hF hs) using 2 with t
  rw [scaleAlt_def, Measure.map_apply (by fun_prop) hs, Set.preimage_preimage]

/-- The null depends measurably on the log-scale. -/
@[fun_prop]
theorem measurable_scaleNull (ν : Measure ℝ) [SFinite ν] (π₀ : Measure M) [SFinite π₀] :
    Measurable (scaleNull ν π₀) := by
  rw [scaleNull_eq_scaleAlt]
  exact measurable_scaleAlt _

/-- The `ρ`-mixture of the alternatives is the law of `(u + t, m)` for `t ∼ ρ` and `(u, m) ∼ Q`
independent. -/
theorem bind_scaleAlt (Q : Measure (ℝ × M)) [SFinite Q] (ρ : Measure ℝ) :
    ρ.bind (scaleAlt Q) = (ρ.prod Q).map fun p ↦ (p.2.1 + p.1, p.2.2) := by
  have hF : Measurable fun p : ℝ × (ℝ × M) ↦ (p.2.1 + p.1, p.2.2) := by fun_prop
  ext s hs
  rw [Measure.bind_apply hs (by fun_prop), Measure.map_apply hF hs,
    Measure.prod_apply (hF hs)]
  refine lintegral_congr fun t ↦ ?_
  rw [scaleAlt_def, Measure.map_apply (by fun_prop) hs, Set.preimage_preimage]

/-- The `ρ`-mixture of the nulls is the product of the convolution `ρ ∗ ν`, the law of `t + u` for
`t ∼ ρ` and `u ∼ ν` independent, and of `π₀`. -/
theorem bind_scaleNull (ν : Measure ℝ) [SFinite ν] (π₀ : Measure M) [SFinite π₀]
    (ρ : Measure ℝ) : ρ.bind (scaleNull ν π₀) = (ρ ∗ ν).prod π₀ := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_scaleNull ν π₀).aemeasurable, Measure.prod_apply hs,
    Measure.lintegral_conv (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun t ↦ ?_
  rw [scaleNull_def, Measure.prod_apply hs,
    lintegral_map (measurable_measure_prodMk_left hs) (measurable_add_const t)]
  simp_rw [add_comm t]

/-- The direction has law `Q.snd` under every mixture of the alternatives. -/
@[simp]
theorem snd_bind_scaleAlt (Q : Measure (ℝ × M)) [SFinite Q] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] : (ρ.bind (scaleAlt Q)).snd = Q.snd := by
  ext s hs
  rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs)
    (measurable_scaleAlt Q).aemeasurable]
  simp_rw [← Measure.snd_apply hs, snd_scaleAlt]
  simp

/-! ### The relative entropy between the mixtures -/

section Mixture

variable {ρ : Measure ℝ} {b : ℝ}

/-- The convolution `ρ ∗ ν` with a probability measure `ν` dominates `exp (-b E_ν |u|) • ρ` if the
translate of `ρ` by every `u` is at most `exp (b |u|) • ρ`, and `ν` has a first moment or
`b = 0`, by Jensen's inequality. -/
private lemma ofReal_exp_smul_le_conv
    (hρ : ∀ u, ρ.map (· + u) ≤ ENNReal.ofReal (Real.exp (b * |u|)) • ρ) [SFinite ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : b = 0 ∨ ∫⁻ u, ‖u‖ₑ ∂ν ≠ ∞) :
    ENNReal.ofReal (Real.exp (-(b * (∫⁻ u, ‖u‖ₑ ∂ν).toReal))) • ρ ≤ ρ ∗ ν := by
  rcases hν with h0 | hA
  · simpa [h0] using Measure.lintegral_smul_le_conv_of_forall_map_add_le hρ ν
  have h := Measure.ofReal_mul_exp_smul_le_conv_of_forall_map_add_le hρ
    (ν := ν) ⟨aestronglyMeasurable_id, hA.lt_top⟩
  have h_eq : ∫ u, |u| ∂ν = (∫⁻ u, ‖u‖ₑ ∂ν).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ abs_nonneg u) (by fun_prop)]
    simp_rw [Real.eNorm_eq_ofReal_abs]
  rwa [probReal_univ, one_mul, average_eq_integral, h_eq] at h

/-- The law of `((u, m), u + t)`, for `(u, m) ∼ Q` and `t ∼ ρ` independent, is at most
`exp (b |u| + k m)` times `Q ⊗ₘ η`, the law of `((u, m), s)` with `s ∼ η m`, if
`exp (-k m) • ρ ≤ η m` for `Q.snd`-almost every `m`. -/
private lemma map_prod_le_compProd_withDensity
    (hρ : ∀ u, ρ.map (· + u) ≤ ENNReal.ofReal (Real.exp (b * |u|)) • ρ) [SFinite ρ]
    (Q : Measure (ℝ × M)) [SFinite Q] (η : Kernel M ℝ) [IsSFiniteKernel η] {k : M → ℝ}
    (hk : Measurable k) (hη : ∀ᵐ m ∂Q.snd, ENNReal.ofReal (Real.exp (-k m)) • ρ ≤ η m) :
    (ρ.prod Q).map (fun p ↦ (p.2, p.2.1 + p.1)) ≤
      (Q ⊗ₘ Kernel.prodMkLeft ℝ η).withDensity
        fun q ↦ ENNReal.ofReal (Real.exp (b * |q.1.1| + k q.1.2)) := by
  have hw : Measurable fun x : ℝ × M ↦ ENNReal.ofReal (Real.exp (b * |x.1| + k x.2)) := by
    fun_prop
  have hG : Measurable fun p : ℝ × (ℝ × M) ↦ (p.2, p.2.1 + p.1) := by fun_prop
  have hη' : ∀ᵐ x ∂Q, ENNReal.ofReal (Real.exp (-k x.2)) • ρ ≤ η x.2 :=
    ae_of_ae_map measurable_snd.aemeasurable hη
  rw [← Measure.withDensity_compProd hw]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply hG hs, Measure.prod_apply_symm (hG hs), Measure.compProd_apply hs,
    lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_mono_ae (hη'.mono fun x hx ↦ ?_)
  set sx := Prod.mk x ⁻¹' s
  have hsx : MeasurableSet sx := measurable_prodMk_left hs
  have h1 : ρ ((fun t ↦ (t, x)) ⁻¹' ((fun p : ℝ × (ℝ × M) ↦ (p.2, p.2.1 + p.1)) ⁻¹' s)) =
      ρ.map (· + x.1) sx := by
    rw [Measure.map_apply (measurable_add_const _) hsx]
    congr 1
    ext t
    simp [sx, add_comm]
  have h2 : ρ sx ≤ ENNReal.ofReal (Real.exp (k x.2)) * η x.2 sx := by
    have h := hx sx
    rw [smul_apply, smul_eq_mul] at h
    calc ρ sx = ENNReal.ofReal (Real.exp (k x.2)) *
          (ENNReal.ofReal (Real.exp (-k x.2)) * ρ sx) := by
          rw [← mul_assoc]
          simp [← ENNReal.ofReal_mul, Real.exp_nonneg, ← Real.exp_add]
    _ ≤ ENNReal.ofReal (Real.exp (k x.2)) * η x.2 sx := by gcongr
  have h3 := hρ x.1 sx
  rw [smul_apply, smul_eq_mul] at h3
  rw [h1, Pi.mul_apply, Kernel.prodMkLeft_apply]
  calc (ρ.map (· + x.1)) sx ≤ ENNReal.ofReal (Real.exp (b * |x.1|)) * ρ sx := h3
  _ ≤ ENNReal.ofReal (Real.exp (b * |x.1|)) *
      (ENNReal.ofReal (Real.exp (k x.2)) * η x.2 sx) := by gcongr
  _ = ENNReal.ofReal (Real.exp (b * |x.1| + k x.2)) * η x.2 sx := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- The relative entropy from the `ρ`-mixture of the alternatives, read with the direction first
as the law of `(m, u + t)` for `(u, m) ∼ Q` and `t ∼ ρ` independent, to `Q.snd ⊗ₘ η` is at most
`E_Q [b |u| + k m]` if `exp (-k m) • ρ ≤ η m` for `Q.snd`-almost every `m`. By the
data-processing inequality, it is at most the relative entropy from the law of `((u, m), u + t)`
to `Q ⊗ₘ η`, which `map_prod_le_compProd_withDensity` bounds. -/
private lemma klDiv_map_swap_bind_scaleAlt_le
    (hρ : ∀ u, ρ.map (· + u) ≤ ENNReal.ofReal (Real.exp (b * |u|)) • ρ)
    [IsProbabilityMeasure ρ] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q] (η : Kernel M ℝ)
    [IsMarkovKernel η] {k : M → ℝ} (hk : Measurable k) (hb : 0 ≤ b) (hk0 : ∀ m, 0 ≤ k m)
    (hη : ∀ᵐ m ∂Q.snd, ENNReal.ofReal (Real.exp (-k m)) • ρ ≤ η m) :
    klDiv ((ρ.bind (scaleAlt Q)).map Prod.swap) (Q.snd ⊗ₘ η) ≤
      ∫⁻ x, ENNReal.ofReal (b * |x.1| + k x.2) ∂Q := by
  have hG : Measurable fun p : ℝ × (ℝ × M) ↦ (p.2, p.2.1 + p.1) := by fun_prop
  have hH : Measurable fun q : (ℝ × M) × ℝ ↦ (q.1.2, q.2) := by fun_prop
  have hR : ((ρ.prod Q).map fun p ↦ (p.2, p.2.1 + p.1)).map (fun q ↦ (q.1.2, q.2)) =
      (ρ.bind (scaleAlt Q)).map Prod.swap := by
    rw [bind_scaleAlt, Measure.map_map hH hG, Measure.map_map measurable_swap (by fun_prop)]
    simp [Function.comp_def]
  have hQη : (Q ⊗ₘ Kernel.prodMkLeft ℝ η).map (fun q ↦ (q.1.2, q.2)) = Q.snd ⊗ₘ η := by
    ext s hs
    rw [Measure.map_apply hH hs, Measure.compProd_apply (hH hs), Measure.compProd_apply hs,
      Measure.snd, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    simp [Kernel.prodMkLeft_apply, Set.preimage_preimage]
  rw [← hR, ← hQη]
  refine (klDiv_map_le _ _ hH).trans ?_
  have h := coe_klDiv_le_eintegral_of_le_withDensity
    (map_prod_le_compProd_withDensity hρ Q η hk hη)
  rw [eintegral_eq_lintegral_of_nonneg
    (fun q ↦ EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg hb (abs_nonneg _)) (hk0 _)))] at h
  simp only [EReal.real_coe_toENNReal] at h
  rw [lintegral_map (by fun_prop) hG, lintegral_prod _ (by fun_prop)] at h
  simpa using h

/-- The expectation under `Q` of `b |u| + b E_{κ₀ m} |u|` is at most
`b (E_Q |u| + ∫ E_{κ₀ m} |u| Q.snd(dm))`. -/
private lemma lintegral_ofReal_mul_abs_add_le (hb : 0 ≤ b) (Q : Measure (ℝ × M))
    (κ₀ : Kernel M ℝ) :
    ∫⁻ x, ENNReal.ofReal (b * |x.1| + b * (∫⁻ u, ‖u‖ₑ ∂κ₀ x.2).toReal) ∂Q ≤
      ENNReal.ofReal b * (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂κ₀ m ∂Q.snd) := by
  have hA : Measurable fun m ↦ ∫⁻ u, ‖u‖ₑ ∂κ₀ m := measurable_eNorm.lintegral_kernel
  calc _ = ENNReal.ofReal b * ∫⁻ x, ‖x.1‖ₑ ∂Q +
        ∫⁻ m, ENNReal.ofReal (b * (∫⁻ u, ‖u‖ₑ ∂κ₀ m).toReal) ∂Q.snd := by
        simp_rw [ENNReal.ofReal_add (mul_nonneg hb (abs_nonneg _))
          (mul_nonneg hb ENNReal.toReal_nonneg), ENNReal.ofReal_mul hb,
          ← Real.eNorm_eq_ofReal_abs]
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), Measure.snd,
          lintegral_map (by fun_prop) measurable_snd]
  _ ≤ ENNReal.ofReal b * ∫⁻ x, ‖x.1‖ₑ ∂Q +
        ∫⁻ m, ENNReal.ofReal b * ∫⁻ u, ‖u‖ₑ ∂κ₀ m ∂Q.snd := by
      gcongr with m
      rw [ENNReal.ofReal_mul hb]
      gcongr
      exact ENNReal.ofReal_toReal_le
  _ = _ := by rw [lintegral_const_mul _ hA, mul_add]

/-- The mixture `ρ.bind (scaleAlt Q₀)` of a scale family, read with the direction first, is the
law of `(m, t + u)` for `m ∼ Q₀.snd`, `u` drawn from the conditional law `κ₀ m` of the log-radius
and `t ∼ ρ` independent: `Q₀.snd ⊗ₘ η` with `η m = ρ ∗ κ₀ m`. -/
private lemma map_swap_bind_scaleAlt (Q₀ : Measure (ℝ × M)) [SFinite Q₀] (κ₀ : Kernel M ℝ)
    [IsSFiniteKernel κ₀] [(Q₀.map Prod.swap).IsCondKernel κ₀] (ρ : Measure ℝ) [SFinite ρ] :
    (ρ.bind (scaleAlt Q₀)).map Prod.swap =
      Q₀.snd ⊗ₘ (Kernel.const M ρ ×ₖ κ₀).map (fun p ↦ p.1 + p.2) := by
  have hF : Measurable fun p : ℝ × (ℝ × M) ↦ (p.2.1 + p.1, p.2.2) := by fun_prop
  ext s hs
  -- the integrand `f (m, u) = ρ {t | (m, t + u) ∈ s}`, integrated against `Q₀`
  set S : Set ((M × ℝ) × ℝ) := {q | (q.1.1, q.2 + q.1.2) ∈ s}
  have hS : MeasurableSet S := (by fun_prop : Measurable fun q : (M × ℝ) × ℝ ↦
    (q.1.1, q.2 + q.1.2)) hs
  have hf : Measurable fun p : M × ℝ ↦ ρ (Prod.mk p ⁻¹' S) := measurable_measure_prodMk_left hS
  rw [Measure.map_apply measurable_swap hs, bind_scaleAlt, Measure.map_apply hF
    (measurable_swap hs), Measure.prod_apply_symm (hF (measurable_swap hs)),
    Measure.compProd_apply hs]
  have hη (m : M) : (Kernel.const M ρ ×ₖ κ₀).map (fun p ↦ p.1 + p.2) m (Prod.mk m ⁻¹' s) =
      ∫⁻ u, ρ (Prod.mk (m, u) ⁻¹' S) ∂κ₀ m := by
    rw [Kernel.map_apply' _ (by fun_prop) _ (measurable_prodMk_left hs), Kernel.prod_apply,
      Kernel.const_apply, Measure.prod_apply_symm ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        p.1 + p.2) (measurable_prodMk_left hs))]
    simp [S, Set.preimage]
  simp_rw [hη]
  rw [← Measure.lintegral_compProd hf, ← Measure.fst_map_swap,
    Measure.IsCondKernel.disintegrate, lintegral_map hf measurable_swap]
  simp [S, Set.preimage, add_comm]

/-- **The relative entropy between the mixtures.** Let `Q₀` be a finite measure of
(log-radius, direction) and `κ₀` a Markov kernel that gives the conditional law of the log-radius
under `Q₀` given the direction. For a prior `ρ` on the log-scale whose translate by every `u` is
at most `exp (b |u|) • ρ` (for the Laplace law of rate `b`, `π_b (t - u) ≤ exp (b |u|) π_b (t)`),
the relative entropy between the `ρ`-mixtures of the alternatives `scaleAlt Q t` and of the null
`scaleAlt Q₀ t` exceeds the relative entropy `D = KL(Q.snd ‖ Q₀.snd)` of the laws of the direction
by at most `b (E_Q |u| + E |u|)`, where the second expectation is of the log-radius under the
null given the direction, averaged over the law `Q.snd` of the direction under the alternative.
No moment condition is needed: the bound is infinite when a moment is. -/
theorem klDiv_bind_scaleAlt_le_of_isCondKernel (Q₀ : Measure (ℝ × M)) [IsFiniteMeasure Q₀]
    (κ₀ : Kernel M ℝ) [IsMarkovKernel κ₀] [(Q₀.map Prod.swap).IsCondKernel κ₀]
    (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hρ : ∀ u, ρ.map (· + u) ≤ ENNReal.ofReal (Real.exp (b * |u|)) • ρ)
    [IsProbabilityMeasure ρ] :
    klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleAlt Q₀)) ≤
      klDiv Q.snd Q₀.snd +
        ENNReal.ofReal b * (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ p, ‖p.2‖ₑ ∂(Q.snd ⊗ₘ κ₀)) := by
  have hb : 0 ≤ b := Measure.nonneg_of_forall_map_add_le hρ
  set X := ∫⁻ x, ‖x.1‖ₑ ∂Q
  -- `A m` is the first moment of the log-radius under the null given the direction `m`
  set A : M → ℝ≥0∞ := fun m ↦ ∫⁻ u, ‖u‖ₑ ∂κ₀ m
  have hA : Measurable A := measurable_eNorm.lintegral_kernel
  rw [Measure.lintegral_compProd (by fun_prop)]
  by_cases htop : ENNReal.ofReal b * (X + ∫⁻ m, A m ∂Q.snd) = ∞
  · rw [htop, add_top]
    exact le_top
  have hfin : ∀ᵐ m ∂Q.snd, b = 0 ∨ A m ≠ ∞ := by
    rcases hb.eq_or_lt with h | h
    · exact ae_of_all _ fun _ ↦ .inl h.symm
    have hA_ne : ∫⁻ m, A m ∂Q.snd ≠ ∞ := fun hA' ↦ htop (by
      rw [hA', add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h).ne'])
    exact (ae_lt_top hA hA_ne).mono fun m hm ↦ .inr hm.ne
  -- the mixture of the nulls given the direction `m` is `η m = ρ ∗ κ₀ m`, which dominates
  -- `exp (-k m) • ρ` by Jensen's inequality
  set k : M → ℝ := fun m ↦ b * (A m).toReal
  have hk0 (m : M) : 0 ≤ k m := mul_nonneg hb ENNReal.toReal_nonneg
  set η : Kernel M ℝ := (Kernel.const M ρ ×ₖ κ₀).map fun p ↦ p.1 + p.2
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hη : ∀ᵐ m ∂Q.snd, ENNReal.ofReal (Real.exp (-k m)) • ρ ≤ η m := by
    refine hfin.mono fun m hm ↦ ?_
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply]
    exact ofReal_exp_smul_le_conv hρ (κ₀ m) hm
  have : IsProbabilityMeasure (ρ.bind (scaleAlt Q)) := by
    rw [bind_scaleAlt]; infer_instance
  have : IsFiniteMeasure (ρ.bind (scaleAlt Q₀)) := by
    rw [bind_scaleAlt]; infer_instance
  -- the chain rule, with the direction first, splits off the relative entropy of the directions
  rw [← klDiv_map_swap, map_swap_bind_scaleAlt Q₀ κ₀ ρ, klDiv_compProd_eq_klDiv_fst_add,
    Measure.fst_map_swap, snd_bind_scaleAlt]
  gcongr
  exact (klDiv_map_swap_bind_scaleAlt_le hρ Q η (by fun_prop) hb hk0 hη).trans
    (lintegral_ofReal_mul_abs_add_le hb Q κ₀)

/-- **The relative entropy between the mixtures, for a product null.** For a prior `ρ` on the
log-scale whose translate by every `u` is at most `exp (b |u|) • ρ`, the relative entropy between
the `ρ`-mixtures of the alternatives and of the nulls `scaleNull ν π₀` exceeds the relative entropy
`D = KL(Q.snd ‖ π₀)` of the laws of the direction by at most `b (E_Q |u| + E_ν |u|)`. No moment
condition is needed: the bound is infinite when a moment is. This sharpens [EVR26, Note 29,
inequality (2)], which has `log E_Q [exp (b |u|)]` in place of `b E_Q |u|`. -/
theorem klDiv_bind_scaleAlt_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (π₀ : Measure M)
    [IsFiniteMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hρ : ∀ u, ρ.map (· + u) ≤ ENNReal.ofReal (Real.exp (b * |u|)) • ρ)
    [IsProbabilityMeasure ρ] :
    klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleNull ν π₀)) ≤
      klDiv Q.snd π₀ + ENNReal.ofReal b * (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ u, ‖u‖ₑ ∂ν) := by
  have : ((ν.prod π₀).map Prod.swap).IsCondKernel (Kernel.const M ν) := by
    rw [Measure.prod_swap]; infer_instance
  have h := klDiv_bind_scaleAlt_le_of_isCondKernel (ν.prod π₀) (Kernel.const M ν) Q hρ
  rw [Measure.snd_prod, Measure.compProd_const, lintegral_prod _ (by fun_prop),
    ← scaleNull_eq_scaleAlt] at h
  simpa using h

end Mixture

/-! ### The GROW bound -/

/-- **The averaged bound.** Let `Q₀` be a probability measure of (log-radius, direction) and `κ₀`
a Markov kernel that gives the conditional law of the log-radius under `Q₀` given the direction.
If the log-radius has a first moment under `Q`, and under the null given the direction, averaged
over the law `Q.snd` of the direction under the alternative, then for every `ε > 0` there is a
prior `ρ` on the log-scale such that every e-variable `X` for the null `Set.range (scaleAlt Q₀)`
satisfies `∫ E_{Q_t} [log X] ρ(dt) ≤ D + ε`, where `D = KL(Q.snd ‖ Q₀.snd)` is the relative entropy
of the laws of the direction. The prior does not depend on `X`. [EVR26, Note 29] -/
theorem exists_eintegral_eintegral_log_scaleAlt_le_of_isCondKernel (Q₀ : Measure (ℝ × M))
    [IsProbabilityMeasure Q₀] (κ₀ : Kernel M ℝ) [IsMarkovKernel κ₀]
    [(Q₀.map Prod.swap).IsCondKernel κ₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hQ : Integrable Prod.fst Q) (hQ₀ : Integrable Prod.snd (Q.snd ⊗ₘ κ₀)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ X : ℝ × M → ℝ≥0∞, IsEVar X (Set.range (scaleAlt Q₀)) →
        ∫ᵉ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ∂ρ ≤
          (klDiv Q.snd Q₀.snd : EReal) + ε := by
  set S := (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ p, ‖p.2‖ₑ ∂(Q.snd ⊗ₘ κ₀)).toReal with hS
  have hS_ne : ∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ p, ‖p.2‖ₑ ∂(Q.snd ⊗ₘ κ₀) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hQ.2.ne, hQ₀.2.ne⟩
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  -- the Laplace prior of scale `(S + 1) / ε`, that is of rate `ε / (S + 1)`
  set s := (S + 1) / ε with hs_def
  have hs : 0 < s := div_pos (by linarith) hε
  have hbS : ENNReal.ofReal s⁻¹ * (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ p, ‖p.2‖ₑ ∂(Q.snd ⊗ₘ κ₀)) ≤
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hS_ne, ← ENNReal.ofReal_mul (inv_pos.mpr hs).le, ← hS]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hs_def, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  set ρ := TauCeti.Probability.laplaceMeasure 0 s
  have hρ : IsProbabilityMeasure ρ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hs 0
  refine ⟨ρ, hρ, fun X hX ↦ ?_⟩
  have hKL : klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleAlt Q₀)) ≤
      klDiv Q.snd Q₀.snd + ENNReal.ofReal ε :=
    (klDiv_bind_scaleAlt_le_of_isCondKernel Q₀ κ₀ Q
      (TauCeti.Probability.laplaceMeasure_map_add_le 0 s)).trans (by gcongr)
  calc ∫ᵉ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ∂ρ
      ≤ (klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleAlt Q₀)) : EReal) :=
        hX.eintegral_eintegral_log_le_klDiv_bind (measurable_scaleAlt Q₀).aemeasurable
          (measurable_scaleAlt Q).aemeasurable
  _ ≤ ((klDiv Q.snd Q₀.snd + ENNReal.ofReal ε : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr hKL
  _ = (klDiv Q.snd Q₀.snd : EReal) + ε := by
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hε.le]

/-- **The averaged bound, for a product null.** If the log-radius has a first moment under `ν` and
under `Q`, then for every `ε > 0` there is a prior `ρ` on the log-scale such that every e-variable
`X` for the null satisfies `∫ E_{Q_t} [log X] ρ(dt) ≤ D + ε`, where `D` is the relative entropy of
the laws of the direction. The prior does not depend on `X`. [EVR26, Note 29] -/
theorem exists_eintegral_eintegral_log_scaleAlt_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsProbabilityMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hν : Integrable id ν) (hQ : Integrable Prod.fst Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ X : ℝ × M → ℝ≥0∞, IsEVar X (Set.range (scaleNull ν π₀)) →
        ∫ᵉ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ∂ρ ≤ (klDiv Q.snd π₀ : EReal) + ε := by
  have : ((ν.prod π₀).map Prod.swap).IsCondKernel (Kernel.const M ν) := by
    rw [Measure.prod_swap]; infer_instance
  have h := exists_eintegral_eintegral_log_scaleAlt_le_of_isCondKernel (ν.prod π₀)
    (Kernel.const M ν) Q hQ (by rw [Measure.compProd_const]; exact hν.comp_snd _) hε
  rwa [Measure.snd_prod, ← scaleNull_eq_scaleAlt] at h

/-- **The GROW bound.** Let `Q₀` be a probability measure of (log-radius, direction) and `κ₀` a
Markov kernel that gives the conditional law of the log-radius under `Q₀` given the direction. If
the log-radius has a first moment under `Q`, and under the null given the direction, averaged over
the law `Q.snd` of the direction under the alternative, then every e-variable `X` for the null
`Set.range (scaleAlt Q₀)` satisfies `inf_t E_{Q_t} [log X] ≤ D`, where `D = KL(Q.snd ‖ Q₀.snd)` is
the relative entropy of the laws of the direction. [EVR26, Note 29] -/
theorem iInf_eintegral_log_scaleAlt_le_of_isCondKernel (Q₀ : Measure (ℝ × M))
    [IsProbabilityMeasure Q₀] (κ₀ : Kernel M ℝ) [IsMarkovKernel κ₀]
    [(Q₀.map Prod.swap).IsCondKernel κ₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hQ : Integrable Prod.fst Q) (hQ₀ : Integrable Prod.snd (Q.snd ⊗ₘ κ₀))
    {X : ℝ × M → ℝ≥0∞} (hX : IsEVar X (Set.range (scaleAlt Q₀))) :
    ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ≤ (klDiv Q.snd Q₀.snd : EReal) := by
  set D := klDiv Q.snd Q₀.snd
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  have hD : (D : EReal) = ((D : EReal).toReal : EReal) :=
    (EReal.coe_toReal hz.ne_top (EReal.coe_ennreal_ne_bot D)).symm
  have hDz : (D : EReal).toReal < z := by
    rw [hD] at hz
    exact EReal.coe_lt_coe_iff.mp hz
  obtain ⟨ρ, hρ, h⟩ :=
    exists_eintegral_eintegral_log_scaleAlt_le_of_isCondKernel Q₀ κ₀ Q hQ hQ₀ (sub_pos.mpr hDz)
  calc ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t)
      = ∫ᵉ _, ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ∂ρ := by
        rw [eintegral_const, measure_univ, EReal.coe_ennreal_one, mul_one]
  _ ≤ ∫ᵉ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ∂ρ := eintegral_mono fun t ↦ iInf_le _ t
  _ ≤ (D : EReal) + ((z - (D : EReal).toReal : ℝ) : EReal) := h X hX
  _ = z := by
    rw [hD, ← EReal.coe_add, EReal.toReal_coe, add_sub_cancel]

/-- **The GROW bound, for a product null.** If the log-radius has a first moment under `ν` and
under `Q`, then every e-variable `X` for the null satisfies `inf_t E_{Q_t} [log X] ≤ D`, where `D`
is the relative entropy of the laws of the direction. [EVR26, Note 29] -/
theorem iInf_eintegral_log_scaleAlt_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsProbabilityMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hν : Integrable id ν) (hQ : Integrable Prod.fst Q) {X : ℝ × M → ℝ≥0∞}
    (hX : IsEVar X (Set.range (scaleNull ν π₀))) :
    ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ≤ (klDiv Q.snd π₀ : EReal) := by
  have : ((ν.prod π₀).map Prod.swap).IsCondKernel (Kernel.const M ν) := by
    rw [Measure.prod_swap]; infer_instance
  rw [scaleNull_eq_scaleAlt] at hX
  simpa using iInf_eintegral_log_scaleAlt_le_of_isCondKernel (ν.prod π₀) (Kernel.const M ν) Q hQ
    (by rw [Measure.compProd_const]; exact hν.comp_snd _) hX

/-! ### The likelihood ratio of the direction -/

/-- The likelihood ratio `T (u, m) = dQ.snd/dQ₀.snd (m)` of the direction is an e-variable for the
null `Set.range (scaleAlt Q₀)`. -/
theorem isEVar_rnDeriv_snd_scaleAlt (Q₀ : Measure (ℝ × M)) (Q : Measure (ℝ × M))
    [IsProbabilityMeasure Q] :
    IsEVar (fun x ↦ Q.snd.rnDeriv Q₀.snd x.2) (Set.range (scaleAlt Q₀)) := by
  have hr : Measurable fun x : ℝ × M ↦ Q.snd.rnDeriv Q₀.snd x.2 :=
    (Measure.measurable_rnDeriv _ _).comp measurable_snd
  refine ⟨hr, ?_⟩
  rintro μ ⟨t, rfl⟩
  rw [← lintegral_map (μ := scaleAlt Q₀ t) (Measure.measurable_rnDeriv Q.snd Q₀.snd)
    measurable_snd, ← Measure.snd, snd_scaleAlt]
  exact Measure.lintegral_rnDeriv_le.trans_eq (by simp)

/-- The likelihood ratio `T (u, m) = dQ.snd/dπ₀ (m)` of the direction is an e-variable for the
product null. -/
theorem isEVar_rnDeriv_snd_scaleNull (ν : Measure ℝ) [IsProbabilityMeasure ν] (π₀ : Measure M)
    [SFinite π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q] :
    IsEVar (fun x ↦ Q.snd.rnDeriv π₀ x.2) (Set.range (scaleNull ν π₀)) := by
  simpa [scaleNull_eq_scaleAlt] using isEVar_rnDeriv_snd_scaleAlt (ν.prod π₀) Q

/-- If `Q.snd ≪ π₀`, the likelihood ratio `T (u, m) = dQ.snd/dπ₀ (m)` of the direction has
expected logarithm `D = KL(Q.snd ‖ π₀)` under every alternative. [EVR26, Note 29] -/
theorem eintegral_log_rnDeriv_snd_scaleAlt (π₀ : Measure M) [IsProbabilityMeasure π₀]
    (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q] (hac : Q.snd ≪ π₀) (t : ℝ) :
    ∫ᵉ x, ENNReal.log (Q.snd.rnDeriv π₀ x.2) ∂(scaleAlt Q t) = (klDiv Q.snd π₀ : EReal) := by
  have hr' : Measurable fun m ↦ ENNReal.log (Q.snd.rnDeriv π₀ m) :=
    (Measure.measurable_rnDeriv _ _).ennreal_log
  have h := eintegral_map (μ := scaleAlt Q t) hr' measurable_snd
  rw [← Measure.snd, snd_scaleAlt] at h
  rw [← h, coe_klDiv_eq_eintegral_llr_of_measure_eq hac (by simp),
    eintegral_congr_ae (coe_llr_ae_eq_log_rnDeriv hac)]

/-- **The likelihood ratio of the direction is GROW.** Let `Q₀` be a probability measure of
(log-radius, direction) and `κ₀` a Markov kernel that gives the conditional law of the log-radius
under `Q₀` given the direction. If the log-radius has a first moment under `Q`, and under the null
given the direction, averaged over the law `Q.snd` of the direction under the alternative, and
`Q.snd ≪ Q₀.snd`, then `D = KL(Q.snd ‖ Q₀.snd)` is the largest worst-case expected logarithm
`inf_t E_{Q_t} [log X]` of an e-variable `X` for the null `Set.range (scaleAlt Q₀)`, and the
likelihood ratio of the direction attains it. [EVR26, Note 29] -/
theorem isGreatest_iInf_eintegral_log_scaleAlt_of_isCondKernel (Q₀ : Measure (ℝ × M))
    [IsProbabilityMeasure Q₀] (κ₀ : Kernel M ℝ) [IsMarkovKernel κ₀]
    [(Q₀.map Prod.swap).IsCondKernel κ₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hQ : Integrable Prod.fst Q) (hQ₀ : Integrable Prod.snd (Q.snd ⊗ₘ κ₀))
    (hac : Q.snd ≪ Q₀.snd) :
    IsGreatest {v | ∃ X, IsEVar X (Set.range (scaleAlt Q₀)) ∧
      v = ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t)} (klDiv Q.snd Q₀.snd : EReal) := by
  refine ⟨⟨_, isEVar_rnDeriv_snd_scaleAlt Q₀ Q, ?_⟩, ?_⟩
  · simp_rw [eintegral_log_rnDeriv_snd_scaleAlt Q₀.snd Q hac, ciInf_const]
  · rintro v ⟨X, hX, rfl⟩
    exact iInf_eintegral_log_scaleAlt_le_of_isCondKernel Q₀ κ₀ Q hQ hQ₀ hX

/-- **The likelihood ratio of the direction is GROW, for a product null.** If the log-radius has a
first moment under `ν` and under `Q`, and `Q.snd ≪ π₀`, then `D = KL(Q.snd ‖ π₀)` is the largest
worst-case expected logarithm `inf_t E_{Q_t} [log X]` of an e-variable `X` for the null, and the
likelihood ratio of the direction attains it. [EVR26, Note 29] -/
theorem isGreatest_iInf_eintegral_log_scaleAlt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsProbabilityMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hν : Integrable id ν) (hQ : Integrable Prod.fst Q) (hac : Q.snd ≪ π₀) :
    IsGreatest {v | ∃ X, IsEVar X (Set.range (scaleNull ν π₀)) ∧
      v = ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t)} (klDiv Q.snd π₀ : EReal) := by
  have : ((ν.prod π₀).map Prod.swap).IsCondKernel (Kernel.const M ν) := by
    rw [Measure.prod_swap]; infer_instance
  have h := isGreatest_iInf_eintegral_log_scaleAlt_of_isCondKernel (ν.prod π₀)
    (Kernel.const M ν) Q hQ (by rw [Measure.compProd_const]; exact hν.comp_snd _)
    (by rwa [Measure.snd_prod])
  rwa [Measure.snd_prod, ← scaleNull_eq_scaleAlt] at h

end ProbabilityTheory
