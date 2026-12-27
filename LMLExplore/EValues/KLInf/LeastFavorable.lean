/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.MeasureTheory.Measure.SingletonLLR
import LMLExplore.InformationTheory.KullbackLeibler.Continuity
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Countable
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import LMLExplore.Topology.Instances.EReal.Lemmas

/-!
# The least favorable laws of a null

The **least favorable laws** of a null `S : Set (Measure Ω)` against a measure `Q` are the members
of `S` at the smallest relative entropy from `Q`: the minimizers on `S` of `P ↦ klIntegral Q P`,
with minimum `klInf Q S`. In the tests of `S` against independent observations of law `Q`, they are
the members of the null that are hardest to reject, and they determine the terms after the leading
one in the expansions of the growth of the numeraire and of the smallest expected sample size.

The minimum over an infinite null need not be attained. On a countable space with measurable
singletons, for a nonempty null whose members have masses at most `c < ∞`, it is attained on the
closure of the null for the convergence of the masses of the points. The members of the closure that
are almost minimizers are close to a minimizer, in the following sense: on every finite set of
points, their log-likelihood ratios `log (Q {x} / P {x})` are uniformly close to those of a least
favorable law, which may depend on the member. If the space is finite, the smallest relative entropy
to the closure is the smallest relative entropy to the null.

## Main definitions

* `ProbabilityTheory.leastFavorable Q S`: the set of the least favorable laws of `S` against `Q`.

## Main statements

* `ProbabilityTheory.mem_leastFavorable_iff`: they are the `P ∈ S` with
  `klIntegral Q P = klInf Q S`.
* `ProbabilityTheory.integral_singletonLLR_of_mem_leastFavorable`,
  `ProbabilityTheory.abs_singletonLLR_le_of_mem_leastFavorable`: if `klInf Q S < ∞`, for a finite
  measure `Q` and a least favorable law `P` of finite mass, the log-likelihood ratios
  `log (Q {x} / P {x})` have mean `klInf Q S` under `Q` on a countable space, and each of them is at
  most `(klInf Q S + 2 P(univ)) / Q {x}` in absolute value.
* `ProbabilityTheory.nonempty_leastFavorable_of_finite`: a nonempty finite null has a least
  favorable law.
* `ProbabilityTheory.nonempty_leastFavorable_pointwiseClosure`: on a countable space with measurable
  singletons, for a finite measure `Q` and a nonempty null `S` whose members have masses at most
  `c < ∞`, the pointwise closure of `S` has a least favorable law.
* `ProbabilityTheory.exists_forall_abs_singletonLLR_sub_le`: if moreover
  `klInf Q (pointwiseClosure S) < ∞`, then for every finite set `s` of points and every `ε > 0`
  there is `η > 0` such that every `P` in the closure with
  `klIntegral Q P ≤ klInf Q (pointwiseClosure S) + η` has a least favorable law `P'` with
  `|log (Q {x} / P {x}) - log (Q {x} / P' {x})| ≤ ε` for every `x ∈ s`.
* `ProbabilityTheory.klInf_pointwiseClosure_of_finite`: on a finite space with measurable
  singletons, for a finite measure `Q` and a null `S` whose members have masses at most `c < ∞`,
  `klInf Q (pointwiseClosure S) = klInf Q S`.

## Implementation notes

On a countable space, the existence of a least favorable law of the closure and the statement on the
almost minimizers follow from the sequential compactness of the pointwise closure and from the lower
semicontinuity of `klIntegral Q`, along measures of bounded mass, for the convergence of the masses
of the points. The members of the closure of a null of probability measures may have mass
less than one if the space is infinite. The log-likelihood ratios are close at finitely many points:
on an infinite space, the masses converge at each point, with no uniformity over the points.

This file is adapted from `EValuesResearch/Results/SecondOrderRate/AlphabetLetters.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the space is finite.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  development of the paper project `RemyDegenne/evalues_research`,
  https://github.com/RemyDegenne/evalues_research, 2026; written and refereed by AI agents: Note 60,
  Section 5.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q P : Measure Ω} {S : Set (Measure Ω)}

/-- The **least favorable laws** of a null `S` against a measure `Q`: the members of `S` at the
smallest relative entropy `klIntegral Q P` from `Q`. All the members of `S` are least favorable if
they are all at relative entropy `∞`. -/
def leastFavorable (Q : Measure Ω) (S : Set (Measure Ω)) : Set (Measure Ω) :=
  {P ∈ S | IsMinOn (klIntegral Q) S P}

/-- The least favorable laws of `S` against `Q` are the minimizers of `klIntegral Q` on `S`. -/
lemma mem_leastFavorable_iff_isMinOn :
    P ∈ leastFavorable Q S ↔ P ∈ S ∧ IsMinOn (klIntegral Q) S P := Iff.rfl

/-- The least favorable laws of `S` against `Q` are the members of `S` at relative entropy
`klInf Q S` from `Q`. -/
lemma mem_leastFavorable_iff :
    P ∈ leastFavorable Q S ↔ P ∈ S ∧ klIntegral Q P = klInf Q S := by
  rw [mem_leastFavorable_iff_isMinOn, and_congr_right_iff]
  exact fun hP ↦ ⟨fun h ↦ le_antisymm (le_klInf_iff.2 (isMinOn_iff.1 h)) (klInf_le_klIntegral hP),
    fun h ↦ isMinOn_iff.2 fun P' hP' ↦ h.trans_le (klInf_le_klIntegral hP')⟩

/-- The least favorable laws of `S` belong to `S`. -/
lemma leastFavorable_subset : leastFavorable Q S ⊆ S := sep_subset _ _

/-- The empty null has no least favorable law. -/
@[simp]
lemma leastFavorable_empty (Q : Measure Ω) : leastFavorable Q ∅ = ∅ :=
  subset_empty_iff.1 leastFavorable_subset

/-- The only member of a null of one measure is least favorable. -/
@[simp]
lemma leastFavorable_singleton (Q P : Measure Ω) : leastFavorable Q {P} = {P} := by
  ext P'
  simp +contextual [mem_leastFavorable_iff_isMinOn, isMinOn_iff]

/-- If the smallest relative entropy `klInf Q S` is finite, then `Q` is absolutely continuous with
respect to every least favorable law of `S` against `Q`. -/
lemma absolutelyContinuous_of_mem_leastFavorable (hd : klInf Q S ≠ ⊤)
    (hP : P ∈ leastFavorable Q S) : Q ≪ P :=
  absolutelyContinuous_of_klIntegral_ne_top ((mem_leastFavorable_iff.1 hP).2 ▸ hd)

/-- A nonempty finite null has a least favorable law, against every measure. -/
lemma nonempty_leastFavorable_of_finite (hS : S.Finite) (hne : S.Nonempty) :
    (leastFavorable Q S).Nonempty :=
  let ⟨P, hP, h⟩ := S.exists_min_image (klIntegral Q) hS hne
  ⟨P, hP, isMinOn_iff.2 h⟩

/-- If `klInf Q S` is finite, the log-likelihood ratio of `Q` against a least favorable law of `S`
is integrable under `Q`. -/
lemma integrable_llr_of_mem_leastFavorable (hd : klInf Q S ≠ ⊤) (hP : P ∈ leastFavorable Q S) :
    Integrable (llr Q P) Q :=
  integrable_llr_of_klIntegral_ne_top ((mem_leastFavorable_iff.1 hP).2 ▸ hd)

/-- If `klInf Q S` is finite, it is the mean under `Q` of the log-likelihood ratio of `Q` against
every least favorable law of `S`. -/
lemma integral_llr_of_mem_leastFavorable (hd : klInf Q S ≠ ⊤) (hP : P ∈ leastFavorable Q S) :
    ∫ x, llr Q P x ∂Q = (klInf Q S).toReal := by
  rw [← (mem_leastFavorable_iff.1 hP).2, klIntegral_of_ac_of_integrable
    (absolutelyContinuous_of_mem_leastFavorable hd hP) (integrable_llr_of_mem_leastFavorable hd hP),
    EReal.toReal_coe]

/-- On a countable space, let `klInf Q S` be finite and let `P` be a least favorable law of `S` of
finite mass. Then the log-likelihood ratios `log (Q {x} / P {x})` have mean `klInf Q S` under
`Q`. -/
lemma integral_singletonLLR_of_mem_leastFavorable [Countable Ω] [IsFiniteMeasure P]
    (hd : klInf Q S ≠ ⊤) (hP : P ∈ leastFavorable Q S) :
    ∫ x, singletonLLR Q P x ∂Q = (klInf Q S).toReal := by
  rw [← integral_llr_of_mem_leastFavorable hd hP]
  exact integral_congr_ae
    (llr_ae_eq_singletonLLR (absolutelyContinuous_of_mem_leastFavorable hd hP)).symm

/-- On a space with measurable singletons, let `klInf Q S` be finite and let `P` be a least
favorable law of `S`, with `Q` and `P` finite measures. Then
`|log (Q {x} / P {x})| ≤ (klInf Q S + 2 P(univ)) / Q {x}` for every point `x`. At a point of mass
zero under `Q`, both sides are `0`. -/
lemma abs_singletonLLR_le_of_mem_leastFavorable [MeasurableSingletonClass Ω] [IsFiniteMeasure Q]
    [IsFiniteMeasure P] (hd : klInf Q S ≠ ⊤) (hP : P ∈ leastFavorable Q S) (x : Ω) :
    |singletonLLR Q P x| ≤ ((klInf Q S).toReal + 2 * P.real univ) / Q.real {x} := by
  rw [← integral_llr_of_mem_leastFavorable hd hP]
  exact abs_singletonLLR_le (absolutelyContinuous_of_mem_leastFavorable hd hP)
    (integrable_llr_of_mem_leastFavorable hd hP) x

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure Q] {c : ℝ≥0∞}

/-- Let the members of `S` have masses at most `c < ∞`, and let `P k` be members of the pointwise
closure of `S` at relative entropies at most `a k` from `Q`, with `a k` tending to `b`. Then the
masses of the points under a subsequence of `P` tend to those under a member of the closure, at
relative entropy at most `b`. -/
lemma exists_mem_pointwiseClosure_klIntegral_le (hc : c ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ c)
    {P : ℕ → Measure Ω} (hP : ∀ k, P k ∈ pointwiseClosure S) {a : ℕ → EReal} {b : EReal}
    (hPa : ∀ k, klIntegral Q (P k) ≤ a k) (ha : Tendsto a atTop (𝓝 b)) :
    ∃ R ∈ pointwiseClosure S, klIntegral Q R ≤ b ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x, Tendsto (fun k ↦ P (φ k) {x}) atTop (𝓝 (R {x})) := by
  obtain ⟨R, hR, φ, hφ, hlim⟩ := exists_mem_pointwiseClosure_tendsto_subseq hP
  rw [pointwiseClosure_pointwiseClosure] at hR
  refine ⟨R, hR, ?_, φ, hφ, hlim⟩
  calc klIntegral Q R ≤ liminf (fun k ↦ klIntegral Q (P (φ k))) atTop :=
        klIntegral_le_liminf_of_tendsto_measure_singleton hc (μs := fun _ ↦ Q)
          (fun _ ↦ tendsto_const_nhds) tendsto_const_nhds
          (.of_forall fun k ↦ measure_univ_le_of_mem_pointwiseClosure hS (hP (φ k))) hlim
    _ ≤ liminf (a ∘ φ) atTop := liminf_le_liminf (.of_forall fun k ↦ hPa (φ k))
    _ = b := (ha.comp hφ.tendsto_atTop).liminf_eq

/-- **The smallest relative entropy to the closure of a null is attained.** On a countable space
with measurable singletons, let `Q` be a finite measure and `S` a nonempty null whose members have
masses at most `c < ∞`. Then the pointwise closure of `S` has a least favorable law against `Q`. -/
theorem nonempty_leastFavorable_pointwiseClosure (hc : c ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ c)
    (hne : S.Nonempty) : (leastFavorable Q (pointwiseClosure S)).Nonempty := by
  -- a sequence of members at a relative entropy that tends to the smallest one
  obtain ⟨a, -, ha, haS⟩ := exists_seq_tendsto_sInf
    ((hne.mono subset_pointwiseClosure).image (klIntegral Q)) (OrderBot.bddBelow _)
  rw [sInf_image, ← klInf_def] at ha
  choose P hP hPa using haS
  obtain ⟨R, hR, hRd, -⟩ :=
    exists_mem_pointwiseClosure_klIntegral_le hc hS hP (fun k ↦ (hPa k).le) ha
  exact ⟨R, mem_leastFavorable_iff.2 ⟨hR, le_antisymm hRd (klInf_le_klIntegral hR)⟩⟩

/-- **The log-likelihood ratios of the almost least favorable laws.** On a countable space with
measurable singletons, let `Q` be a finite measure and `S` a null whose members have masses at most
`c < ∞`, with `d = klInf Q (pointwiseClosure S)` finite. For every finite set `s` of points and
every `ε > 0` there is `η > 0` such that every `P` in the pointwise closure of `S` with
`klIntegral Q P ≤ d + η` has a least favorable law `P'` of the closure with
`|log (Q {x} / P {x}) - log (Q {x} / P' {x})| ≤ ε` for every `x ∈ s`. -/
theorem exists_forall_abs_singletonLLR_sub_le (hc : c ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ c)
    (hd : klInf Q (pointwiseClosure S) ≠ ⊤) (s : Finset Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ P ∈ pointwiseClosure S,
      klIntegral Q P ≤ klInf Q (pointwiseClosure S) + η →
        ∃ P' ∈ leastFavorable Q (pointwiseClosure S),
          ∀ x ∈ s, |singletonLLR Q P x - singletonLLR Q P' x| ≤ ε := by
  by_contra! hcon
  choose P hP hPd hPne using fun k : ℕ ↦ hcon (1 / (k + 1)) (by positivity)
  have ha : Tendsto (fun k : ℕ ↦ klInf Q (pointwiseClosure S) + ((1 / (k + 1) : ℝ) : EReal)) atTop
      (𝓝 (klInf Q (pointwiseClosure S) + ((0 : ℝ) : EReal))) :=
    EReal.Tendsto.add tendsto_const_nhds
      (EReal.tendsto_coe.2 tendsto_one_div_add_atTop_nhds_zero_nat) (.inl hd) (.inr (by simp))
  rw [EReal.coe_zero, add_zero] at ha
  obtain ⟨R, hR, hRd, φ, hφ, hlim⟩ := exists_mem_pointwiseClosure_klIntegral_le hc hS hP hPd ha
  have hRl : R ∈ leastFavorable Q (pointwiseClosure S) :=
    mem_leastFavorable_iff.2 ⟨hR, le_antisymm hRd (klInf_le_klIntegral hR)⟩
  have := isFiniteMeasure_of_mem_pointwiseClosure hS hc hR
  have hQR := absolutelyContinuous_of_mem_leastFavorable hd hRl
  have h : ∀ᶠ k in atTop, ∀ x ∈ s, |singletonLLR Q (P (φ k)) x - singletonLLR Q R x| ≤ ε := by
    refine s.eventually_all.2 fun x _ ↦ ?_
    have h := ((tendsto_singletonLLR (μ := Q) (mt (@hQR {x})) (hlim x)).sub_const
      (singletonLLR Q R x)).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually_le_const hε
  obtain ⟨k, hk⟩ := h.exists
  obtain ⟨x, hx, hxε⟩ := hPne (φ k) R hRl
  exact hxε.not_ge (hk x hx)

/-- **On a finite alphabet, the closure of a null is at the same relative entropy.** On a finite
space with measurable singletons, let `Q` be a finite measure and `S` a null whose members have
masses at most `c < ∞`. Then `klInf Q (pointwiseClosure S) = klInf Q S`. So the least favorable laws
of the closure are the limits of the members of `S` whose relative entropies tend to `klInf Q S`. On
an infinite space, `klInf Q (pointwiseClosure S)` may be smaller. -/
theorem klInf_pointwiseClosure_of_finite {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω}
    [MeasurableSingletonClass Ω] {Q : Measure Ω} [IsFiniteMeasure Q] {S : Set (Measure Ω)}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ c) :
    klInf Q (pointwiseClosure S) = klInf Q S := by
  refine le_antisymm (klInf_anti subset_pointwiseClosure) (le_klInf_iff.2 fun R hR ↦ ?_)
  have := isFiniteMeasure_of_mem_pointwiseClosure hS hc hR
  obtain ⟨P, hP, hlim⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  have (k : ℕ) : IsFiniteMeasure (P k) := ⟨(hS _ (hP k)).trans_lt hc.lt_top⟩
  have hkl := InformationTheory.tendsto_klDiv_of_tendsto_measure_singleton (μ := Q)
    (μs := fun _ ↦ Q) (fun _ ↦ tendsto_const_nhds) hlim fun x hx _ ↦ .of_forall fun _ ↦ hx
  have hmass := (tendsto_measureReal_of_tendsto_measure (measure_ne_top R univ)
    (tendsto_measure_of_tendsto_measure_singleton hlim univ)).neg.const_add (Q.real univ)
  refine ge_of_tendsto' (f := fun k ↦ klIntegral Q (P k)) (x := atTop) ?_
    fun k ↦ klInf_le_klIntegral (hP k)
  simp only [klIntegral_eq_klDiv_add_sub, sub_eq_add_neg, add_assoc, ← EReal.coe_neg,
    ← EReal.coe_add]
  exact EReal.Tendsto.add (EReal.tendsto_coe_ennreal.2 hkl) (EReal.tendsto_coe.2 hmass)
    (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

end ProbabilityTheory
