/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EVariable
public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.MeasureTheory.Measure.LinearSpan
public import LMLExplore.Probability.Martingale.TestSupermartingale
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.BipolarRate.AlmostSure
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.KLInf.ConvexHull
import LMLExplore.EValues.TestSupermartingale.BetAfterVisits
import LMLExplore.EValues.TestSupermartingale.Betting
import LMLExplore.Probability.ProductMeasure

/-!
# The rates of the test supermartingales and of the test martingales

Let `S` be a set of probability measures on `𝓧`, `Q` a probability measure, and
`𝒫 = dominatingLaws Q S` the set of the `P ∈ S` with `Q ≪ P`. We observe independent variables with
law `Q`, and `M` is a test supermartingale, or a test martingale, for the i.i.d. null `iidNull S` in
the filtration `Filtration.piLT` of the past observations. At almost every past, `M` satisfies the
one-step inequality for every law in the convex hull of `𝒫`, and a test martingale satisfies the
one-step equality for every law in the signed hull of `𝒫`, the probability measures of its linear
span.

So the logarithm of a test supermartingale grows at most at the rate `klInf Q (convexHull 𝒫)`, and
that of a test martingale at most at the rate `klInf Q (signedHull 𝒫)`, in expectation and almost
surely, on every space and for every null. The second rate is at most the first one. The first rate
is attained if `S` is finite or if `𝓧` has finitely many measurable sets.

## Main statements

* `ProbabilityTheory.IsTestSupermartingale.ae_lintegral_update_le_of_mem_convexHull`,
  `ProbabilityTheory.IsTestMartingale.ae_lintegral_update_eq_of_mem_signedHull`: the one-step
  conditions for the two hulls, at almost every past.
* `ProbabilityTheory.IsTestSupermartingale.eintegral_log_le_mul_klInf_convexHull`,
  `ProbabilityTheory.IsTestMartingale.eintegral_log_le_mul_klInf_signedHull`: the expected
  logarithm at time `n ≠ 0` is at most `n` times the rate.
* `ProbabilityTheory.IsTestSupermartingale.ae_limsup_log_div_le_klInf_convexHull`,
  `ProbabilityTheory.IsTestMartingale.ae_limsup_log_div_le_klInf_signedHull`: almost surely,
  `limsup (1/n) log (M n)` is at most the rate.
* `ProbabilityTheory.klInf_signedHull_le_klInf_convexHull`: the comparison of the two rates.
* `ProbabilityTheory.exists_isTestSupermartingale_tendsto_log_div_klInf_convexHull`: some test
  supermartingale attains the rate almost surely and in expectation, if `S` is finite or `𝓧` has
  finitely many measurable sets.
* `ProbabilityTheory.IsEVar.exists_isTestSupermartingale_tendsto_log_div`,
  `ProbabilityTheory.IsExactEVar.exists_isTestMartingale_tendsto_log_div`: under the same
  hypothesis, every e-variable for `𝒫` with a nonnegative expected logarithm, and every exact one
  whose expected logarithm is not `-∞`, give a test supermartingale and a test martingale for all of
  `S` with this expected logarithm as rate.

## Implementation notes

The process of the last two statements is `ProbabilityTheory.betAfterVisits`, which bets once
finitely many events have been visited, and is constant under the laws that give mass zero to one of
them. The test supermartingale that attains the rate bets on the numeraire of `𝒫`.

The bounds on the expected logarithms and the attainment are adapted from
`EValuesResearch/Results/Atlas/ThreeHulls.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values
  atlas and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026;
  written and refereed by AI agents.
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {S T : Set (Measure 𝓧)}
  {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞}

/-! ### The one-step conditions for the two hulls -/

/-- **The one-step condition for the convex hull.** Let `M` be a test supermartingale for the i.i.d.
null of a set `S` of probability measures. For every `ν` in the convex hull of the laws of `S` that
dominate `Q`, `∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω` for almost every sequence `ω` of
independent observations with law `Q`. -/
theorem IsTestSupermartingale.ae_lintegral_update_le_of_mem_convexHull [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsTestSupermartingale M Filtration.piLT (iidNull S)) {ν : Measure 𝓧}
    (hν : ν ∈ convexHull ℝ≥0∞ (dominatingLaws Q S)) (n : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω := by
  refine convexHull_min (t := {ν | ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
    ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω}) (fun P hP ↦ ?_) ?_ hν
  · obtain ⟨hPS, hQP⟩ := mem_dominatingLaws_iff.1 hP
    have := hS P hPS
    exact (hM.toIsENNSupermartingale.anti_set (singleton_subset_iff.2
      (infinitePi_mem_iidNull hPS))).ae_lintegral_update_le_of_infinitePi fun _ _ ↦ hQP
  · intro μ₁ h₁ μ₂ h₂ a b _ _ hab
    simp only [mem_ofPred_eq] at h₁ h₂ ⊢
    filter_upwards [h₁, h₂] with ω h₁ h₂
    calc ∫⁻ y, M (n + 1) (update ω n y) ∂(a • μ₁ + b • μ₂)
      _ = a * ∫⁻ y, M (n + 1) (update ω n y) ∂μ₁ + b * ∫⁻ y, M (n + 1) (update ω n y) ∂μ₂ := by
          simp
      _ ≤ a * M n ω + b * M n ω := by gcongr
      _ = M n ω := by rw [← add_mul, hab, one_mul]

/-- **The one-step condition for the signed hull.** Let `M` be a test martingale for the i.i.d. null
of a set `S` of probability measures. For every `ν` in the signed hull of the laws of `S` that
dominate `Q`, `∫⁻ y, M (n + 1) (update ω n y) ∂ν = M n ω` for almost every sequence `ω` of
independent observations with law `Q`. -/
theorem IsTestMartingale.ae_lintegral_update_eq_of_mem_signedHull [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsTestMartingale M Filtration.piLT (iidNull S)) {ν : Measure 𝓧}
    (hν : ν ∈ signedHull (dominatingLaws Q S)) (n : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∫⁻ y, M (n + 1) (update ω n y) ∂ν = M n ω := by
  have hν1 := isProbabilityMeasure_of_mem_signedHull hν
  -- `ν` is in the linear span of finitely many laws, which all satisfy the one-step equality
  obtain ⟨T, hTS, hνT⟩ := exists_finset_subset_mem_linearSpan (mem_signedHull_iff.1 hν).1
  have hT (P : Measure 𝓧) (hP : P ∈ T) : IsProbabilityMeasure P :=
    hS P (dominatingLaws_subset (hTS hP))
  have h (P : Measure 𝓧) (hP : P ∈ T) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      ∫⁻ y, M (n + 1) (update ω n y) ∂P = M n ω ∧ M n ω ≠ ∞ := by
    obtain ⟨hPS, hQP⟩ := mem_dominatingLaws_iff.1 (hTS hP)
    have := hT P hP
    have hMP := hM.anti_set (singleton_subset_iff.2 (infinitePi_mem_iidNull hPS))
    exact (hMP.ae_lintegral_update_eq_of_infinitePi fun _ _ ↦ hQP).and
      (hMP.isTestSupermartingale.ae_ne_top_of_infinitePi fun _ _ ↦ hQP)
  obtain ⟨P, hP⟩ := nonempty_of_mem_signedHull (mem_signedHull_iff.2 ⟨hνT, hν1⟩)
  filter_upwards [(ae_ball_iff T.finite_toSet.countable).2 h] with ω hω
  have h1 := lintegral_eq_mul_of_mem_linearSpan (hω P hP).2
    (fun P hP ↦ have := hT P hP; inferInstance)
    (fun P hP ↦ by have := hT P hP; rw [(hω P hP).1]; simp) hνT
  simpa using h1

/-! ### The bounds given by the one-step conditions -/

/-- A process with the one-step condition for `ν` at almost every past is, almost surely, an
e-process for the i.i.d. law of `ν`. -/
private lemma exists_isEProcess_ae_eq {ν : Measure 𝓧} [IsProbabilityMeasure ν]
    (hM : Adapted Filtration.piLT M) (h0 : ∀ ω, M 0 ω ≤ 1)
    (h : ∀ n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E Filtration.piLT (iidNull {ν}) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ n, E n ω = M n ω := by
  obtain ⟨E, hE, heq⟩ :=
    exists_isTestSupermartingale_infinitePi_ae_eq_of_ae_lintegral_update_le hM h0 h
  rw [← iidNull_singleton] at hE
  exact ⟨E, hE.isEProcess, heq⟩

/-- **The one-step condition bounds the expected logarithm.** Let `T` be a set of probability
measures, and `M` an adapted process with `M 0 ≤ 1`. If for every `ν ∈ T` and every `n` the one-step
condition `∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω` holds for almost every sequence `ω` of
independent observations with law `Q`, then the expected logarithm of `M n` under these observations
is at most `n * klInf Q T`, for `n ≠ 0`. The condition `M 0 ≤ 1` is only needed if `T` is
nonempty. -/
theorem eintegral_log_le_mul_klInf_of_ae_lintegral_update_le [IsProbabilityMeasure Q]
    (hT : ∀ ν ∈ T, IsProbabilityMeasure ν) (hM : Adapted Filtration.piLT M)
    (h0 : T.Nonempty → ∀ ω, M 0 ω ≤ 1)
    (h : ∀ ν ∈ T, ∀ n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω) {n : ℕ} (hn : n ≠ 0) :
    ∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) ≤ n * klInf Q T := by
  rw [← EReal.div_natCast_le_iff (Nat.pos_of_ne_zero hn), le_klInf_iff]
  intro ν hν
  have := hT ν hν
  obtain ⟨E, hE, heq⟩ := exists_isEProcess_ae_eq hM (h0 ⟨ν, hν⟩) (h ν hν)
  have h1 := hE.eintegral_log_div_le_bipolarRate Q (by simpa) hn
  rw [eintegral_congr_ae (heq.mono fun ω hω ↦ congrArg ENNReal.log (hω n))] at h1
  exact h1.trans ((bipolarRate_le_klInf Q (by simpa)).trans_eq klInf_singleton)

/-- **The one-step condition bounds the almost sure growth rate.** Let `T` be a set of probability
measures, and `M` an adapted process with `M 0 ≤ 1`. If for every `ν ∈ T` and every `n` the one-step
condition `∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω` holds for almost every sequence `ω` of
independent observations with law `Q`, then `limsup (1/n) log (M n) ≤ klInf Q T` almost surely under
these observations. The condition `M 0 ≤ 1` is only needed if `T` is nonempty. -/
theorem ae_limsup_log_div_le_klInf_of_ae_lintegral_update_le [IsProbabilityMeasure Q]
    (hT : ∀ ν ∈ T, IsProbabilityMeasure ν) (hM : Adapted Filtration.piLT M)
    (h0 : T.Nonempty → ∀ ω, M 0 ω ≤ 1)
    (h : ∀ ν ∈ T, ∀ n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      ∫⁻ y, M (n + 1) (update ω n y) ∂ν ≤ M n ω) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      limsup (fun n : ℕ ↦ ENNReal.log (M n ω) / (n : EReal)) atTop ≤ klInf Q T := by
  have h1 (q : {q : ℚ // klInf Q T < ((q : ℝ) : EReal)}) :
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
        limsup (fun n : ℕ ↦ ENNReal.log (M n ω) / (n : EReal)) atTop ≤ ((q : ℝ) : EReal) := by
    obtain ⟨ν, hν, hq⟩ : ∃ ν ∈ T, klIntegral Q ν < ((q : ℝ) : EReal) := by
      simpa [klInf_def, iInf_lt_iff] using q.property
    have := hT ν hν
    obtain ⟨E, hE, heq⟩ := exists_isEProcess_ae_eq hM (h0 ⟨ν, hν⟩) (h ν hν)
    filter_upwards [heq, hE.ae_limsup_log_div_le_bipolarRate Q (by simpa)] with ω hω h1
    simp only [hω] at h1
    exact h1.trans (((bipolarRate_le_klInf Q (by simpa)).trans_eq klInf_singleton).trans hq.le)
  filter_upwards [ae_all_iff.2 h1] with ω hω
  exact EReal.le_of_forall_lt_ratCast_imp_le fun q hq ↦ hω ⟨q, hq⟩

/-! ### The upper bounds, on every space -/

/-- The smallest relative entropy from `Q` to the signed hull of a set of probability measures is at
most the one to its convex hull. -/
lemma klInf_signedHull_le_klInf_convexHull (hT : ∀ P ∈ T, IsProbabilityMeasure P) :
    klInf Q (signedHull T) ≤ klInf Q (convexHull ℝ≥0∞ T) :=
  klInf_anti (convexHull_subset_signedHull hT)

private lemma isProbabilityMeasure_of_mem_convexHull_dominatingLaws
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {ν : Measure 𝓧}
    (hν : ν ∈ convexHull ℝ≥0∞ (dominatingLaws Q S)) : IsProbabilityMeasure ν :=
  isProbabilityMeasure_of_mem_signedHull
    (convexHull_subset_signedHull (fun P hP ↦ hS P (dominatingLaws_subset hP)) hν)

private lemma IsTestSupermartingale.apply_zero_le_one_of_nonempty
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsTestSupermartingale M Filtration.piLT (iidNull S))
    (hne : (dominatingLaws Q S).Nonempty) (ω : ℕ → 𝓧) : M 0 ω ≤ 1 := by
  obtain ⟨P, hP⟩ := hne.mono dominatingLaws_subset
  have := hS P hP
  exact hM.apply_zero_le_one (infinitePi_mem_iidNull hP) ω

section UpperBounds

variable [IsProbabilityMeasure Q]

/-- **The expected logarithm of a test supermartingale.** Let `S` be a set of probability measures
on any space. At time `n ≠ 0`, a test supermartingale for the i.i.d. null of `S` has expected
logarithm, under independent observations with law `Q`, at most `n` times the smallest relative
entropy from `Q` to the convex hull of the laws of `S` that dominate `Q`. At time `0` a test
supermartingale of the empty null can be infinite. -/
theorem IsTestSupermartingale.eintegral_log_le_mul_klInf_convexHull
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsTestSupermartingale M Filtration.piLT (iidNull S)) {n : ℕ} (hn : n ≠ 0) :
    ∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) ≤
      n * klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) :=
  eintegral_log_le_mul_klInf_of_ae_lintegral_update_le
    (fun _ ↦ isProbabilityMeasure_of_mem_convexHull_dominatingLaws hS) hM.adapted
    (fun h ↦ hM.apply_zero_le_one_of_nonempty hS (convexHull_nonempty_iff.1 h))
    (fun _ ↦ hM.ae_lintegral_update_le_of_mem_convexHull hS) hn

/-- **The almost sure growth rate of a test supermartingale.** Let `S` be a set of probability
measures on any space, and `M` a test supermartingale for the i.i.d. null of `S`. Under independent
observations with law `Q`, almost surely, `limsup (1/n) log (M n)` is at most the smallest relative
entropy from `Q` to the convex hull of the laws of `S` that dominate `Q`. -/
theorem IsTestSupermartingale.ae_limsup_log_div_le_klInf_convexHull
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsTestSupermartingale M Filtration.piLT (iidNull S)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      limsup (fun n : ℕ ↦ ENNReal.log (M n ω) / (n : EReal)) atTop ≤
        klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) :=
  ae_limsup_log_div_le_klInf_of_ae_lintegral_update_le
    (fun _ ↦ isProbabilityMeasure_of_mem_convexHull_dominatingLaws hS) hM.adapted
    (fun h ↦ hM.apply_zero_le_one_of_nonempty hS (convexHull_nonempty_iff.1 h))
    fun _ ↦ hM.ae_lintegral_update_le_of_mem_convexHull hS

/-- **The expected logarithm of a test martingale.** Let `S` be a set of probability measures on any
space. At time `n ≠ 0`, a test martingale for the i.i.d. null of `S` has expected logarithm, under
independent observations with law `Q`, at most `n` times the smallest relative entropy from `Q` to
the signed hull of the laws of `S` that dominate `Q`. -/
theorem IsTestMartingale.eintegral_log_le_mul_klInf_signedHull
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsTestMartingale M Filtration.piLT (iidNull S)) {n : ℕ} (hn : n ≠ 0) :
    ∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) ≤
      n * klInf Q (signedHull (dominatingLaws Q S)) :=
  eintegral_log_le_mul_klInf_of_ae_lintegral_update_le
    (fun _ ↦ isProbabilityMeasure_of_mem_signedHull) hM.adapted
    (fun ⟨_, h⟩ ↦ hM.isTestSupermartingale.apply_zero_le_one_of_nonempty hS
      (nonempty_of_mem_signedHull h))
    (fun _ hν n ↦ (hM.ae_lintegral_update_eq_of_mem_signedHull hS hν n).mono fun _ h ↦ h.le) hn

/-- **The almost sure growth rate of a test martingale.** Let `S` be a set of probability measures
on any space, and `M` a test martingale for the i.i.d. null of `S`. Under independent observations
with law `Q`, almost surely, `limsup (1/n) log (M n)` is at most the smallest relative entropy from
`Q` to the signed hull of the laws of `S` that dominate `Q`. -/
theorem IsTestMartingale.ae_limsup_log_div_le_klInf_signedHull
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hM : IsTestMartingale M Filtration.piLT (iidNull S)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      limsup (fun n : ℕ ↦ ENNReal.log (M n ω) / (n : EReal)) atTop ≤
        klInf Q (signedHull (dominatingLaws Q S)) :=
  ae_limsup_log_div_le_klInf_of_ae_lintegral_update_le
    (fun _ ↦ isProbabilityMeasure_of_mem_signedHull) hM.adapted
    (fun ⟨_, h⟩ ↦ hM.isTestSupermartingale.apply_zero_le_one_of_nonempty hS
      (nonempty_of_mem_signedHull h))
    fun _ hν n ↦ (hM.ae_lintegral_update_eq_of_mem_signedHull hS hν n).mono fun _ h ↦ h.le

end UpperBounds

/-! ### The delayed bets -/

section Attainment

variable [IsProbabilityMeasure Q]

/-- **The rate of an e-variable for the dominating laws.** Let `S` be a set of probability measures
which is finite, or on a space with finitely many measurable sets, and `E` an e-variable for the
laws of `S` that dominate `Q`, with expected logarithm `L ≥ 0` under `Q`. Some test supermartingale
`M` for the i.i.d. null of all of `S` has the rate `L` under independent observations with law `Q`:
`(1/n) log (M n)` tends to `L` almost surely and in expectation, and the expected logarithm of `M n`
is at least `(n - C) L`, for a real number `C` and every `n`. -/
theorem IsEVar.exists_isTestSupermartingale_tendsto_log_div
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hfin : S.Finite ∨ {s : Set 𝓧 | MeasurableSet s}.Finite) {E : 𝓧 → ℝ≥0∞}
    (hE : IsEVar E (dominatingLaws Q S)) (h0 : 0 ≤ ∫ᵉ x, ENNReal.log (E x) ∂Q) :
    ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestSupermartingale M Filtration.piLT (iidNull S) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
        Tendsto (fun n : ℕ ↦ ENNReal.log (M n ω) / (n : EReal)) atTop
          (𝓝 (∫ᵉ x, ENNReal.log (E x) ∂Q))) ∧
      Tendsto (fun n : ℕ ↦
          (∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q)) / (n : EReal)) atTop
        (𝓝 (∫ᵉ x, ENNReal.log (E x) ∂Q)) ∧
      ∃ C : ℝ, ∀ n : ℕ, n * ∫ᵉ x, ENNReal.log (E x) ∂Q ≤
        ∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) +
          C * ∫ᵉ x, ENNReal.log (E x) ∂Q := by
  obtain ⟨𝒩, h𝒩, hQ𝒩, hP𝒩⟩ := exists_finite_forall_absolutelyContinuous_or Q hfin
  have := h𝒩.fintype
  have hbot := (EReal.bot_lt_zero.trans_le h0).ne'
  have hN (s : 𝒩) : MeasurableSet (s : Set 𝓧) := (hQ𝒩 s s.property).1
  have hQN (s : 𝒩) : Q (s : Set 𝓧) ≠ 0 := (hQ𝒩 s s.property).2
  exact ⟨betAfterVisits (fun s : 𝒩 ↦ (s : Set 𝓧)) E,
    isTestSupermartingale_betAfterVisits hS hN hE.measurable fun P hP ↦ (hP𝒩 P hP).imp
      (fun hQP ↦ hE.lintegral_le_one (mem_dominatingLaws_iff.2 ⟨hP, hQP⟩))
      fun ⟨s, hs, hPs⟩ ↦ ⟨⟨s, hs⟩, hPs⟩,
    ae_tendsto_log_betAfterVisits_div hN hQN hE.measurable (eintegrable_of_eintegral_ne_bot hbot),
    tendsto_eintegral_log_betAfterVisits_div hN hQN hE.measurable hbot, _,
    mul_le_eintegral_log_betAfterVisits_add hN hQN hE.measurable h0⟩

/-- **The rate of an exact e-variable for the dominating laws.** Let `S` be a set of probability
measures which is finite, or on a space with finitely many measurable sets, and `E` an exact
e-variable for the laws of `S` that dominate `Q`, with expected logarithm `L ≠ -∞` under `Q`. Some
test martingale `M` for the i.i.d. null of all of `S` has the rate `L` under independent
observations with law `Q`: `(1/n) log (M n)` tends to `L` almost surely and in expectation. -/
theorem IsExactEVar.exists_isTestMartingale_tendsto_log_div
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hfin : S.Finite ∨ {s : Set 𝓧 | MeasurableSet s}.Finite) {E : 𝓧 → ℝ≥0∞}
    (hE : IsExactEVar E (dominatingLaws Q S)) (hbot : ∫ᵉ x, ENNReal.log (E x) ∂Q ≠ ⊥) :
    ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestMartingale M Filtration.piLT (iidNull S) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
        Tendsto (fun n : ℕ ↦ ENNReal.log (M n ω) / (n : EReal)) atTop
          (𝓝 (∫ᵉ x, ENNReal.log (E x) ∂Q))) ∧
      Tendsto (fun n : ℕ ↦
          (∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q)) / (n : EReal)) atTop
        (𝓝 (∫ᵉ x, ENNReal.log (E x) ∂Q)) := by
  obtain ⟨𝒩, h𝒩, hQ𝒩, hP𝒩⟩ := exists_finite_forall_absolutelyContinuous_or Q hfin
  have := h𝒩.to_subtype
  have hN (s : 𝒩) : MeasurableSet (s : Set 𝓧) := (hQ𝒩 s s.property).1
  have hQN (s : 𝒩) : Q (s : Set 𝓧) ≠ 0 := (hQ𝒩 s s.property).2
  exact ⟨betAfterVisits (fun s : 𝒩 ↦ (s : Set 𝓧)) E,
    isTestMartingale_betAfterVisits hS hN hE.measurable fun P hP ↦ (hP𝒩 P hP).imp
      (fun hQP ↦ hE.lintegral_eq_one (mem_dominatingLaws_iff.2 ⟨hP, hQP⟩))
      fun ⟨s, hs, hPs⟩ ↦ ⟨⟨s, hs⟩, hPs⟩,
    ae_tendsto_log_betAfterVisits_div hN hQN hE.measurable (eintegrable_of_eintegral_ne_bot hbot),
    tendsto_eintegral_log_betAfterVisits_div hN hQN hE.measurable hbot⟩

/-! ### The rate of the test supermartingales is attained -/

variable (Q) in
/-- **The rate of the test supermartingales is attained.** Let `S` be a set of probability measures
which is finite, or on a space with finitely many measurable sets, and `L` the smallest relative
entropy from `Q` to the convex hull of the laws of `S` that dominate `Q`. Some test supermartingale
`M` for the i.i.d. null of `S` has the rate `L` under independent observations with law `Q`:
`(1/n) log (M n)` tends to `L` almost surely and in expectation, and the expected logarithm of `M n`
is at least `(n - C) L`, for a real number `C` and every `n`. -/
theorem exists_isTestSupermartingale_tendsto_log_div_klInf_convexHull
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hfin : S.Finite ∨ {s : Set 𝓧 | MeasurableSet s}.Finite) :
    ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsTestSupermartingale M Filtration.piLT (iidNull S) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
        Tendsto (fun n : ℕ ↦ ENNReal.log (M n ω) / (n : EReal)) atTop
          (𝓝 (klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S))))) ∧
      Tendsto (fun n : ℕ ↦
          (∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q)) / (n : EReal)) atTop
        (𝓝 (klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)))) ∧
      ∃ C : ℝ, ∀ n : ℕ, n * klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) ≤
        ∫ᵉ ω, ENNReal.log (M n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) +
          C * klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) := by
  have hT (P : Measure 𝓧) (hP : P ∈ dominatingLaws Q S) : IsProbabilityMeasure P :=
    hS P (dominatingLaws_subset hP)
  have hT1 (P : Measure 𝓧) (hP : P ∈ dominatingLaws Q S) : P univ ≤ 1 := (hT P hP).measure_univ.le
  -- the rate is the expected logarithm of the numeraire of the dominating laws
  have hrate : ∫ᵉ x, ENNReal.log (numeraire Q (dominatingLaws Q S) x) ∂Q =
      klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) :=
    (maxEPower_eq_eintegral_numeraire hT1).symm.trans (hfin.elim
      (fun h ↦ maxEPower_eq_klInf_convexHull_of_finite (h.subset dominatingLaws_subset) hT1)
      (maxEPower_eq_klInf_convexHull_of_finite_measurableSet hT))
  rw [← hrate]
  exact (isEVar_numeraire Q hT1).exists_isTestSupermartingale_tendsto_log_div hS hfin
    ((maxEPower_nonneg Q hT1).trans_eq (maxEPower_eq_eintegral_numeraire hT1))

end Attainment

end ProbabilityTheory
