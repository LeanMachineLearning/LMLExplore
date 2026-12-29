/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Numeraire.AnytimeOptimality
public import LMLExplore.EValues.Null.PointwiseClosure
public import Statlib.EValues.RIPr
import LMLExplore.Basic.ENNReal.Operations
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.Numeraire.Basic
import LMLExplore.EValues.EffectiveSet.Compact
import LMLExplore.EValues.EffectiveSet.CountableSample
import LMLExplore.EValues.EProcess.Closure
import LMLExplore.EValues.EProcess.Exact
import LMLExplore.EValues.Numeraire
import LMLExplore.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.MeasureTheory.Measure.Decomposition.RNDeriv.Trim
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Moments.Variance
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# When the numeraires form an e-process, on a countable alphabet

Let `S` be a set of probability measures on a countable alphabet `𝓧` (the null) and `Q` a
probability measure (the alternative). The observations are i.i.d. Suppose that

* the pointwise closure of `S` contains only probability measures: no mass escapes along the
  sequences of null laws;
* the null laws are absolutely continuous with respect to `Q`;
* `Q` is absolutely continuous with respect to some member of the closure.

If versions of the numeraires of the first `n` observations form an e-process
(`ProbabilityTheory.HasNumeraireEProcess`), then the reverse information projection `ripr Q S` is in
the pointwise closure of `S` [EVR26, e-values atlas]. On a finite alphabet, the first hypothesis
always holds (`ProbabilityTheory.isProbabilityMeasure_of_mem_pointwiseClosure`), and the other two
hold when `Q` and one null law have full support.

## Main statements

Under the three hypotheses above:

* `ProbabilityTheory.HasNumeraireEProcess.ripr_mem_pointwiseClosure`: if versions of the numeraires
  form an e-process, then `ripr Q S` is in the pointwise closure of `S`.
* `ProbabilityTheory.IsEProcess.exists_mixture_of_ae_eq_seqNumeraire`: if an e-process is almost
  surely the numeraire at the times `n ≤ N`, its values at these times are the likelihood ratios of
  `Q ^ n` to one mixture of the laws `R ^ n`, for `R` in the closure, and it has the same integrals
  at the times `n` and `N`, on the events of the first `n` observations, under almost every `R`.

## Implementation notes

The projection of `Q ^ N` is below a mixture over `π` of the laws `R ^ N`, for `R` in the closure.
As the e-process has expectation at most one at the stopping times with values in `{n, N}`, its
value at every time `n ≤ N` is the likelihood ratio of `Q ^ n` to the mixture of the `R ^ n`, and
its mean over the next letter is known under almost every `R` (see
`LMLExplore/EValues/EProcess/Exact.lean`).

The values at the words `y`, `y y` and `y y y` give the first three moments of the mass `R {y}`
under `π`. Those at the words `y x` and `y y x`, for all `x`, give a function that has mean one
under `Q`, as its inverse does, so that it is equal to `1`. By this relation, the three moments are
in the equality case of the Cauchy–Schwarz inequality, and `R {y}` takes only one value `c y` other
than `0`, which depends neither on `N` nor on `π`. For finitely many letters charged by `Q` and `N`
larger than their number, some `R` charges them all, so that the sum of the `c y` is at most one.
Hence almost every `R` is the measure of masses `c`.

The statement is adapted from `EValuesResearch/Results/Atlas/WordMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the alphabet is finite and `Q` and one
null law have full support. There, the likelihood ratios to the mixture are obtained by a descending
induction on the number `n` of observations, on words.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} [Countable 𝓧] [MeasurableSingletonClass 𝓧]
  {Q : Measure 𝓧} {S : Set (Measure 𝓧)}

/-! ### One mixture of i.i.d. laws for all the times up to a horizon -/

/-- If a member of the pointwise closure of the null, a set of probability measures, dominates `Q`,
then the numeraire of `n` observations is almost surely finite. -/
private lemma ae_numeraire_sampleNull_ne_top [IsProbabilityMeasure Q]
    (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R) {P : Measure 𝓧}
    (hP : P ∈ pointwiseClosure S) (hQP : Q ≪ P) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ Q,
      numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) x ≠ ∞ := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦
    (hcl P (subset_pointwiseClosure hP)).measure_univ.le
  have := hcl P hP
  exact (Measure.AbsolutelyContinuous.pi fun _ ↦ hQP).ae_le
    ((isEVar_effectiveSet_iff.2 (isEVar_numeraire_sampleNull Q hS1 n)).ae_ne_top
      (pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure hS1 hP))

/-- The projection of `Q ^ n` on the `n`-sample null is at most a mixture of the laws `R ^ n`, for
`R` in the pointwise closure of the null, so that on the events of the first `n` observations the
i.i.d. law of `Q` is at most the measure of density `seqNumeraire Q S n` with respect to the
mixture of the i.i.d. laws of these `R`. -/
private lemma exists_infinitePi_le_setLIntegral_seqNumeraire [IsProbabilityMeasure Q]
    (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R) (hne : S.Nonempty) {n : ℕ}
    (h_top : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ Q,
      numeraire (Measure.pi fun _ : Fin n ↦ Q) (sampleNull S n) x ≠ ∞) :
    ∃ π : Measure (Measure 𝓧), IsProbabilityMeasure π ∧ (∀ᵐ R ∂π, R ∈ pointwiseClosure S) ∧
      ∀ A, MeasurableSet[Filtration.piLT n] A → Measure.infinitePi (fun _ : ℕ ↦ Q) A ≤
        ∫⁻ ω in A, seqNumeraire Q S n ω ∂(π.bind fun R ↦ Measure.infinitePi fun _ : ℕ ↦ R) := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦
    (hcl P (subset_pointwiseClosure hP)).measure_univ.le
  have hSn := measure_univ_le_one_of_mem_sampleNull hS1 n
  set Qn := Measure.pi fun _ : Fin n ↦ Q with hQn
  set X := numeraire Qn (sampleNull S n)
  have hX : Measurable X := measurable_numeraire _ _
  obtain ⟨π, hπ, hπS, hle⟩ := (mem_effectiveSet_sampleNull_iff_exists_le_lintegral_pi hS1 hne).1
    (ripr_mem_effectiveSet Qn hSn)
  set M := π.bind fun R ↦ Measure.infinitePi fun _ : ℕ ↦ R
  have hleM : ripr Qn (sampleNull S n) ≤ M.map (initSeg n) := by
    refine Measure.le_iff.2 fun B hB ↦ (hle B hB).trans_eq ?_
    rw [Measure.map_apply (measurable_initSeg n) hB, Measure.bind_apply (measurable_initSeg n hB)
      Measure.measurable_infinitePi_const.aemeasurable]
    refine lintegral_congr_ae (hπS.mono fun R hR ↦ ?_)
    have := hcl R hR
    exact ((measurePreserving_initSeg (fun _ ↦ R) n).measure_preimage hB.nullMeasurableSet).symm
  -- the numeraire is the density of `Q ^ n` with respect to its projection
  have hQX : (ripr Qn (sampleNull S n)).withDensity X = Qn := by
    have h0 := (isNumeraire_numeraire Qn hSn).ae_ne_zero hSn
    have h := withDensity_inv_same₀ (μ := Qn) (f := fun x ↦ (X x)⁻¹) hX.inv.aemeasurable
      (h_top.mono fun x hx ↦ ENNReal.inv_ne_zero.2 hx) (h0.mono fun x hx ↦ ENNReal.inv_ne_top.2 hx)
    simp only [inv_inv] at h
    exact h
  refine ⟨π, hπ, hπS, fun A hA ↦ ?_⟩
  rw [Filtration.piLT_eq_comap_initSeg] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [(measurePreserving_initSeg (fun _ ↦ Q) n).measure_preimage hB.nullMeasurableSet, ← hQn,
    ← hQX, withDensity_apply _ hB]
  simp only [seqNumeraire_apply]
  exact (lintegral_mono' (Measure.restrict_mono_measure hleM B) le_rfl).trans_eq
    (setLIntegral_map hB hX (measurable_initSeg n))

/-- **One mixture for all the times up to a horizon.** Let `S` be a null on a countable alphabet
whose pointwise closure contains only probability measures and whose members are absolutely
continuous with respect to the probability measure `Q`, itself absolutely continuous with respect
to some member of the closure. If an e-process `E` for the i.i.d. laws of the members of `S` is, at
every time `n ≤ N`, almost surely the numeraire of the first `n` observations, then there is a
probability measure `π`, carried by the pointwise closure of `S`, such that for `n ≤ N`, on the
events of the first `n` observations, `E n` is the likelihood ratio of the i.i.d. law of `Q` to the
mixture over `π` of the i.i.d. laws of the `R` in the closure, and `E n` and `E N` have the same
integral under the i.i.d. law of `R`, for `π`-almost every `R`. -/
theorem IsEProcess.exists_mixture_of_ae_eq_seqNumeraire [IsProbabilityMeasure Q]
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : IsEProcess E Filtration.piLT (iidNull S))
    {N : ℕ} (hEQ : ∀ n ≤ N, E n =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q] seqNumeraire Q S n)
    (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R) (hSQ : ∀ P ∈ S, P ≪ Q)
    (hQS : ∃ P ∈ pointwiseClosure S, Q ≪ P) :
    ∃ π : Measure (Measure 𝓧), IsProbabilityMeasure π ∧ (∀ᵐ R ∂π, R ∈ pointwiseClosure S) ∧
      ∀ n ≤ N, ∀ A, MeasurableSet[Filtration.piLT n] A →
        ∫⁻ ω in A, E n ω ∂(π.bind fun R ↦ Measure.infinitePi fun _ : ℕ ↦ R) =
          Measure.infinitePi (fun _ : ℕ ↦ Q) A ∧
        ∀ᵐ R ∂π, ∫⁻ ω in A, E n ω ∂(Measure.infinitePi fun _ : ℕ ↦ R) =
          ∫⁻ ω in A, E N ω ∂(Measure.infinitePi fun _ : ℕ ↦ R) := by
  obtain ⟨P, hP, hQP⟩ := hQS
  have hne : S.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by simp [h0] at hP
  have h_top := ae_numeraire_sampleNull_ne_top hcl hP hQP
  obtain ⟨π, hπ, hπS, hle⟩ := exists_infinitePi_le_setLIntegral_seqNumeraire hcl hne (h_top N)
  refine ⟨π, hπ, hπS, ?_⟩
  have hκ := Measure.measurable_infinitePi_const (𝓧 := 𝓧)
  have hκS : ∀ᵐ R ∂π, Measure.infinitePi (fun _ : ℕ ↦ R) ∈ iidNull (pointwiseClosure S) :=
    hπS.mono fun R hR ↦ infinitePi_mem_iidNull hR
  have hEcl := (isEProcess_iidNull_pointwiseClosure_iff hcl).2 hE
  set M := π.bind fun R ↦ Measure.infinitePi fun _ : ℕ ↦ R
  have hMprob : IsProbabilityMeasure M := isProbabilityMeasure_bind hκ.aemeasurable
    (hπS.mono fun R hR ↦ have := hcl R hR; inferInstance)
  have hEM : IsEProcess E Filtration.piLT {M} :=
    hEcl.singleton_comp (κ := ⟨fun R ↦ Measure.infinitePi fun _ : ℕ ↦ R, hκ⟩) hκS
  have hMQ (n : ℕ) : M.trim (Filtration.piLT.le n) ≪
      (Measure.infinitePi fun _ : ℕ ↦ Q).trim (Filtration.piLT.le n) := by
    refine Measure.absolutelyContinuous_trim_bind _ hκ (hπS.mono fun R hR ↦ ?_)
    have := hcl R hR
    exact Measure.absolutelyContinuous_trim_piLT_infinitePi fun _ _ ↦
      absolutelyContinuous_of_mem_effectiveSet (pointwiseClosure_subset_effectiveSet hR) hSQ
  have hlr (A) (hA : MeasurableSet[Filtration.piLT N] A) :
      Measure.infinitePi (fun _ : ℕ ↦ Q) A ≤ ∫⁻ ω in A, E N ω ∂M := by
    refine (hle A hA).trans_eq (lintegral_congr_ae (ae_restrict_of_ae ?_))
    exact ae_eq_of_ae_eq_trim ((hMQ N).ae_le (ae_eq_trim_of_measurable _
      (adapted_seqNumeraire Q S N) (hE.adapted N) (hEQ N le_rfl).symm))
  have key {n : ℕ} (hn : n ≤ N) {A : Set (ℕ → 𝓧)} (hA : MeasurableSet[Filtration.piLT n] A) :
      ∫⁻ ω in A, E n ω ∂M = Measure.infinitePi (fun _ : ℕ ↦ Q) A := by
    have hn_pres := measurePreserving_initSeg (fun _ : ℕ ↦ Q) n
    refine hEM.setLIntegral_eq_of_forall_le rfl (hMQ n) hlr hn ?_ ?_ hA
    · filter_upwards [hEQ n hn, hn_pres.quasiMeasurePreserving.ae (h_top n)] with ω h1 h2
      rwa [h1, seqNumeraire_apply]
    · rw [lintegral_congr_ae ((hEQ n hn).mono fun ω hω ↦ by rw [hω, seqNumeraire_apply]),
        hn_pres.lintegral_comp (f := fun x ↦ (numeraire _ _ x)⁻¹) (measurable_numeraire _ _).inv]
      exact (ripr_univ _).symm.trans_le (ripr_univ_le_one (S := sampleNull S n) _)
  refine fun n hn A hA ↦ ⟨key hn hA, ?_⟩
  have hEN : 1 ≤ ∫⁻ ω, E N ω ∂M := by simpa using hlr univ MeasurableSet.univ
  refine hEcl.ae_setLIntegral_eq_of_bind hκ hκS hEN hn hA ?_
  rw [key hn hA, key le_rfl (Filtration.piLT.mono hn _ hA)]

/-- The conclusion of `ProbabilityTheory.IsEProcess.exists_mixture_of_ae_eq_seqNumeraire` read on
words: `E n = G n ∘ initSeg n` for `n`-sample e-variables `G n`, and for every horizon `N` there is
a probability measure `π` on the pointwise closure of the null such that `G n` is the likelihood
ratio of `Q ^ n` to the mixture over `π` of the `R ^ n`, for `n ≤ N`, and the mean of `G (n + 1)`
over the next letter, under `R`, is `G n` at every word charged by `R ^ n`, for `n < N`. -/
private lemma HasNumeraireEProcess.exists_mixture [IsProbabilityMeasure Q]
    (h : HasNumeraireEProcess Q S) (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R)
    (hSQ : ∀ P ∈ S, P ≪ Q) (hQS : ∃ P ∈ pointwiseClosure S, Q ≪ P) :
    ∃ G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞, (∀ n, IsEVar (G n) (sampleNull S n)) ∧
      ∀ N, ∃ π : Measure (Measure 𝓧), IsProbabilityMeasure π ∧
        (∀ᵐ R ∂π, R ∈ pointwiseClosure S) ∧
        (∀ n ≤ N, ∀ w : Fin n → 𝓧, G n w * ∫⁻ R, ∏ i, R {w i} ∂π = ∏ i, Q {w i}) ∧
        ∀ n < N, ∀ w : Fin n → 𝓧, ∀ᵐ R ∂π,
          (∏ i, R {w i}) * ∫⁻ x, G (n + 1) (Fin.snoc w x) ∂R = (∏ i, R {w i}) * G n w := by
  have hS : ∀ P ∈ S, IsProbabilityMeasure P := fun P hP ↦ hcl P (subset_pointwiseClosure hP)
  obtain ⟨E, hE, hEQ⟩ := hasNumeraireEProcess_iff.1 h
  choose G hG hEG using fun n ↦ exists_isEVar_eq_comp_initSeg hS (hE.adapted n) (hE.isEVar n)
  refine ⟨G, hG, fun N ↦ ?_⟩
  obtain ⟨π, hπ, hπS, h⟩ := hE.exists_mixture_of_ae_eq_seqNumeraire (fun n _ ↦ hEQ n) hcl hSQ hQS
  have hcyl {n : ℕ} (w : Fin n → 𝓧) :
      MeasurableSet[Filtration.piLT n] (initSeg (𝓧 := 𝓧) n ⁻¹' {w}) :=
    Filtration.measurable_piLT_initSeg le_rfl (measurableSet_singleton w)
  have hEw {n : ℕ} (w : Fin n → 𝓧) (μ : Measure (ℕ → 𝓧)) :
      ∫⁻ ω in initSeg n ⁻¹' {w}, E n ω ∂μ = G n w * μ (initSeg n ⁻¹' {w}) := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ G n w) (Filtration.piLT.le n _ (hcyl w))
      fun ω (hω : initSeg n ω = w) ↦ by simp [hEG n, hω], setLIntegral_const]
  refine ⟨π, hπ, hπS, fun n hn w ↦ ?_, fun n hn w ↦ ?_⟩
  · have h1 := (h n hn _ (hcyl w)).1
    rw [hEw, infinitePi_initSeg_preimage_singleton, Measure.bind_apply
      (Filtration.piLT.le n _ (hcyl w)) Measure.measurable_infinitePi_const.aemeasurable] at h1
    rw [← h1]
    congr 1
    refine lintegral_congr_ae (hπS.mono fun R hR ↦ ?_)
    have := hcl R hR
    exact (infinitePi_initSeg_preimage_singleton (fun _ ↦ R) w).symm
  · filter_upwards [hπS, (h n hn.le _ (hcyl w)).2,
      (h (n + 1) hn _ (Filtration.piLT.mono n.le_succ _ (hcyl w))).2] with R hR h1 h2
    have := hcl R hR
    rw [← h1, hEw, infinitePi_initSeg_preimage_singleton, setLIntegral_congr_fun
      (g := fun ω ↦ G (n + 1) (Fin.snoc w (ω n))) (Filtration.piLT.le n _ (hcyl w))
      fun ω (hω : initSeg n ω = w) ↦ by simp [hEG (n + 1), initSeg_succ, hω]] at h2
    rw [mul_comm (∏ i, R {w i}) (G n w), ← h2, setLIntegral_comp_eval_infinitePi
      (fun _ : ℕ ↦ R) (f := fun x ↦ G (n + 1) (Fin.snoc w x)) (Measurable.of_discrete).aemeasurable
      (hcyl w), infinitePi_initSeg_preimage_singleton]

/-! ### The mass of one letter under the members of the mixture -/

/-- If `g x * ∫⁻ R, u R * R {x} ∂π = c * Q {x}` for every letter `x`, that is, `Q` has density
`g / c` with respect to the mixture of the laws `R` with weights `u R`, then integrating `f / g`
against `Q` is integrating `f` against this mixture, up to the factor `c`. -/
private lemma mul_lintegral_div_eq_lintegral_mul_lintegral [IsFiniteMeasure Q]
    {π : Measure (Measure 𝓧)} (hπQ : ∀ᵐ R ∂π, R ≪ Q) {u : Measure 𝓧 → ℝ≥0∞} (hu : Measurable u)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) {g : 𝓧 → ℝ≥0∞}
    (hg : ∀ x, g x * ∫⁻ R, u R * R {x} ∂π = c * Q {x}) (f : 𝓧 → ℝ≥0∞) :
    c * ∫⁻ x, f x / g x ∂Q = ∫⁻ R, u R * ∫⁻ x, f x ∂R ∂π := by
  have hmeas (x : 𝓧) : Measurable fun R : Measure 𝓧 ↦ u R * R {x} :=
    hu.mul (Measure.measurable_coe (measurableSet_singleton x))
  simp_rw [lintegral_countable', ← ENNReal.tsum_mul_left, mul_left_comm (u _) (f _)]
  rw [lintegral_tsum fun x ↦ ((hmeas x).const_mul (f x)).aemeasurable]
  refine tsum_congr fun x ↦ ?_
  rw [lintegral_const_mul _ (hmeas x)]
  rcases eq_or_ne (Q {x}) 0 with hx | hx
  · rw [hx, mul_zero, mul_zero, lintegral_congr_ae (g := 0), lintegral_zero_fun, mul_zero]
    filter_upwards [hπQ] with R hR
    simp [hR hx]
  · obtain ⟨⟨h0, ht⟩, -⟩ := ENNReal.ne_zero_and_ne_top_of_mul ((hg x).trans_ne (mul_ne_zero hc hx))
      ((hg x).trans_ne (ENNReal.mul_ne_top hc' (measure_ne_top _ _)))
    rw [mul_left_comm, ← hg x, ← mul_assoc, ENNReal.div_mul_cancel h0 ht]

/-- Let `a`, `g₂ x` and `g₃ x` be the likelihood ratios of `Q ^ n` to a mixture of the laws `R ^ n`
at the words `y`, `y x` and `y y x` (hypotheses `h1`, `h2` and `h3`), such that the means of `g₂`
and `g₃` under almost every `R` that charges `y` are `a` and `g₂ y`. Then
`a * g₃ y = g₂ y ^ 2`: the ratio `a * g₃ / (g₂ y * g₂)` and its inverse have mean one under `Q`. -/
private lemma mul_eq_sq_of_words [IsProbabilityMeasure Q] {π : Measure (Measure 𝓧)}
    (hπQ : ∀ᵐ R ∂π, R ≪ Q) {y : 𝓧} (hy : Q {y} ≠ 0) {a : ℝ≥0∞} {g₂ g₃ : 𝓧 → ℝ≥0∞}
    (h1 : a * ∫⁻ R, R {y} ∂π = Q {y})
    (h2 : ∀ x, g₂ x * ∫⁻ R, R {y} * R {x} ∂π = Q {y} * Q {x})
    (h3 : ∀ x, g₃ x * ∫⁻ R, R {y} ^ 2 * R {x} ∂π = Q {y} ^ 2 * Q {x})
    (h4 : ∀ᵐ R ∂π, R {y} * ∫⁻ x, g₂ x ∂R = R {y} * a)
    (h5 : ∀ᵐ R ∂π, R {y} * ∫⁻ x, g₃ x ∂R = R {y} * g₂ y) : a * g₃ y = g₂ y ^ 2 := by
  have hyt : Q {y} ≠ ∞ := measure_ne_top _ _
  have hmy : Measurable fun R : Measure 𝓧 ↦ R {y} :=
    Measure.measurable_coe (measurableSet_singleton y)
  obtain ⟨⟨ha0, hat⟩, -⟩ := ENNReal.ne_zero_and_ne_top_of_mul (h1.trans_ne hy) (h1.trans_ne hyt)
  have hg2 {x : 𝓧} (hx : Q {x} ≠ 0) := (ENNReal.ne_zero_and_ne_top_of_mul
    ((h2 x).trans_ne (mul_ne_zero hy hx))
    ((h2 x).trans_ne (ENNReal.mul_ne_top hyt (measure_ne_top _ _)))).1
  obtain ⟨hb0, hbt⟩ := hg2 hy
  have hA : ∫⁻ x, a * g₃ x / (g₂ y * g₂ x) ∂Q = 1 := by
    rw [← ENNReal.mul_eq_left (mul_ne_zero hb0 hy) (ENNReal.mul_ne_top hbt hyt),
      mul_lintegral_div_eq_lintegral_mul_lintegral hπQ hmy (mul_ne_zero hb0 hy)
        (ENNReal.mul_ne_top hbt hyt) fun x ↦ by rw [mul_assoc, h2, mul_assoc],
      ← h1, ← mul_assoc, ← lintegral_const_mul _ hmy]
    refine lintegral_congr_ae ?_
    filter_upwards [h5] with R hR
    rw [lintegral_const_mul _ .of_discrete, mul_left_comm, hR]
    ring
  have hB : ∫⁻ x, g₂ y * g₂ x / (a * g₃ x) ∂Q = 1 := by
    have hc0 : a * Q {y} ^ 2 ≠ 0 := mul_ne_zero ha0 (pow_ne_zero 2 hy)
    have hct : a * Q {y} ^ 2 ≠ ∞ := ENNReal.mul_ne_top hat (ENNReal.pow_ne_top hyt)
    rw [← ENNReal.mul_eq_left hc0 hct, mul_lintegral_div_eq_lintegral_mul_lintegral hπQ
      (hmy.pow_const 2) hc0 hct fun x ↦ by rw [mul_assoc, h3, mul_assoc]]
    rw [sq (Q {y}), ← h2 y, ← mul_assoc,
      ← lintegral_const_mul _ (f := fun R : Measure 𝓧 ↦ R {y} * R {y}) (hmy.mul hmy)]
    refine lintegral_congr_ae ?_
    filter_upwards [h4] with R hR
    rw [lintegral_const_mul _ .of_discrete, sq, mul_assoc, mul_left_comm (R {y}) (g₂ y), hR]
    ring
  have hf : (fun x ↦ a * g₃ x / (g₂ y * g₂ x)) =ᵐ[Q] 1 := by
    refine ae_eq_one_of_lintegral_le_one_of_lintegral_inv_le_one
      (Measurable.of_discrete).aemeasurable hA.le ((lintegral_congr_ae ?_).trans_le hB.le)
    filter_upwards [ae_iff_of_countable.2 fun _ hx ↦ hx] with x (hx : Q {x} ≠ 0)
    exact ENNReal.inv_div (.inl (ENNReal.mul_ne_top hbt (hg2 hx).2))
      (.inl (mul_ne_zero hb0 (hg2 hx).1))
  have hfy : a * g₃ y / (g₂ y * g₂ y) = 1 := ae_iff_of_countable.1 hf y hy
  rwa [ENNReal.div_eq_one_iff (mul_ne_zero hb0 hb0) (ENNReal.mul_ne_top hbt hbt), ← sq] at hfy

/-- With the functions `G n` and a probability measure `π` given by
`ProbabilityTheory.HasNumeraireEProcess.exists_mixture` for a horizon `N ≥ 3`, almost every `R`
gives to each letter `y` the mass `0` or the mass `Q {y} * G 1 y / G 2 (y, y)`, which depends
neither on `N` nor on `π`. -/
private lemma ae_measure_singleton_eq_zero_or_eq [IsProbabilityMeasure Q] {π : Measure (Measure 𝓧)}
    (hπQ : ∀ᵐ R ∂π, R ≪ Q) (hπ : ∀ᵐ R ∂π, IsProbabilityMeasure R)
    {G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞} {N : ℕ} (hN : 3 ≤ N)
    (hw : ∀ n ≤ N, ∀ w : Fin n → 𝓧, G n w * ∫⁻ R, ∏ i, R {w i} ∂π = ∏ i, Q {w i})
    (hsucc : ∀ n < N, ∀ w : Fin n → 𝓧, ∀ᵐ R ∂π,
      (∏ i, R {w i}) * ∫⁻ x, G (n + 1) (Fin.snoc w x) ∂R = (∏ i, R {w i}) * G n w) :
    ∀ᵐ R ∂π, ∀ y, R {y} = 0 ∨ R {y} = Q {y} * G 1 (fun _ ↦ y) / G 2 fun _ ↦ y := by
  refine ae_all_iff.2 fun y ↦ ?_
  rcases eq_or_ne (Q {y}) 0 with hy | hy
  · exact hπQ.mono fun R hR ↦ .inl (hR hy)
  have hmy : Measurable fun R : Measure 𝓧 ↦ R {y} :=
    Measure.measurable_coe (measurableSet_singleton y)
  -- the relations at the words `y ⋯ y` and `y ⋯ y x`
  have hprod (n : ℕ) (x : 𝓧) (μ : Measure 𝓧) :
      ∏ i, μ {(Fin.snoc (fun _ : Fin n ↦ y) x : Fin (n + 1) → 𝓧) i} = μ {y} ^ n * μ {x} := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_fin]
  have hsnoc (n : ℕ) : (Fin.snoc (fun _ : Fin n ↦ y) y : Fin (n + 1) → 𝓧) = fun _ ↦ y :=
    funext (Fin.lastCases (Fin.snoc_last _ _) fun i ↦ Fin.snoc_castSucc _ _ i)
  have hpow (n : ℕ) (hn : n ≤ N) : G n (fun _ ↦ y) * ∫⁻ R, R {y} ^ n ∂π = Q {y} ^ n := by
    simpa using hw n hn fun _ ↦ y
  have h1 := hpow 1 (by lia)
  simp only [pow_one] at h1
  have h2 := hpow 2 (by lia)
  have h3 := hpow 3 hN
  have hsq : G 1 (fun _ ↦ y) * G 3 (fun _ ↦ y) = G 2 (fun _ ↦ y) ^ 2 := by
    rw [← hsnoc 1, ← hsnoc 2]
    refine mul_eq_sq_of_words (g₂ := fun x ↦ G 2 (Fin.snoc (fun _ : Fin 1 ↦ y) x))
      (g₃ := fun x ↦ G 3 (Fin.snoc (fun _ : Fin 2 ↦ y) x)) hπQ hy h1 (fun x ↦ ?_) (fun x ↦ ?_) ?_ ?_
    · simpa only [hprod, pow_one] using hw 2 (by lia) (Fin.snoc (fun _ : Fin 1 ↦ y) x)
    · simpa only [hprod] using hw 3 hN (Fin.snoc (fun _ : Fin 2 ↦ y) x)
    · simpa using hsucc 1 (by lia) fun _ ↦ y
    · filter_upwards [hsucc 2 (by lia) fun _ ↦ y, hπ] with R hR _
      rcases eq_or_ne (R {y}) 0 with h0 | h0
      · simp [h0]
      · rw [hsnoc 1, (ENNReal.mul_right_inj (by simpa using h0)
          (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)).1 hR]
  -- the three moments of `R {y}` are in the equality case of the Cauchy–Schwarz inequality
  obtain ⟨⟨ha0, hat⟩, hm0, hmt⟩ := ENNReal.ne_zero_and_ne_top_of_mul (h1.trans_ne hy)
    (h1.trans_ne (measure_ne_top _ _))
  obtain ⟨⟨hb0, hbt⟩, -, hm2⟩ := ENNReal.ne_zero_and_ne_top_of_mul
    (h2.trans_ne (pow_ne_zero 2 hy)) (h2.trans_ne (by finiteness))
  obtain ⟨⟨hd0, hdt⟩, -⟩ := ENNReal.ne_zero_and_ne_top_of_mul
    (h3.trans_ne (pow_ne_zero 3 hy)) (h3.trans_ne (by finiteness))
  have hle : (∫⁻ R, R {y} ∂π) * ∫⁻ R, R {y} ^ 3 ∂π ≤ (∫⁻ R, R {y} ^ 2 ∂π) ^ 2 := by
    rw [← ENNReal.mul_le_mul_iff_right (mul_ne_zero ha0 hd0) (ENNReal.mul_ne_top hat hdt),
      mul_mul_mul_comm, h1, h3, hsq, ← mul_pow, h2]
    exact le_of_eq (by ring)
  refine (ae_eq_zero_or_eq_div_of_lintegral_mul_lintegral_pow_le hmy.aemeasurable hmt hm2 hle).mono
    fun R hR ↦ hR.imp_right fun h ↦ h.trans ?_
  rw [ENNReal.div_eq_div_iff hb0 hbt hm0 hmt, h2, mul_left_comm, mul_comm (lintegral _ _), h1, sq]

/-! ### The projection of the alternative -/

/-- With the functions `G n` given by `ProbabilityTheory.HasNumeraireEProcess.exists_mixture`, the
masses `Q {y} * G 1 y / G 2 (y, y)` of the letters have sum at most one: for finitely many letters
charged by `Q`, they are the masses that some member of the pointwise closure gives to them. -/
private lemma sum_mul_div_le_one [IsProbabilityMeasure Q]
    (hclQ : ∀ R ∈ pointwiseClosure S, R ≪ Q)
    (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R)
    {G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞}
    (hG : ∀ N, ∃ π : Measure (Measure 𝓧), IsProbabilityMeasure π ∧
        (∀ᵐ R ∂π, R ∈ pointwiseClosure S) ∧
        (∀ n ≤ N, ∀ w : Fin n → 𝓧, G n w * ∫⁻ R, ∏ i, R {w i} ∂π = ∏ i, Q {w i}) ∧
        ∀ n < N, ∀ w : Fin n → 𝓧, ∀ᵐ R ∂π,
          (∏ i, R {w i}) * ∫⁻ x, G (n + 1) (Fin.snoc w x) ∂R = (∏ i, R {w i}) * G n w)
    (t : Finset 𝓧) : ∑ y ∈ t, Q {y} * G 1 (fun _ ↦ y) / G 2 (fun _ ↦ y) ≤ 1 := by
  classical
  -- only the letters charged by `Q` count
  rw [← Finset.sum_filter_of_ne (p := fun y ↦ Q {y} ≠ 0) fun y _ hy h0 ↦ hy (by simp [h0])]
  set s := {y ∈ t | Q {y} ≠ 0}
  obtain ⟨π, hπ, hπS, hw, hsucc⟩ := hG (s.card + 3)
  -- the word made of these letters is charged by some member of the closure
  have hne : ∫⁻ R, ∏ i, R {(s.equivFin.symm i : 𝓧)} ∂π ≠ 0 := by
    refine right_ne_zero_of_mul (a := G s.card fun i ↦ s.equivFin.symm i) ?_
    rw [hw _ (by lia)]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (Finset.mem_filter.1 (s.equivFin.symm i).property).2
  have hfreq : ∃ᵐ R ∂π, ∏ i, R {(s.equivFin.symm i : 𝓧)} ≠ 0 := fun h0 ↦
    hne ((lintegral_congr_ae (h0.mono fun R hR ↦ not_not.1 hR)).trans lintegral_zero)
  obtain ⟨R, hRw, hR, hRc⟩ := (hfreq.and_eventually (hπS.and (ae_measure_singleton_eq_zero_or_eq
    (hπS.mono hclQ) (hπS.mono hcl) (by lia) hw hsucc))).exists
  have := hcl R hR
  calc ∑ y ∈ s, Q {y} * G 1 (fun _ ↦ y) / G 2 (fun _ ↦ y)
  _ = ∑ y ∈ s, R {y} := Finset.sum_congr rfl fun y hy ↦ by
    refine ((hRc y).resolve_left ?_).symm
    simpa using Finset.prod_ne_zero_iff.1 hRw (s.equivFin ⟨y, hy⟩) (Finset.mem_univ _)
  _ = R s := sum_measure_singleton
  _ ≤ 1 := prob_le_one

/-- Under the hypotheses of `ProbabilityTheory.HasNumeraireEProcess.ripr_mem_pointwiseClosure`, `Q`
is the measure of density `e` with respect to `R`, for some member `R` of the pointwise closure of
the null and some e-variable `e` for the null. -/
private lemma HasNumeraireEProcess.exists_withDensity_eq [IsProbabilityMeasure Q]
    (h : HasNumeraireEProcess Q S) (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R)
    (hSQ : ∀ P ∈ S, P ≪ Q) (hQS : ∃ P ∈ pointwiseClosure S, Q ≪ P) :
    ∃ R ∈ pointwiseClosure S, ∃ e, IsEVar e S ∧ R.withDensity e = Q := by
  have hclQ : ∀ R ∈ pointwiseClosure S, R ≪ Q := fun R hR ↦
    absolutelyContinuous_of_mem_effectiveSet (pointwiseClosure_subset_effectiveSet hR) hSQ
  obtain ⟨G, hG, hmix⟩ := h.exists_mixture hcl hSQ hQS
  -- the measure `ν` of masses `c`, of total mass at most one
  set c : 𝓧 → ℝ≥0∞ := fun y ↦ Q {y} * G 1 (fun _ ↦ y) / G 2 fun _ ↦ y
  have hc : ∑' y, c y ≤ 1 :=
    CompleteLattice.summable.tsum_le_of_sum_le (sum_mul_div_le_one hclQ hcl hmix)
  set ν : Measure 𝓧 := Measure.sum fun y ↦ c y • Measure.dirac y
  have hνc (y : 𝓧) : ν {y} = c y := Measure.sum_smul_dirac_singleton
  -- almost every `R` is at most `ν`, hence equal to it
  obtain ⟨π, hπ, hπS, hw, hsucc⟩ := hmix 3
  have hπν : ∀ᵐ R ∂π, R = ν := by
    filter_upwards [hπS, ae_measure_singleton_eq_zero_or_eq (hπS.mono hclQ) (hπS.mono hcl) le_rfl
      hw hsucc] with R hR hRc
    have := hcl R hR
    have hle : R ≤ ν := Measure.le_iff_singleton.2 fun y ↦ by
      rcases hRc y with h | h
      · simp [h]
      · rw [h, hνc]
    refine Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle univ) ?_)
    rw [measure_univ (μ := R), ← Measure.tsum_measure_singleton]
    simpa only [hνc] using hc
  have hνS : ν ∈ pointwiseClosure S := by
    obtain ⟨R, hR, rfl⟩ := (hπS.and hπν).exists
    exact hR
  refine ⟨ν, hνS, fun x ↦ G 1 fun _ ↦ x, ⟨.of_discrete, fun P hP ↦ ?_⟩,
    Measure.ext_of_singleton fun y ↦ ?_⟩
  · have := hcl P (subset_pointwiseClosure hP)
    exact ((measurePreserving_funUnique P (Fin 1)).symm.lintegral_comp (hG 1).measurable).trans_le
      ((hG 1).lintegral_le_one (pi_mem_sampleNull hP))
  · have hy := hw 1 (by simp) fun _ ↦ y
    rw [lintegral_congr_ae (g := fun _ ↦ ν {y}) (hπν.mono fun R hR ↦ by simp [hR])] at hy
    rw [withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]
    simpa using hy

/-- **If the numeraires form an e-process, the projection of the alternative is a limit of null
laws** [EVR26, e-values atlas]. Let `S` be a null on a countable alphabet whose pointwise closure
contains only probability measures and whose members are absolutely continuous with respect to the
probability measure `Q`, itself absolutely continuous with respect to some member of the closure.
If versions of the numeraires of the first `n` observations form an e-process for the i.i.d. laws of
the members of `S`, then the reverse information projection `ripr Q S` is in the pointwise closure
of `S`. On a finite alphabet, the three hypotheses on `S` and `Q` hold for every null of probability
measures one of which has full support, when `Q` has full support. -/
theorem HasNumeraireEProcess.ripr_mem_pointwiseClosure [IsProbabilityMeasure Q]
    (h : HasNumeraireEProcess Q S) (hcl : ∀ R ∈ pointwiseClosure S, IsProbabilityMeasure R)
    (hSQ : ∀ P ∈ S, P ≪ Q) (hQS : ∃ P ∈ pointwiseClosure S, Q ≪ P) :
    ripr Q S ∈ pointwiseClosure S := by
  obtain ⟨R, hR, e, he, rfl⟩ := h.exists_withDensity_eq hcl hSQ hQS
  have := hcl R hR
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦
    (hcl P (subset_pointwiseClosure hP)).measure_univ.le
  have hReff := pointwiseClosure_subset_effectiveSet hR
  have hac : R.withDensity e ≪ R := withDensity_absolutelyContinuous _ _
  have hnum : IsNumeraire e S (R.withDensity e) := isNumeraire_withDensity_of_mem_effectiveSet he
    hReff (by rw [← withDensity_apply_univ, measure_univ])
  rwa [hnum.ripr_eq_of_ae_eq_rnDeriv hS1
    (hac.ae_le (Measure.rnDeriv_withDensity R he.measurable).symm) hac
    (absolutelyContinuous_of_mem_effectiveSet hReff hSQ)]

end ProbabilityTheory
