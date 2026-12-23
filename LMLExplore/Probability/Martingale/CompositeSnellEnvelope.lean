/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.SnellEnvelope
public import LMLExplore.Probability.Process.ForkConvex
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.Trim

/-!
# The composite Snell envelope of a fork-convex set of laws

Let `S` be a set of finite measures, dominated by a reference measure `R` on the σ-algebra of every
time. The **composite Snell envelope** of a process `E : ℕ → Ω → ℝ≥0∞` at time `n` is the essential
supremum, over the laws `P ∈ S` and the bounded stopping times `τ ≥ n`, of the conditional
expectations of `E τ` given `ℱ n` under `P`. When `S` is fork-convex, it is the smallest process
that dominates `E` and is a nonnegative supermartingale under every member of `S`
[RRLK22, Theorem 14]. For one law it is the Snell envelope `ProbabilityTheory.snellEnvelope`.

Under a member `Q` of `S`, the conditional expectations under another member `P` have a meaning only
where `P` charges the past, that is where the density of `P` with respect to `R` on `ℱ n` does not
vanish. Outside this set they are replaced by `0`, as in [RRLK22].

No integrability is needed, and the process need not start with a finite value. Without
fork-convexity the composite Snell envelope still dominates `E` and lies below the supermartingales
that dominate `E`, but it may fail to be a supermartingale.

## Main definitions

* `ProbabilityTheory.compositeSnellEnvelope E ℱ S R`: the composite Snell envelope.

## Main statements

* `ProbabilityTheory.snellEnvelope_ae_le_compositeSnellEnvelope`,
  `ProbabilityTheory.compositeSnellEnvelope_ae_le`: at every time `n` it is the `R`-almost
  everywhere least `ℱ n`-measurable function above the Snell envelope of each member `P` of `S`,
  `P`-almost everywhere.
* `ProbabilityTheory.compositeSnellEnvelope_singleton`: for one law it is the Snell envelope.
* `ProbabilityTheory.ae_le_compositeSnellEnvelope`: it dominates the process under every member.
* `ProbabilityTheory.setLIntegral_compositeSnellEnvelope`: for a fork-convex `S`, its integral over
  an `ℱ n`-measurable set under `Q ∈ S` is the supremum of the integrals of `E τ` under the members
  of `S` that agree with `Q` on `ℱ n`, over the bounded stopping times `τ` after `n`.
* `ProbabilityTheory.isENNSupermartingale_compositeSnellEnvelope`: for a fork-convex `S`, it is a
  nonnegative supermartingale under every member of `S`, and
  `ProbabilityTheory.IsENNSupermartingale.compositeSnellEnvelope_ae_le`: it is below every such
  supermartingale that dominates the process.
* `ProbabilityTheory.isTestSupermartingale_compositeSnellEnvelope`: it is a test supermartingale for
  `S` when the expectations of the process at the bounded stopping times are at most `1` under every
  member of `S`.

## Implementation notes

The definition takes the essential supremum of the Snell envelopes of the members of `S`, which are
themselves essential suprema over stopping times. The proof of the supermartingale property differs
from that of [RRLK22] in its order: the laws that agree with `Q` on `ℱ n` already give the whole
envelope `Q`-almost everywhere, since another member can be followed from time `n` on, wherever it
charges the past, by a fork from `Q`. The Snell envelopes under these laws are directed upward, by a
fork along the set where one of them is the larger. This gives the formula for the set integrals,
and the supermartingale property compares the formulas at times `n` and `n + 1`: a law that agrees
with `Q` on `ℱ (n + 1)` agrees with it on `ℱ n`.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {P Q R : Measure Ω} {E M : ℕ → Ω → ℝ≥0∞} {n : ℕ} {h : Ω → ℝ≥0∞}

/-! ### Definition and minimality -/

/-- The **composite Snell envelope** of a process `E` for a filtration `ℱ`, a set `S` of measures
and a reference measure `R`: at time `n`, the essential supremum under `R`, over `P ∈ S`, of the
Snell envelopes of `E` under `P`, each replaced by `0` where the density of `P` with respect to `R`
on `ℱ n` vanishes. It is meant for a set `S` dominated by `R` on every `ℱ n`. -/
noncomputable def compositeSnellEnvelope (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (S : Set (Measure Ω)) (R : Measure Ω) (n : ℕ) : Ω → ℝ≥0∞ :=
  essSupFamily (fun P : S ↦ {ω | (P.val.trim (ℱ.le n)).rnDeriv (R.trim (ℱ.le n)) ω ≠ 0}.indicator
    (snellEnvelope E ℱ P.val n)) R

/-- The defining equation of `compositeSnellEnvelope`. -/
theorem compositeSnellEnvelope_def (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω))
    (R : Measure Ω) (n : ℕ) :
    compositeSnellEnvelope E ℱ S R n = essSupFamily (fun P : S ↦
      {ω | (P.val.trim (ℱ.le n)).rnDeriv (R.trim (ℱ.le n)) ω ≠ 0}.indicator
        (snellEnvelope E ℱ P.val n)) R :=
  (rfl)

/-- The set where the density of `P` with respect to `R` on `ℱ n` does not vanish is
`ℱ n`-measurable. -/
private lemma measurableSet_rnDeriv_trim_ne_zero (ℱ : Filtration ℕ mΩ) (P R : Measure Ω) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | (P.trim (ℱ.le n)).rnDeriv (R.trim (ℱ.le n)) ω ≠ 0} :=
  (Measure.measurable_rnDeriv _ _ (measurableSet_singleton 0)).compl

/-- The members of the family whose essential supremum is the composite Snell envelope are
`ℱ n`-measurable. -/
private lemma measurable_indicator_snellEnvelope (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (P R : Measure Ω) (n : ℕ) :
    Measurable[ℱ n] ({ω | (P.trim (ℱ.le n)).rnDeriv (R.trim (ℱ.le n)) ω ≠ 0}.indicator
      (snellEnvelope E ℱ P n)) :=
  (adapted_snellEnvelope E ℱ P n).indicator (measurableSet_rnDeriv_trim_ne_zero ℱ P R n)

/-- The composite Snell envelope is adapted, for every process and every set of measures. -/
theorem adapted_compositeSnellEnvelope (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (S : Set (Measure Ω)) (R : Measure Ω) : Adapted ℱ (compositeSnellEnvelope E ℱ S R) := fun n ↦
  measurable_essSupFamily fun P ↦ measurable_indicator_snellEnvelope E ℱ P.val R n

/-- If `R` dominates the member `P` of `S` on `ℱ n`, the composite Snell envelope at time `n`
dominates the Snell envelope under `P`, `P`-almost everywhere. -/
theorem snellEnvelope_ae_le_compositeSnellEnvelope [SigmaFiniteFiltration R ℱ]
    [SigmaFiniteFiltration P ℱ] (hP : P ∈ S) (hPR : P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)) :
    snellEnvelope E ℱ P n ≤ᵐ[P] compositeSnellEnvelope E ℱ S R n := by
  have := SigmaFinite.of_trim (μ := R) (ℱ.le n)
  have h_le := ae_le_essSupFamily (μ := R) (fun P : S ↦ ((measurable_indicator_snellEnvelope E ℱ
    P.val R n).mono (ℱ.le n) le_rfl).aemeasurable) ⟨P, hP⟩
  rw [← compositeSnellEnvelope_def] at h_le
  -- the comparison and the positivity of the density are properties of the past
  have h_le' := (ae_trim_iff (ℱ.le n) (measurableSet_le
    (measurable_indicator_snellEnvelope E ℱ P R n) (adapted_compositeSnellEnvelope E ℱ S R n))).2
    h_le
  filter_upwards [ae_of_ae_trim (ℱ.le n) (hPR.ae_le h_le'),
    ae_of_ae_trim (ℱ.le n) (Measure.rnDeriv_pos hPR)] with ω h1 h2
  simpa [indicator_apply, h2.ne'] using h1

/-- The composite Snell envelope at time `n` is `R`-almost everywhere below every
`ℱ n`-measurable function that dominates the Snell envelope of each member `P` of `S`, `P`-almost
everywhere. -/
theorem compositeSnellEnvelope_ae_le [SigmaFiniteFiltration R ℱ]
    (hS : ∀ P ∈ S, SigmaFiniteFiltration P ℱ) (hh : Measurable[ℱ n] h)
    (hle : ∀ P ∈ S, snellEnvelope E ℱ P n ≤ᵐ[P] h) :
    compositeSnellEnvelope E ℱ S R n ≤ᵐ[R] h := by
  rw [compositeSnellEnvelope_def]
  refine essSupFamily_ae_le fun ⟨P, hP⟩ ↦ ?_
  have := hS P hP
  have hle' := (ae_trim_iff (ℱ.le n) (measurableSet_le (adapted_snellEnvelope E ℱ P n) hh)).2
    (hle P hP)
  filter_upwards [ae_of_ae_trim (ℱ.le n) (Measure.ae_rnDeriv_ne_zero_imp_of_ae (R.trim (ℱ.le n))
    hle')] with ω hω
  exact indicator_apply_le hω

/-- For one law `P`, with itself as reference measure, the composite Snell envelope is the Snell
envelope. -/
theorem compositeSnellEnvelope_singleton [SigmaFiniteFiltration P ℱ] :
    compositeSnellEnvelope E ℱ {P} P n =ᵐ[P] snellEnvelope E ℱ P n :=
  (compositeSnellEnvelope_ae_le (by simpa) (adapted_snellEnvelope E ℱ P n)
    (by simp [EventuallyLE.rfl])).antisymm
    (snellEnvelope_ae_le_compositeSnellEnvelope (mem_singleton P) .rfl)

/-- If `R` dominates the member `P` of `S` on `ℱ n`, the composite Snell envelope of an adapted
process dominates it at time `n`, `P`-almost everywhere. -/
theorem ae_le_compositeSnellEnvelope [SigmaFiniteFiltration R ℱ] [SigmaFiniteFiltration P ℱ]
    (hE : Adapted ℱ E) (hP : P ∈ S) (hPR : P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)) :
    E n ≤ᵐ[P] compositeSnellEnvelope E ℱ S R n :=
  (ae_le_snellEnvelope hE n).trans (snellEnvelope_ae_le_compositeSnellEnvelope hP hPR)

/-- **Minimality of the composite Snell envelope**, part of [RRLK22, Theorem 14]. The composite
Snell envelope is `R`-almost everywhere below every process that is a nonnegative supermartingale
under every member of `S` and dominates `E` almost everywhere under every member of `S`. -/
theorem IsENNSupermartingale.compositeSnellEnvelope_ae_le [SigmaFiniteFiltration R ℱ]
    (hS : ∀ P ∈ S, SigmaFiniteFiltration P ℱ) (hM : IsENNSupermartingale M ℱ S)
    (hEM : ∀ P ∈ S, ∀ n, E n ≤ᵐ[P] M n) (n : ℕ) : compositeSnellEnvelope E ℱ S R n ≤ᵐ[R] M n :=
  ProbabilityTheory.compositeSnellEnvelope_ae_le hS (hM.adapted n) fun P hP ↦
    have := hS P hP
    hM.snellEnvelope_ae_le hP (hEM P hP) n

/-! ### The laws that agree on the past -/

/-- If two laws have, on an event `A` of `ℱ n`, the same continuation up to an `ℱ n`-measurable
density, their Snell envelopes at time `n` agree on `A`. The conclusion is stated under a law `Q`
that agrees with the second one on `ℱ n`. -/
private lemma ae_mem_imp_snellEnvelope_eq {P' : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (hE : ∀ k, Measurable (E k)) {g : Ω → ℝ≥0∞} (hg : Measurable[ℱ n] g) {A : Set Ω}
    (hA : MeasurableSet[ℱ n] A) (h_eq : P.withDensity g = P'.restrict A)
    (h_trim : P'.trim (ℱ.le n) = Q.trim (ℱ.le n)) :
    ∀ᵐ ω ∂Q, ω ∈ A → snellEnvelope E ℱ P n ω = snellEnvelope E ℱ P' n ω := by
  have h_ind : Measurable[ℱ n] (A.indicator (1 : Ω → ℝ≥0∞)) :=
    Measurable.indicator measurable_const hA
  have h_one : P'.withDensity (A.indicator 1) = P'.restrict A :=
    withDensity_indicator_one (ℱ.le n A hA)
  have : IsFiniteMeasure (P.withDensity g) := by rw [h_eq]; infer_instance
  have : IsFiniteMeasure (P'.withDensity (A.indicator 1)) := by rw [h_one]; infer_instance
  have h1 := snellEnvelope_withDensity (P := P) hE hg
  have h2 := snellEnvelope_withDensity (P := P') hE h_ind
  rw [h_eq] at h1
  rw [h_one] at h2
  have h3 := (ae_restrict_iff' (ℱ.le n A hA)).1 (h1.symm.trans h2)
  have h_meas : MeasurableSet[ℱ n]
      {ω | ω ∈ A → snellEnvelope E ℱ P n ω = snellEnvelope E ℱ P' n ω} :=
    hA.imp (measurableSet_eq_fun (adapted_snellEnvelope E ℱ P n) (adapted_snellEnvelope E ℱ P' n))
  rwa [← ae_trim_iff (ℱ.le n) h_meas, h_trim, ae_trim_iff (ℱ.le n) h_meas] at h3

/-- **The step where fork-convexity is used.** Let `P₁`, `P₂` and `Q` be members of a fork-convex
set, let `P₂` agree with `Q` on `ℱ n`, and let `P₁` dominate `Q` on `ℱ n` inside `D`. Then a member
that agrees with `Q` on `ℱ n` has a Snell envelope at time `n` at least that of `P₂`, and at least
that of `P₁` on `D`. -/
private lemma IsForkConvex.exists_snellEnvelope_ge (hS : IsForkConvex ℱ S)
    (hfin : ∀ P ∈ S, IsFiniteMeasure P) (hE : ∀ k, Measurable (E k)) {P₁ P₂ : Measure Ω}
    (hP₁ : P₁ ∈ S) (hP₂ : P₂ ∈ S) (hQ : Q ∈ S) (h₂ : P₂.trim (ℱ.le n) = Q.trim (ℱ.le n))
    {D : Set Ω} (hD : MeasurableSet[ℱ n] D)
    (h₁ : (Q.trim (ℱ.le n)).restrict D ≪ P₁.trim (ℱ.le n)) :
    ∃ P ∈ S, P.trim (ℱ.le n) = Q.trim (ℱ.le n) ∧
      (∀ᵐ ω ∂Q, ω ∈ D → snellEnvelope E ℱ P₁ n ω ≤ snellEnvelope E ℱ P n ω) ∧
      snellEnvelope E ℱ P₂ n ≤ᵐ[Q] snellEnvelope E ℱ P n := by
  have := hfin P₁ hP₁
  have := hfin P₂ hP₂
  -- follow `P₁` on the part `A` of `D` where its Snell envelope is the larger, `P₂` elsewhere
  set A := D ∩ {ω | snellEnvelope E ℱ P₂ n ω ≤ snellEnvelope E ℱ P₁ n ω}
  have hA : MeasurableSet[ℱ n] A := hD.inter
    (measurableSet_le (adapted_snellEnvelope E ℱ P₂ n) (adapted_snellEnvelope E ℱ P₁ n))
  obtain ⟨P, hP, h_trim, ⟨g₁, hg₁, hP₁'⟩, g₂, hg₂, hP₂'⟩ := hS.exists_withDensity_eq_restrict hfin
    hP₁ hP₂ hQ hA ((Measure.restrict_mono_set _ inter_subset_left).absolutelyContinuous.trans h₁)
    (by rw [h₂]; exact Measure.restrict_le_self.absolutelyContinuous)
  have := hfin P hP
  have h_eq₁ := ae_mem_imp_snellEnvelope_eq hE hg₁ hA hP₁' h_trim
  have h_eq₂ := ae_mem_imp_snellEnvelope_eq hE hg₂ hA.compl hP₂' h_trim
  refine ⟨P, hP, h_trim, ?_, ?_⟩
  · filter_upwards [h_eq₁, h_eq₂] with ω h1 h2 hωD
    by_cases hω : ω ∈ A
    · exact (h1 hω).le
    · exact (not_le.1 fun h' ↦ hω ⟨hωD, h'⟩).le.trans_eq (h2 hω)
  · filter_upwards [h_eq₁, h_eq₂] with ω h1 h2
    by_cases hω : ω ∈ A
    · exact hω.2.trans_eq (h1 hω)
    · exact (h2 hω).le

/-- Under a member `Q` of a fork-convex set, the composite Snell envelope at time `n` is the
essential supremum of the Snell envelopes under the members that agree with `Q` on `ℱ n`. -/
private lemma compositeSnellEnvelope_ae_eq_essSupFamily [SigmaFiniteFiltration R ℱ]
    (hS : IsForkConvex ℱ S) (hfin : ∀ P ∈ S, IsFiniteMeasure P) (hE : ∀ k, Measurable (E k))
    (hSR : ∀ P ∈ S, P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)) (hQ : Q ∈ S) :
    compositeSnellEnvelope E ℱ S R n =ᵐ[Q] essSupFamily
      (fun P : {P | P ∈ S ∧ P.trim (ℱ.le n) = Q.trim (ℱ.le n)} ↦ snellEnvelope E ℱ P.val n) Q := by
  have := hfin Q hQ
  have h_meas (P : Measure Ω) : AEMeasurable (snellEnvelope E ℱ P n) Q :=
    ((adapted_snellEnvelope E ℱ P n).mono (ℱ.le n) le_rfl).aemeasurable
  refine EventuallyLE.antisymm ?_ (essSupFamily_ae_le fun ⟨P, hP, hPQ⟩ ↦ ?_)
  · rw [compositeSnellEnvelope_def]
    refine essSupFamily_ae_le fun ⟨P, hP⟩ ↦ ?_
    -- from `Q`, fork to `P` at time `n` where `P` charges the past
    have hD := measurableSet_rnDeriv_trim_ne_zero ℱ P R n
    obtain ⟨P', hP', hP'Q, h_le, -⟩ := hS.exists_snellEnvelope_ge hfin hE hP hQ hQ rfl hD
      (Measure.absolutelyContinuous_of_ae_rnDeriv_ne_zero
        (Measure.restrict_le_self.absolutelyContinuous.trans (hSR Q hQ)) (ae_restrict_mem hD))
    filter_upwards [h_le, ae_le_essSupFamily (μ := Q) (fun P : {P | P ∈ S ∧
      P.trim (ℱ.le n) = Q.trim (ℱ.le n)} ↦ h_meas P.val) ⟨P', hP', hP'Q⟩] with ω h1 h2
    exact indicator_apply_le fun hω ↦ (h1 hω).trans h2
  · have := hfin P hP
    have h_set := measurableSet_le (adapted_snellEnvelope E ℱ P n)
      (adapted_compositeSnellEnvelope E ℱ S R n)
    refine (ae_trim_iff (ℱ.le n) h_set).1 ?_
    rw [← hPQ, ae_trim_iff (ℱ.le n) h_set]
    exact snellEnvelope_ae_le_compositeSnellEnvelope hP (hSR P hP)

/-! ### The supermartingale property -/

/-- **The composite Snell envelope as a supremum of expectations.** Let `S` be a fork-convex set of
finite measures, dominated by `R` on `ℱ n`, and let `E` be a process of measurable functions. Under
`Q ∈ S`, the integral of the composite Snell envelope at time `n` over an `ℱ n`-measurable set is
the supremum of the integrals of `E τ` under the members of `S` that agree with `Q` on `ℱ n`, over
the bounded stopping times `τ` after `n`. -/
theorem setLIntegral_compositeSnellEnvelope [SigmaFiniteFiltration R ℱ] (hS : IsForkConvex ℱ S)
    (hfin : ∀ P ∈ S, IsFiniteMeasure P) (hE : ∀ k, Measurable (E k))
    (hSR : ∀ P ∈ S, P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)) (hQ : Q ∈ S) {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, compositeSnellEnvelope E ℱ S R n ω ∂Q =
      ⨆ P ∈ {P | P ∈ S ∧ P.trim (ℱ.le n) = Q.trim (ℱ.le n)}, ⨆ τ ∈ boundedStoppingTimesFrom ℱ n,
        ∫⁻ ω in s, stoppedValue E τ ω ∂P := by
  have := hfin Q hQ
  have h_meas (P : {P | P ∈ S ∧ P.trim (ℱ.le n) = Q.trim (ℱ.le n)}) :
      AEMeasurable (snellEnvelope E ℱ P.val n) Q :=
    ((adapted_snellEnvelope E ℱ P.val n).mono (ℱ.le n) le_rfl).aemeasurable
  -- the Snell envelopes under the laws that agree with `Q` are directed upward
  have h_dir : Directed (· ≤ᵐ[Q] ·) (fun P : {P | P ∈ S ∧ P.trim (ℱ.le n) = Q.trim (ℱ.le n)} ↦
      snellEnvelope E ℱ P.val n) := by
    rintro ⟨P₁, hP₁, h₁⟩ ⟨P₂, hP₂, h₂⟩
    obtain ⟨P, hP, hPQ, h_le₁, h_le₂⟩ := hS.exists_snellEnvelope_ge (D := univ) hfin hE hP₁ hP₂ hQ
      h₂ MeasurableSet.univ (by rw [Measure.restrict_univ, h₁])
    exact ⟨⟨P, hP, hPQ⟩, h_le₁.mono fun ω hω ↦ hω (mem_univ ω), h_le₂⟩
  rw [lintegral_congr_ae (ae_restrict_of_ae
      (compositeSnellEnvelope_ae_eq_essSupFamily hS hfin hE hSR hQ)),
    setLIntegral_essSupFamily_of_directed h_meas h_dir s, iSup_subtype]
  refine iSup_congr fun P ↦ iSup_congr fun ⟨hP, hPQ⟩ ↦ ?_
  have := hfin P hP
  have h_snell := adapted_snellEnvelope E ℱ P n
  rw [← setLIntegral_snellEnvelope hs, ← setLIntegral_trim (ℱ.le n) h_snell hs, ← hPQ,
    setLIntegral_trim (ℱ.le n) h_snell hs]

/-- **The composite Snell envelope is a supermartingale**, part of [RRLK22, Theorem 14]. For a
fork-convex set `S` of finite measures, dominated by `R` on the σ-algebra of every time, and a
process of measurable functions, the composite Snell envelope is a nonnegative supermartingale under
every member of `S`. -/
theorem isENNSupermartingale_compositeSnellEnvelope [SigmaFiniteFiltration R ℱ]
    (hS : IsForkConvex ℱ S) (hfin : ∀ P ∈ S, IsFiniteMeasure P) (hE : ∀ k, Measurable (E k))
    (hSR : ∀ P ∈ S, ∀ n, P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)) :
    IsENNSupermartingale (compositeSnellEnvelope E ℱ S R) ℱ S := by
  refine ⟨adapted_compositeSnellEnvelope E ℱ S R, fun Q hQ n s hs ↦ ?_⟩
  rw [setLIntegral_compositeSnellEnvelope hS hfin hE (fun P hP ↦ hSR P hP _) hQ
      (ℱ.mono n.le_succ s hs),
    setLIntegral_compositeSnellEnvelope hS hfin hE (fun P hP ↦ hSR P hP _) hQ hs]
  -- a law that agrees with `Q` at time `n + 1` agrees with it at time `n`
  refine iSup₂_le fun P ⟨hP, hPQ⟩ ↦ le_iSup₂_of_le P ⟨hP, ?_⟩ (biSup_mono fun _ hτ ↦
    boundedStoppingTimesFrom_anti ℱ n.le_succ hτ)
  rw [← trim_trim (hm₂ := ℱ.le (n + 1)) (hm₁₂ := ℱ.mono n.le_succ), hPQ, trim_trim]

/-- **The composite Snell envelope is a test supermartingale**, part of [RRLK22, Theorem 14]. For a
fork-convex set `S` of finite measures, dominated by `R` on the σ-algebra of every time, and a
process of measurable functions whose expectations at the bounded stopping times are at most `1`
under every member of `S`, the composite Snell envelope is a test supermartingale for `S`. -/
theorem isTestSupermartingale_compositeSnellEnvelope [SigmaFiniteFiltration R ℱ]
    (hS : IsForkConvex ℱ S) (hfin : ∀ P ∈ S, IsFiniteMeasure P) (hE : ∀ k, Measurable (E k))
    (hSR : ∀ P ∈ S, ∀ n, P.trim (ℱ.le n) ≪ R.trim (ℱ.le n))
    (hE1 : ∀ P ∈ S, ∀ τ ∈ boundedStoppingTimesFrom ℱ 0, ∫⁻ ω, stoppedValue E τ ω ∂P ≤ 1) :
    IsTestSupermartingale (compositeSnellEnvelope E ℱ S R) ℱ S := by
  refine ⟨isENNSupermartingale_compositeSnellEnvelope hS hfin hE hSR, fun Q hQ ↦ ?_⟩
  rw [← setLIntegral_univ, setLIntegral_compositeSnellEnvelope hS hfin hE
    (fun P hP ↦ hSR P hP 0) hQ MeasurableSet.univ]
  refine iSup₂_le fun P hP ↦ iSup₂_le fun τ hτ ↦ ?_
  rw [setLIntegral_univ]
  exact hE1 P hP.1 τ hτ

end ProbabilityTheory
