/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.MeasureTheory.Measure.LikelihoodRatio
public import TauCeti.Probability.Process.PathLaw.Shift
import LMLExplore.EValues.EProcess.UniversalInference
import LMLExplore.EValues.Numeraire.LikelihoodRatio
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.ProductMeasure.LikelihoodRatio
import LeanMachineLearning.ForMathlib.Probability.Process.HittingTime

/-!
# The generalized likelihood ratio test of an i.i.d. null

Let `S` be a set of measures on `𝓧` (the null) and `Q` a measure on `𝓧` (the alternative). The
observations are the coordinates of `ℕ → 𝓧`, with the filtration `Filtration.piLT`, whose time `n`
has seen `n` observations. The generalized likelihood ratio statistic of the first `n` observations
is their smallest likelihood ratio against the laws in `S`, `⨅ P ∈ S, ∏ k < n, (q / p) (ω k)`, where
`q / p` is `MeasureTheory.likelihoodRatio Q P`. The generalized likelihood ratio test of level `α`
stops the first time that this statistic is at least `α⁻¹`, that is, when all the likelihood ratios
against the laws in `S` are: for `α = exp (-b)`, this is when they are all at least `exp b`.

The definitions make sense for every `S` and every `Q`, without a dominating measure. If `Q` has
mass at most one, the members of `S` are σ-finite and the statistic of the first `n` observations is
measurable for `Filtration.piLT n`, then the statistic is an e-process for the i.i.d. null of `S`,
and the test has level `α`. The measurability holds for a countable `S`, and for every `S` when `𝓧`
is countable with measurable singletons.

For a countable null of `m ≤ ∞` probability measures and a probability measure `Q`, the statistic
loses at most a factor `m` against every e-variable for the i.i.d. null: under the i.i.d. law of
`Q`, an e-variable of `n` observations divided by the statistic has a mean at most `m`
[EVR26, Note 60].

## Main definitions

* `ProbabilityTheory.glrProcess Q S`: the smallest likelihood ratio of `Q` against the members of
  `S`, as a process.
* `ProbabilityTheory.glrTime Q S α`: the first time that it is at least `α⁻¹`.

## Main statements

* `ProbabilityTheory.glrProcess_mul_le`: the statistic is supermultiplicative along the
  observations.
* `ProbabilityTheory.adapted_glrProcess`, `ProbabilityTheory.adapted_glrProcess_of_countable`: the
  statistic is adapted for a countable null, and for every null on a countable space with measurable
  singletons.
* `ProbabilityTheory.isEProcess_glrProcess`: if it is adapted, it is an e-process for the i.i.d.
  null, for `Q` of mass at most one and σ-finite null measures.
* `ProbabilityTheory.isLevelStoppingTime_glrTime`: under the same hypotheses, the generalized
  likelihood ratio test of level `α` is a level-`α` sequential test.
* `ProbabilityTheory.IsEVar.lintegral_div_glrProcess_le`: for a countable null of probability
  measures, an e-variable of `n` observations divided by the statistic has a mean at most the number
  of null laws, under the i.i.d. law of a probability measure `Q`.

## Implementation notes

The statistic is defined with the likelihood ratios `MeasureTheory.likelihoodRatio Q P`, not with
the Radon–Nikodym derivatives `Q.rnDeriv P`, because the comparison with the e-variables then holds
without absolute continuity of `Q` with respect to the members of the null.

Adapted from `EValuesResearch/Results/SecondOrderRate/Basic.lean` and
`EValuesResearch/Results/SecondOrderRate/Lemmas.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
* [WRB20] L. Wasserman, A. Ramdas and S. Balakrishnan, *Universal inference*, PNAS 117 (2020),
  arXiv:1912.11436.
-/

public section

open MeasureTheory Set
open TauCeti.Probability (shift shift_iterate_apply)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S T : Set (Measure 𝓧)} {Q P : Measure 𝓧} {n : ℕ}
  {α β : ℝ≥0∞} {ω : ℕ → 𝓧}

/-! ### The generalized likelihood ratio statistic -/

/-- The **generalized likelihood ratio statistic** of the first `n` observations, with the known
alternative `Q`: their smallest likelihood ratio against the members `P` of the null `S`,
`⨅ P ∈ S, ∏ k < n, (q / p) (ω k)`. -/
noncomputable def glrProcess (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ⨅ P ∈ S, ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k)

/-- The definition of the generalized likelihood ratio statistic. -/
lemma glrProcess_apply (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) :
    glrProcess Q S n ω = ⨅ P ∈ S, ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k) :=
  (rfl)

/-- The generalized likelihood ratio is at least `c` exactly when all the likelihood ratios against
the members of the null are. -/
lemma le_glrProcess_iff {c : ℝ≥0∞} :
    c ≤ glrProcess Q S n ω ↔ ∀ P ∈ S, c ≤ ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k) :=
  le_iInf₂_iff

/-- The generalized likelihood ratio is at most the likelihood ratio against each member of the
null. -/
lemma glrProcess_le_prod (Q : Measure 𝓧) (hP : P ∈ S) (n : ℕ) (ω : ℕ → 𝓧) :
    glrProcess Q S n ω ≤ ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k) :=
  iInf₂_le P hP

/-- The generalized likelihood ratio against a larger null is smaller. -/
@[gcongr]
lemma glrProcess_anti (hST : S ⊆ T) : glrProcess Q T n ω ≤ glrProcess Q S n ω :=
  biInf_mono hST

/-- The generalized likelihood ratio against a simple null is the likelihood ratio. -/
@[simp]
lemma glrProcess_singleton (Q P : Measure 𝓧) (n : ℕ) (ω : ℕ → 𝓧) :
    glrProcess Q {P} n ω = ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k) :=
  iInf_singleton

/-- The generalized likelihood ratio against the empty null is infinite. -/
@[simp]
lemma glrProcess_empty (Q : Measure 𝓧) (n : ℕ) (ω : ℕ → 𝓧) : glrProcess Q ∅ n ω = ∞ :=
  iInf_emptyset

/-- With no observation, the generalized likelihood ratio against a nonempty null is one. -/
lemma glrProcess_zero (Q : Measure 𝓧) (hS : S.Nonempty) (ω : ℕ → 𝓧) : glrProcess Q S 0 ω = 1 := by
  simp only [glrProcess_apply, Finset.range_zero, Finset.prod_empty]
  exact biInf_const hS

/-- **The generalized likelihood ratio is supermultiplicative**: that of the first `m + n`
observations is at least the product of those of the first `m` ones and of the next `n` ones. -/
lemma glrProcess_mul_le (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (m n : ℕ) (ω : ℕ → 𝓧) :
    glrProcess Q S m ω * glrProcess Q S n ((shift 𝓧)^[m] ω) ≤ glrProcess Q S (m + n) ω := by
  refine le_glrProcess_iff.2 fun P hP ↦ ?_
  rw [Finset.prod_range_add]
  refine mul_le_mul' (glrProcess_le_prod Q hP m ω)
    ((glrProcess_le_prod Q hP n _).trans_eq (Finset.prod_congr rfl fun k _ ↦ ?_))
  rw [shift_iterate_apply, Nat.add_comm]

/-- The generalized likelihood ratio against a countable null is an adapted process. -/
lemma adapted_glrProcess (Q : Measure 𝓧) (hS : S.Countable) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S) := fun n ↦
  .biInf S hS fun P _ ↦ adapted_prod_likelihoodRatio (fun _ ↦ Q) (fun _ ↦ P) n

/-- The generalized likelihood ratio of `n` observations against a countable null is measurable. -/
lemma measurable_glrProcess (Q : Measure 𝓧) (hS : S.Countable) (n : ℕ) :
    Measurable (glrProcess Q S n) :=
  (adapted_glrProcess Q hS n).mono (Filtration.piLT.le n) le_rfl

/-- On a countable space with measurable singletons, the generalized likelihood ratio against every
null is an adapted process. -/
lemma adapted_glrProcess_of_countable [Countable 𝓧] [MeasurableSingletonClass 𝓧] (Q : Measure 𝓧)
    (S : Set (Measure 𝓧)) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S) := fun n ↦
  Filtration.measurable_piLT_of_dependsOn_of_countable fun ω ω' h ↦ by
    simp only [glrProcess_apply]
    refine iInf_congr fun P ↦ iInf_congr fun _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
    rw [h k (Finset.mem_range.1 hk)]

/-- **The generalized likelihood ratio is an e-process** for the i.i.d. null of a set `S` of
σ-finite measures, for an alternative `Q` of mass at most one, if it is adapted. This is universal
inference [WRB20] with a simple alternative. -/
theorem isEProcess_glrProcess (hQ : Q univ ≤ 1) (hS : ∀ P ∈ S, SigmaFinite P)
    (hG : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S)) :
    IsEProcess (glrProcess Q S) Filtration.piLT (iidNull S) := by
  have hprod : glrProcess Q S = fun n ω ↦ ⨅ P ∈ S, ∏ k : Fin n, likelihoodRatio Q P (ω k) := by
    ext n ω
    simp only [glrProcess_apply, Finset.prod_range]
  rw [hprod] at hG ⊢
  have h := isEProcess_biInf_prod (P := fun P ↦ P) (fun P hP ↦
    have := hS P hP
    isEVar_likelihoodRatio (P := P) hQ) hG
  rwa [image_id'] at h

/-! ### The generalized likelihood ratio test -/

/-- The **generalized likelihood ratio test** of level `α` of the null `S` against the alternative
`Q`: the first time that all the likelihood ratios of the observations against the members of the
null are at least `α⁻¹`, `⊤` if there is none. -/
noncomputable def glrTime (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    (ℕ → 𝓧) → WithTop ℕ :=
  hittingAfter (glrProcess Q S) (Ici α⁻¹) 0

/-- The definition of the generalized likelihood ratio test, as a hitting time. -/
lemma glrTime_def (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    glrTime Q S α = hittingAfter (glrProcess Q S) (Ici α⁻¹) 0 :=
  (rfl)

/-- The generalized likelihood ratio test of level `α` has stopped by the time `n` exactly when the
statistic was at least `α⁻¹` at some time `m ≤ n`. -/
lemma glrTime_le_iff : glrTime Q S α ω ≤ n ↔ ∃ m ≤ n, α⁻¹ ≤ glrProcess Q S m ω := by
  rw [glrTime_def, Nat.cast_withTop, hittingAfter_le_iff]
  simp

/-- The generalized likelihood ratio test of level `α` stops exactly when the statistic is at least
`α⁻¹` at some time. -/
lemma glrTime_lt_top_iff : glrTime Q S α ω < ⊤ ↔ ∃ n, α⁻¹ ≤ glrProcess Q S n ω := by
  simp [glrTime_def, hittingAfter_lt_top_iff]

/-- The generalized likelihood ratio test of level `α` stops at the latest at a time at which the
statistic is at least `α⁻¹`. -/
lemma glrTime_le (h : α⁻¹ ≤ glrProcess Q S n ω) : glrTime Q S α ω ≤ n :=
  glrTime_le_iff.2 ⟨n, le_rfl, h⟩

/-- When the generalized likelihood ratio test of level `α` stops, the statistic is at least
`α⁻¹`. -/
lemma inv_le_glrProcess_of_glrTime_eq (h : glrTime Q S α ω = n) : α⁻¹ ≤ glrProcess Q S n ω := by
  rw [glrTime_def] at h
  exact mem_Ici.1 (hittingAfter_eq_coe_iff.1 h).2.1

/-- The generalized likelihood ratio test of a larger level stops earlier. -/
@[gcongr]
lemma glrTime_anti (h : α ≤ β) : glrTime Q S β ω ≤ glrTime Q S α ω :=
  hittingAfter_apply_anti _ _ _ (Ici_subset_Ici.2 (ENNReal.inv_le_inv.2 h))

/-- The generalized likelihood ratio test of a larger null stops later. -/
@[gcongr]
lemma glrTime_mono_set (hST : S ⊆ T) : glrTime Q S α ω ≤ glrTime Q T α ω :=
  hittingAfter_apply_le_of_forall_mem fun _ _ h ↦
    mem_Ici.2 ((mem_Ici.1 h).trans (glrProcess_anti hST))

/-- The generalized likelihood ratio test of a nonempty null at a level `α < 1` makes at least one
observation. -/
lemma one_le_glrTime (hS : S.Nonempty) (hα : α < 1) : 1 ≤ glrTime Q S α ω := by
  refine WithTop.one_le_iff_ne_zero.2 fun h ↦ (ENNReal.one_lt_inv.2 hα).not_ge ?_
  exact (inv_le_glrProcess_of_glrTime_eq (n := 0) (by simpa using h)).trans_eq
    (glrProcess_zero Q hS ω)

/-- **The generalized likelihood ratio test of level `α` is a level-`α` sequential test** of the
i.i.d. null of a set `S` of σ-finite measures [EVR26, Note 60], for an alternative
`Q` of mass at most one, if its statistic is adapted. -/
theorem isLevelStoppingTime_glrTime (hQ : Q univ ≤ 1) (hS : ∀ P ∈ S, SigmaFinite P)
    (hG : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S)) (α : ℝ≥0∞) :
    IsLevelStoppingTime (glrTime Q S α) Filtration.piLT (iidNull S) α :=
  (isEProcess_glrProcess hQ hS hG).isLevelStoppingTime_hittingAfter α

/-! ### Countable nulls: the comparison with the e-variables -/

/-- The inverse of the generalized likelihood ratio is at most the sum over the null of the inverses
of the likelihood ratios. -/
lemma inv_glrProcess_le_tsum (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) :
    (glrProcess Q S n ω)⁻¹ ≤ ∑' P : S, (∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k))⁻¹ := by
  simp only [glrProcess_apply, ENNReal.inv_iInf]
  exact iSup₂_le fun P hP ↦
    le_tsum (fun P : S ↦ (∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k))⁻¹) ⟨P, hP⟩

variable [IsProbabilityMeasure Q]

/-- **The e-variables against the generalized likelihood ratio** [EVR26, Note 60, Lemma 0]. Let `S`
be a countable null of probability measures. An e-variable for the i.i.d. null that is a function of
the first `n` observations, divided by the generalized likelihood ratio of these observations, has a
mean at most the number of members of `S` under the i.i.d. law of the probability measure `Q`. -/
theorem IsEVar.lintegral_div_glrProcess_le (hS_count : S.Countable)
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) {Y : (ℕ → 𝓧) → ℝ≥0∞} (hY : IsEVar Y (iidNull S))
    (hYn : Measurable[Filtration.piLT n] Y) :
    ∫⁻ ω, Y ω / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ S.encard := by
  have := hS_count.to_subtype
  have hL (P : Measure 𝓧) : Measurable fun ω : ℕ → 𝓧 ↦
      ∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k) := by fun_prop
  calc ∫⁻ ω, Y ω / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ ≤ ∫⁻ ω, ∑' P : S, Y ω * (∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k))⁻¹
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := lintegral_mono fun ω ↦ by
    rw [div_eq_mul_inv, ENNReal.tsum_mul_left]
    gcongr
    exact inv_glrProcess_le_tsum Q S n ω
  _ = ∑' P : S, ∫⁻ ω, Y ω * (∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k))⁻¹
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
    lintegral_tsum fun P ↦ (hY.measurable.mul (hL P).inv).aemeasurable
  _ ≤ ∑' _ : S, 1 := tsum_le_tsum fun P ↦ by
    have := hS P P.property
    exact (lintegral_mul_inv_prod_likelihoodRatio_le hYn).trans
      (hY.lintegral_le_one (infinitePi_mem_iidNull P.property))
  _ = S.encard := ENNReal.tsum_set_one S

/-- For a countable null `S` of probability measures, the inverse of the generalized likelihood
ratio of `n` observations has a mean at most the number of members of `S` under the i.i.d. law of
the probability measure `Q`. -/
lemma lintegral_inv_glrProcess_le (hS_count : S.Countable) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (n : ℕ) :
    ∫⁻ ω, (glrProcess Q S n ω)⁻¹ ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ S.encard := by
  have h1 : IsEVar 1 (iidNull S) := isEVar_one_iff.2 (measure_univ_le_one_of_mem_iidNull S)
  simpa using h1.lintegral_div_glrProcess_le (Q := Q) (n := n) hS_count hS measurable_const

/-- The generalized likelihood ratios of a finite null of probability measures are all positive,
almost surely under the i.i.d. law of the probability measure `Q`. -/
lemma ae_forall_glrProcess_ne_zero (hS_fin : S.Finite) (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ n, glrProcess Q S n ω ≠ 0 := by
  refine ae_all_iff.2 fun n ↦ ?_
  have h := ne_top_of_le_ne_top (by simpa using hS_fin)
    (lintegral_inv_glrProcess_le (Q := Q) hS_fin.countable hS n)
  filter_upwards [ae_lt_top (measurable_glrProcess Q hS_fin.countable n).inv h] with ω hω
  simpa using hω.ne

end ProbabilityTheory
