/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.MeasureTheory.Measure.LikelihoodRatio
public import TauCeti.Probability.Process.PathLaw.Shift
import LMLExplore.EValues.Numeraire.LikelihoodRatio
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.InformationTheory.MethodOfTypes
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import LMLExplore.MeasureTheory.Measure.AEMeasurable
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.ProductMeasure.LikelihoodRatio
import LeanMachineLearning.ForMathlib.Probability.Process.HittingTime
import TauCeti.MeasureTheory.Constructions.Pi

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
mass at most one and the statistic of the first `n` observations is measurable for
`Filtration.piLT n`, then the statistic is an e-process for the i.i.d. null of `S`, and the test has
level `α`. The measurability holds for a countable `S`, and for every `S` when `𝓧` is countable with
measurable singletons.

For a null of `m ≤ ∞` probability measures and a probability measure `Q`, the statistic loses at
most a factor `m` against every e-variable for the i.i.d. null: under the i.i.d. law of `Q`, an
e-variable of `n` observations divided by the statistic has a mean at most `m` [EVR26, Note 60].
More generally, for a countable null of finite measures, this holds for every measurable function of
`n` observations of mean at most one under the product laws of the null.

If `𝓧` has measurable singletons and the probability measure `Q` is carried by a finite set of `k`
points, for instance if `𝓧` is a finite alphabet with `k` letters, the same holds for every null of
σ-finite measures, with the number `(k + n - 1).choose n` of types of sequences of length `n` in
place of `m`. All the likelihood ratios of `n` observations, hence their infimum, only depend on the
type of the observations, the numbers of occurrences of the `k` points. So on each type the infimum
over the null can be taken after the integration, as if the null had one law.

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
  null, for `Q` of mass at most one.
* `ProbabilityTheory.isLevelStoppingTime_glrTime`: under the same hypotheses, the generalized
  likelihood ratio test of level `α` is a level-`α` sequential test.
* `ProbabilityTheory.lintegral_comp_initSeg_div_glrProcess_le_encard_mul`: for a countable null of
  finite measures, a measurable function of `n` observations with mean at most `c` under the product
  laws of the null, divided by the statistic, has a mean at most `c` times the number of null laws,
  under the i.i.d. law of a probability measure `Q`.
  `ProbabilityTheory.IsEVar.lintegral_div_glrProcess_le` is the case of an e-variable for the i.i.d.
  null of a null of probability measures, countable or not.
* `ProbabilityTheory.ae_forall_glrProcess_ne_zero`: the statistics of a finite null of σ-finite
  measures are all positive, almost surely under the i.i.d. law of a probability measure `Q`.
* `ProbabilityTheory.ae_forall_glrProcess_eq_ofReal_exp_iInf_sum_llr`: for a finite nonempty null of
  σ-finite measures that dominate the probability measure `Q`, the statistic is the exponential of
  the smallest sum of the log-likelihood ratios of the observations, almost surely under the i.i.d.
  law of `Q`.
* `ProbabilityTheory.lintegral_comp_initSeg_div_glrProcess_le`: on a space with measurable
  singletons, for a null of σ-finite measures and a probability measure `Q` carried by a finite set
  of `k` points, a function of `n` observations with mean at most `c` under the null, divided by the
  statistic, has a mean at most `(k + n - 1).choose n * c` under the i.i.d. law of `Q`.

## Implementation notes

The statistic is defined with the likelihood ratios `MeasureTheory.likelihoodRatio Q P`, not with
the Radon–Nikodym derivatives `Q.rnDeriv P`, because the comparison with the e-variables then holds
without absolute continuity of `Q` with respect to the members of the null.

Adapted from `EValuesResearch/Results/SecondOrderRate/Basic.lean` and
`EValuesResearch/Results/SecondOrderRate/Lemmas.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`. The bound with the number of types is adapted from
`EValuesResearch/Results/SecondOrderRate/AlphabetGLR.lean` in the same project at commit `d64e10e`.
The form of the statistic for log-likelihood ratios is adapted from
`EValuesResearch/Results/SecondOrderRate/FiniteLimit.lean` at commit `5f516c4`.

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
open LMLExplore (prod_comp_eq_of_typeCount_eq typeCount typeCount_mem_piAntidiag_iff)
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

/-- The generalized likelihood ratio statistic of the first `n` observations, as a function of the
initial segment of length `n` of the sequence. -/
lemma glrProcess_eq_iInf_prod_initSeg (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) :
    glrProcess Q S n ω = ⨅ P ∈ S, ∏ i, likelihoodRatio Q P (initSeg n ω i) := by
  simp [glrProcess_apply, Finset.prod_range]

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

/-- If `𝓧` has measurable singletons and the probability measure `Q` is carried by a countable set,
the generalized likelihood ratio of `n` observations against every null is almost everywhere
measurable under the i.i.d. law of `Q`. -/
lemma aemeasurable_glrProcess_of_countable_of_ae_mem [MeasurableSingletonClass 𝓧]
    [IsProbabilityMeasure Q] {A : Set 𝓧} (hA : A.Countable) (hQA : ∀ᵐ x ∂Q, x ∈ A)
    (S : Set (Measure 𝓧)) (n : ℕ) :
    AEMeasurable (glrProcess Q S n) (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  have h : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ Q, x ∈ univ.pi fun _ ↦ A := by
    simpa only [mem_univ_pi] using Measure.ae_pi_of_ae fun _ ↦ hQA
  rw [funext (glrProcess_eq_iInf_prod_initSeg Q S n)]
  exact (aemeasurable_comp_initSeg_infinitePi_iff (fun _ ↦ Q)
    (f := fun x ↦ ⨅ P ∈ S, ∏ i, likelihoodRatio Q P (x i))).2
      (aemeasurable_of_countable_of_ae_mem (countable_univ_pi fun _ ↦ hA) h _)

/-- **The generalized likelihood ratio is an e-process** for the i.i.d. null of every set `S` of
measures, for an alternative `Q` of mass at most one, if it is adapted. This is universal inference
[WRB20] with a simple alternative. -/
theorem isEProcess_glrProcess (hQ : Q univ ≤ 1)
    (hG : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S)) :
    IsEProcess (glrProcess Q S) Filtration.piLT (iidNull S) := by
  refine isEProcess_iidNull_iff.2 ⟨hG, fun P hP _ ↦ ?_⟩
  have h := (isEVar_likelihoodRatio (P := P) hQ).isEProcess_prod_piLT (by simpa)
  rw [iidNull_singleton] at h
  exact h.mono hG fun n ω ↦ (glrProcess_le_prod Q hP n ω).trans_eq (Finset.prod_range _)

/-! ### The generalized likelihood ratio test -/

/-- The **generalized likelihood ratio test** of level `α` of the null `S` against the alternative
`Q`: the first time that all the likelihood ratios of the observations against the members of the
null are at least `α⁻¹`, `⊤` if there is none. -/
noncomputable def glrTime (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    (ℕ → 𝓧) → WithTop ℕ :=
  fun ω ↦ Function.hittingAfter (glrProcess Q S · ω) (Ici α⁻¹) 0

/-- The definition of the generalized likelihood ratio test, as a hitting time. -/
lemma glrTime_def (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (α : ℝ≥0∞) :
    glrTime Q S α = (fun ω ↦ Function.hittingAfter (glrProcess Q S · ω) (Ici α⁻¹) 0) :=
  (rfl)

/-- The generalized likelihood ratio test of level `α` has stopped by the time `n` exactly when the
statistic was at least `α⁻¹` at some time `m ≤ n`. -/
lemma glrTime_le_iff : glrTime Q S α ω ≤ n ↔ ∃ m ≤ n, α⁻¹ ≤ glrProcess Q S m ω := by
  rw [glrTime_def, Nat.cast_withTop, Function.hittingAfter_le_iff]
  simp

/-- The generalized likelihood ratio test of level `α` stops exactly when the statistic is at least
`α⁻¹` at some time. -/
lemma glrTime_lt_top_iff : glrTime Q S α ω < ⊤ ↔ ∃ n, α⁻¹ ≤ glrProcess Q S n ω := by
  simp [glrTime_def, lt_top_iff_ne_top, Function.hittingAfter_eq_top_iff]

/-- The generalized likelihood ratio test of level `α` stops at the latest at a time at which the
statistic is at least `α⁻¹`. -/
lemma glrTime_le (h : α⁻¹ ≤ glrProcess Q S n ω) : glrTime Q S α ω ≤ n :=
  glrTime_le_iff.2 ⟨n, le_rfl, h⟩

/-- When the generalized likelihood ratio test of level `α` stops, the statistic is at least
`α⁻¹`. -/
lemma inv_le_glrProcess_of_glrTime_eq (h : glrTime Q S α ω = n) : α⁻¹ ≤ glrProcess Q S n ω := by
  rw [glrTime_def] at h
  exact mem_Ici.1 (Function.hittingAfter_eq_coe_iff.1 h).2.1

/-- The generalized likelihood ratio test of a larger level stops earlier. -/
@[gcongr]
lemma glrTime_anti (h : α ≤ β) : glrTime Q S β ω ≤ glrTime Q S α ω :=
  Function.hittingAfter_set_antitone _ _ (Ici_subset_Ici.2 (ENNReal.inv_le_inv.2 h))

/-- The generalized likelihood ratio test of a larger null stops later. -/
@[gcongr]
lemma glrTime_mono_set (hST : S ⊆ T) : glrTime Q S α ω ≤ glrTime Q T α ω :=
  Function.hittingAfter_le_of_forall_mem fun _ _ h ↦
    mem_Ici.2 ((mem_Ici.1 h).trans (glrProcess_anti hST))

/-- The generalized likelihood ratio test of a nonempty null at a level `α < 1` makes at least one
observation. -/
lemma one_le_glrTime (hS : S.Nonempty) (hα : α < 1) : 1 ≤ glrTime Q S α ω := by
  refine WithTop.one_le_iff_ne_zero.2 fun h ↦ (ENNReal.one_lt_inv.2 hα).not_ge ?_
  exact (inv_le_glrProcess_of_glrTime_eq (n := 0) (by simpa using h)).trans_eq
    (glrProcess_zero Q hS ω)

/-- **The generalized likelihood ratio test of level `α` is a level-`α` sequential test** of the
i.i.d. null of every set `S` of measures [EVR26, Note 60], for an alternative `Q` of mass at most
one, if its statistic is adapted. -/
theorem isLevelStoppingTime_glrTime (hQ : Q univ ≤ 1)
    (hG : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (glrProcess Q S)) (α : ℝ≥0∞) :
    IsLevelStoppingTime (glrTime Q S α) Filtration.piLT (iidNull S) α :=
  (isEProcess_glrProcess hQ hG).isLevelStoppingTime_hittingAfter α

/-! ### The comparison with the e-variables of a finite null -/

/-- The inverse of the generalized likelihood ratio is at most the sum over the null of the inverses
of the likelihood ratios. -/
lemma inv_glrProcess_le_tsum (Q : Measure 𝓧) (S : Set (Measure 𝓧)) (n : ℕ) (ω : ℕ → 𝓧) :
    (glrProcess Q S n ω)⁻¹ ≤ ∑' P : S, (∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k))⁻¹ := by
  simp only [glrProcess_apply, ENNReal.inv_iInf]
  exact iSup₂_le fun P hP ↦
    le_tsum (fun P : S ↦ (∏ k ∈ Finset.range n, likelihoodRatio Q P (ω k))⁻¹) ⟨P, hP⟩

variable [IsProbabilityMeasure Q]

/-- **The functions of the observations against the generalized likelihood ratio** [EVR26, Note 60,
Lemma 0]. Let `S` be a countable null of finite measures. If a measurable function `E` of `n`
observations has mean at most `c` under the product laws of the null, for instance `c = 1` for an
e-variable, then under the i.i.d. law of the probability measure `Q` its quotient by the generalized
likelihood ratio has mean at most `c` times the number of members of `S`. -/
theorem lintegral_comp_initSeg_div_glrProcess_le_encard_mul (hS : S.Countable)
    (hS' : ∀ P ∈ S, IsFiniteMeasure P) {E : (Fin n → 𝓧) → ℝ≥0∞} (hEm : Measurable E) {c : ℝ≥0∞}
    (hE : ∀ P ∈ S, ∫⁻ x, E x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ c) :
    ∫⁻ ω, E (initSeg n ω) / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      S.encard * c := by
  have := hS.to_subtype
  have hL (P : Measure 𝓧) : Measurable fun x : Fin n → 𝓧 ↦ ∏ i, likelihoodRatio Q P (x i) := by
    fun_prop
  calc ∫⁻ ω, E (initSeg n ω) / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ ≤ ∫⁻ ω, ∑' P : S, E (initSeg n ω) * (∏ i, likelihoodRatio Q P (initSeg n ω i))⁻¹
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := lintegral_mono fun ω ↦ by
    rw [div_eq_mul_inv, ENNReal.tsum_mul_left]
    gcongr
    simpa only [Finset.prod_range, initSeg_apply] using inv_glrProcess_le_tsum Q S n ω
  _ = ∫⁻ x, ∑' P : S, E x * (∏ i, likelihoodRatio Q P (x i))⁻¹ ∂Measure.pi fun _ ↦ Q :=
    (measurePreserving_initSeg (fun _ ↦ Q) n).lintegral_comp
      (Measurable.tsum fun P : S ↦ hEm.mul (hL P).inv)
  _ = ∑' P : S, ∫⁻ x, E x * (∏ i, likelihoodRatio Q P (x i))⁻¹ ∂Measure.pi fun _ ↦ Q :=
    lintegral_tsum fun P ↦ (hEm.mul (hL P).inv).aemeasurable
  _ ≤ ∑' _ : S, c := tsum_le_tsum fun P ↦ by
    have := hS' P P.property
    exact (lintegral_mul_inv_prod_likelihoodRatio_pi_le hEm).trans (hE P P.property)
  _ = S.encard * c := by rw [ENNReal.tsum_const, ENat.card_coe_set_eq]

/-- **The e-variables against the generalized likelihood ratio** [EVR26, Note 60, Lemma 0]. Let `S`
be a null of probability measures. An e-variable for the i.i.d. null that is a function of the first
`n` observations, divided by the generalized likelihood ratio of these observations, has a mean at
most the number of members of `S` under the i.i.d. law of the probability measure `Q`. The statement
is trivial for an infinite null. -/
theorem IsEVar.lintegral_div_glrProcess_le (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {Y : (ℕ → 𝓧) → ℝ≥0∞} (hY : IsEVar Y (iidNull S)) (hYn : Measurable[Filtration.piLT n] Y) :
    ∫⁻ ω, Y ω / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ S.encard := by
  obtain hfin | hinf := S.finite_or_infinite
  swap
  · simp [hinf.encard_eq]
  obtain ⟨G, hG, rfl⟩ := hYn.exists_eq_comp_initSeg_of_piLT
  refine (lintegral_comp_initSeg_div_glrProcess_le_encard_mul hfin.countable
    (fun P hP ↦ have := hS P hP; inferInstance) hG (c := 1) fun P hP ↦ ?_).trans_eq (mul_one _)
  have := hS P hP
  exact ((measurePreserving_initSeg (fun _ ↦ P) n).lintegral_comp hG).symm.trans_le
    (hY.lintegral_le_one (infinitePi_mem_iidNull hP))

/-- For a null `S` of measures of mass at most one, the inverse of the generalized likelihood ratio
of `n` observations has a mean at most the number of members of `S` under the i.i.d. law of the
probability measure `Q`. The statement is trivial for an infinite null. -/
lemma lintegral_inv_glrProcess_le (hS : ∀ P ∈ S, P univ ≤ 1) (n : ℕ) :
    ∫⁻ ω, (glrProcess Q S n ω)⁻¹ ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ S.encard := by
  obtain hfin | hinf := S.finite_or_infinite
  swap
  · simp [hinf.encard_eq]
  have hS' (P : Measure 𝓧) (hP : P ∈ S) : IsFiniteMeasure P :=
    ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
  simpa using lintegral_comp_initSeg_div_glrProcess_le_encard_mul (Q := Q) (n := n) (E := 1)
    (c := 1) hfin.countable hS' measurable_const fun P hP ↦ by
      have := hS' P hP
      simpa [Measure.pi_univ] using pow_le_one₀ zero_le (hS P hP)

/-- The generalized likelihood ratios of a finite null of σ-finite measures are all positive, almost
surely under the i.i.d. law of the probability measure `Q`. -/
lemma ae_forall_glrProcess_ne_zero (hS_fin : S.Finite) (hS : ∀ P ∈ S, SigmaFinite P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ n, glrProcess Q S n ω ≠ 0 := by
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simp
  have := hS_fin.to_subtype
  have := hne.to_subtype
  have h (P) (hP : P ∈ S) :
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ k, likelihoodRatio Q P (ω k) ≠ 0 :=
    have := hS P hP
    Measure.ae_forall_apply_infinitePi (fun _ ↦ Q) fun _ ↦ ae_likelihoodRatio_ne_zero Q P
  filter_upwards [(ae_ball_iff hS_fin.countable).2 h] with ω hω n
  rw [glrProcess_apply, iInf_subtype', ← pos_iff_ne_zero, Finite.lt_ciInf_iff]
  exact fun P ↦ pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ ↦ hω P P.property k)

/-- Let `S` be a finite nonempty null of σ-finite measures that dominate the probability measure
`Q`. Almost surely under the i.i.d. law of `Q`, for every `n`, the generalized likelihood ratio of
`n` observations is the exponential of the smallest sum of the log-likelihood ratios of the
observations. -/
lemma ae_forall_glrProcess_eq_ofReal_exp_iInf_sum_llr (hS_fin : S.Finite) (hne : S.Nonempty)
    (hS : ∀ P ∈ S, SigmaFinite P) (hQ : ∀ P ∈ S, Q ≪ P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ n, glrProcess Q S n ω =
      ENNReal.ofReal (Real.exp (⨅ P : S, ∑ k ∈ Finset.range n, llr Q P (ω k))) := by
  have := hS_fin.to_subtype
  have := hne.to_subtype
  have h (P) (hP : P ∈ S) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ k,
      likelihoodRatio Q P (ω k) = ENNReal.ofReal (Real.exp (llr Q P (ω k))) :=
    have := hS P hP
    Measure.ae_forall_apply_infinitePi (fun _ ↦ Q) fun _ ↦
      likelihoodRatio_ae_eq_ofReal_exp_llr (hQ P hP)
  filter_upwards [(ae_ball_iff hS_fin.countable).2 h] with ω hω n
  have hmono : Monotone fun x ↦ ENNReal.ofReal (Real.exp x) :=
    ENNReal.ofReal_mono.comp Real.exp_monotone
  rw [glrProcess_apply, iInf_subtype', Finite.map_iInf_of_monotone _ hmono]
  refine iInf_congr fun P ↦ ?_
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  exact Finset.prod_congr rfl fun k _ ↦ hω P P.property k

/-! ### The comparison with the e-variables for an alternative with finite support -/

omit [IsProbabilityMeasure Q] in
/-- **The mean on one type.** Let `T` be a finite set of sequences of length `n` of the same type.
If a function `E` of `n` observations has mean at most `c` under the null, its quotient by the
generalized likelihood ratio has an integral on `T` at most `c` under the product of `n` copies of
`Q`. -/
private lemma sum_div_biInf_prod_likelihoodRatio_mul_pi_singleton_le [DecidableEq 𝓧]
    [MeasurableSingletonClass 𝓧] [SigmaFinite Q] (hS : ∀ P ∈ S, SigmaFinite P)
    {E : (Fin n → 𝓧) → ℝ≥0∞} {c : ℝ≥0∞}
    (hE : ∀ P ∈ S, ∫⁻ x, E x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ c) {T : Finset (Fin n → 𝓧)}
    {N : 𝓧 → ℕ} (hT : ∀ x ∈ T, typeCount x = N) :
    ∑ x ∈ T, E x / (⨅ P ∈ S, ∏ i, likelihoodRatio Q P (x i)) * Measure.pi (fun _ ↦ Q) {x} ≤ c := by
  obtain rfl | ⟨y, hy⟩ := T.eq_empty_or_nonempty
  · simp
  have hprod {x : Fin n → 𝓧} (hx : x ∈ T) (f : 𝓧 → ℝ≥0∞) : ∏ i, f (x i) = ∏ i, f (y i) :=
    prod_comp_eq_of_typeCount_eq ((hT x hx).trans (hT y hy).symm) f
  calc ∑ x ∈ T, E x / (⨅ P ∈ S, ∏ i, likelihoodRatio Q P (x i)) * Measure.pi (fun _ ↦ Q) {x}
  _ = ∑ x ∈ T, E x * ((⨅ P ∈ S, ∏ i, likelihoodRatio Q P (y i))⁻¹ * ∏ i, Q {y i}) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp_rw [Measure.pi_singleton, hprod hx fun a ↦ Q {a}, hprod hx, div_eq_mul_inv, mul_assoc]
  -- the infimum over the null becomes a supremum outside of the sum
  _ = ⨆ P ∈ S, (∑ x ∈ T, E x) * ((∏ i, likelihoodRatio Q P (y i))⁻¹ * ∏ i, Q {y i}) := by
    simp_rw [← Finset.sum_mul, ENNReal.inv_iInf, ENNReal.iSup_mul, ENNReal.mul_iSup]
  _ ≤ ⨆ P ∈ S, ∫⁻ x, E x ∂Measure.pi (fun _ : Fin n ↦ P) := iSup₂_mono fun P hP ↦ by
    have := hS P hP
    calc (∑ x ∈ T, E x) * ((∏ i, likelihoodRatio Q P (y i))⁻¹ * ∏ i, Q {y i})
    _ ≤ (∑ x ∈ T, E x) * ∏ i, P {y i} := by
      gcongr
      exact inv_prod_likelihoodRatio_mul_prod_measure_singleton_le _ (fun _ ↦ Q) (fun _ ↦ P) y
    _ = ∑ x ∈ T, E x * Measure.pi (fun _ ↦ P) {x} := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Measure.pi_singleton, hprod hx fun a ↦ P {a}]
    _ = ∫⁻ x in T, E x ∂Measure.pi fun _ ↦ P := (lintegral_finset T E).symm
    _ ≤ ∫⁻ x, E x ∂Measure.pi fun _ ↦ P := setLIntegral_le_lintegral _ _
  _ ≤ c := iSup₂_le hE

open Finset in
/-- **The e-variables against the generalized likelihood ratio, for a known alternative with finite
support** [EVR26, Note 60, proof of Theorem 8]. Let `𝓧` have measurable singletons, let the
probability measure `Q` be carried by a finite set `A` of `k` points, and let `S` be any null of
σ-finite measures. If a function `E` of `n` observations has mean at most `c` under the product laws
of the null, for instance `c = 1` for an e-variable, then under the i.i.d. law of `Q` its quotient
by the generalized likelihood ratio has mean at most `(k + n - 1).choose n * c`. The factor is the
number of types of sequences of length `n` with letters in `A`. The function `E` need not be
measurable. -/
theorem lintegral_comp_initSeg_div_glrProcess_le [MeasurableSingletonClass 𝓧] {A : Finset 𝓧}
    (hA : ∀ᵐ x ∂Q, x ∈ A) (hS : ∀ P ∈ S, SigmaFinite P) {E : (Fin n → 𝓧) → ℝ≥0∞} {c : ℝ≥0∞}
    (hE : ∀ P ∈ S, ∫⁻ x, E x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ c) :
    ∫⁻ ω, E (initSeg n ω) / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      (#A + n - 1).choose n * c := by
  classical
  set F : (Fin n → 𝓧) → ℝ≥0∞ := fun x ↦ E x / ⨅ P ∈ S, ∏ i, likelihoodRatio Q P (x i) with hF
  set B : Finset (Fin n → 𝓧) := Fintype.piFinset fun _ ↦ A
  have hB : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ Q, x ∈ B := by
    simpa only [B, Fintype.mem_piFinset] using Measure.ae_pi_of_ae fun _ ↦ hA
  calc ∫⁻ ω, E (initSeg n ω) / glrProcess Q S n ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ = ∫⁻ ω, F (initSeg n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
    simp only [hF, glrProcess_eq_iInf_prod_initSeg]
  _ = ∫⁻ x, F x ∂Measure.pi fun _ ↦ Q :=
    (measurePreserving_initSeg (fun _ ↦ Q) n).hasLaw.lintegral_comp
      (aemeasurable_of_countable_of_ae_mem B.countable_toSet hB F)
  _ = ∑ x ∈ B, F x * Measure.pi (fun _ ↦ Q) {x} :=
    lintegral_eq_sum_of_measure_compl_eq_zero (mem_ae_iff.1 hB) F
  _ = ∑ N ∈ piAntidiag A n, ∑ x ∈ B with typeCount x = N, F x * Measure.pi (fun _ ↦ Q) {x} :=
    (sum_fiberwise_of_maps_to
      (fun x hx ↦ by simpa using typeCount_mem_piAntidiag_iff.2 (Fintype.mem_piFinset.1 hx)) _).symm
  _ ≤ ∑ N ∈ piAntidiag A n, c := sum_le_sum fun N _ ↦
    sum_div_biInf_prod_likelihoodRatio_mul_pi_singleton_le hS hE fun x hx ↦ (mem_filter.1 hx).2
  _ = (#A + n - 1).choose n * c := by
    rw [sum_const, card_piAntidiag_nat_eq_choose, nsmul_eq_mul]

end ProbabilityTheory
