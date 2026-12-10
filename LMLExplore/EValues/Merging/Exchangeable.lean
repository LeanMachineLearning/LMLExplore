/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Exchangeable
import LMLExplore.Basic.ENNReal.BigOperators
public import LMLExplore.EValues.Merging

/-!
# Merging functions for exchangeable e-values

A merging function for exchangeable e-values indexed by `ι` is a measurable
`F : (ι → ℝ≥0∞) → ℝ≥0∞` with `∫⁻ e, F e ∂μ ≤ 1` for every probability measure `μ` on `ι → ℝ≥0∞`
that is invariant under the permutations of the coordinates and whose coordinates have expectation
at most `1`. It turns e-variables that form an exchangeable family under every member of the null
into an e-variable (`ProbabilityTheory.IsExchangeableEMerging.isEVar_comp`). No monotonicity is
assumed. Equivalently, these functions are the e-variables of the merging null of the
exchangeable laws `ProbabilityTheory.exchangeableLaws`, the measures invariant under the
permutations of the coordinates (`ProbabilityTheory.isExchangeableEMerging_iff_isEVar_mergingNull`);
so every e-merging function is one.

For finite `ι`, a measurable `F` is a merging function for exchangeable e-values exactly when its
symmetrization, the average of `F` over the orderings of its arguments, is an e-merging function:
symmetrizing a joint law of e-values keeps its coordinate means at most `1` and makes it
exchangeable, and the integral of `F` against the symmetrized law is that of the symmetrization of
`F` against the law. The symmetrization is symmetric, so by the characterization of the symmetric
e-merging functions [VW21, Theorem 3.2], this holds exactly when it is at most a convex
combination `(1 - l) + l * mean` of `1` and the arithmetic mean, at every point with finite
coordinates [EVR26, Note 09].

The exchangeable Markov inequality of Ramdas and Manole [RM26] says that
`β * 𝟙{some running mean reaches β}` is such a function, where the running means are the means of
the first `k + 1` e-values. Wang asks whether it is admissible [Wan25, Section 4 (d)]. It is not:
its maximum with the smallest e-value is a monotone merging function for exchangeable e-values,
which dominates it and differs from it.

## Main definitions

* `ProbabilityTheory.IsExchangeableEMerging F`: `F` is a merging function for exchangeable
  e-values.
* `ProbabilityTheory.RunningMeanReaches β e`: some running mean of the `K` e-values `e` reaches
  `β`.
* `ProbabilityTheory.runningMeanTest β`: the function `β * 𝟙{some running mean reaches β}` of
  `K` e-values.

## Main statements

* `ProbabilityTheory.isExchangeableEMerging_iff_isEVar_mergingNull`: the merging functions for
  exchangeable e-values are the e-variables of the merging null of the exchangeable laws, and
  `ProbabilityTheory.IsEMerging.isExchangeableEMerging`: e-merging functions are among them.
* `ProbabilityTheory.IsExchangeableEMerging.isEVar_comp`: a merging function for exchangeable
  e-values of an exchangeable family of e-variables is an e-variable.
* `ProbabilityTheory.isExchangeableEMerging_iff_isEMerging_sum_perm_div`: a measurable function is
  a merging function for exchangeable e-values exactly when its symmetrization is an e-merging
  function.
* `ProbabilityTheory.isExchangeableEMerging_iff`,
  `ProbabilityTheory.IsExchangeableEMerging.exists_sum_perm_div_le`,
  `ProbabilityTheory.isExchangeableEMerging_of_sum_perm_div_le`: the characterization by the
  symmetrization [EVR26, Note 09].
* `ProbabilityTheory.isExchangeableEMerging_runningMeanTest`: the exchangeable Markov inequality
  [RM26].
* `ProbabilityTheory.exists_isExchangeableEMerging_monotone_runningMeanTest_lt`: the function of
  the exchangeable Markov inequality is not admissible.

## Implementation notes

The reduction to e-merging functions is the instance, for the permutations of the coordinates
and the null of all the joint laws of e-values, of
`ProbabilityTheory.isEVar_inter_smulInvariantMeasure_iff`: the e-variables for the invariant
members of a null that contains the symmetrization of each of its members are the functions whose
average over the orbits is an e-variable for the null.

The exchangeable Markov inequality is proved in its orbit form: among the orderings of a point for
which some running mean reaches `β`, the sum of the first coordinates is at least `β` times their
number. The proof splits these orderings according to the last prefix whose mean reaches `β`, an
event that is invariant under the permutations of that prefix.

The characterization and the non-admissibility have no published source other than
[EVR26, Note 09]. The statements and proofs are adapted from the formalization in the paper
project `RemyDegenne/evalues_research` (same author), files
`EValuesResearch/ForLMLExplore/EValues/ExchangeableMerging.lean` (statements, commit `9c51e1d`) and
`EValuesResearch/Results/ExchangeableMerging.lean` (proofs, commit `af4950b`).

## References

* [RM26] A. Ramdas and T. Manole, *Randomized and exchangeable improvements of Markov's,
  Chebyshev's and Chernoff's inequalities*, Statist. Sci. 41 (2026), arXiv:2304.02611v3.
* [Wan25] R. Wang, *The only admissible way of merging arbitrary e-values*, Biometrika (2025),
  arXiv:2409.19888v2: Section 4 (d).
* [VW21] V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist.
  49 (2021), arXiv:1912.06116v4: Theorem 3.2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 09.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Merging functions for exchangeable e-values -/

section Definition

variable {ι : Type*} {F G : (ι → ℝ≥0∞) → ℝ≥0∞}

/-- A **merging function for exchangeable e-values** indexed by `ι`: a measurable
`F : (ι → ℝ≥0∞) → ℝ≥0∞` with `∫⁻ e, F e ∂μ ≤ 1` for every probability measure `μ` on
`ι → ℝ≥0∞` that is invariant under the permutations of the coordinates and whose coordinates have
expectation at most `1`. It is not required to be monotone. -/
structure IsExchangeableEMerging (F : (ι → ℝ≥0∞) → ℝ≥0∞) : Prop where
  measurable : Measurable F
  lintegral_le_one : ∀ (μ : Measure (ι → ℝ≥0∞)) [IsProbabilityMeasure μ],
    (∀ σ : Equiv.Perm ι, μ.map (fun e i ↦ e (σ i)) = μ) → (∀ i, ∫⁻ e, e i ∂μ ≤ 1) →
    ∫⁻ e, F e ∂μ ≤ 1

/-- **Merging functions for exchangeable e-values are the e-variables of the merging null of the
exchangeable laws**: they are the bets on the space of values against the joint laws of
exchangeable e-values. -/
theorem isExchangeableEMerging_iff_isEVar_mergingNull :
    IsExchangeableEMerging F ↔ IsEVar F (mergingNull exchangeableLaws) :=
  ⟨fun hF ↦ ⟨hF.measurable, fun μ hμ ↦ have := isProbabilityMeasure_of_mem_mergingNull hμ;
      hF.lintegral_le_one μ (mem_exchangeableLaws.1 (mem_mergingNull.1 hμ).1)
        (mem_mergingNull.1 hμ).2.2⟩,
    fun hF ↦ ⟨hF.measurable, fun μ _ hσ hμ ↦
      hF.lintegral_le_one (mem_mergingNull.2 ⟨mem_exchangeableLaws.2 hσ, ‹_›, hμ⟩)⟩⟩

/-- An e-merging function is a merging function for exchangeable e-values. -/
theorem IsEMerging.isExchangeableEMerging (hF : IsEMerging F) : IsExchangeableEMerging F :=
  isExchangeableEMerging_iff_isEVar_mergingNull.2 (hF.isEVar_mergingNull _)

/-- A measurable function below a merging function for exchangeable e-values is one. -/
theorem IsExchangeableEMerging.of_le (hG : IsExchangeableEMerging G) (hF : Measurable F)
    (hle : F ≤ G) : IsExchangeableEMerging F :=
  isExchangeableEMerging_iff_isEVar_mergingNull.2
    ((isExchangeableEMerging_iff_isEVar_mergingNull.1 hG).mono hF hle)

/-- A constant at most one is a merging function for exchangeable e-values. -/
theorem isExchangeableEMerging_const {c : ℝ≥0∞} (hc : c ≤ 1) :
    IsExchangeableEMerging fun _ : ι → ℝ≥0∞ ↦ c :=
  ⟨measurable_const, fun μ _ _ _ ↦ by simpa using hc⟩

/-- A merging function for exchangeable e-values, applied to e-variables that form an exchangeable
family under every member of the null, is an e-variable. -/
theorem IsExchangeableEMerging.isEVar_comp [Countable ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : Set (Measure Ω)} (hF : IsExchangeableEMerging F) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {E : ι → Ω → ℝ≥0∞} (hE : ∀ i, IsEVar (E i) S) (hexch : ∀ P ∈ S, ExchangeableFamily P E) :
    IsEVar (fun ω ↦ F fun i ↦ E i ω) S :=
  (isExchangeableEMerging_iff_isEVar_mergingNull.1 hF).comp_isEVar hS hE fun P hP ↦
    have := hS P hP
    (hexch P hP).map_mem_exchangeableLaws fun i ↦ (hE i).measurable.aemeasurable

end Definition

/-! ### The characterization by the symmetrization -/

section Characterization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The merging null of all the joint laws of e-values contains the symmetrization of each of its
members under the permutations of the coordinates: the coordinate means of the symmetrization are
averages of those of the member. -/
private lemma symmetrization_mem_mergingNull_univ {μ : Measure (ι → ℝ≥0∞)}
    (hμ : μ ∈ mergingNull Set.univ) :
    symmetrization (Equiv.Perm ι)ᵈᵐᵃ μ ∈ mergingNull Set.univ := by
  obtain ⟨-, hprob, hmean⟩ := mem_mergingNull.1 hμ
  refine mem_mergingNull.2 ⟨Set.mem_univ _, inferInstance, fun i ↦ ?_⟩
  rw [lintegral_symmetrization (measurable_pi_apply i)]
  simp_rw [Fintype.sum_domMulAct, DomMulAct.mk_smul, Equiv.Perm.smul_def, Fintype.card_domMulAct]
  calc ∫⁻ e, (∑ σ : Equiv.Perm ι, e (σ i)) / Fintype.card (Equiv.Perm ι) ∂μ
      = (∑ σ : Equiv.Perm ι, ∫⁻ e, e (σ i) ∂μ) / Fintype.card (Equiv.Perm ι) := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const _ (Finset.measurable_sum _ fun σ _ ↦ measurable_pi_apply _),
          lintegral_finsetSum _ fun σ _ ↦ measurable_pi_apply _]
    _ ≤ (∑ _σ : Equiv.Perm ι, (1 : ℝ≥0∞)) / Fintype.card (Equiv.Perm ι) := by
        gcongr with σ
        exact hmean (σ i)
    _ = 1 := by simp [ENNReal.div_self]

omit [Fintype ι] [DecidableEq ι] in
/-- The merging null of the exchangeable laws consists of the members of the merging null of all
the joint laws of e-values that are invariant under the permutations of the coordinates. -/
private lemma mergingNull_exchangeableLaws :
    mergingNull (exchangeableLaws : Set (Measure (ι → ℝ≥0∞))) =
      mergingNull Set.univ ∩ {μ | SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → ℝ≥0∞) μ} := by
  ext μ
  simp only [mem_mergingNull, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq,
    mem_exchangeableLaws_iff_smulInvariantMeasure]
  tauto

/-- **Merging exchangeable e-values is merging arbitrary e-values after symmetrization**: a
function of finitely many e-values is a merging function for exchangeable e-values exactly when it
is measurable and its symmetrization, the average `e ↦ (∑ σ, F (e ∘ σ)) / #(Equiv.Perm ι)` of `F`
over the orderings of its arguments, is an e-merging function. -/
theorem isExchangeableEMerging_iff_isEMerging_sum_perm_div {F : (ι → ℝ≥0∞) → ℝ≥0∞} :
    IsExchangeableEMerging F ↔ Measurable F ∧
      IsEMerging fun e ↦ (∑ σ : Equiv.Perm ι, F fun i ↦ e (σ i)) / Fintype.card (Equiv.Perm ι) := by
  have h (hF : Measurable F) := isEVar_inter_smulInvariantMeasure_iff
    (G := (Equiv.Perm ι)ᵈᵐᵃ) (fun μ hμ ↦ symmetrization_mem_mergingNull_univ hμ) hF
  simp_rw [Fintype.sum_domMulAct, DomMulAct.mk_smul, Equiv.Perm.smul_def,
    Fintype.card_domMulAct] at h
  rw [isExchangeableEMerging_iff_isEVar_mergingNull, isEMerging_iff_isEVar_mergingNull,
    mergingNull_exchangeableLaws]
  exact ⟨fun hF ↦ ⟨hF.measurable, (h hF.measurable).1 hF⟩, fun ⟨hF, hA⟩ ↦ (h hF).2 hA⟩

/-- The symmetrization of a function of finitely many e-values is measurable. -/
private lemma measurable_sum_perm_div {F : (ι → ℝ≥0∞) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun e : ι → ℝ≥0∞ ↦
      (∑ σ : Equiv.Perm ι, F fun i ↦ e (σ i)) / (Fintype.card (Equiv.Perm ι) : ℝ≥0∞) :=
  (Finset.measurable_sum _ fun σ _ ↦ hF.comp (by fun_prop)).div_const _

/-- The symmetrization of a measurable function of finitely many e-values, which is symmetric, is an
e-merging function exactly when it is at most `λ + (1 - λ) * mean` at the points with finite
coordinates, for some `λ ≤ 1` [VW21, Theorem 3.2]. -/
private lemma isEMerging_sum_perm_div_iff {F : (ι → ℝ≥0∞) → ℝ≥0∞} (hF : Measurable F) :
    (IsEMerging fun e ↦
        (∑ σ : Equiv.Perm ι, F fun i ↦ e (σ i)) / (Fintype.card (Equiv.Perm ι) : ℝ≥0∞)) ↔
      ∃ lam ≤ (1 : ℝ≥0), ∀ e : ι → ℝ≥0,
        (∑ σ : Equiv.Perm ι, F fun i ↦ e (σ i)) / (Fintype.card (Equiv.Perm ι) : ℝ≥0∞) ≤
          lam + (1 - lam) * ((∑ i, (e i : ℝ≥0∞)) / (Fintype.card ι : ℝ≥0∞)) := by
  rw [isEMerging_iff_of_symmetric fun τ e ↦ congrArg (· / (Fintype.card (Equiv.Perm ι) : ℝ≥0∞))
    (Fintype.sum_equiv (Equiv.mulLeft τ) (fun σ ↦ F fun i ↦ (e (τ (σ i)) : ℝ≥0∞))
      (fun σ ↦ F fun i ↦ (e (σ i) : ℝ≥0∞)) fun _ ↦ rfl)]
  exact and_iff_right (measurable_sum_perm_div hF)

/-- The symmetrization of a merging function for exchangeable e-values is at most
`(1 - l) + l * mean` at every point with finite coordinates, for some `l ≤ 1`
[EVR26, Note 09]. -/
theorem IsExchangeableEMerging.exists_sum_perm_div_le {F : (ι → ℝ≥0∞) → ℝ≥0∞}
    (hF : IsExchangeableEMerging F) :
    ∃ l : ℝ≥0∞, l ≤ 1 ∧ ∀ e : ι → ℝ≥0,
      (∑ σ : Equiv.Perm ι, F fun i ↦ e (σ i)) / (Fintype.card (Equiv.Perm ι) : ℝ≥0∞) ≤
        (1 - l) + l * ((∑ i, (e i : ℝ≥0∞)) / (Fintype.card ι : ℝ≥0∞)) := by
  -- the characterization of the symmetric e-merging functions [VW21, Theorem 3.2], applied to
  -- the symmetrization, with `l = 1 - λ`
  obtain ⟨lam, hlam, hle⟩ := (isEMerging_sum_perm_div_iff hF.measurable).1
    (isExchangeableEMerging_iff_isEMerging_sum_perm_div.1 hF).2
  refine ⟨((1 - lam : ℝ≥0) : ℝ≥0∞), ENNReal.coe_le_one_iff.2 tsub_le_self, fun e ↦ ?_⟩
  rw [ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.coe_le_one_iff.2 hlam)]
  exact hle e

/-- A measurable function whose symmetrization is at most `(1 - l) + l * mean` at every point
with finite coordinates, for some `l ≤ 1`, is a merging function for exchangeable e-values
[EVR26, Note 09]. -/
theorem isExchangeableEMerging_of_sum_perm_div_le {F : (ι → ℝ≥0∞) → ℝ≥0∞}
    (hF : Measurable F) {l : ℝ≥0∞} (hl : l ≤ 1)
    (h : ∀ e : ι → ℝ≥0,
      (∑ σ : Equiv.Perm ι, F fun i ↦ e (σ i)) / (Fintype.card (Equiv.Perm ι) : ℝ≥0∞) ≤
        (1 - l) + l * ((∑ i, (e i : ℝ≥0∞)) / (Fintype.card ι : ℝ≥0∞))) :
    IsExchangeableEMerging F := by
  -- with `λ = 1 - l`, the bound is that of [VW21, Theorem 3.2] for the symmetrization
  have hlam : (((1 - l).toNNReal : ℝ≥0) : ℝ≥0∞) = 1 - l :=
    ENNReal.coe_toNNReal (ENNReal.sub_ne_top ENNReal.one_ne_top)
  refine isExchangeableEMerging_iff_isEMerging_sum_perm_div.2 ⟨hF,
    (isEMerging_sum_perm_div_iff hF).2 ⟨(1 - l).toNNReal, ?_, fun e ↦ ?_⟩⟩
  · rw [← ENNReal.coe_le_coe, hlam, ENNReal.coe_one]
    exact tsub_le_self
  · rw [hlam, ENNReal.sub_sub_cancel ENNReal.one_ne_top hl]
    exact h e

/-- **The merging functions for exchangeable e-values** [EVR26, Note 09]: a function of finitely
many e-values is one exactly when it is measurable and, for some `l ≤ 1`, its symmetrization is at
most `(1 - l) + l * mean` at every point with finite coordinates. -/
theorem isExchangeableEMerging_iff (F : (ι → ℝ≥0∞) → ℝ≥0∞) :
    IsExchangeableEMerging F ↔ Measurable F ∧ ∃ l : ℝ≥0∞, l ≤ 1 ∧ ∀ e : ι → ℝ≥0,
      (∑ σ : Equiv.Perm ι, F fun i ↦ e (σ i)) / (Fintype.card (Equiv.Perm ι) : ℝ≥0∞) ≤
        (1 - l) + l * ((∑ i, (e i : ℝ≥0∞)) / (Fintype.card ι : ℝ≥0∞)) :=
  ⟨fun hF ↦ ⟨hF.measurable, hF.exists_sum_perm_div_le⟩,
    fun ⟨hF, _, hl, h⟩ ↦ isExchangeableEMerging_of_sum_perm_div_le hF hl h⟩

end Characterization

/-! ### The exchangeable Markov inequality -/

variable {K : ℕ}

/-- Some running mean of the `K` e-values `e` reaches `β`: for some `k`, the mean of the first
`k + 1` e-values is at least `β`. -/
def RunningMeanReaches (β : ℝ≥0∞) (e : Fin K → ℝ≥0∞) : Prop :=
  ∃ k : Fin K, β * ((k : ℕ) + 1 : ℕ) ≤ ∑ j ∈ Finset.Iic k, e j

/-- Unfolding `RunningMeanReaches`. -/
theorem runningMeanReaches_iff {β : ℝ≥0∞} {e : Fin K → ℝ≥0∞} :
    RunningMeanReaches β e ↔ ∃ k : Fin K, β * ((k : ℕ) + 1 : ℕ) ≤ ∑ j ∈ Finset.Iic k, e j :=
  Iff.rfl

/-- Whether some running mean reaches `β` is decided by the order on `ℝ≥0∞`. -/
noncomputable instance (β : ℝ≥0∞) : DecidablePred (RunningMeanReaches (K := K) β) :=
  fun _ ↦ decidable_of_iff _ runningMeanReaches_iff.symm

/-- The set of e-values some running mean of which reaches `β` is measurable. -/
@[measurability]
theorem measurableSet_runningMeanReaches (β : ℝ≥0∞) :
    MeasurableSet {e : Fin K → ℝ≥0∞ | RunningMeanReaches β e} := by
  simp_rw [runningMeanReaches_iff, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_le measurable_const
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

/-- If some running mean of `e` reaches `β`, so does some running mean of every larger `e'`. -/
theorem RunningMeanReaches.mono {β : ℝ≥0∞} {e e' : Fin K → ℝ≥0∞} (h : RunningMeanReaches β e)
    (hle : e ≤ e') : RunningMeanReaches β e' :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.trans (Finset.sum_le_sum fun j _ ↦ hle j)⟩

/-- The function `β * 𝟙{some running mean reaches β}` of `K` e-values [RM26]: its value is `β`
when, for some `k`, the mean of the first `k + 1` e-values is at least `β`, and `0` otherwise. -/
noncomputable def runningMeanTest (β : ℝ≥0∞) (e : Fin K → ℝ≥0∞) : ℝ≥0∞ :=
  Set.indicator {e : Fin K → ℝ≥0∞ | RunningMeanReaches β e} (fun _ ↦ β) e

/-- The value of `β * 𝟙{some running mean reaches β}`. -/
theorem runningMeanTest_apply (β : ℝ≥0∞) (e : Fin K → ℝ≥0∞) :
    runningMeanTest β e = if RunningMeanReaches β e then β else 0 := by
  simp only [runningMeanTest, Set.indicator_apply, Set.mem_ofPred_eq]

/-- `β * 𝟙{some running mean reaches β}` is `β` when some running mean reaches `β`. -/
theorem runningMeanTest_of_runningMeanReaches {β : ℝ≥0∞} {e : Fin K → ℝ≥0∞}
    (h : RunningMeanReaches β e) : runningMeanTest β e = β :=
  Set.indicator_of_mem h _

/-- `β * 𝟙{some running mean reaches β}` is `0` when no running mean reaches `β`. -/
theorem runningMeanTest_of_not_runningMeanReaches {β : ℝ≥0∞} {e : Fin K → ℝ≥0∞}
    (h : ¬ RunningMeanReaches β e) : runningMeanTest β e = 0 :=
  Set.indicator_of_notMem h _

/-- With no e-values, `β * 𝟙{some running mean reaches β}` is `0`. -/
theorem runningMeanTest_of_isEmpty [IsEmpty (Fin K)] (β : ℝ≥0∞) : runningMeanTest (K := K) β = 0 :=
  funext fun _ ↦ runningMeanTest_of_not_runningMeanReaches fun ⟨k, _⟩ ↦ isEmptyElim k

/-- The function `β * 𝟙{some running mean reaches β}` is measurable. -/
@[fun_prop]
theorem measurable_runningMeanTest (β : ℝ≥0∞) : Measurable (runningMeanTest (K := K) β) :=
  measurable_const.indicator (measurableSet_runningMeanReaches β)

/-- The function `β * 𝟙{some running mean reaches β}` is monotone. -/
theorem monotone_runningMeanTest (β : ℝ≥0∞) : Monotone (runningMeanTest (K := K) β) := by
  intro e e' h
  simp only [runningMeanTest_apply]
  split_ifs with he he'
  · exact le_rfl
  · exact absurd (he.mono h) he'
  · exact zero_le
  · exact le_rfl

open Finset in
/-- If every ordering `σ ∈ B` has a mean of its first `k + 1` coordinates at least `β`, and `B` is
invariant under the swaps of `0` with the indices of that prefix, then
`β * #B ≤ ∑ σ ∈ B, e (σ 0)`: by the invariance, the first coordinate has the same sum over `B` as
every coordinate of the prefix. -/
private lemma mul_card_le_sum_apply_zero_of_swap_mem [NeZero K] {β : ℝ≥0∞} {e : Fin K → ℝ≥0∞}
    {k : Fin K} {B : Finset (Equiv.Perm (Fin K))}
    (hswap : ∀ i ≤ k, ∀ σ ∈ B, σ * Equiv.swap 0 i ∈ B)
    (hB : ∀ σ ∈ B, β * ((k : ℕ) + 1 : ℕ) ≤ ∑ j ∈ Iic k, e (σ j)) :
    β * #B ≤ ∑ σ ∈ B, e (σ 0) := by
  have hsym : ∀ i ∈ Iic k, ∑ σ ∈ B, e (σ i) = ∑ σ ∈ B, e (σ 0) := by
    intro i hi
    rw [mem_Iic] at hi
    exact sum_nbij' (· * Equiv.swap 0 i) (· * Equiv.swap 0 i) (hswap i hi) (hswap i hi)
      (fun σ _ ↦ by simp) (fun σ _ ↦ by simp) (fun σ _ ↦ by simp)
  refine (ENNReal.mul_le_mul_iff_right (a := (((k : ℕ) + 1 : ℕ) : ℝ≥0∞)) (by simp)
    (by simp)).mp ?_
  calc (((k : ℕ) + 1 : ℕ) : ℝ≥0∞) * (β * #B)
      = ∑ σ ∈ B, β * ((k : ℕ) + 1 : ℕ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ σ ∈ B, ∑ j ∈ Iic k, e (σ j) := sum_le_sum hB
    _ = ∑ j ∈ Iic k, ∑ σ ∈ B, e (σ j) := sum_comm
    _ = ∑ j ∈ Iic k, ∑ σ ∈ B, e (σ 0) := sum_congr rfl hsym
    _ = (((k : ℕ) + 1 : ℕ) : ℝ≥0∞) * ∑ σ ∈ B, e (σ 0) := by
      rw [sum_const, Fin.card_Iic, nsmul_eq_mul]

open Finset in
/-- The orbit form of the exchangeable Markov inequality: if `A` is the set of orderings `σ` of
`e` for which some running mean reaches `β`, then `β * #A ≤ ∑ σ ∈ A, e (σ 0)`. The proof splits
`A` according to the last prefix whose mean reaches `β`; that event is invariant under the
permutations of the prefix, so on it the first coordinate has the same sum as the prefix mean. -/
private lemma mul_card_le_sum_apply_zero_of_runningMean [NeZero K] (β : ℝ≥0∞)
    (e : Fin K → ℝ≥0∞) :
    β * #{σ : Equiv.Perm (Fin K) | RunningMeanReaches β fun j ↦ e (σ j)} ≤
      ∑ σ : Equiv.Perm (Fin K) with RunningMeanReaches β fun j ↦ e (σ j), e (σ 0) := by
  classical
  let P : Fin K → Equiv.Perm (Fin K) → Prop := fun k σ ↦
    β * ((k : ℕ) + 1 : ℕ) ≤ ∑ j ∈ Iic k, e (σ j)
  -- `B k` is the set of orderings for which `k` is the last prefix whose mean reaches `β`
  let B : Fin K → Finset (Equiv.Perm (Fin K)) := fun k ↦ {σ | P k σ ∧ ∀ j, k < j → ¬ P j σ}
  have hunion : ({σ | RunningMeanReaches β fun j ↦ e (σ j)} : Finset (Equiv.Perm (Fin K))) =
      univ.biUnion B := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, B, runningMeanReaches_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩⟩
    have hne : ({j | P j σ} : Finset (Fin K)).Nonempty := ⟨k, by simpa [P] using hk⟩
    refine ⟨_, (mem_filter.mp (max'_mem _ hne)).2, fun j hj hPj ↦ ?_⟩
    exact absurd (le_max' _ j (by simpa using hPj)) (not_le.mpr hj)
  have hdisj : ((univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint B := by
    intro k _ k' _ hkk'
    refine disjoint_left.mpr fun σ hσ hσ' ↦ ?_
    simp only [mem_filter, mem_univ, true_and, B] at hσ hσ'
    rcases lt_or_gt_of_ne hkk' with h | h
    · exact hσ.2 k' h hσ'.1
    · exact hσ'.2 k h hσ.1
  -- the event that `k` is the last prefix whose mean reaches `β` is invariant under the swaps
  -- of `0` with an index of the prefix
  have hswap : ∀ k i : Fin K, i ≤ k → ∀ σ ∈ B k, σ * Equiv.swap 0 i ∈ B k := by
    intro k i hi σ hσ
    have hP : ∀ j, k ≤ j → (P j (σ * Equiv.swap 0 i) ↔ P j σ) := fun j hj ↦ by
      simp only [P, Equiv.Perm.mul_apply, Equiv.Perm.sum_comp_swap (mem_Iic.2 (Fin.zero_le j))
        (mem_Iic.2 (hi.trans hj)) fun l ↦ e (σ l)]
    simp only [mem_filter, mem_univ, true_and, B] at hσ ⊢
    exact ⟨(hP k le_rfl).2 hσ.1, fun j hj ↦ by rw [hP j hj.le]; exact hσ.2 j hj⟩
  rw [hunion, card_biUnion hdisj, sum_biUnion hdisj, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun k _ ↦ mul_card_le_sum_apply_zero_of_swap_mem (hswap k)
    fun σ hσ ↦ (mem_filter.mp hσ).2.1

open Finset in
/-- The symmetrization of `max (runningMeanTest β) (min_k e_k)` at `e` is at most the mean of
`e`, in the form `∑ σ, G (fun i ↦ e (σ i)) ≤ ∑ σ, e (σ 0)`. -/
private lemma sum_perm_max_runningMeanTest_iInf_le [NeZero K] (β : ℝ≥0∞) (e : Fin K → ℝ≥0∞) :
    ∑ σ : Equiv.Perm (Fin K), max (runningMeanTest β fun i ↦ e (σ i)) (⨅ k, e (σ k)) ≤
      ∑ σ : Equiv.Perm (Fin K), e (σ 0) := by
  classical
  have hc : ∀ σ : Equiv.Perm (Fin K), ⨅ k, e (σ k) = ⨅ k, e k := fun σ ↦ Equiv.iInf_comp σ
  simp_rw [hc]
  rw [← sum_filter_add_sum_filter_not univ fun σ ↦ RunningMeanReaches β fun j ↦ e (σ j),
    ← sum_filter_add_sum_filter_not univ (fun σ ↦ RunningMeanReaches β fun j ↦ e (σ j))
      fun σ : Equiv.Perm (Fin K) ↦ e (σ 0)]
  refine add_le_add ?_ (sum_le_sum fun σ hσ ↦ ?_)
  · rw [sum_congr rfl fun σ hσ ↦ by
      rw [runningMeanTest_of_runningMeanReaches (mem_filter.mp hσ).2], sum_const, nsmul_eq_mul]
    rcases le_total β (⨅ k, e k) with h | h
    · rw [max_eq_right h, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun σ _ ↦ iInf_le _ _
    · rw [max_eq_left h, mul_comm]
      exact mul_card_le_sum_apply_zero_of_runningMean β e
  · rw [runningMeanTest_of_not_runningMeanReaches (mem_filter.mp hσ).2, max_eq_right zero_le]
    exact iInf_le _ _

/-- The maximum of `β * 𝟙{some running mean reaches β}` and the smallest e-value is a merging
function for exchangeable e-values [EVR26, Note 09]. -/
theorem isExchangeableEMerging_max_runningMeanTest_iInf [NeZero K] (β : ℝ≥0∞) :
    IsExchangeableEMerging fun e : Fin K → ℝ≥0∞ ↦ max (runningMeanTest β e) (⨅ k, e k) := by
  refine isExchangeableEMerging_of_sum_perm_div_le ((measurable_runningMeanTest β).max
    (Measurable.iInf fun k ↦ measurable_pi_apply k)) le_rfl fun e ↦ ?_
  have h := ENNReal.sum_perm_apply_div_card (fun i ↦ (e i : ℝ≥0∞)) 0
  rw [tsub_self, zero_add, one_mul, ← h]
  exact ENNReal.div_le_div_right
    (sum_perm_max_runningMeanTest_iInf_le β fun i ↦ (e i : ℝ≥0∞)) _

/-- **The exchangeable Markov inequality** [RM26]: for every number `K` of e-values and every
level `β`, the function `β * 𝟙{some running mean reaches β}` is a merging function for
exchangeable e-values. -/
theorem isExchangeableEMerging_runningMeanTest (β : ℝ≥0∞) :
    IsExchangeableEMerging (runningMeanTest (K := K) β) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [runningMeanTest_of_isEmpty]
    exact isExchangeableEMerging_const zero_le
  · have : NeZero K := ⟨hK.ne'⟩
    exact (isExchangeableEMerging_max_runningMeanTest_iInf β).of_le (measurable_runningMeanTest β)
      fun e ↦ le_max_left _ _

/-- **The function of the exchangeable Markov inequality is not admissible**: for every number
`K` of e-values and every level `β`, there is a monotone merging function for exchangeable
e-values that is at least `β * 𝟙{some running mean reaches β}` and differs from it. This answers
the question of [Wan25, Section 4 (d)], which is asked for `K ≥ 2` and `1 < β < ∞`
[EVR26, Note 09]. For `K ≥ 1` the function is the maximum with the smallest e-value. -/
theorem exists_isExchangeableEMerging_monotone_runningMeanTest_lt (β : ℝ≥0∞) :
    ∃ G : (Fin K → ℝ≥0∞) → ℝ≥0∞, IsExchangeableEMerging G ∧ Monotone G ∧
      runningMeanTest β < G := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨fun _ ↦ 1, isExchangeableEMerging_const le_rfl, monotone_const,
      lt_of_le_of_ne (fun e ↦ by simp [runningMeanTest_of_isEmpty]) fun h ↦ ?_⟩
    simpa [runningMeanTest_of_isEmpty] using congr_fun h 0
  have : NeZero K := ⟨hK.ne'⟩
  refine ⟨fun e ↦ max (runningMeanTest β e) (⨅ k, e k),
    isExchangeableEMerging_max_runningMeanTest_iInf β, fun e e' h ↦ ?_,
    lt_of_le_of_ne (fun e ↦ le_max_left _ _) fun h ↦ ?_⟩
  · exact max_le_max (monotone_runningMeanTest β h) (iInf_mono fun k ↦ h k)
  · -- at a constant vector `x` with `0 < x < ∞` and `x ≠ β`, the two functions differ
    obtain ⟨x, hx₀, hx_top, hxβ⟩ : ∃ x : ℝ≥0∞, x ≠ 0 ∧ x ≠ ⊤ ∧ x ≠ β := by
      by_cases hβ : β = 1
      · exact ⟨2, by simp, by simp, by rw [hβ]; norm_num⟩
      · exact ⟨1, one_ne_zero, ENNReal.one_ne_top, Ne.symm hβ⟩
    have hx : x ≤ runningMeanTest β fun _ ↦ x :=
      calc x = ⨅ _ : Fin K, x := iInf_const.symm
        _ ≤ max (runningMeanTest β fun _ ↦ x) (⨅ _ : Fin K, x) := le_max_right _ _
        _ = runningMeanTest β fun _ ↦ x := (congr_fun h fun _ ↦ x).symm
    rw [runningMeanTest_apply] at hx
    split_ifs at hx with hmem
    · obtain ⟨k, hk⟩ := runningMeanReaches_iff.1 hmem
      rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_comm β] at hk
      exact hxβ (le_antisymm hx ((ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp hk))
    · exact hx₀ (nonpos_iff_eq_zero.mp hx)

end ProbabilityTheory
