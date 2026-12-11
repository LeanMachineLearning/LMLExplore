/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Simplex
public import LMLExplore.EValues.BipolarRate.Basic
import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.Data.EReal.Inv
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.EReal.Operations

/-!
# The value and the rate of designs with several sources

Finitely many sources `a : α` produce observations in a common measurable space `𝓧`. An instance
is a family `μ : α → Measure 𝓧` of laws, one for each source, and a set of instances is any
`Λ : Set (α → Measure 𝓧)`: products of models of the sources and structured models are both
covered. A design `n : α → ℕ` observes the source `a` exactly `n a` times, with no adaptivity. Its
observations form a table indexed by the entries `⟨a, i⟩` with `i < n a`, a point of
`(Σ a, Fin (n a)) → 𝓧`, whose law under the instance `μ` is the product `designLaw μ n`.

The value `designValue μ Λ n` of the design `n` is the largest expected logarithm under `μ` of an
e-variable of its table for the instances of `Λ`, and the rate `designRate μ Λ` of the designs is
the supremum of the values per observation, `D* = ⨆ n, designValue μ Λ n / ∑ a, n a`. These are
the constants of the Wald inequality with a design, which bounds the expected logarithm of an
e-variable at a stopping time of an algorithm that chooses adaptively which source to observe
[EVR26, Note 41]: adaptive sampling does not beat the best fixed design. With one source, the
rate of the designs is the bipolar rate of `ProbabilityTheory.bipolarRate`.

## Main definitions

* `ProbabilityTheory.designLaw μ n`: the law of the table of the design `n` under the instance
  `μ`, the product of `n a` copies of `μ a` for every source `a`.
* `ProbabilityTheory.designEntryEquiv n`: an enumeration of the `∑ a, n a` entries of the table of
  the design `n`.
* `ProbabilityTheory.designValue μ Λ n`: the value of the design `n`, the largest e-power under
  `designLaw μ n` of the null `{designLaw ν n | ν ∈ Λ}`.
* `ProbabilityTheory.designRate μ Λ`: the rate of the designs,
  `⨆ n, designValue μ Λ n / ∑ a, n a`.
* `ProbabilityTheory.weightedKLInf μ Λ x`: the weighted smallest relative entropy
  `Ψ_x(μ) = ⨅ ν ∈ Λ, ∑ a, x a * klDiv (μ a) (ν a)`, for weights `x : α → ℝ≥0`.

* `ProbabilityTheory.designBlockEquiv r m`: `m` tables of the design `r`, as one table of the
  design `m • r`.

## Main statements

* `ProbabilityTheory.measurePreserving_designLaw_row`: the row of a source `a` in the table of a
  design `n` has the law of `n a` independent observations of `μ a`.
* `ProbabilityTheory.designValue_mono`: the value of a design is monotone in the design.
* `ProbabilityTheory.designRate_empty`: against no instance, the rate of the designs of a nonempty
  family of sources with probability measures `μ a` is `⊤`.
* `ProbabilityTheory.exists_lt_designRate_one_lt_mul`: for `b > 1 / D*`, there is a real `D` with
  `0 ≤ D < D*` and `1 < D b`.
* `ProbabilityTheory.klDiv_designLaw`: the relative entropy between the tables of a design is
  `∑ a, n a * klDiv (μ a) (ν a)`.
* `ProbabilityTheory.klIntegral_designLaw`: the divergence between the tables of a design under an
  instance of probability measures and an instance of finite measures is
  `∑ a, n a * klIntegral (μ a) (ν a)`.
* `ProbabilityTheory.designValue_le_weightedKLInf`: the entropy bound
  `designValue μ Λ n ≤ Ψ_n(μ) = ⨅ ν ∈ Λ, ∑ a, n a * klDiv (μ a) (ν a)`.
* `ProbabilityTheory.designRate_le_iSup_iInf_of_forall_designValue_le`: if the value of every
  design `n ≠ 0` is at most `⨅ s ∈ S, ∑ a, n a * k s a`, the rate of the designs is at most
  `⨆ w, ⨅ s ∈ S, ∑ a, w a * k s a` over the probability vectors `w`.
* `ProbabilityTheory.mul_weightedKLInf_le_of_forall_mul_le`: `t * Ψ_x(κ) ≤ Ψ_y(κ)` when
  `t * x ≤ y`; `ProbabilityTheory.mul_iInf_weightedKLInf_le_of_forall_mul_le`: the same for the
  cost `⨅ κ ∈ V, Ψ_x(κ)` of a set `V` of instances.
* `ProbabilityTheory.iSup_weightedKLInf_le_iSup_rat`: the supremum of `Ψ_w(κ)` over the simplex
  is its supremum over the allocations with rational coordinates.
* `ProbabilityTheory.designRate_le_iSup_weightedKLInf`: the entropy bound on the rate,
  `designRate μ Λ ≤ ⨆ w, Ψ_w(μ)` over the probability vectors `w`.
* `ProbabilityTheory.measurePreserving_designBlockEquiv`: `m` independent tables of the design `r`
  have the law of the table of the design `m • r`.
* `ProbabilityTheory.maxLogGrowth_designLaw`: `m` independent tables of the design `r` are the
  table of the design `m • r`, so the value of `m • r` is the largest expected logarithm of an
  `m`-sample e-variable for the i.i.d. null of the laws `designLaw ν r`, `ν ∈ Λ`.
* `ProbabilityTheory.designRate_eq_iSup_bipolarRate`: the rate of the designs is the supremum,
  over the designs `r`, of the bipolar rate of the tables of `r` per observation.
* `ProbabilityTheory.designRate_eq_iSup_iInf_of_bipolarRate_designLaw_eq`: if the bipolar rates
  of the tables of the designs `r ≠ 0` are `⨅ s ∈ S, ∑ a, r a * k s a` for a family of costs,
  the rate of the designs is `⨆ w, ⨅ s ∈ S, ∑ a, w a * k s a`.
* `ProbabilityTheory.designRate_unique`: with one source, the rate of the designs is the bipolar
  rate of the law of the source against the laws of the source in `Λ`.
* `ProbabilityTheory.designValue_eq_maxLogGrowth_of_forall_ne`: if the instances of `Λ` differ
  from `μ` at the source `a` only, the value of a design `n` is the largest expected logarithm of
  an e-variable of `n a` observations of the source `a`, against the laws of `a` in `Λ`; the
  other observations carry no evidence.
* `ProbabilityTheory.designRate_eq_bipolarRate_of_forall_ne`: in the same setting, the rate of the
  designs is the bipolar rate of `μ a` against the laws of the source `a` in `Λ`.

## Implementation notes

The definitions and proofs are adapted from the draft `notes/lean-wip/SeveralArmsAux.lean` of the
paper project `RemyDegenne/evalues_research`, changed to `maxEPower` and `maxLogGrowth`. The rate
of the designs from the bipolar rates of the tables
(`ProbabilityTheory.designRate_eq_iSup_iInf_of_bipolarRate_designLaw_eq`) is adapted from
`EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) of the same project, and so is
the additivity of `klIntegral` between the tables (`ProbabilityTheory.klIntegral_designLaw`), here
derived from the tensorization `ProbabilityTheory.klIntegral_pi`. The weighted smallest relative
entropy `ProbabilityTheory.weightedKLInf` is adapted from
`EValuesResearch/Results/DesignTestFunctions.lean` (same commit).

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 41,
  `results/41-several-arms-bipolar-rate.md`, Sections 1, 2, 5 and 7; Note 55, *Classes that are
  not dominated: attaining the rate and `D*` with one procedure*, Section 2.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [Fintype α] {m𝓧 : MeasurableSpace 𝓧} {μ ν : α → Measure 𝓧}
  {Λ Λ' : Set (α → Measure 𝓧)} {n n' : α → ℕ}

/-! ### The table of a design -/

/-- The law of the table of the design `n` under the instance `μ`: the source `a` is observed
`n a` times, and the observations are independent, those of the source `a` with law `μ a`. The
table is indexed by the entries `⟨a, i⟩` with `i < n a`. -/
noncomputable def designLaw (μ : α → Measure 𝓧) (n : α → ℕ) :
    Measure ((Σ a, Fin (n a)) → 𝓧) :=
  Measure.pi fun p ↦ μ p.1

lemma designLaw_def (μ : α → Measure 𝓧) (n : α → ℕ) :
    designLaw μ n = Measure.pi fun p : Σ a, Fin (n a) ↦ μ p.1 :=
  (rfl)

instance [∀ a, IsProbabilityMeasure (μ a)] : IsProbabilityMeasure (designLaw μ n) := by
  rw [designLaw_def]
  infer_instance

/-- An enumeration of the entries of the table of the design `n`: the entry `p` is the
`designEntryEquiv n p`-th of the `∑ a, n a` entries. -/
noncomputable def designEntryEquiv (n : α → ℕ) : (Σ a, Fin (n a)) ≃ Fin (∑ a, n a) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The table of a design under an instance of measures of mass at most `1` has mass at most
`1`. -/
lemma designLaw_univ_le_one (hν : ∀ a, ν a Set.univ ≤ 1) (n : α → ℕ) :
    designLaw ν n Set.univ ≤ 1 := by
  have (a : α) : IsFiniteMeasure (ν a) := ⟨(hν a).trans_lt ENNReal.one_lt_top⟩
  rw [designLaw_def, Measure.pi_univ]
  exact Finset.prod_le_one fun p _ ↦ hν p.1

/-- The table of the empty design is a point mass. -/
lemma designLaw_zero (ν : α → Measure 𝓧) :
    designLaw ν 0 = Measure.dirac fun p : Σ a, Fin ((0 : α → ℕ) a) ↦ p.2.elim0 := by
  have : IsEmpty (Σ a, Fin ((0 : α → ℕ) a)) := ⟨fun p ↦ p.2.elim0⟩
  rw [designLaw_def]
  exact Measure.pi_of_empty _ _

/-- The first `n a` observations of each source `a`, read in the table of a larger design `n'`,
form the table of the design `n`. -/
lemma map_designLaw_comp_sigmaMap [∀ a, IsProbabilityMeasure (ν a)] (h : n ≤ n') :
    (designLaw ν n').map (fun y : (Σ a, Fin (n' a)) → 𝓧 ↦
        y ∘ Sigma.map id fun a : α ↦ (Fin.castLE (h a) : Fin (n a) → Fin (n' a))) =
      designLaw ν n := by
  rw [designLaw_def, designLaw_def, ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (Function.injective_id.sigma_map fun a ↦ Fin.castLE_injective (h a))

/-- The row of the source `a` of the table of a design `n` has the law of `n a` independent
observations of `μ a`. -/
lemma measurePreserving_designLaw_row (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (n : α → ℕ) (a : α) :
    MeasurePreserving (fun y : (Σ a, Fin (n a)) → 𝓧 ↦ fun i : Fin (n a) ↦ y ⟨a, i⟩)
      (designLaw μ n) (Measure.pi fun _ : Fin (n a) ↦ μ a) := by
  refine ⟨by fun_prop, ?_⟩
  rw [designLaw_def, ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj sigma_mk_injective

/-! ### The value of a design -/

/-- The value of the design `n` for the instance `μ` against the set of instances `Λ`: the largest
expected logarithm `∫ᵉ y, log (X y) ∂(designLaw μ n)` of a function `X` of the table of `n` that
is an e-variable for the laws `designLaw ν n` of that table under the instances `ν` of `Λ`
[DS26, Definition 6.1]. -/
noncomputable def designValue (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) (n : α → ℕ) :
    EReal :=
  maxEPower (designLaw μ n) ((fun ν ↦ designLaw ν n) '' Λ)

/-- The rate of the designs for the instance `μ` against the set of instances `Λ`: the supremum
over the designs `n` of the value of `n` per observation, `designValue μ Λ n / ∑ a, n a`
[DS26, Definition 6.1]. The empty design contributes `0`, since division by `0` in `EReal`
gives `0`. -/
noncomputable def designRate (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) : EReal :=
  ⨆ n : α → ℕ, designValue μ Λ n / ((∑ a, n a : ℕ) : EReal)

lemma designValue_def (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) (n : α → ℕ) :
    designValue μ Λ n = maxEPower (designLaw μ n) ((fun ν ↦ designLaw ν n) '' Λ) :=
  (rfl)

lemma designRate_def (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) :
    designRate μ Λ = ⨆ n : α → ℕ, designValue μ Λ n / ((∑ a, n a : ℕ) : EReal) :=
  (rfl)

/-- The value of a design against instances of measures of mass at most `1` is nonnegative, as
the constant `1` is an e-variable. -/
lemma designValue_nonneg (μ : α → Measure 𝓧) (hΛ : ∀ ν ∈ Λ, ∀ a, ν a Set.univ ≤ 1)
    (n : α → ℕ) : 0 ≤ designValue μ Λ n :=
  maxEPower_nonneg _ fun _ ⟨ν, hν, h⟩ ↦ h ▸ designLaw_univ_le_one (hΛ ν hν) n

/-- The value of a design is antitone in the set of instances. -/
@[gcongr]
lemma designValue_anti (h : Λ ⊆ Λ') : designValue μ Λ' n ≤ designValue μ Λ n :=
  maxEPower_anti (Set.image_mono h)

/-- The value of a design is monotone in the design: an e-variable of the table of a design is an
e-variable of the table of every larger design, which contains it. -/
lemma designValue_mono [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (h : n ≤ n') :
    designValue μ Λ n ≤ designValue μ Λ n' := by
  rw [designValue_def, designValue_def, ← map_designLaw_comp_sigmaMap (ν := μ) h]
  refine (maxEPower_anti fun P hP ↦ ?_).trans (maxEPower_map_le _ (by fun_prop))
  obtain ⟨_, ⟨ν, hν, rfl⟩, rfl⟩ := mem_mapNull.1 hP
  have := hΛ ν hν
  exact ⟨ν, hν, (map_designLaw_comp_sigmaMap h).symm⟩

/-- The value of the empty design is `0` when the set of instances is not empty: an e-variable of
the empty table is a constant at most `1`. -/
@[simp]
lemma designValue_zero (μ : α → Measure 𝓧) (hΛ : Λ.Nonempty) : designValue μ Λ 0 = 0 := by
  obtain ⟨ν, hν⟩ := hΛ
  refine le_antisymm (maxEPower_le_iff.2 fun X hX ↦ ?_)
    (maxEPower_nonneg _ fun _ ⟨ν', _, h⟩ ↦ by simp [← h, designLaw_zero])
  have hX1 : ∫⁻ y, X y ∂designLaw ν 0 ≤ 1 := hX.lintegral_le_one ⟨ν, hν, rfl⟩
  rw [designLaw_zero, lintegral_dirac' _ hX.measurable] at hX1
  rw [designLaw_zero, eintegral_dirac' _ hX.measurable.ennreal_log]
  exact ENNReal.log_le_zero_iff.2 hX1

/-- The rate of the designs is nonnegative. -/
lemma designRate_nonneg (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) :
    0 ≤ designRate μ Λ :=
  le_iSup_of_le (0 : α → ℕ) (by simp)

/-- The value of a design per observation is at most the rate of the designs. -/
lemma designValue_div_le_designRate (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧))
    (n : α → ℕ) : designValue μ Λ n / ((∑ a, n a : ℕ) : EReal) ≤ designRate μ Λ :=
  le_iSup (fun n : α → ℕ ↦ designValue μ Λ n / ((∑ a, n a : ℕ) : EReal)) n

/-- Against no instance, the rate of the designs of a nonempty family of sources with probability
measures `μ a` is `⊤`. -/
@[simp]
theorem designRate_empty [Nonempty α] (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)] :
    designRate μ ∅ = ⊤ := by
  refine top_le_iff.1 (le_trans (le_of_eq ?_) (designValue_div_le_designRate μ ∅ fun _ ↦ 1))
  rw [designValue_def, Set.image_empty, maxEPower_empty, EReal.top_div_of_pos_ne_top
    (by simpa using Fintype.card_pos) (EReal.natCast_ne_top _)]

/-- For `b > 1 / D*` with `D*` the rate of the designs, there is a real `D` with `0 ≤ D < D*` and
`1 < D b`. -/
lemma exists_lt_designRate_one_lt_mul {b : ℝ≥0} (hb : (designRate μ Λ).toENNReal⁻¹ < b) :
    ∃ D : ℝ≥0, ((D : ℝ) : EReal) < designRate μ Λ ∧ 1 < D * b := by
  obtain ⟨D, hD, hDb⟩ := ENNReal.exists_nnreal_lt_one_lt_mul_of_inv_lt hb
  refine ⟨D, ?_, hDb⟩
  rw [← EReal.coe_toENNReal (designRate_nonneg μ Λ), ← EReal.coe_nnreal_eq_coe_real]
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hD

/-- The value of a design that is not empty is at most its number of observations times the rate
of the designs. -/
lemma designValue_le_mul_designRate (μ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧))
    (hn : n ≠ 0) : designValue μ Λ n ≤ ((∑ a, n a : ℕ) : EReal) * designRate μ Λ :=
  (EReal.div_natCast_le_iff (Fintype.sum_pos (pos_iff_ne_zero.2 hn))).1
    (designValue_div_le_designRate μ Λ n)

/-- The rate of the designs is at most `c ≥ 0` if and only if the value of every design that is
not empty is at most its number of observations times `c`. -/
lemma designRate_le_iff {c : EReal} (hc : 0 ≤ c) :
    designRate μ Λ ≤ c ↔
      ∀ n : α → ℕ, n ≠ 0 → designValue μ Λ n ≤ ((∑ a, n a : ℕ) : EReal) * c := by
  refine ⟨fun h n hn ↦ (designValue_le_mul_designRate μ Λ hn).trans
    (mul_le_mul_of_nonneg_left h (by positivity)), fun h ↦ iSup_le fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hc
  exact (EReal.div_natCast_le_iff (Fintype.sum_pos (pos_iff_ne_zero.2 hn))).2 (h n hn)

/-- If a real `t` is below the supremum over the designs `n` of `f n / ∑ a, n a`, for a function
`f` of the designs that is nonnegative at the design `1`, then some design `n ≠ 0` has `f n` above
`t` times its number of observations: the empty design contributes `0 ≤ f 1 / ∑ a, 1`. -/
lemma exists_ne_zero_mul_lt_of_lt_iSup_div [Nonempty α] {f : (α → ℕ) → EReal} (h1 : 0 ≤ f 1)
    {t : ℝ} (ht : (t : EReal) < ⨆ n : α → ℕ, f n / ((∑ a, n a : ℕ) : EReal)) :
    ∃ n : α → ℕ, n ≠ 0 ∧ (((∑ a, n a : ℕ) * t : ℝ) : EReal) < f n := by
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 ht
  rcases eq_or_ne n 0 with rfl | hn0
  · have h1' : (0 : ℝ) < ((∑ a, (1 : α → ℕ) a : ℕ) : ℝ) := by
      exact_mod_cast Fintype.sum_pos (pos_iff_ne_zero.2 (one_ne_zero : (1 : α → ℕ) ≠ 0))
    refine ⟨1, one_ne_zero, lt_of_lt_of_le ?_ h1⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, EReal.div_zero] at hn
    exact EReal.coe_neg'.2 (mul_neg_of_pos_of_neg h1' (EReal.coe_neg'.1 hn))
  · exact ⟨n, hn0, (EReal.coe_lt_div_natCast_iff (Fintype.sum_pos (pos_iff_ne_zero.2 hn0))).1 hn⟩

/-- A real `t` is below the rate of the designs against instances of measures of mass at most `1`
if and only if the value of some design that is not empty is above its number of observations
times `t`. -/
lemma lt_designRate_iff [Nonempty α] (hΛ : ∀ ν ∈ Λ, ∀ a, ν a Set.univ ≤ 1) {t : ℝ} :
    (t : EReal) < designRate μ Λ ↔
      ∃ n : α → ℕ, n ≠ 0 ∧ (((∑ a, n a : ℕ) * t : ℝ) : EReal) < designValue μ Λ n := by
  refine ⟨fun ht ↦ exists_ne_zero_mul_lt_of_lt_iSup_div (designValue_nonneg μ hΛ 1) ht, ?_⟩
  rintro ⟨n, hn, htn⟩
  exact ((EReal.coe_lt_div_natCast_iff (Fintype.sum_pos (pos_iff_ne_zero.2 hn))).2 htn).trans_le
    (designValue_div_le_designRate μ Λ n)

/-- The rate of the designs is antitone in the set of instances. -/
@[gcongr]
lemma designRate_anti (h : Λ ⊆ Λ') : designRate μ Λ' ≤ designRate μ Λ :=
  iSup_mono fun _ ↦ EReal.div_le_div_right_of_nonneg (by positivity) (designValue_anti h)

/-! ### The entropy bound -/

/-- The relative entropy between the tables of a design under two instances of probability
measures is `∑ a, n a * klDiv (μ a) (ν a)`, by the tensorization of the relative entropy. -/
theorem klDiv_designLaw (μ ν : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] (n : α → ℕ) :
    klDiv (designLaw μ n) (designLaw ν n) = ∑ a, (n a : ℝ≥0∞) * klDiv (μ a) (ν a) := by
  rw [designLaw_def, designLaw_def, klDiv_pi, Fintype.sum_sigma]
  simp

/-- The divergence `klIntegral` between the tables of a design under an instance of probability
measures and an instance of finite measures is `∑ a, n a * klIntegral (μ a) (ν a)`. -/
theorem klIntegral_designLaw (μ ν : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsFiniteMeasure (ν a)] (n : α → ℕ) :
    klIntegral (designLaw μ n) (designLaw ν n) = ∑ a, (n a : EReal) * klIntegral (μ a) (ν a) := by
  rw [designLaw_def, designLaw_def, klIntegral_pi, Fintype.sum_sigma]
  simp [EReal.nsmul_eq_mul]

/-- The value of a design is at most the sum of the relative entropies of its observations from
`μ` to any instance `ν` of `Λ`, `designValue μ Λ n ≤ ∑ a, n a * klDiv (μ a) (ν a)`: this is the
value of the design against the simple null `{ν}`, by the tensorization of the relative entropy
[DS26, Corollary 6.6]. -/
lemma designValue_le_sum_mul_klDiv [∀ a, IsProbabilityMeasure (μ a)] (hν : ν ∈ Λ)
    [∀ a, IsProbabilityMeasure (ν a)] (n : α → ℕ) :
    designValue μ Λ n ≤ ((∑ a, (n a : ℝ≥0∞) * klDiv (μ a) (ν a) : ℝ≥0∞) : EReal) := by
  calc designValue μ Λ n
  _ ≤ maxEPower (designLaw μ n) {designLaw ν n} :=
    maxEPower_anti (Set.singleton_subset_iff.2 ⟨ν, hν, rfl⟩)
  _ = ((∑ a, (n a : ℝ≥0∞) * klDiv (μ a) (ν a) : ℝ≥0∞) : EReal) := by
    rw [maxEPower_singleton_eq_klDiv, klDiv_designLaw]

/-! ### The weighted smallest relative entropy -/

section WeightedKLInf

variable {κ : α → Measure 𝓧} {x y : α → ℝ≥0}

/-- The weighted smallest relative entropy `Ψ_x(κ) = ⨅ ν ∈ Λ, ∑ a, x a * KL(κ a, ν a)` from the
instance `κ` to the set of instances `Λ`, with the weights `x : α → ℝ≥0` and `0 * ∞ = 0`
[EVR26, Note 55, Section 2]. It is the entropy bound on the value of a design
(`ProbabilityTheory.designValue_le_weightedKLInf`) and on the growth of the designs
(`ProbabilityTheory.designGrowth_le_weightedKLInf`). At the laws of the arms at a model of an
identification task, against the laws of the arms at the alternatives to an answer, and with
`x a = (w a).toNNReal`, it is the cost `LMLExplore.Identification.IdentTask.altCost` of the
alternatives at the allocation `w`. -/
noncomputable def weightedKLInf (κ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) (x : α → ℝ≥0) :
    ℝ≥0∞ :=
  ⨅ ν ∈ Λ, ∑ a, (x a : ℝ≥0∞) * klDiv (κ a) (ν a)

/-- The definition of `Ψ_x(κ)`. -/
lemma weightedKLInf_def (κ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) (x : α → ℝ≥0) :
    weightedKLInf κ Λ x = ⨅ ν ∈ Λ, ∑ a, (x a : ℝ≥0∞) * klDiv (κ a) (ν a) :=
  (rfl)

/-- `Ψ_x(κ)` is at most the weighted sum of the relative entropies to any instance of `Λ`. -/
lemma weightedKLInf_le_sum (hν : ν ∈ Λ) :
    weightedKLInf κ Λ x ≤ ∑ a, (x a : ℝ≥0∞) * klDiv (κ a) (ν a) :=
  iInf₂_le ν hν

/-- `Ψ_x(κ)` is monotone in the weights. -/
lemma weightedKLInf_mono (h : x ≤ y) : weightedKLInf κ Λ x ≤ weightedKLInf κ Λ y :=
  iInf₂_mono fun _ _ ↦ Finset.sum_le_sum fun a _ ↦ by gcongr; exact h a

/-- `Ψ_x(κ)` is antitone in the set of instances. -/
@[gcongr]
lemma weightedKLInf_anti {Λ' : Set (α → Measure 𝓧)} (h : Λ ⊆ Λ') :
    weightedKLInf κ Λ' x ≤ weightedKLInf κ Λ x :=
  biInf_mono h

/-- `Ψ_x(κ)` is positively homogeneous in the weights. -/
lemma weightedKLInf_smul {t : ℝ≥0} (ht : t ≠ 0) (κ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧))
    (x : α → ℝ≥0) : weightedKLInf κ Λ (t • x) = t * weightedKLInf κ Λ x := by
  simp only [weightedKLInf, Pi.smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_assoc,
    ← Finset.mul_sum]
  rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 ht) ENNReal.coe_ne_top]
  exact iInf_congr fun ν ↦
    (ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 ht) ENNReal.coe_ne_top).symm

/-- `Ψ_x(κ)` is monotone and positively homogeneous in the weights: if `t * x a ≤ y a` for every
`a`, then `t * Ψ_x(κ) ≤ Ψ_y(κ)`. -/
lemma mul_weightedKLInf_le_of_forall_mul_le {t : ℝ≥0∞} (h : ∀ a, t * x a ≤ y a) :
    t * weightedKLInf κ Λ x ≤ weightedKLInf κ Λ y :=
  ENNReal.mul_iInf_sum_mul_le_iInf_sum_mul h

/-- The cost `⨅ κ ∈ V, Ψ_x(κ)` of a set `V` of instances is monotone and positively homogeneous in
the weights: if `t * x a ≤ y a` for every `a`, then `t * ⨅ κ ∈ V, Ψ_x(κ) ≤ ⨅ κ ∈ V, Ψ_y(κ)`. -/
lemma mul_iInf_weightedKLInf_le_of_forall_mul_le {V : Set (α → Measure 𝓧)} {t : ℝ≥0∞}
    (h : ∀ a, t * x a ≤ y a) :
    t * ⨅ κ ∈ V, weightedKLInf κ Λ x ≤ ⨅ κ ∈ V, weightedKLInf κ Λ y :=
  le_iInf₂ fun κ hκ ↦ (mul_le_mul_right (iInf₂_le κ hκ) _).trans
    (mul_weightedKLInf_le_of_forall_mul_le h)

open Filter Topology in
/-- The supremum of `Ψ_w(κ)` over the simplex is its supremum over the allocations with rational
coordinates, since `w ↦ Ψ_w(κ)` is monotone and positively homogeneous. -/
theorem iSup_weightedKLInf_le_iSup_rat (κ : α → Measure 𝓧) (Λ : Set (α → Measure 𝓧)) :
    ⨆ w ∈ LMLExplore.simplex α, weightedKLInf κ Λ (fun a ↦ (w a).toNNReal) ≤
      ⨆ w ∈ LMLExplore.simplex α, ⨆ (_ : ∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)),
        weightedKLInf κ Λ (fun a ↦ (w a).toNNReal) := by
  refine iSup₂_le fun w hw ↦ ?_
  set R := ⨆ w ∈ LMLExplore.simplex α, ⨆ (_ : ∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)),
    weightedKLInf κ Λ (fun a ↦ (w a).toNNReal)
  -- `t Ψ_w(κ) ≤ R` for every `t < 1`, and `t Ψ_w(κ) → Ψ_w(κ)` as `t → 1`
  have h_tendsto : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * weightedKLInf κ Λ (fun a ↦ (w a).toNNReal))
      (𝓝[<] 1) (𝓝 ((1 : ℝ≥0) * weightedKLInf κ Λ (fun a ↦ (w a).toNNReal))) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 (tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id)) (Or.inl (by simp))
  rw [ENNReal.coe_one, one_mul] at h_tendsto
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  refine le_of_tendsto h_tendsto ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ≥0) < 1)] with t ht
  obtain ⟨w', hw', hw'q, hw'le⟩ := LMLExplore.exists_rat_mem_simplex_mul_le hw (t := t)
    (by exact_mod_cast ht.2)
  calc (t : ℝ≥0∞) * weightedKLInf κ Λ (fun a ↦ (w a).toNNReal)
  _ = weightedKLInf κ Λ (t • fun a ↦ (w a).toNNReal) := (weightedKLInf_smul ht.1.ne' _ _ _).symm
  _ ≤ weightedKLInf κ Λ (fun a ↦ (w' a).toNNReal) := by
    refine weightedKLInf_mono fun a ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← NNReal.coe_le_coe, NNReal.coe_mul,
      Real.coe_toNNReal _ ((LMLExplore.mem_simplex_iff.1 hw).1 a),
      Real.coe_toNNReal _ ((LMLExplore.mem_simplex_iff.1 hw').1 a)]
    exact hw'le a
  _ ≤ R := le_iSup₂_of_le w' hw' (le_iSup_of_le hw'q le_rfl)

end WeightedKLInf

/-- **The entropy bound.** The value of a design is at most the infimum over the instances `ν` of
`Λ` of the sum of the relative entropies of its observations,
`designValue μ Λ n ≤ Ψ_n(μ) = ⨅ ν ∈ Λ, ∑ a, n a * klDiv (μ a) (ν a)`
[EVR26, Note 41, Section 2]. -/
theorem designValue_le_weightedKLInf [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (n : α → ℕ) :
    designValue μ Λ n ≤ (weightedKLInf μ Λ (fun a ↦ (n a : ℝ≥0)) : EReal) := by
  simp only [weightedKLInf_def, ENNReal.coe_natCast, EReal.coe_ennreal_iInf]
  refine le_iInf₂ fun ν hν ↦ ?_
  have := hΛ ν hν
  exact designValue_le_sum_mul_klDiv hν n

/-- **The rate of the designs from bounds on the values.** If the value of every design `n ≠ 0`
is at most `⨅ s ∈ S, ∑ a, n a * k s a` for a family of costs `k s : α → ℝ≥0∞`, then the rate of
the designs is at most `⨆ w ∈ Δ, ⨅ s ∈ S, ∑ a, w a * k s a` over the probability vectors `w`. -/
theorem designRate_le_iSup_iInf_of_forall_designValue_le {ι : Type*} {S : Set ι}
    {k : ι → α → ℝ≥0∞}
    (h : ∀ n : α → ℕ, n ≠ 0 →
      designValue μ Λ n ≤ ((⨅ s ∈ S, ∑ a, (n a : ℝ≥0∞) * k s a : ℝ≥0∞) : EReal)) :
    designRate μ Λ ≤ ((⨆ w ∈ LMLExplore.simplex α, ⨅ s ∈ S,
      ∑ a, ENNReal.ofReal (w a) * k s a : ℝ≥0∞) : EReal) := by
  -- the bound of the design `n` is `∑ a, n a` times the bound of its proportions
  refine (designRate_le_iff (EReal.coe_ennreal_nonneg _)).2 fun n hn ↦ ?_
  set N := ∑ a, n a
  have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.sum_pos (pos_iff_ne_zero.2 hn)).ne'
  -- the proportions of the design `n`
  set w : α → ℝ := fun a ↦ n a / N
  have hw : w ∈ LMLExplore.simplex α := by
    refine LMLExplore.mem_simplex_iff.2 ⟨fun a ↦ by positivity, ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, div_self (by exact_mod_cast hN)]
  have hn_eq (a : α) : (n a : ℝ≥0∞) = N * ENNReal.ofReal (w a) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (pos_iff_ne_zero.2 hN)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel hN (ENNReal.natCast_ne_top N)]
  refine (h n hn).trans ?_
  rw [← ENNReal.toEReal_natCast, ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff]
  calc ⨅ s ∈ S, ∑ a, (n a : ℝ≥0∞) * k s a
  _ = N * ⨅ s ∈ S, ∑ a, ENNReal.ofReal (w a) * k s a := by
    simp_rw [ENNReal.mul_iInf_of_ne hN (ENNReal.natCast_ne_top N), Finset.mul_sum, ← mul_assoc,
      hn_eq]
  _ ≤ N * ⨆ w ∈ LMLExplore.simplex α, ⨅ s ∈ S, ∑ a, ENNReal.ofReal (w a) * k s a := by
    gcongr
    exact le_iSup₂ (f := fun w _ ↦ ⨅ s ∈ S, ∑ a, ENNReal.ofReal (w a) * k s a) w hw

/-- **The entropy bound on the rate of the designs.** The rate of the designs is at most the
supremum over the probability vectors `w` of `⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)`: the
rate is at most the inverse `1 / T*(μ)` of the characteristic time of Garivier and Kaufmann, with
the alternatives `Λ` [DS26, Corollary 6.6]. The weights of `w` enter `Ψ_w(μ)` as
`(w a).toNNReal`, so that `((w a).toNNReal : ℝ≥0∞)` is `ENNReal.ofReal (w a)`. -/
theorem designRate_le_iSup_weightedKLInf [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) :
    designRate μ Λ ≤ ((⨆ w ∈ LMLExplore.simplex α,
      weightedKLInf μ Λ (fun a ↦ (w a).toNNReal) : ℝ≥0∞) : EReal) :=
  designRate_le_iSup_iInf_of_forall_designValue_le fun n _ ↦
    (designValue_le_weightedKLInf hΛ n).trans_eq (by simp only [weightedKLInf_def,
      ENNReal.coe_natCast])

/-! ### Blocks of observations and the bipolar rate -/

/-- The entries of `m` tables of the design `r` are the entries of the table of the design
`m • r`: the entry `⟨a, i⟩` of the table number `k` is the entry `⟨a, finProdFinEquiv (k, i)⟩`.
-/
def designBlockIndexEquiv (r : α → ℕ) (m : ℕ) :
    Fin m × (Σ a, Fin (r a)) ≃ Σ a, Fin ((m • r) a) :=
  (Equiv.prodComm _ _).trans ((Equiv.sigmaProdDistrib _ _).trans
    (Equiv.sigmaCongrRight fun _ ↦ (Equiv.prodComm _ _).trans finProdFinEquiv))

omit [Fintype α] in
/-- The entry `p` of the table number `k` is the entry `⟨p.1, finProdFinEquiv (k, p.2)⟩`. -/
@[simp]
lemma designBlockIndexEquiv_apply (r : α → ℕ) (m : ℕ) (k : Fin m) (p : Σ a, Fin (r a)) :
    designBlockIndexEquiv r m (k, p) = ⟨p.1, finProdFinEquiv (k, p.2)⟩ :=
  (rfl)

omit [Fintype α] in
/-- The entry `q` of the table of `m • r` is an entry of the table number
`(finProdFinEquiv.symm q.2).1`. -/
@[simp]
lemma designBlockIndexEquiv_symm_apply (r : α → ℕ) (m : ℕ) (q : Σ a, Fin ((m • r) a)) :
    (designBlockIndexEquiv r m).symm q =
      ((finProdFinEquiv.symm q.2).1, ⟨q.1, (finProdFinEquiv.symm q.2).2⟩) :=
  (rfl)

/-- `m` tables of the design `r`, as one table of the design `m • r`, through
`designBlockIndexEquiv`. -/
def designBlockEquiv (r : α → ℕ) (m : ℕ) :
    (Fin m → (Σ a, Fin (r a)) → 𝓧) ≃ᵐ ((Σ a, Fin ((m • r) a)) → 𝓧) :=
  (MeasurableEquiv.curry (Fin m) (Σ a, Fin (r a)) 𝓧).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ 𝓧) (designBlockIndexEquiv r m))

omit [Fintype α] in
/-- The entry `q` of the table of `m • r` built from `m` tables `x` of `r`. -/
@[simp]
lemma designBlockEquiv_apply (r : α → ℕ) (m : ℕ) (x : Fin m → (Σ a, Fin (r a)) → 𝓧)
    (q : Σ a, Fin ((m • r) a)) :
    designBlockEquiv (m𝓧 := m𝓧) r m x q =
      x (finProdFinEquiv.symm q.2).1 ⟨q.1, (finProdFinEquiv.symm q.2).2⟩ := by
  rw [designBlockEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, cast_eq, designBlockIndexEquiv_symm_apply,
    MeasurableEquiv.coe_curry_symm, Function.uncurry_apply_pair]

omit [Fintype α] in
/-- The entry `p` of the table number `k` read in a table `y` of `m • r`. -/
@[simp]
lemma designBlockEquiv_symm_apply (r : α → ℕ) (m : ℕ) (y : (Σ a, Fin ((m • r) a)) → 𝓧)
    (k : Fin m) (p : Σ a, Fin (r a)) :
    (designBlockEquiv (m𝓧 := m𝓧) r m).symm y k p = y ⟨p.1, finProdFinEquiv (k, p.2)⟩ :=
  (rfl)

/-- `m` independent tables of the design `r` have the law of the table of the design `m • r`. -/
theorem measurePreserving_designBlockEquiv (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (r : α → ℕ) (m : ℕ) :
    MeasurePreserving (designBlockEquiv (m𝓧 := m𝓧) r m)
      (Measure.pi fun _ : Fin m ↦ designLaw μ r) (designLaw μ (m • r)) := by
  refine ⟨(designBlockEquiv r m).measurable, ?_⟩
  have h_pi : (Measure.pi fun _ : Fin m ↦ designLaw μ r) =
      Measure.infinitePi fun _ : Fin m ↦ Measure.infinitePi fun p : Σ a, Fin (r a) ↦ μ p.1 := by
    simp_rw [designLaw_def, Measure.infinitePi_eq_pi]
  unfold designBlockEquiv
  rw [h_pi, MeasurableEquiv.coe_trans, ← Measure.map_map (MeasurableEquiv.measurable _)
    (MeasurableEquiv.measurable _),
    Measure.infinitePi_map_curry_symm (fun (_ : Fin m) (p : Σ a, Fin (r a)) ↦ μ p.1),
    designLaw_def, ← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_piCongrLeft (fun p : Σ a, Fin ((m • r) a) ↦ μ p.1)
    (designBlockIndexEquiv r m)

/-- **Blocks.** The table of the design `m • r` is made of `m` independent tables of the design
`r`, so its value is the largest expected logarithm of an `m`-sample e-variable for the i.i.d.
null of the laws `designLaw ν r` of the tables of `r`, `ν ∈ Λ` [DS26, Proposition 6.2]. -/
theorem maxLogGrowth_designLaw (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (r : α → ℕ) (m : ℕ) :
    maxLogGrowth (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) m = designValue μ Λ (m • r) := by
  rw [maxLogGrowth_def, designValue_def, ← (measurePreserving_designBlockEquiv μ r m).map_eq,
    ← (designBlockEquiv (m𝓧 := m𝓧) r m).maxEPower_map_eq,
    mapNull_sampleNull_image fun ν hν ↦ have := hΛ ν hν
      (measurePreserving_designBlockEquiv ν r m).map_eq]

/-- The bipolar rate of the tables of a design `r` that is not empty is at most the number of
observations of `r` times the rate of the designs [EVR26, Note 41, Section 1]. -/
theorem bipolarRate_designLaw_le (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) {r : α → ℕ} (hr : r ≠ 0) :
    bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) ≤
      ((∑ a, r a : ℕ) : EReal) * designRate μ Λ := by
  refine bipolarRate_le_iff.2 fun m hm ↦ ?_
  rw [maxLogGrowth_designLaw μ hΛ r m]
  refine (designValue_le_mul_designRate μ Λ (smul_ne_zero hm hr)).trans_eq ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, EReal.natCast_mul, mul_assoc]

/-- **The rate of the designs and the bipolar rates of blocks.** The rate of the designs is the
supremum over the designs `r` of the bipolar rate of the tables of `r` against the tables of the
instances of `Λ`, per observation of `r` [DS26, Proposition 6.2]. As in `designRate`, the
empty design contributes `0`. -/
theorem designRate_eq_iSup_bipolarRate (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) :
    designRate μ Λ = ⨆ r : α → ℕ,
      bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) / ((∑ a, r a : ℕ) : EReal) := by
  refine le_antisymm (iSup_mono fun n ↦ EReal.div_le_div_right_of_nonneg (by positivity) ?_)
    (iSup_le fun r ↦ ?_)
  · -- the value of a design is the growth of one table of that design
    rw [← one_smul ℕ n, ← maxLogGrowth_designLaw μ hΛ n 1, one_smul]
    exact maxLogGrowth_one_le_bipolarRate _ _
  · rcases eq_or_ne r 0 with rfl | hr
    · simpa using designRate_nonneg μ Λ
    exact (EReal.div_natCast_le_iff (Fintype.sum_pos (pos_iff_ne_zero.2 hr))).2
      (bipolarRate_designLaw_le μ hΛ hr)

/-- **The rate of the designs from the bipolar rates of the tables.** If the bipolar rate of the
tables of every design `r ≠ 0` is `⨅ s ∈ S, ∑ a, r a * k s a` for a family of costs
`k s : α → ℝ≥0∞`, then the rate of the designs is `⨆ w ∈ Δ, ⨅ s ∈ S, ∑ a, w a * k s a` over the
probability vectors `w`, with `0 * ∞ = 0` [EVR26, Note 41, Section 5]. -/
theorem designRate_eq_iSup_iInf_of_bipolarRate_designLaw_eq {ι : Type*} (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    {S : Set ι} {k : ι → α → ℝ≥0∞}
    (h : ∀ r : α → ℕ, r ≠ 0 → bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) =
      ((⨅ s ∈ S, ∑ a, (r a : ℝ≥0∞) * k s a : ℝ≥0∞) : EReal)) :
    designRate μ Λ = ((⨆ w ∈ LMLExplore.simplex α, ⨅ s ∈ S,
      ∑ a, ENNReal.ofReal (w a) * k s a : ℝ≥0∞) : EReal) := by
  refine le_antisymm (designRate_le_iSup_iInf_of_forall_designValue_le fun n hn ↦ ?_) ?_
  · -- the value of a design is the growth of one table of that design
    rw [← h n hn, ← one_smul ℕ n, ← maxLogGrowth_designLaw μ hΛ n 1, one_smul]
    exact maxLogGrowth_one_le_bipolarRate _ _
  -- the lower bound takes the designs `⌈m w⌉`: since the bound is monotone and positively
  -- homogeneous in `w`, and `⌈m w⌉` has at most `m + Fintype.card α` observations, no concavity
  -- or continuity of the bound in `w` is used
  rw [← EReal.coe_toENNReal (designRate_nonneg μ Λ), EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup₂_le fun w hw ↦ ENNReal.le_of_forall_natCast_mul_le_add_mul (Fintype.card α)
    fun m hm ↦ ?_
  -- the design `⌈m w⌉`: `m` times the bound at `w` is at most its bound, the bipolar rate of its
  -- tables, which is at most its `m + Fintype.card α` observations times the rate
  set r : α → ℕ := fun a ↦ ⌈(m : ℝ) * w a⌉₊
  have hr0 : r ≠ 0 := by
    rintro hr
    have := LMLExplore.le_sum_ceil_mul_of_mem_simplex hw m
    simp only [r] at hr
    simp [hr] at this
    omega
  have h1 : (m : ℝ≥0∞) * ⨅ s ∈ S, ∑ a, ENNReal.ofReal (w a) * k s a ≤
      ⨅ s ∈ S, ∑ a, (r a : ℝ≥0∞) * k s a := by
    refine ENNReal.mul_iInf_sum_mul_le_iInf_sum_mul fun a ↦ ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
  have h2 := bipolarRate_designLaw_le μ hΛ hr0
  rw [h r hr0, ← EReal.coe_toENNReal (designRate_nonneg μ Λ),
    ← ENNReal.toEReal_natCast, ← EReal.coe_ennreal_mul,
    EReal.coe_ennreal_le_coe_ennreal_iff] at h2
  refine h1.trans (h2.trans (mul_le_mul_left ?_ _))
  exact_mod_cast LMLExplore.sum_ceil_mul_le_of_mem_simplex hw m

/-! ### One source -/

/-- With one source, the value of a design is the largest expected logarithm of an e-variable of
that many observations of the source, for the i.i.d. null of the laws of the source in `Λ`. -/
theorem designValue_unique [Unique α] (μ : α → Measure 𝓧) [∀ a, SigmaFinite (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, SigmaFinite (ν a)) (n : α → ℕ) :
    designValue μ Λ n = maxLogGrowth (μ default) ((fun ν ↦ ν default) '' Λ) (n default) := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : Σ a, Fin (n a) ↦ 𝓧)
    (Equiv.uniqueSigma fun a ↦ Fin (n a)).symm
  have h_map (ν : α → Measure 𝓧) [∀ a, SigmaFinite (ν a)] :
      (Measure.pi fun _ : Fin (n default) ↦ ν default).map e = designLaw ν n :=
    (measurePreserving_piCongrLeft (fun p : Σ a, Fin (n a) ↦ ν p.1)
      (Equiv.uniqueSigma fun a ↦ Fin (n a)).symm).map_eq
  rw [maxLogGrowth_def, designValue_def, ← h_map μ, ← e.maxEPower_map_eq,
    mapNull_sampleNull_image fun ν hν ↦ have := hΛ ν hν; h_map ν]

/-- **One source.** With one source, the rate of the designs is the bipolar rate of the law of the
source against the laws of the source in `Λ` [DS26, Proposition 6.2]. -/
theorem designRate_unique [Unique α] (μ : α → Measure 𝓧) [∀ a, SigmaFinite (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, ν a Set.univ ≤ 1) :
    designRate μ Λ = bipolarRate (μ default) ((fun ν ↦ ν default) '' Λ) := by
  have hΛ' (ν : α → Measure 𝓧) (hν : ν ∈ Λ) (a : α) : SigmaFinite (ν a) :=
    have : IsFiniteMeasure (ν a) := ⟨(hΛ ν hν a).trans_lt ENNReal.one_lt_top⟩
    inferInstance
  simp_rw [designRate_def, designValue_unique μ hΛ', Fintype.sum_unique]
  refine le_antisymm (iSup_le fun n ↦ ?_) ((bipolarRate_def _ _).trans_le (iSup_le fun k ↦ ?_))
  · rcases Nat.eq_zero_or_pos (n default) with h | h
    · refine (le_of_eq (by simp [h])).trans (bipolarRate_nonneg (μ default) ?_)
      rintro _ ⟨ν, hν, rfl⟩
      exact hΛ ν hν default
    · exact maxLogGrowth_div_le_bipolarRate _ _ h.ne'
  · exact le_iSup (fun n : α → ℕ ↦ maxLogGrowth (μ default) ((fun ν ↦ ν default) '' Λ)
      (n default) / ((n default : ℕ) : EReal)) fun _ ↦ k + 1

/-! ### One informative source -/

/-- The table of the design `n`, split into the sample of the `n a` observations of the source `a`
and the entries of the other sources. -/
private def designSplitEquiv [DecidableEq α] (n : α → ℕ) (a : α) :
    ((Σ b, Fin (n b)) → 𝓧) ≃ᵐ
      (Fin (n a) → 𝓧) × ({p : Σ b, Fin (n b) // ¬p.1 = a} → 𝓧) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ 𝓧) fun p : Σ b, Fin (n b) ↦ p.1 = a).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ 𝓧) (Equiv.sigmaSubtype (β := fun b ↦ Fin (n b)) a))
      (MeasurableEquiv.refl _))

/-- Under the instance `ν`, the split table of the design `n` is a sample of `n a` observations of
law `ν a`, independent of the entries of the other sources. -/
private lemma map_designLaw_designSplitEquiv [DecidableEq α] (ν : α → Measure 𝓧)
    [∀ b, SigmaFinite (ν b)] (n : α → ℕ) (a : α) :
    (designLaw ν n).map (designSplitEquiv (m𝓧 := m𝓧) n a) =
      (Measure.pi fun _ : Fin (n a) ↦ ν a).prod
        (Measure.pi fun p : {p : Σ b, Fin (n b) // ¬p.1 = a} ↦ ν p.val.1) := by
  have h_pi : (Measure.pi fun p : {p : Σ b, Fin (n b) // p.1 = a} ↦ ν p.val.1) =
      Measure.pi fun _ ↦ ν a :=
    congrArg Measure.pi (funext fun p ↦ congrArg ν p.property)
  have h_split := measurePreserving_piEquivPiSubtypeProd (fun p : Σ b, Fin (n b) ↦ ν p.1)
    fun p ↦ p.1 = a
  rw [h_pi] at h_split
  have h_sample := (measurePreserving_piCongrLeft (fun _ : Fin (n a) ↦ ν a)
    (Equiv.sigmaSubtype (β := fun b ↦ Fin (n b)) a)).prod (MeasurePreserving.id
      (Measure.pi fun p : {p : Σ b, Fin (n b) // ¬p.1 = a} ↦ ν p.val.1))
  rw [designLaw_def]
  exact (h_sample.comp h_split).map_eq

/-- **One informative source.** If the instances of `Λ` give every source other than `a` the
law it has under `μ`, the value of a design is the largest expected logarithm of an e-variable of
the `n a` observations of the source `a`, for the i.i.d. null of the laws of the source `a` in
`Λ`: the observations of the other sources carry no evidence [EVR26, Note 41, Section 7]. -/
theorem designValue_eq_maxLogGrowth_of_forall_ne [∀ b, IsProbabilityMeasure (μ b)] {a : α}
    (hΛ : ∀ ν ∈ Λ, ν a Set.univ ≤ 1)
    (hΛa : ∀ ν ∈ Λ, ∀ b ≠ a, ν b = μ b) (n : α → ℕ) :
    designValue μ Λ n = maxLogGrowth (μ a) ((fun ν ↦ ν a) '' Λ) (n a) := by
  classical
  -- the law of the entries of the other sources, the same under `μ` and under `Λ`
  set R := Measure.pi fun p : {p : Σ b, Fin (n b) // ¬p.1 = a} ↦ μ p.val.1
  have h_map (ν : α → Measure 𝓧) (hν : ν ∈ Λ) :
      (designLaw ν n).map (designSplitEquiv (m𝓧 := m𝓧) n a) =
        (Measure.pi fun _ : Fin (n a) ↦ ν a).prod R := by
    have (b : α) : SigmaFinite (ν b) := by
      rcases eq_or_ne b a with rfl | hb
      · have : IsFiniteMeasure (ν b) := ⟨(hΛ ν hν).trans_lt ENNReal.one_lt_top⟩
        infer_instance
      · rw [hΛa ν hν b hb]
        infer_instance
    rw [map_designLaw_designSplitEquiv]
    congr 1
    exact congrArg Measure.pi (funext fun p ↦ hΛa ν hν _ p.property)
  have h_null : mapNull (designSplitEquiv (m𝓧 := m𝓧) n a) ((fun ν ↦ designLaw ν n) '' Λ) =
      Set.image2 Measure.prod (sampleNull ((fun ν ↦ ν a) '' Λ) (n a)) {R} := by
    ext P
    simp only [mem_mapNull, Set.image2_singleton_right, sampleNull_def, Set.image_image,
      Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun ν ↦ and_congr_right fun hν ↦ by rw [h_map ν hν]
  have hS := measure_univ_le_one_of_mem_sampleNull (Set.forall_mem_image.2 hΛ) (n a)
  rw [designValue_def, ← (designSplitEquiv (m𝓧 := m𝓧) n a).maxEPower_map_eq,
    map_designLaw_designSplitEquiv, h_null, maxEPower_prod_eq_add hS (by simp),
    maxEPower_singleton_eq_klDiv, klDiv_self, EReal.coe_ennreal_zero, add_zero, maxLogGrowth_def]

/-- With one informative source `a`, the value of a design is at most `n a` times the bipolar rate
of the source `a` against its laws in `Λ` [DS26, Example 6.16]. -/
theorem designValue_le_mul_bipolarRate_of_forall_ne [∀ b, IsProbabilityMeasure (μ b)] {a : α}
    (hΛ : ∀ ν ∈ Λ, ν a Set.univ ≤ 1) (hne : Λ.Nonempty)
    (hΛa : ∀ ν ∈ Λ, ∀ b ≠ a, ν b = μ b) (n : α → ℕ) :
    designValue μ Λ n ≤ (n a : EReal) * bipolarRate (μ a) ((fun ν ↦ ν a) '' Λ) := by
  rw [designValue_eq_maxLogGrowth_of_forall_ne hΛ hΛa]
  rcases eq_or_ne (n a) 0 with h | h
  · simp [h, hne]
  · exact maxLogGrowth_le_mul_bipolarRate _ _ h

/-- **One informative source.** If the instances of `Λ` give every source other than `a` the law
it has under `μ`, the rate of the designs is the bipolar rate of the source `a` against its laws
in `Λ` [EVR26, Note 41, Section 7]. -/
theorem designRate_eq_bipolarRate_of_forall_ne [∀ b, IsProbabilityMeasure (μ b)] {a : α}
    (hΛ : ∀ ν ∈ Λ, ν a Set.univ ≤ 1)
    (hΛa : ∀ ν ∈ Λ, ∀ b ≠ a, ν b = μ b) :
    designRate μ Λ = bipolarRate (μ a) ((fun ν ↦ ν a) '' Λ) := by
  classical
  refine le_antisymm ?_ ((bipolarRate_def _ _).trans_le (iSup_le fun k ↦ ?_))
  · rcases Λ.eq_empty_or_nonempty with rfl | hne
    · simp
    have hd := bipolarRate_nonneg (μ a) (Set.forall_mem_image.2 hΛ)
    refine (designRate_le_iff hd).2 fun n _ ↦
      (designValue_le_mul_bipolarRate_of_forall_ne hΛ hne hΛa n).trans
        (mul_le_mul_of_nonneg_right ?_ hd)
    exact_mod_cast Finset.single_le_sum (fun b _ ↦ Nat.zero_le (n b)) (Finset.mem_univ a)
  · -- the design that observes the source `a` exactly `k + 1` times
    simpa [designValue_eq_maxLogGrowth_of_forall_ne hΛ hΛa] using
      designValue_div_le_designRate μ Λ (Pi.single a (k + 1))

end ProbabilityTheory
