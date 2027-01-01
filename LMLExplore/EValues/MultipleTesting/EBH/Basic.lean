/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.WeightedEBH
public import LMLExplore.EValues.Null.SuperUniform

/-!
# Compound p-variables and e-variables, and the e-BH procedure

Hypotheses are indexed by a finite type `ι` of cardinality `K`, with nulls
`H : ι → Set (Measure Ω)`. Statistics `E i : Ω → ℝ≥0∞` are compound e-variables
(`ProbabilityTheory.IsCompoundEVar`) when the expectations of the statistics of the true nulls sum
to at most `K` under every probability measure [IWR, Definition 2.1; RW, Definition 9.1]:
e-variables for the hypotheses `H i` are compound e-variables, but a compound e-variable need not
be an e-variable. The means `S ↦ ∑ i ∈ S, E i / K` of statistics, which are the weighted
e-collection of `LMLExplore.EValues.MultipleTesting.WeightedEBH` for the weights `1 / K`, form an
e-collection exactly when the statistics are compound e-variables [XSF+26, Proposition 24], so that
the procedures of this file are instances of the e-Closure Principle of
`LMLExplore.EValues.MultipleTesting.EClosure`.

Statistics `p i` are compound p-variables (`ProbabilityTheory.IsCompoundPVar`) when, for every
threshold `t`, the probabilities `P {ω | p i ω ≤ t}` of the true nulls sum to at most `K * t` under
every probability measure `P` [IWR, Definition 2.1]. P-variables for the hypotheses `H i` are
compound p-variables, and a calibrator turns compound p-variables into compound e-variables [IWR,
Theorem 2.3], whatever their dependence.

A set `R` of hypotheses is self-consistent at level `α` for realized values `e : ι → ℝ≥0∞`
(`ProbabilityTheory.IsSelfConsistent`) when `K ≤ α * #R * e i` for every `i ∈ R`; for a level
`α ∉ {0, ∞}`, this says that every rejected e-value is at least `K / (α * #R)` [WR22, §5; RW,
Definition 9.9]. Every self-consistent
set belongs to the e-closure of the means for the false discovery proportion. Hence
every self-consistent rejection procedure has false discovery rate at most
`α * (∑ i ∈ N, ∫⁻ E i) / K` for the true nulls `N`, so at most `α` for compound e-variables and at
most `α * #N / K` for e-variables, whatever their dependence; the bound holds post hoc, uniformly
over the levels [RW, Theorem 9.11; WR22, Proposition 2; IWR, Theorem 4.3]. These bounds are the
case of the weights `1 / K` of the bounds on weighted self-consistent procedures of
`LMLExplore.EValues.MultipleTesting.WeightedEBH`.

The e-BH procedure (`ProbabilityTheory.eBH`) [WR22, (5); RW, Definition 9.8] rejects the
hypotheses `i` with `K ≤ α * k* * e i`, for the largest `k* ≤ K` such that at least `k*`
hypotheses `j` satisfy `K ≤ α * k* * e j`; for a level `α ∉ {0, ∞}` and `k* ≠ 0`, these are the
hypotheses whose e-values are at least `K / (α * k*)`. It rejects `k*` hypotheses; for e-values
in nonincreasing order, `k*` is the largest rank `k` such that the `k`-th largest e-value `e[k]`
satisfies `K ≤ α * k * e[k]`, and `0` when there is none, as in [WR22, (5)]. e-BH is the
largest self-consistent set and the union of all of them. For a level `α ∉ {0, ∞}`, it rejects
exactly the hypotheses whose e-values are at least its threshold `t = K / (α * max k* 1)`
(`ProbabilityTheory.eBHThreshold`), the least `t` with `K / α ≤ t * max #{k | t ≤ e k} 1`, so that
its false discovery proportion for the true nulls `N` is `α / K * ∑ k ∈ N, t * 𝟙{t ≤ e k}`
[WR22, Proposition 1, (35)]. Raising a rejected e-value to `∞` does not change the rejection set
of e-BH (the leave-one-out identity), so that e-BH rejects `i` exactly when `K ≤ α * c * e i`, with
`c` the number of rejections of e-BH run with `e i` raised to `∞`, which does not depend on `e i`;
this is how the false discovery rate of the Benjamini–Hochberg procedure is computed for p-values
independent of one another. Self-consistency and e-BH are the
weighted self-consistency and the weighted e-BH procedure of
`LMLExplore.EValues.MultipleTesting.WeightedEBH` for the weights `1 / K` on all hypotheses, from
which their API is derived. Conversely, every measurable rejection
procedure `R` that controls the false discovery rate at a level `α ∉ {0, ∞}` is the e-BH procedure
applied to its universal compound e-values `K * 𝟙{i ∈ R} / (α * max #R 1)` [IWR, Theorem 4.4; RW,
Theorems 9.18–9.19].

Post-selection e-BH [WR22, §5.1] runs e-BH on the hypotheses of a set `S` alone, chosen in any way
from the data, at the amended level `α * #S / K`. It is weighted e-BH on `S` for the weights
`1 / K`, so its rejection set is self-consistent among all `K` hypotheses and it inherits the
bounds on the false discovery rate of self-consistent procedures, whatever the selection. A
structured e-BH procedure [WR22, §5.1], which returns some self-consistent set of a prescribed
class, is covered by these bounds directly.

## Main definitions

* `ProbabilityTheory.IsCompoundEVar E H`: the statistics `E i` are compound e-variables for the
  hypotheses `H`.
* `ProbabilityTheory.IsCompoundPVar p H`: the statistics `p i` are compound p-variables for the
  hypotheses `H`.
* `ProbabilityTheory.IsSelfConsistent e α R`: the rejection set `R` is self-consistent at level
  `α` for the e-values `e`.
* `ProbabilityTheory.eBH e α`: the rejection set of the e-BH procedure at level `α`.
* `ProbabilityTheory.universalEValue α R`: the universal compound e-values of a rejection set.
* `ProbabilityTheory.eBHThreshold e α`: the threshold `K / (α * max k* 1)` of e-BH.

## Main statements

* `ProbabilityTheory.isCompoundEVar_iff_isECollection`: statistics are compound e-variables
  exactly when their means form an e-collection [XSF+26, Proposition 24].
* `ProbabilityTheory.IsECollection.isCompoundEVar_of_ae_sum_le`,
  `ProbabilityTheory.sum_universalEValue_le_of_mem_eClosure`: statistics dominated by an
  e-collection are compound e-variables, and the universal compound e-values of a member of an
  e-closure are dominated [XSF+26, Proposition 26].
* `ProbabilityTheory.IsCompoundPVar.isCompoundEVar_comp`: an e-variable for the super-uniform null,
  for instance a calibrator, composed with compound p-variables gives compound e-variables [IWR,
  Theorem 2.3].
* `ProbabilityTheory.IsSelfConsistent.mem_eClosure`: a self-consistent set belongs to the
  e-closure of the means for the false discovery proportion.
* `ProbabilityTheory.IsSelfConsistent.one_le_mul`: every member `i` of a self-consistent set has
  `1 ≤ α * e i`.
* `ProbabilityTheory.isSelfConsistent_iff_isWeightedSelfConsistent`,
  `ProbabilityTheory.eBH_eq_weightedEBH`: self-consistency and e-BH are weighted
  self-consistency and weighted e-BH for the weights `1 / K` [FXR26, §2].
* `ProbabilityTheory.isGreatest_eBH`, `ProbabilityTheory.mem_eBH_iff_exists`: e-BH is the largest
  self-consistent set and the union of all of them [WR22, §5]; it makes a rejection exactly when
  some nonempty set is self-consistent (`ProbabilityTheory.eBH_nonempty_iff`).
* `ProbabilityTheory.card_eBH`, `ProbabilityTheory.mem_eBH_iff_le_mul_card`: the number of
  rejections of e-BH, and its threshold form [WR22, Proposition 1].
* `ProbabilityTheory.eBH_eq_univ_iff`: e-BH at level `α` rejects every hypothesis iff
  `1 ≤ α * e i` for every `i`.
* `Antitone.le_card_eBH_iff`: for e-values in nonincreasing order, e-BH rejects at least `k ≥ 1`
  hypotheses exactly when some rank `l ≥ k` has `K ≤ α * l * e[l]`, the form of e-BH with order
  statistics [WR22, (5)].
* `ProbabilityTheory.mem_eBH_iff_eBHThreshold_le`,
  `ProbabilityTheory.eBH_eq_filter_eBHThreshold_le`, `ProbabilityTheory.eBHThreshold_mul_max_card`,
  `ProbabilityTheory.isLeast_eBHThreshold`: for a level `α ∉ {0, ∞}`, e-BH rejects exactly the
  e-values at least its threshold `t`, which is the least `t` with
  `K / α ≤ t * max #{k | t ≤ e k} 1`, with equality there [WR22, Proposition 1].
* `ProbabilityTheory.mem_eBH_of_eq_top`, `ProbabilityTheory.eBH_update_top`,
  `ProbabilityTheory.mem_eBH_iff_le_mul_card_eBH_update_top`,
  `ProbabilityTheory.ite_mem_eBH_inv_card_eq_update_top`: at a nonzero level, e-BH rejects every
  infinite e-value; raising a rejected e-value to `∞` does not change the rejection set, the
  leave-one-out identity; so whether e-BH rejects `i`, and the contribution `𝟙{i ∈ R} / #R` of `i`
  to its false discovery proportion, are given by the number of rejections of e-BH run with `e i`
  raised to `∞`.
* `ProbabilityTheory.mem_eBH_iff_one_le_mul`: for one hypothesis, e-BH is the e-test.
* `ProbabilityTheory.isSelfConsistent_div_iff`, `ProbabilityTheory.eBH_div`: dividing the level
  by `c` is dividing the e-values by `c`.
* `ProbabilityTheory.eBH_zero`, `ProbabilityTheory.eBH_mono`,
  `ProbabilityTheory.mem_eBH_comp_equiv`, `ProbabilityTheory.card_eBH_comp_equiv`,
  `ProbabilityTheory.eBH_comp_equiv_nonempty`, `ProbabilityTheory.fdp_map_eBH_comp_equiv`: e-BH
  rejects nothing at level `0`, is monotone in the level and the e-values, and commutes with
  relabelling the hypotheses.
* `ProbabilityTheory.measurable_eBH`, `ProbabilityTheory.measurable_eBH_id`,
  `ProbabilityTheory.measurable_card_eBH`, `ProbabilityTheory.measurable_eBHThreshold`: e-BH, its
  number of rejections and its threshold are measurable.
* `ProbabilityTheory.antitone_eBHThreshold`, `ProbabilityTheory.exists_eBHThreshold_eq`: the
  threshold of e-BH is nonincreasing in the e-values, and is one of the values `K / (α * j)`,
  `1 ≤ j ≤ K`.
* `ProbabilityTheory.map_eBH_subtype_eq_weightedEBH`,
  `ProbabilityTheory.isSelfConsistent_map_eBH_subtype`: post-selection e-BH is weighted e-BH on
  the selected hypotheses for the weights `1 / K`, and its rejection set is self-consistent
  [WR22, §5.1].
* `ProbabilityTheory.lintegral_iSup_fdp_div_le_of_isSelfConsistent`,
  `ProbabilityTheory.lintegral_fdp_le_of_isSelfConsistent`: the post-hoc and fixed-level bounds
  on the false discovery rate of self-consistent procedures.
* `ProbabilityTheory.IsCompoundEVar.lintegral_iSup_fdp_div_le_one`,
  `ProbabilityTheory.IsCompoundEVar.lintegral_fdp_le`,
  `ProbabilityTheory.lintegral_iSup_fdp_div_le_of_isEVar`,
  `ProbabilityTheory.lintegral_fdp_le_of_isEVar`: false discovery rate control by self-consistent
  procedures with compound e-variables and with e-variables [RW, Theorem 9.11; WR22,
  Proposition 2; IWR, Theorem 4.3].
* `ProbabilityTheory.IsCompoundEVar.lintegral_fdp_eBH_le`,
  `ProbabilityTheory.lintegral_fdp_eBH_le_of_isEVar`: false discovery rate control by e-BH
  [WR22, Theorem 2; IWR, Theorem 4.3].
* `ProbabilityTheory.fdp_eBH_eq`, `ProbabilityTheory.lintegral_fdp_eBH_eq`: for a level
  `α ≠ ∞`, the false discovery proportion and the false discovery rate of e-BH through its
  threshold [WR22, (35); proof of Theorem 3].
* `ProbabilityTheory.lintegral_fdp_eBH_top_le`: at the level `∞`, the false discovery rate of e-BH
  is at most the sum over `N` of the probabilities that the statistics are nonzero.
* `ProbabilityTheory.IsCompoundEVar.lintegral_fdp_map_eBH_subtype_le`,
  `ProbabilityTheory.lintegral_fdp_map_eBH_subtype_le_of_isEVar`: false discovery rate control by
  post-selection e-BH with compound e-variables and with e-variables [WR22, §5.1].
* `ProbabilityTheory.isCompoundEVar_universalEValue`,
  `ProbabilityTheory.forall_lintegral_fdp_le_iff_exists_isCompoundEVar`: the universal compound
  e-values of a procedure that controls the false discovery rate, and the universality of e-BH
  with compound e-variables [IWR, Theorem 4.4; RW, Theorems 9.18–9.19].

## Implementation notes

The threshold of e-BH and its lemmas are adapted from
`Wang2022False/ForLMLExplore/EValues/MultipleTesting/Threshold.lean` in `RemyDegenne/Wang2022False`
at commit `3bcb78f0d7ca4ace314278c2ec19d1a7eaeaf4f7` (Apache 2.0).

The statements on post-selection e-BH are adapted from `Wang2022False/WR2022/Section5.lean` in
`RemyDegenne/Wang2022False` at commit `721db5f33e6cd23334687b2eaa37fb10f37d3c8c`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
* [FXR26] L. Fischer, Z. Xu and A. Ramdas, *An online generalization of the (e-)Benjamini–Hochberg
  procedure*, arXiv:2407.20683v5.
* [IWR] N. Ignatiadis, R. Wang and A. Ramdas, *Asymptotic and compound e-values: multiple testing
  and empirical Bayes*, arXiv:2409.19812v4.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6.
* [XSF+26] Z. Xu, A. Solari, L. Fischer, R. de Heide, A. Ramdas and J. Goeman, *Bringing closure
  to false discovery rate control: a general principle for multiple testing*,
  arXiv:2509.02517v3.
-/

public section

open MeasureTheory Finset
open Function (Embedding)
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-- The number of hypotheses is nonzero as soon as there is one. -/
private lemma natCast_card_ne_zero (i : ι) : (Fintype.card ι : ℝ≥0∞) ≠ 0 :=
  haveI : Nonempty ι := ⟨i⟩
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- Dividing by the number of hypotheses: `K ≤ α * c * x` exactly when `1 ≤ α * K⁻¹ * c * x`. -/
private lemma natCast_card_le_iff (i : ι) {α c x : ℝ≥0∞} :
    (Fintype.card ι : ℝ≥0∞) ≤ α * c * x ↔ 1 ≤ α * (Fintype.card ι : ℝ≥0∞)⁻¹ * c * x := by
  have h : α * (Fintype.card ι : ℝ≥0∞)⁻¹ * c * x = (α * c * x) / Fintype.card ι := by
    rw [ENNReal.div_eq_inv_mul]
    ring
  rw [h, ENNReal.le_div_iff_mul_le (Or.inl (natCast_card_ne_zero i))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]

/-! ### Self-consistent rejection sets -/

section SelfConsistent

variable {e e' : ι → ℝ≥0∞} {α α' : ℝ≥0∞} {R R' : Finset ι}

/-- A rejection set `R` is **self-consistent** at level `α` for the e-values `e` [WR22, §5; RW,
Definition 9.9] when `K ≤ α * #R * e i` for every `i ∈ R`, with `K` the number of hypotheses. For
a level `α ∉ {0, ∞}`, this says that every rejected e-value is at least `K / (α * #R)`. -/
def IsSelfConsistent (e : ι → ℝ≥0∞) (α : ℝ≥0∞) (R : Finset ι) : Prop :=
  ∀ i ∈ R, (Fintype.card ι : ℝ≥0∞) ≤ α * #R * e i

theorem isSelfConsistent_iff :
    IsSelfConsistent e α R ↔ ∀ i ∈ R, (Fintype.card ι : ℝ≥0∞) ≤ α * #R * e i :=
  Iff.rfl

@[simp]
theorem isSelfConsistent_empty : IsSelfConsistent e α ∅ := by
  simp [isSelfConsistent_iff]

/-- **Self-consistency is weighted self-consistency for the weights `1 / K`**, with `K` the number
of hypotheses [FXR26, §2]. -/
theorem isSelfConsistent_iff_isWeightedSelfConsistent :
    IsSelfConsistent e α R ↔
      IsWeightedSelfConsistent (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) e α R := by
  rw [isSelfConsistent_iff, isWeightedSelfConsistent_iff]
  exact forall₂_congr fun i _ ↦ natCast_card_le_iff i

/-- Self-consistency is preserved by raising the level and the e-values. -/
theorem IsSelfConsistent.mono (h : IsSelfConsistent e α R) (hα : α ≤ α') (he : e ≤ e') :
    IsSelfConsistent e' α' R :=
  isSelfConsistent_iff_isWeightedSelfConsistent.2
    ((isSelfConsistent_iff_isWeightedSelfConsistent.1 h).mono hα le_rfl he)

/-- **Dividing the level is dividing the e-values**: a set is self-consistent at level `α / c`
for the e-values `e` exactly when it is self-consistent at level `α` for the e-values `e i / c`.
-/
theorem isSelfConsistent_div_iff {c : ℝ≥0∞} :
    IsSelfConsistent e (α / c) R ↔ IsSelfConsistent (fun i ↦ e i / c) α R := by
  simp only [isSelfConsistent_iff, div_eq_mul_inv, mul_right_comm α c⁻¹, mul_assoc, mul_comm c⁻¹]

/-- The union of two self-consistent sets is self-consistent. -/
theorem IsSelfConsistent.union [DecidableEq ι] (h : IsSelfConsistent e α R)
    (h' : IsSelfConsistent e α R') : IsSelfConsistent e α (R ∪ R') :=
  isSelfConsistent_iff_isWeightedSelfConsistent.2
    ((isSelfConsistent_iff_isWeightedSelfConsistent.1 h).union
      (isSelfConsistent_iff_isWeightedSelfConsistent.1 h'))

/-- The hypotheses whose e-values are at least `t` form a self-consistent set at level `α` as soon
as `K ≤ α * #{k | t ≤ e k} * t`. -/
theorem isSelfConsistent_filter_le {t : ℝ≥0∞}
    (h : (Fintype.card ι : ℝ≥0∞) ≤ α * #{k | t ≤ e k} * t) :
    IsSelfConsistent e α {k | t ≤ e k} :=
  isSelfConsistent_iff.2 fun _ hk ↦ h.trans (mul_le_mul_right (mem_filter.1 hk).2 _)

/-- Every member `i` of a self-consistent set `R` has `(#R)⁻¹ ≤ α * (e i / K)`: its contribution
`1 / #R` to the false discovery proportion of `R` is at most `α * e i / K`. -/
theorem IsSelfConsistent.inv_card_le (h : IsSelfConsistent e α R) {i : ι} (hi : i ∈ R) :
    (#R : ℝ≥0∞)⁻¹ ≤ α * (e i / Fintype.card ι) := by
  simpa only [← ENNReal.div_eq_inv_mul] using
    (isSelfConsistent_iff_isWeightedSelfConsistent.1 h).inv_card_le hi

/-- Every member `i` of a self-consistent set has `1 ≤ α * e i`: for a level `α ∉ {0, ∞}`, its
e-value is at least `α⁻¹`. -/
theorem IsSelfConsistent.one_le_mul (h : IsSelfConsistent e α R) {i : ι} (hi : i ∈ R) :
    1 ≤ α * e i := by
  refine (ENNReal.mul_le_mul_iff_right (natCast_card_ne_zero i) (ENNReal.natCast_ne_top _)).1 ?_
  calc (Fintype.card ι : ℝ≥0∞) * 1 ≤ α * #R * e i := by
        rw [mul_one]
        exact isSelfConsistent_iff.1 h i hi
    _ ≤ α * Fintype.card ι * e i := by
        gcongr
        exact card_le_univ R
    _ = Fintype.card ι * (α * e i) := by ring

/-- **The false discovery proportion of a self-consistent set** [WR22, (12)]: for every set `N`
of hypotheses, `fdp N R ≤ α * ∑ i ∈ N, e i / K`. -/
theorem IsSelfConsistent.fdp_le [DecidableEq ι] (h : IsSelfConsistent e α R) (N : Finset ι) :
    fdp N R ≤ α * ∑ i ∈ N, e i / Fintype.card ι := by
  simpa only [← ENNReal.div_eq_inv_mul] using
    (isSelfConsistent_iff_isWeightedSelfConsistent.1 h).fdp_le N

/-- **Self-consistent sets belong to the e-closure** of the weighted e-collection
`S ↦ ∑ i ∈ S, E i / K` for the weights `1 / K`, for the false discovery proportion. -/
theorem IsSelfConsistent.mem_eClosure [DecidableEq ι] {E : ι → Ω → ℝ≥0∞} {ω : Ω}
    (h : IsSelfConsistent (E · ω) α R) :
    R ∈ eClosure fdp α (weightedECollection (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) E) ω :=
  (isSelfConsistent_iff_isWeightedSelfConsistent.1 h).mem_eClosure

end SelfConsistent

/-! ### The e-BH procedure -/

section EBH

variable {e : ι → ℝ≥0∞} {α : ℝ≥0∞} {R : Finset ι} {i : ι}

/-- **The e-BH procedure** at level `α` for the e-values `e` [WR22, (5); RW, Definition 9.8]:
with `K` the number of hypotheses and `k*` the largest `k ≤ K` such that at least `k` hypotheses
`j` satisfy `K ≤ α * k * e j`, it rejects the hypotheses `i` with `K ≤ α * k* * e i`. For a level
`α ∉ {0, ∞}` and `k* ≠ 0`, these are the hypotheses whose e-values are at least `K / (α * k*)`,
and the condition on `k ≠ 0` is the condition `k * e[k] / K ≥ 1 / α` of [WR22, (5)] on the
`k`-th largest e-value `e[k]`, written without order statistics (for e-values in nonincreasing
order, `Antitone.le_card_eBH_iff` gives `k*` through order statistics). e-BH rejects `k*`
hypotheses (`card_eBH`). -/
noncomputable def eBH (e : ι → ℝ≥0∞) (α : ℝ≥0∞) : Finset ι :=
  ({i | (Fintype.card ι : ℝ≥0∞) ≤ α * (Nat.findGreatest
    (fun k ↦ k ≤ #{j | (Fintype.card ι : ℝ≥0∞) ≤ α * k * e j}) (Fintype.card ι) : ℕ) * e i} :
    Finset ι)

theorem eBH_def (e : ι → ℝ≥0∞) (α : ℝ≥0∞) :
    eBH e α = ({i | (Fintype.card ι : ℝ≥0∞) ≤ α * (Nat.findGreatest
      (fun k ↦ k ≤ #{j | (Fintype.card ι : ℝ≥0∞) ≤ α * k * e j}) (Fintype.card ι) : ℕ) * e i} :
      Finset ι) :=
  (rfl)

/-- **Online e-BH generalizes e-BH** [FXR26, §2]: e-BH on `K` hypotheses is weighted e-BH on all of
them with the weights `1 / K`. -/
theorem eBH_eq_weightedEBH :
    eBH e α = weightedEBH (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) e α univ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact Subsingleton.elim _ _
  rw [eBH_def, weightedEBH_def, card_univ]
  simp only [natCast_card_le_iff i]

/-- A self-consistent set is contained in the e-BH rejection set. -/
theorem IsSelfConsistent.subset_eBH (h : IsSelfConsistent e α R) : R ⊆ eBH e α := by
  rw [eBH_eq_weightedEBH]
  exact (isSelfConsistent_iff_isWeightedSelfConsistent.1 h).subset_weightedEBH (subset_univ R)

/-- The e-BH rejection set is self-consistent. -/
theorem isSelfConsistent_eBH : IsSelfConsistent e α (eBH e α) := by
  rw [isSelfConsistent_iff_isWeightedSelfConsistent, eBH_eq_weightedEBH]
  exact isWeightedSelfConsistent_weightedEBH

/-- **e-BH is the largest self-consistent set** [WR22, §5; RW, Definition 9.9]. -/
theorem isGreatest_eBH : IsGreatest {R | IsSelfConsistent e α R} (eBH e α) :=
  ⟨isSelfConsistent_eBH, fun _ h ↦ h.subset_eBH⟩

/-- `eBH e α = univ` if and only if `1 ≤ α * e i` for every `i`. -/
theorem eBH_eq_univ_iff : eBH e α = (univ : Finset ι) ↔ ∀ i, 1 ≤ α * e i := by
  constructor
  · intro h_eq i
    have hmem : i ∈ eBH e α := by
      rw [h_eq]
      exact Finset.mem_univ i
    exact isSelfConsistent_eBH.one_le_mul hmem
  · intro h
    have hself : IsSelfConsistent e α (univ : Finset ι) := by
      apply isSelfConsistent_iff.2
      intro i _
      have hcard : (Fintype.card ι : ℝ≥0∞) ≤ α * #(univ : Finset ι) * e i := by
        rw [Finset.card_univ]
        calc (Fintype.card ι : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞) * 1 := (mul_one _).symm
          _ ≤ (Fintype.card ι : ℝ≥0∞) * (α * e i) := by
            gcongr
            exact h i
          _ = α * (Fintype.card ι : ℝ≥0∞) * e i := by ring
      exact hcard
    exact Finset.eq_univ_of_forall fun i => hself.subset_eBH (Finset.mem_univ i)

/-- **e-BH is the union of all self-consistent sets**: it rejects `i` exactly when some
self-consistent set contains `i`. -/
theorem mem_eBH_iff_exists : i ∈ eBH e α ↔ ∃ R, IsSelfConsistent e α R ∧ i ∈ R :=
  ⟨fun hi ↦ ⟨_, isSelfConsistent_eBH, hi⟩, fun ⟨_, h, hi⟩ ↦ h.subset_eBH hi⟩

/-- **e-BH makes a rejection exactly when some nonempty set is self-consistent.** -/
theorem eBH_nonempty_iff : (eBH e α).Nonempty ↔ ∃ R, R.Nonempty ∧ IsSelfConsistent e α R :=
  ⟨fun h ↦ ⟨_, h, isSelfConsistent_eBH⟩, fun ⟨_, hR, h⟩ ↦ Finset.Nonempty.mono h.subset_eBH hR⟩

/-- **The number of rejections of e-BH** is `k*`, the largest `k ≤ K` such that at least `k`
hypotheses `j` satisfy `K ≤ α * k * e j`. -/
theorem card_eBH : #(eBH e α) = Nat.findGreatest
    (fun k ↦ k ≤ #{j | (Fintype.card ι : ℝ≥0∞) ≤ α * k * e j}) (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp [Subsingleton.elim (eBH e α) ∅]
  rw [eBH_eq_weightedEBH, card_weightedEBH]
  simp only [card_univ, natCast_card_le_iff i]

/-- **The threshold form of e-BH** [WR22, Proposition 1]: e-BH rejects `i` exactly when
`K ≤ α * #(eBH e α) * e i`. For a level `α ∉ {0, ∞}` and a nonempty rejection set, this says that
`e i` is at least `K / (α * #(eBH e α))`. -/
theorem mem_eBH_iff_le_mul_card :
    i ∈ eBH e α ↔ (Fintype.card ι : ℝ≥0∞) ≤ α * #(eBH e α) * e i := by
  rw [eBH_eq_weightedEBH, mem_weightedEBH_iff_one_le_mul_card, natCast_card_le_iff i]
  exact and_iff_right (mem_univ i)

/-- **The order-statistics form of e-BH** [WR22, (5)]: for e-values `e : Fin K → ℝ≥0∞` in
nonincreasing order, so that `e j` is the `(j + 1)`-th largest e-value, e-BH rejects at least
`k ≥ 1` hypotheses exactly when some `j` with `k ≤ j + 1` satisfies `K ≤ α * (j + 1) * e j`.
That is, the number of rejections of e-BH is the largest rank `j + 1` with
`K ≤ α * (j + 1) * e j`, or `0` when there is none. -/
theorem _root_.Antitone.le_card_eBH_iff {K : ℕ} {e : Fin K → ℝ≥0∞} (he : Antitone e) {k : ℕ}
    (hk : 0 < k) :
    k ≤ #(eBH e α) ↔ ∃ j : Fin K, k ≤ j + 1 ∧ (K : ℝ≥0∞) ≤ α * (j + 1 : ℕ) * e j := by
  constructor
  · -- the largest rejected index `j` has `#(eBH e α) ≤ j + 1`, and passes the threshold of e-BH
    intro h
    have hne : (eBH e α).Nonempty := card_pos.1 (hk.trans_le h)
    have hn : #(eBH e α) ≤ (eBH e α).max' hne + 1 :=
      (card_le_card fun i hi ↦ mem_Iic.2 (le_max' _ i hi)).trans_eq (Fin.card_Iic _)
    have hj := mem_eBH_iff_le_mul_card.1 (max'_mem _ hne)
    rw [Fintype.card_fin] at hj
    exact ⟨_, h.trans hn, hj.trans (by gcongr)⟩
  · -- the `j + 1` largest e-values form a self-consistent set
    rintro ⟨j, hkj, hj⟩
    have hR : IsSelfConsistent e α (Iic j) := isSelfConsistent_iff.2 fun i hi ↦ by
      rw [Fin.card_Iic, Fintype.card_fin]
      exact hj.trans (mul_le_mul_right (he (mem_Iic.1 hi)) _)
    exact hkj.trans ((Fin.card_Iic j).symm.trans_le (card_le_card hR.subset_eBH))

/-- **e-BH for one hypothesis is the e-test**: it rejects exactly when `1 ≤ α * e i`. For a
level `α ∉ {0, ∞}`, this says that the e-value is at least `α⁻¹`. -/
theorem mem_eBH_iff_one_le_mul [Unique ι] : i ∈ eBH e α ↔ 1 ≤ α * e i :=
  ⟨isSelfConsistent_eBH.one_le_mul, fun h ↦
    mem_eBH_iff_exists.2 ⟨{i}, by simpa [isSelfConsistent_iff] using h, mem_singleton_self i⟩⟩

/-- At level `0`, e-BH rejects nothing. -/
@[simp]
theorem eBH_zero (e : ι → ℝ≥0∞) : eBH e 0 = ∅ :=
  eq_empty_of_forall_notMem fun i hi ↦ by
    have h := mem_eBH_iff_le_mul_card.1 hi
    rw [zero_mul, zero_mul] at h
    have : Nonempty ι := ⟨i⟩
    exact absurd h (not_le.2 (Nat.cast_pos.2 Fintype.card_pos))

/-- **e-BH is monotone** in the level and in the e-values. -/
theorem eBH_mono {e' : ι → ℝ≥0∞} {α' : ℝ≥0∞} (hα : α ≤ α') (he : e ≤ e') :
    eBH e α ⊆ eBH e' α' :=
  (isSelfConsistent_eBH.mono hα he).subset_eBH

/-- **e-BH rejects every infinite e-value** at a nonzero level. -/
theorem mem_eBH_of_eq_top (hα : α ≠ 0) (hi : e i = ∞) : i ∈ eBH e α :=
  mem_eBH_iff_exists.2 ⟨{i}, isSelfConsistent_iff.2 fun j hj ↦ by
    simp [mem_singleton.1 hj, hi, ENNReal.mul_top hα], mem_singleton_self i⟩

/-- **The leave-one-out identity of e-BH**: raising a rejected e-value to `∞` does not change the
e-BH rejection set. -/
theorem eBH_update_top [DecidableEq ι] (hi : i ∈ eBH e α) :
    eBH (Function.update e i ∞) α = eBH e α := by
  have hsub : eBH e α ⊆ eBH (Function.update e i ∞) α :=
    eBH_mono le_rfl (le_update_iff.2 ⟨le_top, fun _ _ ↦ le_rfl⟩)
  refine Subset.antisymm (IsSelfConsistent.subset_eBH fun j hj ↦ ?_) hsub
  rcases eq_or_ne j i with rfl | hji
  · exact (mem_eBH_iff_le_mul_card.1 hi).trans (by gcongr)
  · simpa [Function.update_of_ne hji] using isSelfConsistent_eBH j hj

/-- **The leave-one-out form of e-BH**: e-BH rejects `i` exactly when
`K ≤ α * #(eBH (update e i ∞) α) * e i`, the threshold of e-BH run with the e-value of `i` raised
to `∞`, which does not depend on `e i`. -/
theorem mem_eBH_iff_le_mul_card_eBH_update_top [DecidableEq ι] :
    i ∈ eBH e α ↔
      (Fintype.card ι : ℝ≥0∞) ≤ α * #(eBH (Function.update e i ∞) α) * e i := by
  refine ⟨fun hi ↦ by rw [eBH_update_top hi]; exact mem_eBH_iff_le_mul_card.1 hi, fun h ↦ ?_⟩
  -- Adding `i` to the rejection set with `e i` raised to `∞` gives a self-consistent set.
  set R := eBH (Function.update e i ∞) α
  have hR : (#R : ℝ≥0∞) ≤ #(insert i R) := Nat.cast_le.2 (card_le_card (subset_insert i R))
  refine (IsSelfConsistent.subset_eBH (R := insert i R) fun j hj ↦ ?_) (mem_insert_self i R)
  rcases eq_or_ne j i with rfl | hji
  · exact h.trans (by gcongr)
  · have hjR := (mem_insert.1 hj).resolve_left hji
    have := isSelfConsistent_eBH j hjR
    rw [Function.update_of_ne hji] at this
    exact this.trans (by gcongr)

/-- **The contribution of a hypothesis to the false discovery proportion of e-BH, leave-one-out**:
`𝟙{i ∈ eBH e α} / #(eBH e α) = 𝟙{K ≤ α * c * e i} / c`, with `c = #(eBH (update e i ∞) α)` the
number of rejections of e-BH run with the e-value of `i` raised to `∞`, which does not depend on
`e i`. -/
theorem ite_mem_eBH_inv_card_eq_update_top [DecidableEq ι] :
    (if i ∈ eBH e α then (#(eBH e α) : ℝ≥0∞)⁻¹ else 0) =
      if (Fintype.card ι : ℝ≥0∞) ≤ α * #(eBH (Function.update e i ∞) α) * e i then
        (#(eBH (Function.update e i ∞) α) : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hi : i ∈ eBH e α
  · rw [eBH_update_top hi]
    simp [hi, mem_eBH_iff_le_mul_card.1 hi]
  · simp [hi, mt mem_eBH_iff_le_mul_card_eBH_update_top.2 hi]

/-- **e-BH at a divided level** is e-BH applied to the divided e-values. -/
theorem eBH_div (e : ι → ℝ≥0∞) (α c : ℝ≥0∞) : eBH e (α / c) = eBH (fun i ↦ e i / c) α := by
  have h := isGreatest_eBH (e := e) (α := α / c)
  simp_rw [isSelfConsistent_div_iff] at h
  exact h.unique isGreatest_eBH

/-- **e-BH commutes with relabelling the hypotheses**: for a bijection `σ : κ ≃ ι`, e-BH applied
to `e ∘ σ` rejects `i` exactly when e-BH applied to `e` rejects `σ i`. -/
theorem mem_eBH_comp_equiv [Fintype κ] (σ : κ ≃ ι) {i : κ} : i ∈ eBH (e ∘ σ) α ↔ σ i ∈ eBH e α := by
  have hK : Fintype.card κ = Fintype.card ι := Fintype.card_congr σ
  have hc (k : ℕ) : #{j : κ | (Fintype.card ι : ℝ≥0∞) ≤ α * k * e (σ j)} =
      #{j : ι | (Fintype.card ι : ℝ≥0∞) ≤ α * k * e j} :=
    card_equiv σ fun j ↦ by simp
  simp only [eBH_def, mem_filter, mem_univ, true_and, Function.comp_apply, hK, hc]

/-- Relabelling the hypotheses does not change the number of rejections of e-BH. -/
theorem card_eBH_comp_equiv [Fintype κ] (σ : κ ≃ ι) : #(eBH (e ∘ σ) α) = #(eBH e α) :=
  card_equiv σ fun _ ↦ mem_eBH_comp_equiv σ

/-- **Relabelling the hypotheses does not change the false discovery proportion of e-BH**: for a
bijection `σ : κ ≃ ι` and a set `N` of true nulls, the false discovery proportion of e-BH applied
to `e` for the true nulls `σ '' N` is that of e-BH applied to `e ∘ σ` for the true nulls `N`. -/
theorem fdp_map_eBH_comp_equiv [Fintype κ] [DecidableEq ι] [DecidableEq κ] (σ : κ ≃ ι)
    (N : Finset κ) : fdp (N.map σ.toEmbedding) (eBH e α) = fdp N (eBH (e ∘ σ) α) := by
  have h : #(eBH (e ∘ σ) α ∩ N) = #(eBH e α ∩ N.map σ.toEmbedding) :=
    card_equiv σ fun i ↦ by simp [mem_eBH_comp_equiv]
  rw [fdp_def, fdp_def, h, card_eBH_comp_equiv]

/-- Relabelling the hypotheses does not change whether e-BH makes a rejection. -/
theorem eBH_comp_equiv_nonempty [Fintype κ] (σ : κ ≃ ι) :
    (eBH (e ∘ σ) α).Nonempty ↔ (eBH e α).Nonempty := by
  rw [← card_pos, card_eBH_comp_equiv, card_pos]

/-- The e-BH rejection set is measurable in measurable e-values. -/
theorem measurable_eBH {E : ι → Ω → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) (α : ℝ≥0∞) :
    Measurable fun ω ↦ eBH (E · ω) α := by
  have hset (c : Ω → ℝ≥0∞) (hc : Measurable c) :
      Measurable fun ω ↦ ({j | (Fintype.card ι : ℝ≥0∞) ≤ c ω * E j ω} : Finset ι) :=
    measurable_finset_iff.2 fun j ↦ by
      simpa using measurableSet_setOfPred.1 (measurableSet_le measurable_const (hc.mul (hE j)))
  -- The number of rejections `k*` is measurable, as a largest index of measurable conditions.
  have hk : Measurable fun ω ↦ Nat.findGreatest
      (fun k ↦ k ≤ #{j | (Fintype.card ι : ℝ≥0∞) ≤ α * k * E j ω}) (Fintype.card ι) :=
    measurable_findGreatest fun k _ ↦ measurableSet_le measurable_const
      ((Measurable.of_discrete (f := fun s : Finset ι ↦ #s)).comp (hset _ measurable_const))
  simp_rw [eBH_def]
  exact hset _ (measurable_const.mul (measurable_from_nat.comp hk))

/-- The e-BH rejection set is measurable in the e-values. -/
theorem measurable_eBH_id (α : ℝ≥0∞) : Measurable fun s : ι → ℝ≥0∞ ↦ eBH s α :=
  measurable_eBH (E := fun i (s : ι → ℝ≥0∞) ↦ s i) measurable_pi_apply α

/-- The number of rejections of e-BH is measurable in the e-values. -/
theorem measurable_card_eBH (α : ℝ≥0∞) :
    Measurable fun s : ι → ℝ≥0∞ ↦ (#(eBH s α) : ℝ≥0∞) :=
  (measurable_of_finite fun R : Finset ι ↦ (#R : ℝ≥0∞)).comp (measurable_eBH_id α)

/-! ### The threshold of e-BH -/

/-- **The threshold of e-BH** at level `α` for the e-values `e`: `K / (α * max k* 1)`, with `K`
the number of hypotheses and `k*` the number of rejections of e-BH. For a level `α ∉ {0, ∞}`, e-BH
rejects exactly the hypotheses whose e-values are at least this threshold
(`mem_eBH_iff_eBHThreshold_le`), and it is the threshold `t_α` of [WR22, (6)], the least `t` such
that `K / α ≤ t * max #{k | t ≤ e k} 1` (`isLeast_eBHThreshold`). -/
noncomputable def eBHThreshold (e : ι → ℝ≥0∞) (α : ℝ≥0∞) : ℝ≥0∞ :=
  Fintype.card ι / (α * max (#(eBH e α) : ℝ≥0∞) 1)

theorem eBHThreshold_def (e : ι → ℝ≥0∞) (α : ℝ≥0∞) :
    eBHThreshold e α = Fintype.card ι / (α * max (#(eBH e α) : ℝ≥0∞) 1) :=
  (rfl)

/-- For a level `α ∉ {0, ∞}`, `α` times the threshold of e-BH is `K / max k* 1`, with `k*` the
number of rejections. -/
theorem mul_eBHThreshold (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    α * eBHThreshold e α = Fintype.card ι / max (#(eBH e α) : ℝ≥0∞) 1 := by
  rw [eBHThreshold_def, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hα₀ hα]

/-- The threshold of e-BH times `max k* 1` is `K / α`: the factor `max k* 1 ∉ {0, ∞}` cancels. -/
private lemma eBHThreshold_mul_max_card_eBH :
    eBHThreshold e α * max (#(eBH e α) : ℝ≥0∞) 1 = Fintype.card ι / α := by
  rw [eBHThreshold_def, ENNReal.mul_comm_div, ← mul_div_assoc,
    ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]

/-- **The threshold form of e-BH** [WR22, Proposition 1]: for a level `α ∉ {0, ∞}`, e-BH rejects
`i` exactly when `e i` is at least the threshold `K / (α * max k* 1)`. -/
theorem mem_eBH_iff_eBHThreshold_le (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    i ∈ eBH e α ↔ eBHThreshold e α ≤ e i := by
  rw [eBHThreshold_def, ENNReal.div_le_iff (by positivity) (by finiteness), mul_comm (e i)]
  rcases (eBH e α).eq_empty_or_nonempty with h | h
  · -- With no rejection, `K ≤ α * e i` would make `{i}` self-consistent.
    refine ⟨fun hi ↦ by simp [h] at hi, fun hle ↦ ?_⟩
    have hsc : IsSelfConsistent e α {i} := isSelfConsistent_iff.2 fun j hj ↦ by
      simpa [mem_singleton.1 hj, h] using hle
    simpa [h] using hsc.subset_eBH (mem_singleton_self i)
  · rw [max_eq_left (Nat.one_le_cast.2 h.card_pos)]
    exact mem_eBH_iff_le_mul_card

/-- **e-BH rejects the e-values above its threshold** [WR22, Proposition 1]: for a level
`α ∉ {0, ∞}`, e-BH rejects the hypotheses whose e-values are at least `K / (α * max k* 1)`. -/
theorem eBH_eq_filter_eBHThreshold_le (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    eBH e α = ({k | eBHThreshold e α ≤ e k} : Finset ι) := by
  ext k
  rw [mem_filter, mem_eBH_iff_eBHThreshold_le hα₀ hα, and_iff_right (mem_univ k)]

/-- **The threshold of e-BH balances the number of e-values above it** [WR22, Proposition 1]: for
a level `α ∉ {0, ∞}`, the threshold `t` of e-BH satisfies `t * max #{k | t ≤ e k} 1 = K / α`. -/
theorem eBHThreshold_mul_max_card (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    eBHThreshold e α * max (#{k | eBHThreshold e α ≤ e k} : ℝ≥0∞) 1 = Fintype.card ι / α := by
  rw [← eBH_eq_filter_eBHThreshold_le hα₀ hα]
  exact eBHThreshold_mul_max_card_eBH

/-- **The threshold of e-BH is the least admissible one** [WR22, Proposition 1]: for a level
`α ∉ {0, ∞}`, the threshold `K / (α * max k* 1)` of e-BH is the least `t` such that
`K / α ≤ t * max #{k | t ≤ e k} 1`. -/
theorem isLeast_eBHThreshold (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    IsLeast {t | (Fintype.card ι : ℝ≥0∞) / α ≤ t * max (#{k | t ≤ e k} : ℝ≥0∞) 1}
      (eBHThreshold e α) := by
  refine ⟨(eBHThreshold_mul_max_card hα₀ hα).ge, fun t ht ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at ht
  rw [eBHThreshold_def, ENNReal.div_le_iff (by positivity) (by finiteness)]
  rcases Nat.eq_zero_or_pos #{k | t ≤ e k} with h0 | hpos
  · -- No e-value is at least `t`, so `K ≤ t * α`.
    rw [h0, Nat.cast_zero, max_eq_right zero_le_one, mul_one, ENNReal.div_le_iff hα₀ hα] at ht
    exact ht.trans (by gcongr; exact le_mul_of_one_le_right' (le_max_right _ _))
  · -- The e-values at least `t` form a self-consistent set, so there are at most `k*` of them.
    rw [max_eq_left (Nat.one_le_cast.2 hpos), ENNReal.div_le_iff hα₀ hα] at ht
    have hle : (Fintype.card ι : ℝ≥0∞) ≤ α * #{k | t ≤ e k} * t := ht.trans_eq (by ring)
    have hcard : (#{k | t ≤ e k} : ℝ≥0∞) ≤ max (#(eBH e α) : ℝ≥0∞) 1 :=
      le_max_of_le_left (Nat.cast_le.2 (card_le_card (isSelfConsistent_filter_le hle).subset_eBH))
    calc (Fintype.card ι : ℝ≥0∞) ≤ α * #{k | t ≤ e k} * t := hle
      _ ≤ α * max (#(eBH e α) : ℝ≥0∞) 1 * t := by gcongr
      _ = t * (α * max (#(eBH e α) : ℝ≥0∞) 1) := mul_comm _ _

/-- The threshold of e-BH is measurable in the e-values. -/
theorem measurable_eBHThreshold (α : ℝ≥0∞) : Measurable fun s : ι → ℝ≥0∞ ↦ eBHThreshold s α := by
  simp_rw [eBHThreshold_def]
  exact measurable_const.div (measurable_const.mul ((measurable_card_eBH α).max measurable_const))

/-- The threshold of e-BH is nonincreasing in the e-values: larger e-values make more rejections,
hence a lower threshold. -/
theorem antitone_eBHThreshold (α : ℝ≥0∞) : Antitone fun s : ι → ℝ≥0∞ ↦ eBHThreshold s α :=
  fun s s' hss' ↦ by
    simp_rw [eBHThreshold_def]
    gcongr
    exact eBH_mono le_rfl hss'

/-- The threshold of e-BH is one of the values `K / (α * j)`, `1 ≤ j ≤ K`, with `K` the number of
hypotheses. -/
theorem exists_eBHThreshold_eq [Nonempty ι] (e : ι → ℝ≥0∞) (α : ℝ≥0∞) :
    ∃ j ∈ Icc 1 (Fintype.card ι), eBHThreshold e α = Fintype.card ι / (α * j) :=
  ⟨max #(eBH e α) 1, mem_Icc.2 ⟨le_max_right _ _, max_le (card_le_univ _) Fintype.card_pos⟩, by
    rw [eBHThreshold_def, Nat.mono_cast.map_max, Nat.cast_one]⟩

end EBH

/-! ### Post-selection e-BH -/

section PostSelection

/-- **Post-selection e-BH is weighted e-BH** [WR22, §5.1]: e-BH run on the hypotheses of a set `S`
alone, at the amended level `α * #S / K` with `K` the number of all hypotheses, rejects the
hypotheses that weighted e-BH on `S` at level `α` rejects for the weights `1 / K`. -/
theorem map_eBH_subtype_eq_weightedEBH (e : ι → ℝ≥0∞) (α : ℝ≥0∞) (S : Finset ι) :
    (eBH (fun i : S ↦ e i) (α * #S / Fintype.card ι)).map (Embedding.subtype (· ∈ S)) =
      weightedEBH (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) e α S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hS : (#S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem hi)
  -- The amended level times the weight `1 / #S` of e-BH on `S` is `α / K`.
  have h (j : S) (_ : j ∈ univ) : α * #S / Fintype.card ι * (Fintype.card S : ℝ≥0∞)⁻¹ =
      α * (Fintype.card ι : ℝ≥0∞)⁻¹ := by
    calc α * #S / Fintype.card ι * (Fintype.card S : ℝ≥0∞)⁻¹
        = α * (Fintype.card ι : ℝ≥0∞)⁻¹ * (#S * (#S : ℝ≥0∞)⁻¹) := by
          rw [Fintype.card_coe, div_eq_mul_inv]; ring
      _ = α * (Fintype.card ι : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hS (ENNReal.natCast_ne_top _), mul_one]
  rw [eBH_eq_weightedEBH, weightedEBH_congr h]
  -- `(fun _ ↦ K⁻¹) ∘ Subtype.val` and `e ∘ Subtype.val` are the weights and e-values on `S`.
  exact (map_weightedEBH (Embedding.subtype (· ∈ S)) (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) e α
    univ).trans (by rw [univ_eq_attach, attach_map_val])

/-- **Post-selection e-BH is self-consistent** [WR22, §5.1]: e-BH run on the hypotheses of a set
`S` alone, at the amended level `α * #S / K` with `K` the number of all hypotheses, rejects a set
that is self-consistent at level `α` among all `K` hypotheses. -/
theorem isSelfConsistent_map_eBH_subtype (e : ι → ℝ≥0∞) (α : ℝ≥0∞) (S : Finset ι) :
    IsSelfConsistent e α
      ((eBH (fun i : S ↦ e i) (α * #S / Fintype.card ι)).map (Embedding.subtype (· ∈ S))) := by
  rw [map_eBH_subtype_eq_weightedEBH, isSelfConsistent_iff_isWeightedSelfConsistent]
  exact isWeightedSelfConsistent_weightedEBH

end PostSelection

/-! ### Compound e-variables -/

section Compound

variable {H H' : ι → Set (Measure Ω)} {E E' : ι → Ω → ℝ≥0∞}

/-- **Compound e-variables** for the hypotheses `H` [IWR, Definition 2.1; RW, Definition 9.1]:
measurable statistics `E i` whose expectations over the true nulls sum to at most the number `K`
of hypotheses, under every probability measure. -/
structure IsCompoundEVar (E : ι → Ω → ℝ≥0∞) (H : ι → Set (Measure Ω)) : Prop where
  /-- Each statistic is measurable. -/
  measurable (i : ι) : Measurable (E i)
  /-- The expectations of the statistics of the true nulls sum to at most `K`. -/
  sum_lintegral_le (P : Measure Ω) [IsProbabilityMeasure P] :
    ∑ i ∈ trueNulls H P, ∫⁻ ω, E i ω ∂P ≤ Fintype.card ι

/-- The expectations of e-variables over the true nulls sum to at most the number of true
nulls. -/
theorem sum_lintegral_le_card_trueNulls (hE : ∀ i, IsEVar (E i) (H i)) (P : Measure Ω) :
    ∑ i ∈ trueNulls H P, ∫⁻ ω, E i ω ∂P ≤ #(trueNulls H P) := by
  rw [cast_card]
  exact sum_le_sum fun i hi ↦ (hE i).lintegral_le_one (mem_trueNulls.1 hi)

/-- **E-variables are compound e-variables** [IWR, §2; RW, §9.1]. -/
theorem IsCompoundEVar.of_isEVar (hE : ∀ i, IsEVar (E i) (H i)) : IsCompoundEVar E H where
  measurable i := (hE i).measurable
  sum_lintegral_le P _ := (sum_lintegral_le_card_trueNulls hE P).trans
    (Nat.cast_le.2 (card_le_univ _))

/-- Compound e-variables for `H` are compound e-variables for smaller hypotheses. -/
theorem IsCompoundEVar.anti_set (hE : IsCompoundEVar E H) (hH : ∀ i, H' i ⊆ H i) :
    IsCompoundEVar E H' where
  measurable := hE.measurable
  sum_lintegral_le P _ := (sum_le_sum_of_subset fun i hi ↦
    mem_trueNulls.2 (hH i (mem_trueNulls.1 hi))).trans (hE.sum_lintegral_le P)

/-- Measurable statistics below compound e-variables are compound e-variables. -/
theorem IsCompoundEVar.of_le (hE : IsCompoundEVar E H) (hE' : ∀ i, Measurable (E' i))
    (hle : ∀ i ω, E' i ω ≤ E i ω) : IsCompoundEVar E' H where
  measurable := hE'
  sum_lintegral_le P _ :=
    (sum_le_sum fun i _ ↦ lintegral_mono (hle i)).trans (hE.sum_lintegral_le P)

/-- **Compound e-variables and e-collections** [XSF+26, Proposition 24]: statistics are
compound e-variables exactly when their means `S ↦ ∑ i ∈ S, E i / K`, the weighted e-collection
for the weights `1 / K`, form an e-collection. -/
theorem isCompoundEVar_iff_isECollection :
    IsCompoundEVar E H ↔
      IsECollection (weightedECollection (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) E) H := by
  have hle (hE : ∀ i, Measurable (E i)) (P : Measure Ω) :
      ∫⁻ ω, weightedECollection (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) E (trueNulls H P) ω ∂P ≤ 1 ↔
        ∑ i ∈ trueNulls H P, ∫⁻ ω, E i ω ∂P ≤ Fintype.card ι := by
    rw [lintegral_weightedECollection fun i _ ↦ (hE i).aemeasurable, ← mul_sum]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp [Finset.eq_empty_of_isEmpty (trueNulls H P)]
    rw [ENNReal.inv_mul_le_iff (natCast_card_ne_zero i) (ENNReal.natCast_ne_top _), mul_one]
  refine ⟨fun h ↦ ⟨fun S ↦ measurable_weightedECollection fun i _ ↦ h.measurable i,
    weightedECollection_empty _ _, fun P _ ↦ (hle h.measurable P).2 (h.sum_lintegral_le P)⟩,
    fun h ↦ ?_⟩
  -- The statistic of `{i}` is `E i / K`, from which `E i` is recovered.
  have hE (i : ι) : Measurable (E i) := by
    have := (h.measurable {i}).const_mul (Fintype.card ι : ℝ≥0∞)
    simpa [← mul_assoc, ENNReal.mul_inv_cancel (natCast_card_ne_zero i)
      (ENNReal.natCast_ne_top _)] using this
  exact ⟨hE, fun P _ ↦ (hle hE P).1 (h.lintegral_le_one P)⟩

/-- **Statistics dominated by an e-collection are compound e-variables** [XSF+26,
Proposition 26]: measurable statistics whose sum over the true nulls is almost surely at most `K`
times the statistic of the true nulls of an e-collection, under every probability measure, are
compound e-variables. -/
theorem IsECollection.isCompoundEVar_of_ae_sum_le {e : Finset ι → Ω → ℝ≥0∞}
    (he : IsECollection e H) (hE : ∀ i, Measurable (E i))
    (hle : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      ∀ᵐ ω ∂P, ∑ i ∈ trueNulls H P, E i ω ≤ Fintype.card ι * e (trueNulls H P) ω) :
    IsCompoundEVar E H where
  measurable := hE
  sum_lintegral_le P _ := by
    calc ∑ i ∈ trueNulls H P, ∫⁻ ω, E i ω ∂P = ∫⁻ ω, ∑ i ∈ trueNulls H P, E i ω ∂P :=
          (lintegral_finsetSum _ fun i _ ↦ hE i).symm
      _ ≤ ∫⁻ ω, Fintype.card ι * e (trueNulls H P) ω ∂P := lintegral_mono_ae (hle P)
      _ = Fintype.card ι * ∫⁻ ω, e (trueNulls H P) ω ∂P :=
          lintegral_const_mul _ (he.measurable _)
      _ ≤ Fintype.card ι := mul_le_of_le_one_right' (he.lintegral_le_one P)

/-- Compound e-variables give the e-collection of their means `S ↦ ∑ i ∈ S, E i / K`, the
weighted e-collection for the weights `1 / K`. -/
theorem IsCompoundEVar.isECollection (hE : IsCompoundEVar E H) :
    IsECollection (weightedECollection (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) E) H :=
  isCompoundEVar_iff_isECollection.1 hE

end Compound

/-! ### Compound p-variables -/

section CompoundPVar

variable {H H' : ι → Set (Measure Ω)} {p p' : ι → Ω → ℝ≥0∞} {f : ℝ≥0∞ → ℝ≥0∞}

/-- **Compound p-variables** for the hypotheses `H` [IWR, Definition 2.1]: measurable statistics
`p i` whose probabilities `P {ω | p i ω ≤ t}` over the true nulls sum to at most `K * t`, with `K`
the number of hypotheses, for every threshold `t` and under every probability measure `P`. The
bound holds for every `t ≥ 1`, so that it is a condition on the thresholds `t < 1`
(`isCompoundPVar_iff_forall_lt_one`). -/
structure IsCompoundPVar (p : ι → Ω → ℝ≥0∞) (H : ι → Set (Measure Ω)) : Prop where
  /-- Each statistic is measurable. -/
  measurable (i : ι) : Measurable (p i)
  /-- The probabilities that the statistics of the true nulls are at most `t` sum to at most
  `K * t`. -/
  sum_measure_le (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ≥0∞) :
    ∑ i ∈ trueNulls H P, P {ω | p i ω ≤ t} ≤ Fintype.card ι * t

/-- **Compound p-variables from the thresholds `t < 1`** [IWR, Definition 2.1]: measurable
statistics are compound p-variables exactly when, under every probability measure `P` and for every
`t < 1`, the probabilities `P {ω | p i ω ≤ t}` over the true nulls sum to at most `K * t`. -/
theorem isCompoundPVar_iff_forall_lt_one :
    IsCompoundPVar p H ↔ (∀ i, Measurable (p i)) ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P], ∀ t < 1,
        ∑ i ∈ trueNulls H P, P {ω | p i ω ≤ t} ≤ Fintype.card ι * t := by
  refine ⟨fun h ↦ ⟨h.measurable, fun P _ t _ ↦ h.sum_measure_le P t⟩,
    fun h ↦ ⟨h.1, fun P _ t ↦ ?_⟩⟩
  rcases lt_or_ge t 1 with ht | ht
  · exact h.2 P t ht
  · calc ∑ i ∈ trueNulls H P, P {ω | p i ω ≤ t} ≤ ∑ _i ∈ trueNulls H P, 1 :=
          sum_le_sum fun _ _ ↦ prob_le_one
      _ ≤ Fintype.card ι * 1 := by simpa using card_le_univ (trueNulls H P)
      _ ≤ Fintype.card ι * t := by gcongr

/-- **P-variables are compound p-variables** [IWR, §2]. -/
theorem IsCompoundPVar.of_isPVar (hp : ∀ i, IsPVar (p i) (H i)) : IsCompoundPVar p H where
  measurable i := (hp i).measurable
  sum_measure_le P _ t := by
    calc ∑ i ∈ trueNulls H P, P {ω | p i ω ≤ t} ≤ ∑ _i ∈ trueNulls H P, t :=
          sum_le_sum fun i hi ↦ (hp i).measure_le_le P (mem_trueNulls.1 hi) t
      _ = #(trueNulls H P) * t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card ι * t := by gcongr; exact card_le_univ _

/-- Compound p-variables for `H` are compound p-variables for smaller hypotheses. -/
theorem IsCompoundPVar.anti_set (hp : IsCompoundPVar p H) (hH : ∀ i, H' i ⊆ H i) :
    IsCompoundPVar p H' where
  measurable := hp.measurable
  sum_measure_le P _ t := (sum_le_sum_of_subset fun i hi ↦
    mem_trueNulls.2 (hH i (mem_trueNulls.1 hi))).trans (hp.sum_measure_le P t)

/-- Measurable statistics above compound p-variables are compound p-variables. -/
theorem IsCompoundPVar.of_le (hp : IsCompoundPVar p H) (hp' : ∀ i, Measurable (p' i))
    (hle : ∀ i ω, p i ω ≤ p' i ω) : IsCompoundPVar p' H where
  measurable := hp'
  sum_measure_le P _ t := (sum_le_sum fun i _ ↦ measure_mono fun ω hω ↦
    (hle i ω).trans hω).trans (hp.sum_measure_le P t)

/-- **Calibrated compound p-variables are compound e-variables** [IWR, Theorem 2.3]: if the `p i`
are compound p-variables for `H` and `f` is an e-variable for the super-uniform null, then the
`f ∘ p i` are compound e-variables for `H`. The calibrators of [IWR], which are nonincreasing, are
such e-variables (`isEVar_superUniformNull_iff_of_antitone`). The same `f` is used for all
hypotheses, and nothing is assumed on the dependence of the `p i`. -/
theorem IsCompoundPVar.isCompoundEVar_comp (hp : IsCompoundPVar p H)
    (hf : IsEVar f superUniformNull) : IsCompoundEVar (fun i ↦ f ∘ p i) H where
  measurable i := hf.measurable.comp (hp.measurable i)
  sum_lintegral_le P _ := by
    classical
    -- Replace the statistics of the false nulls by `∞`, which is above every threshold `t < 1`.
    let q (i : ι) : Ω → ℝ≥0∞ := if P ∈ H i then p i else fun _ ↦ ∞
    have hq (i : ι) : Measurable (q i) := by
      by_cases hi : P ∈ H i <;> simp [q, hi, hp.measurable i]
    have hqp (t : ℝ≥0∞) (ht : t < 1) :
        ∑ i, P {ω | q i ω ≤ t} = ∑ i ∈ trueNulls H P, P {ω | p i ω ≤ t} := by
      rw [← sum_subset (subset_univ (trueNulls H P)) fun i _ hi ↦ by
        simp [q, mt mem_trueNulls.2 hi, ht.ne_top]]
      exact sum_congr rfl fun i hi ↦ by simp [q, mem_trueNulls.1 hi]
    calc ∑ i ∈ trueNulls H P, ∫⁻ ω, (f ∘ p i) ω ∂P
        = ∑ i ∈ trueNulls H P, ∫⁻ ω, f (q i ω) ∂P :=
          sum_congr rfl fun i hi ↦ by simp [q, mem_trueNulls.1 hi]
      _ ≤ ∑ i, ∫⁻ ω, f (q i ω) ∂P := sum_le_sum_of_subset (subset_univ _)
      _ ≤ Fintype.card ι := hf.sum_lintegral_comp_le_card_of_sum_measure_le hq fun t ht ↦
          (hqp t ht).trans_le (hp.sum_measure_le P t)

end CompoundPVar

/-! ### False discovery rate control by self-consistent procedures -/

section FDR

variable [DecidableEq ι] {H : ι → Set (Measure Ω)} {E : ι → Ω → ℝ≥0∞} {α : ℝ≥0∞}
  {D : Ω → Finset ι}

/-- **The post-hoc false discovery rate of self-consistent procedures** [RW, Theorem 9.11]: for
rejection sets `D k ω` self-consistent at levels `α k`, and a set `N` of hypotheses whose
statistics `E i` are almost everywhere measurable for a measure `P`, the expected largest ratio of
the false discovery proportion to the level is at most `(∑ i ∈ N, ∫⁻ E i) / K`. The level may thus
be chosen after seeing the data. -/
theorem lintegral_iSup_fdp_div_le_of_isSelfConsistent {P : Measure Ω} {N : Finset ι}
    (hE : ∀ i ∈ N, AEMeasurable (E i) P) {α : κ → ℝ≥0∞} {D : κ → Ω → Finset ι}
    (hD : ∀ k ω, IsSelfConsistent (E · ω) (α k) (D k ω)) :
    ∫⁻ ω, ⨆ k, fdp N (D k ω) / α k ∂P ≤ (∑ i ∈ N, ∫⁻ ω, E i ω ∂P) / Fintype.card ι :=
  (lintegral_iSup_fdp_div_le_of_isWeightedSelfConsistent hE
    fun k ω ↦ isSelfConsistent_iff_isWeightedSelfConsistent.1 (hD k ω)).trans_eq
    (by rw [← mul_sum, ← ENNReal.div_eq_inv_mul])

/-- **The false discovery rate of a self-consistent procedure** [WR22, Proposition 2; RW,
Theorem 9.11]: for rejection sets `D ω` self-consistent at level `α`, and a set `N` of hypotheses
whose statistics `E i` are almost everywhere measurable for a measure `P`, the expected false
discovery proportion is at most `α * (∑ i ∈ N, ∫⁻ E i) / K`. -/
theorem lintegral_fdp_le_of_isSelfConsistent {P : Measure Ω} {N : Finset ι}
    (hE : ∀ i ∈ N, AEMeasurable (E i) P) (hD : ∀ ω, IsSelfConsistent (E · ω) α (D ω)) :
    ∫⁻ ω, fdp N (D ω) ∂P ≤ α * (∑ i ∈ N, ∫⁻ ω, E i ω ∂P) / Fintype.card ι :=
  (lintegral_fdp_le_of_isWeightedSelfConsistent hE
    fun ω ↦ isSelfConsistent_iff_isWeightedSelfConsistent.1 (hD ω)).trans_eq
    (by rw [← mul_sum, ← ENNReal.div_eq_inv_mul, mul_div_assoc])

/-- **Post-hoc false discovery rate control with compound e-variables** [RW, Theorem 9.11]: for
rejection sets `D k ω` self-consistent at levels `α k` for compound e-variables, the expected
largest ratio of the false discovery proportion of the true nulls to the level is at most one,
under every probability measure. This is the post-hoc e-Closure Principle for the e-collection
of the means. -/
theorem IsCompoundEVar.lintegral_iSup_fdp_div_le_one (hE : IsCompoundEVar E H)
    {α : κ → ℝ≥0∞} {D : κ → Ω → Finset ι} (hD : ∀ k ω, IsSelfConsistent (E · ω) (α k) (D k ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∫⁻ ω, ⨆ k, fdp (trueNulls H P) (D k ω) / α k ∂P ≤ 1 :=
  (lintegral_mono fun ω ↦ iSup_le fun k ↦ le_iSup_of_le k (le_iSup₂_of_le (D k ω)
    (hD k ω).mem_eClosure le_rfl)).trans
    (hE.isECollection.lintegral_iSup_div_le_one (fun _ ↦ fdp) α P)

/-- **False discovery rate control with compound e-variables** [RW, Theorem 9.11; IWR,
Theorem 4.3]: a rejection procedure self-consistent at level `α` for compound e-variables has
false discovery rate at most `α` under every probability measure, whatever the dependence of the
statistics. This is the e-Closure Principle for the e-collection of the means. -/
theorem IsCompoundEVar.lintegral_fdp_le (hE : IsCompoundEVar E H)
    (hD : ∀ ω, IsSelfConsistent (E · ω) α (D ω)) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∫⁻ ω, fdp (trueNulls H P) (D ω) ∂P ≤ α :=
  (lintegral_mono fun ω ↦ le_iSup₂_of_le (f := fun R _ ↦ fdp (trueNulls H P) R) (D ω)
    (hD ω).mem_eClosure le_rfl).trans (hE.isECollection.lintegral_biSup_eClosure_le fdp α P)

/-- **False discovery rate control with e-variables** [WR22, Proposition 2]: a rejection procedure
self-consistent at level `α` for e-variables has false discovery rate at most `α * #N / K`, with
`N` the true nulls, under every measure and whatever the dependence of the e-variables. -/
theorem lintegral_fdp_le_of_isEVar (hE : ∀ i, IsEVar (E i) (H i))
    (hD : ∀ ω, IsSelfConsistent (E · ω) α (D ω)) (P : Measure Ω) :
    ∫⁻ ω, fdp (trueNulls H P) (D ω) ∂P ≤ α * #(trueNulls H P) / Fintype.card ι :=
  (lintegral_fdp_le_of_isWeightedSelfConsistent_of_isEVar (fun i _ ↦ hE i)
    (fun _ ↦ mem_trueNulls.1) fun ω ↦
      isSelfConsistent_iff_isWeightedSelfConsistent.1 (hD ω)).trans_eq
    (by rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv])

/-- **Post-hoc false discovery rate control with e-variables** [RW, Theorem 9.11]: for rejection
sets `D k ω` self-consistent at levels `α k` for e-variables, the expected largest ratio of the
false discovery proportion to the level is at most `#N / K`, with `N` the true nulls. -/
theorem lintegral_iSup_fdp_div_le_of_isEVar (hE : ∀ i, IsEVar (E i) (H i)) {α : κ → ℝ≥0∞}
    {D : κ → Ω → Finset ι} (hD : ∀ k ω, IsSelfConsistent (E · ω) (α k) (D k ω))
    (P : Measure Ω) :
    ∫⁻ ω, ⨆ k, fdp (trueNulls H P) (D k ω) / α k ∂P ≤
      #(trueNulls H P) / Fintype.card ι :=
  (lintegral_iSup_fdp_div_le_of_isWeightedSelfConsistent_of_isEVar (fun i _ ↦ hE i)
    (fun _ ↦ mem_trueNulls.1) fun k ω ↦
      isSelfConsistent_iff_isWeightedSelfConsistent.1 (hD k ω)).trans_eq
    (by rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv])

/-- **False discovery rate control by e-BH with compound e-variables** [IWR, Theorem 4.3; RW,
Theorem 9.11]. -/
theorem IsCompoundEVar.lintegral_fdp_eBH_le (hE : IsCompoundEVar E H) (α : ℝ≥0∞) (P : Measure Ω)
    [IsProbabilityMeasure P] : ∫⁻ ω, fdp (trueNulls H P) (eBH (E · ω) α) ∂P ≤ α :=
  hE.lintegral_fdp_le (fun _ ↦ isSelfConsistent_eBH) P

/-- **False discovery rate control by e-BH with e-variables** [WR22, Theorem 2]: e-BH applied to
arbitrarily dependent e-variables has false discovery rate at most `α * #N / K`, with `N` the true
nulls. -/
theorem lintegral_fdp_eBH_le_of_isEVar (hE : ∀ i, IsEVar (E i) (H i)) (α : ℝ≥0∞)
    (P : Measure Ω) :
    ∫⁻ ω, fdp (trueNulls H P) (eBH (E · ω) α) ∂P ≤ α * #(trueNulls H P) / Fintype.card ι :=
  lintegral_fdp_le_of_isEVar hE (fun _ ↦ isSelfConsistent_eBH) P

/-- **The false discovery proportion of e-BH through its threshold** [WR22, (35)]: for a level
`α ≠ ∞` and the threshold `t = K / (α * max k* 1)` of e-BH, the false discovery proportion
of e-BH for a set `N` of hypotheses is `α / K * ∑ k ∈ N, t * 𝟙{t ≤ e k}`. -/
theorem fdp_eBH_eq {e : ι → ℝ≥0∞} (hα : α ≠ ∞) (N : Finset ι) :
    fdp N (eBH e α) = α / Fintype.card ι * ∑ k ∈ N,
      if eBHThreshold e α ≤ e k then eBHThreshold e α else 0 := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp [eBH_zero, fdp_empty_right]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp [Subsingleton.elim N ∅]
  have hR : eBH e α ∩ N = {k ∈ N | eBHThreshold e α ≤ e k} := by
    ext k
    rw [mem_inter, mem_filter, mem_eBH_iff_eBHThreshold_le hα₀ hα, and_comm]
  -- `α / K * t = (max k* 1)⁻¹`, the weight of each false discovery.
  have ht : α / Fintype.card ι * eBHThreshold e α = (max (#(eBH e α) : ℝ≥0∞) 1)⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, eBHThreshold_mul_max_card_eBH,
      ENNReal.div_mul_div_cancel (natCast_card_ne_zero i) (by finiteness), ENNReal.div_self hα₀ hα]
  rw [fdp_def, hR, ← sum_filter, sum_const]
  rw [nsmul_eq_mul, mul_left_comm, ht, div_eq_mul_inv]

/-- **The false discovery rate of e-BH through its threshold** [WR22, proof of Theorem 3]: for
statistics `E k` with any dependence, almost everywhere measurable for a measure `P`, a level
`α ≠ ∞` and the threshold `t ω` of e-BH applied to `E · ω`, the expected false discovery
proportion of e-BH for a set `N` of hypotheses is `α / K * ∑ k ∈ N, 𝔼[t * 𝟙{t ≤ E k}]`. -/
theorem lintegral_fdp_eBH_eq {P : Measure Ω} (hE : ∀ k, AEMeasurable (E k) P) (hα : α ≠ ∞)
    (N : Finset ι) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P = α / Fintype.card ι * ∑ k ∈ N,
      ∫⁻ ω, (if eBHThreshold (E · ω) α ≤ E k ω then eBHThreshold (E · ω) α else 0) ∂P := by
  -- Each term is a measurable function of the vector of statistics.
  have hterm (k : ι) : AEMeasurable (fun ω ↦
      if eBHThreshold (E · ω) α ≤ E k ω then eBHThreshold (E · ω) α else 0) P :=
    (Measurable.ite (measurableSet_le (measurable_eBHThreshold α) (measurable_pi_apply k))
      (measurable_eBHThreshold α) measurable_const).comp_aemeasurable
      (AEMeasurable.of_eval hE)
  simp_rw [fdp_eBH_eq hα]
  rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun k _ ↦ hterm k),
    lintegral_finsetSum' _ fun k _ ↦ hterm k]

/-- **The false discovery rate of e-BH at the level `∞`**: for statistics `E k`, almost
everywhere measurable for a measure `P`, the false discovery rate of e-BH at the level `∞`, for a
set `N` of hypotheses, is at most the sum over `N` of the probabilities that the statistics are
nonzero. -/
theorem lintegral_fdp_eBH_top_le {P : Measure Ω} (hE : ∀ k, AEMeasurable (E k) P)
    (N : Finset ι) :
    ∫⁻ ω, fdp N (eBH (E · ω) ⊤) ∂P ≤ ∑ k ∈ N, P {ω | E k ω ≠ 0} := by
  have hmeas (k : ι) : NullMeasurableSet {ω | E k ω ≠ 0} P :=
    (hE k).nullMeasurable (measurableSet_singleton 0).compl
  calc ∫⁻ ω, fdp N (eBH (E · ω) ⊤) ∂P
      ≤ ∫⁻ ω, ∑ k ∈ N, {ω | E k ω ≠ 0}.indicator 1 ω ∂P :=
        lintegral_mono fun ω ↦ fdp_le_sum_of_forall_inv_card_le fun k hk ↦ by
          -- A rejection `k` has `(#R)⁻¹ ≤ ∞ * (E k ω / K)`, so `E k ω ≠ 0`, and `(#R)⁻¹ ≤ 1`.
          have hkR := (mem_inter.1 hk).1
          have hk0 : ω ∈ {ω | E k ω ≠ 0} := Set.mem_ofPred.2 fun h0 ↦ by
            simpa [h0] using isSelfConsistent_eBH.inv_card_le hkR
          rw [Set.indicator_of_mem hk0, Pi.one_apply]
          exact ENNReal.inv_le_one.2 (Nat.one_le_cast.2 (card_pos.2 ⟨k, hkR⟩))
    _ = ∑ k ∈ N, P {ω | E k ω ≠ 0} := by
        rw [lintegral_finsetSum' _ fun k _ ↦
          AEMeasurable.indicator₀ (f := 1) aemeasurable_one (hmeas k)]
        exact Finset.sum_congr rfl fun k _ ↦ lintegral_indicator_one₀ (hmeas k)

/-- **False discovery rate control by post-selection e-BH with compound e-variables**: for any
selection `S ω` of hypotheses, e-BH run on the compound e-variables of the hypotheses of `S ω`
alone, at the amended level `α * #(S ω) / K`, has false discovery rate at most `α` under every
probability measure, whatever the dependence of the statistics and the selection. -/
theorem IsCompoundEVar.lintegral_fdp_map_eBH_subtype_le (hE : IsCompoundEVar E H) (α : ℝ≥0∞)
    (S : Ω → Finset ι) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∫⁻ ω, fdp (trueNulls H P) ((eBH (fun i : S ω ↦ E i ω) (α * #(S ω) / Fintype.card ι)).map
      (Embedding.subtype (· ∈ S ω))) ∂P ≤ α :=
  hE.lintegral_fdp_le (fun ω ↦ isSelfConsistent_map_eBH_subtype _ α (S ω)) P

/-- **False discovery rate control by post-selection e-BH with e-variables** [WR22, §5.1]: for any
selection `S ω` of hypotheses, e-BH run on the e-variables of the hypotheses of `S ω` alone, at the
amended level `α * #(S ω) / K`, has false discovery rate at most `α * #N / K`, with `N` the true
nulls, under every measure and whatever the dependence of the e-variables and the selection. -/
theorem lintegral_fdp_map_eBH_subtype_le_of_isEVar (hE : ∀ i, IsEVar (E i) (H i)) (α : ℝ≥0∞)
    (S : Ω → Finset ι) (P : Measure Ω) :
    ∫⁻ ω, fdp (trueNulls H P) ((eBH (fun i : S ω ↦ E i ω) (α * #(S ω) / Fintype.card ι)).map
      (Embedding.subtype (· ∈ S ω))) ∂P ≤ α * #(trueNulls H P) / Fintype.card ι :=
  lintegral_fdp_le_of_isEVar hE (fun ω ↦ isSelfConsistent_map_eBH_subtype _ α (S ω)) P

end FDR

/-! ### Universality of e-BH -/

section Universality

variable [DecidableEq ι] {H : ι → Set (Measure Ω)} {α : ℝ≥0∞} {R S : Finset ι} {i : ι}

/-- **The universal compound e-values** of a rejection set `R` at level `α` [IWR, (4); RW, (9.3);
XSF+26, (10)]: `K * 𝟙{i ∈ R} / (α * max #R 1)`, with `K` the number of hypotheses. -/
noncomputable def universalEValue (α : ℝ≥0∞) (R : Finset ι) (i : ι) : ℝ≥0∞ :=
  if i ∈ R then (Fintype.card ι : ℝ≥0∞) / (α * max (#R : ℝ≥0∞) 1) else 0

theorem universalEValue_def (α : ℝ≥0∞) (R : Finset ι) (i : ι) :
    universalEValue α R i =
      if i ∈ R then (Fintype.card ι : ℝ≥0∞) / (α * max (#R : ℝ≥0∞) 1) else 0 :=
  (rfl)

@[simp]
theorem universalEValue_of_mem (hi : i ∈ R) :
    universalEValue α R i = (Fintype.card ι : ℝ≥0∞) / (α * #R) := by
  simp only [universalEValue_def, hi, ↓reduceIte]
  rw [max_eq_left (Nat.one_le_cast.2 (card_pos.2 ⟨i, hi⟩))]

@[simp]
theorem universalEValue_of_notMem (hi : i ∉ R) : universalEValue α R i = 0 := by
  simp [universalEValue_def, hi]

/-- The universal compound e-values of the members of `S` sum to `K / α` times the false
discovery proportion of `R` when the set of true nulls is `S`. -/
theorem sum_universalEValue (α : ℝ≥0∞) (R S : Finset ι) :
    ∑ i ∈ S, universalEValue α R i = Fintype.card ι / α * fdp S R := by
  simp [universalEValue_def, fdp_def, sum_ite_mem, div_eq_mul_inv, ENNReal.mul_inv, inter_comm,
    mul_assoc, mul_left_comm]

/-- The universal compound e-values of a measurable rejection procedure are measurable. -/
theorem measurable_universalEValue {R : Ω → Finset ι} (hR : Measurable R) (α : ℝ≥0∞) (i : ι) :
    Measurable fun ω ↦ universalEValue α (R ω) i :=
  (Measurable.of_discrete (f := fun R : Finset ι ↦ universalEValue α R i)).comp hR

/-- The e-BH procedure applied to the universal compound e-values of `R` rejects exactly `R`, for
a level `α ∉ {0, ∞}` [IWR, proof of Theorem 4.4]. -/
theorem eBH_universalEValue (hα₀ : α ≠ 0) (hα : α ≠ ∞) (R : Finset ι) :
    eBH (universalEValue α R) α = R := by
  refine subset_antisymm (fun i hi ↦ ?_) (IsSelfConsistent.subset_eBH fun i hi ↦ ?_)
  · -- A hypothesis outside `R` has e-value `0`, below every positive threshold.
    by_contra hiR
    exact natCast_card_ne_zero i (by simpa [hiR] using mem_eBH_iff_le_mul_card.1 hi)
  · have hR0 : α * (#R : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero hα₀ (Nat.cast_ne_zero.2 (card_ne_zero_of_mem hi))
    rw [universalEValue_of_mem hi, ENNReal.mul_div_cancel hR0
      (ENNReal.mul_ne_top hα (ENNReal.natCast_ne_top _))]

/-- **From false discovery rate control to compound e-variables** [RW, Theorem 9.18; IWR, proof
of Theorem 4.4]: if a measurable rejection procedure `R` has false discovery rate at most `α`
under every probability measure, then its universal compound e-values are compound
e-variables. -/
theorem isCompoundEVar_universalEValue {R : Ω → Finset ι} (hR : Measurable R)
    (hfdr : ∀ (P : Measure Ω) [IsProbabilityMeasure P], ∫⁻ ω, fdp (trueNulls H P) (R ω) ∂P ≤ α) :
    IsCompoundEVar (fun i ω ↦ universalEValue α (R ω) i) H where
  measurable := measurable_universalEValue hR α
  sum_lintegral_le P _ := by
    rw [← lintegral_finsetSum _ fun i _ ↦ measurable_universalEValue hR α i]
    simp_rw [sum_universalEValue]
    rw [lintegral_const_mul (f := fun ω ↦ fdp (trueNulls H P) (R ω)) _
      ((Measurable.of_discrete (f := fdp (trueNulls H P))).comp hR)]
    calc (Fintype.card ι : ℝ≥0∞) / α * ∫⁻ ω, fdp (trueNulls H P) (R ω) ∂P
        ≤ Fintype.card ι / α * α := by gcongr; exact hfdr P
      _ ≤ Fintype.card ι := (mul_comm _ _).trans_le ENNReal.mul_div_le

/-- **The universal compound e-values of a member of an e-closure** [XSF+26, Proposition 26]: if
`R` belongs to the e-closure of `e` for the false discovery proportion at level `α`, then the
universal compound e-values of `R` over every set `S` of hypotheses sum to at most `K * e S`. -/
theorem sum_universalEValue_le_of_mem_eClosure {e : Finset ι → Ω → ℝ≥0∞} {ω : Ω}
    (hR : R ∈ eClosure fdp α e ω) (S : Finset ι) :
    ∑ i ∈ S, universalEValue α R i ≤ Fintype.card ι * e S ω := by
  rw [sum_universalEValue]
  calc (Fintype.card ι : ℝ≥0∞) / α * fdp S R ≤ Fintype.card ι / α * (α * e S ω) := by
        gcongr; exact ProbabilityTheory.mem_eClosure.1 hR S
    _ = Fintype.card ι / α * α * e S ω := (mul_assoc ..).symm
    _ ≤ Fintype.card ι * e S ω := by
        gcongr; exact (mul_comm _ _).trans_le ENNReal.mul_div_le

/-- **The universality of e-BH with compound e-variables** [IWR, Theorem 4.4; RW,
Theorems 9.18–9.19]: for a level `α ∉ {0, ∞}`, a measurable rejection procedure controls the
false discovery rate at level `α` under every probability measure exactly when it is the e-BH
procedure applied to some compound e-variables. -/
theorem forall_lintegral_fdp_le_iff_exists_isCompoundEVar (hα₀ : α ≠ 0) (hα : α ≠ ∞)
    {R : Ω → Finset ι} (hR : Measurable R) :
    (∀ (P : Measure Ω) [IsProbabilityMeasure P], ∫⁻ ω, fdp (trueNulls H P) (R ω) ∂P ≤ α) ↔
      ∃ E, IsCompoundEVar E H ∧ ∀ ω, eBH (E · ω) α = R ω := by
  refine ⟨fun hfdr ↦ ⟨_, isCompoundEVar_universalEValue hR hfdr,
    fun ω ↦ eBH_universalEValue hα₀ hα (R ω)⟩, fun ⟨E, hE, hER⟩ P _ ↦ ?_⟩
  simpa only [hER] using hE.lintegral_fdp_eBH_le α P

end Universality

end ProbabilityTheory
