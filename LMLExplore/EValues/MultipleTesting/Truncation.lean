/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH.Basic
import LMLExplore.Basic.ENNReal.BigOperators
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add

/-!
# The truncation of e-values to the grid of e-BH

For `K` hypotheses, a set `R` self-consistent at level `α` for the e-values `e` (in particular the
e-BH rejection set) contains only hypotheses `k` with `K / #R ≤ α * e k`, and `K / #R` lies in the
grid `{K / j | 1 ≤ j ≤ K}`. The truncation `T` of [WR22, (7)] rounds a value down to this grid, or
to `0` below it: `T x` is the largest element of `{K / j | 1 ≤ j ≤ K} ∪ {0}` that is at most `x`.

Since `K / #R ≤ T (α * e k)` for every `k ∈ R`, the false discovery proportion of `R` for a set `N`
of true nulls is at most `(∑ k ∈ N, T (α * e k)) / K`. Hence, whatever the dependence of the
statistics `E k`, every self-consistent procedure, and e-BH in particular, has false discovery
rate at most `(∑ k ∈ N, 𝔼[T (α * E k)]) / K` [WR22, Theorem 3]. As `T x ≤ x`, this improves the
bound `α * (∑ k ∈ N, 𝔼[E k]) / K` of `ProbabilityTheory.lintegral_fdp_le_of_isSelfConsistent`: e-BH
applied to statistics with `𝔼[T (α * E k)] ≤ α` for `k ∈ N`, such as boosted e-values
[WR22, (9)], has false discovery rate at most `α * #N / K`. The layer-cake formula
`T x = 𝟙{1 ≤ x} + ∑_{j=1}^{K-1} K / (j * (j + 1)) * 𝟙{K / j ≤ x}` computes `𝔼[T X]` from the tails
of `X`.

## Main definitions

* `ProbabilityTheory.eBHTruncation K x`: the truncation `T` of `x` to the grid of `K` hypotheses.

## Main statements

* `ProbabilityTheory.isGreatest_eBHTruncation`: `T x` is the largest element of
  `{K / j | 1 ≤ j ≤ K} ∪ {0}` that is at most `x`; hence `T x ≤ x`
  (`ProbabilityTheory.eBHTruncation_le`), `T x` is at least every grid point below `x`
  (`ProbabilityTheory.div_le_eBHTruncation`), and `T` is monotone and measurable. A grid point is
  at most `T x` exactly when it is at most `x` (`ProbabilityTheory.div_le_eBHTruncation_iff`).
* `ProbabilityTheory.eBHTruncation_eq_add_sum`, `ProbabilityTheory.lintegral_eBHTruncation`: the
  layer-cake formulas for `T x` and for `𝔼[T X]`, for `K ≠ 0`.
* `ProbabilityTheory.isSelfConsistent_eBHTruncation_mul_div_iff`,
  `ProbabilityTheory.eBH_eBHTruncation_mul_div`: at a level `α ≠ ∞`, replacing the e-values `e i`
  by `T (α * e i) / α` changes neither the self-consistent sets nor the rejections of e-BH
  [RW, §9.1.3].
* `ProbabilityTheory.IsSelfConsistent.div_card_le_eBHTruncation`: a member `k` of a
  self-consistent set `R` has `K / #R ≤ T (α * e k)`.
* `ProbabilityTheory.IsSelfConsistent.fdp_le_sum_eBHTruncation`,
  `ProbabilityTheory.lintegral_fdp_le_sum_lintegral_eBHTruncation`,
  `ProbabilityTheory.lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation`: the false discovery
  proportion and the false discovery rate of self-consistent procedures and of e-BH under
  arbitrary dependence [WR22, Theorem 3].

## Implementation notes

Adapted from `Wang2022False/ForLMLExplore/EValues/MultipleTesting/Truncation.lean` in
`RemyDegenne/Wang2022False` at commit `3bcb78f0d7ca4ace314278c2ec19d1a7eaeaf4f7` (Apache 2.0),
with the bound on the false discovery proportion stated for every self-consistent set.
`div_le_eBHTruncation_iff`, `eBHTruncation_le_natCast`, `eBHTruncation_zero_right` and
`eBHTruncation_top` are adapted from
`DeHeide2026Dynamic/ForLMLExplore/EValues/MultipleTesting/Truncation.lean` in
`RemyDegenne/DeHeide2026Dynamic` at commit `b5cd2f2f89fb46165e042083722aeddb2c013ada`
(Apache 2.0).

## References

* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6.
* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {K : ℕ} {x : ℝ≥0∞}

/-- **The truncation to the grid of e-BH** [WR22, (7)]: for `K` hypotheses, the largest element
of `{K / j | 1 ≤ j ≤ K} ∪ {0}` that is at most `x`. -/
noncomputable def eBHTruncation (K : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) | y ≤ x}

theorem eBHTruncation_def (K : ℕ) (x : ℝ≥0∞) :
    eBHTruncation K x = sSup {y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) | y ≤ x} :=
  (rfl)

/-! ### Basic properties -/

/-- `T x` is the largest element of `{K / j | 1 ≤ j ≤ K} ∪ {0}` that is at most `x`. -/
theorem isGreatest_eBHTruncation (K : ℕ) (x : ℝ≥0∞) :
    IsGreatest {y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) | y ≤ x}
      (eBHTruncation K x) := by
  have hfin : {y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) | y ≤ x}.Finite :=
    (((Set.finite_Icc 1 K).image _).insert 0).subset fun _ hy ↦ hy.1
  rw [eBHTruncation_def]
  exact ⟨Set.Nonempty.csSup_mem ⟨0, Set.mem_insert _ _, zero_le⟩ hfin, fun _ hy ↦ le_sSup hy⟩

/-- The truncation rounds down: `T x ≤ x`. -/
theorem eBHTruncation_le (K : ℕ) (x : ℝ≥0∞) : eBHTruncation K x ≤ x :=
  (isGreatest_eBHTruncation K x).1.2

/-- The truncation of `x` is at least every grid point `K / j ≤ x`, for `1 ≤ j ≤ K`. -/
theorem div_le_eBHTruncation {j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) (h : (K : ℝ≥0∞) / j ≤ x) :
    (K : ℝ≥0∞) / j ≤ eBHTruncation K x :=
  (isGreatest_eBHTruncation K x).2 ⟨Set.mem_insert_of_mem _ ⟨j, ⟨hj, hjK⟩, rfl⟩, h⟩

/-- A grid point `K / j`, `1 ≤ j ≤ K`, is at most the truncation of `x` exactly when it is at most
`x`. -/
theorem div_le_eBHTruncation_iff {j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) :
    (K : ℝ≥0∞) / j ≤ eBHTruncation K x ↔ (K : ℝ≥0∞) / j ≤ x :=
  ⟨fun h ↦ h.trans (eBHTruncation_le K x), div_le_eBHTruncation hj hjK⟩

theorem monotone_eBHTruncation (K : ℕ) : Monotone (eBHTruncation K) := fun x _ hxy ↦
  (isGreatest_eBHTruncation K _).2
    ⟨(isGreatest_eBHTruncation K x).1.1, (eBHTruncation_le K x).trans hxy⟩

@[fun_prop]
theorem measurable_eBHTruncation (K : ℕ) : Measurable (eBHTruncation K) :=
  (monotone_eBHTruncation K).measurable

/-- The truncation is `0` or a grid point `K / j` with `1 ≤ j ≤ K` and `K / j ≤ x`. -/
private lemma eBHTruncation_eq_zero_or (K : ℕ) (x : ℝ≥0∞) :
    eBHTruncation K x = 0 ∨
      ∃ j, 1 ≤ j ∧ j ≤ K ∧ (K : ℝ≥0∞) / j ≤ x ∧ eBHTruncation K x = K / j := by
  obtain ⟨hmem, hle⟩ := (isGreatest_eBHTruncation K x).1
  rcases hmem with h | ⟨j, ⟨hj, hjK⟩, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, hjK, h.trans_le hle, h.symm⟩

/-- Below `1`, the truncation is `0`. -/
theorem eBHTruncation_of_lt_one (hx : x < 1) : eBHTruncation K x = 0 := by
  rcases eBHTruncation_eq_zero_or K x with h | ⟨j, hj, hjK, hle, -⟩
  · exact h
  · exact absurd (((ENNReal.one_le_div (Nat.cast_ne_zero.2 (by omega)) (by finiteness)).2
      (Nat.cast_le.2 hjK)).trans hle) (not_le.2 hx)

/-- For no hypothesis, the truncation is `0`. -/
@[simp]
theorem eBHTruncation_zero_left (x : ℝ≥0∞) : eBHTruncation 0 x = 0 := by
  rcases eBHTruncation_eq_zero_or 0 x with h | ⟨j, hj, hjK, -⟩
  · exact h
  · omega

@[simp]
theorem eBHTruncation_zero_right (K : ℕ) : eBHTruncation K 0 = 0 :=
  eBHTruncation_of_lt_one zero_lt_one

/-- The truncation is at most the number `K` of hypotheses. -/
theorem eBHTruncation_le_natCast (K : ℕ) (x : ℝ≥0∞) : eBHTruncation K x ≤ K := by
  rcases eBHTruncation_eq_zero_or K x with h | ⟨j, hj, -, -, h⟩
  · simp [h]
  · exact h.trans_le (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (Nat.one_le_cast.2 hj)))

/-- The truncation of `∞` is the largest grid point `K`. -/
@[simp]
theorem eBHTruncation_top (K : ℕ) : eBHTruncation K ∞ = K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact le_antisymm (eBHTruncation_le_natCast K ∞) <| by
      simpa using div_le_eBHTruncation (K := K) le_rfl hK le_top

/-! ### The layer-cake formula -/

/-- **The layer-cake formula for the truncation** [WR22, proof of Proposition 4]: for `K ≠ 0`,
`T x = 𝟙{1 ≤ x} + ∑_{j=1}^{K-1} K / (j * (j + 1)) * 𝟙{K / j ≤ x}`. -/
theorem eBHTruncation_eq_add_sum (hK : K ≠ 0) (x : ℝ≥0∞) :
    eBHTruncation K x = (if 1 ≤ x then 1 else 0) +
      ∑ j ∈ Ico 1 K, if (K : ℝ≥0∞) / j ≤ x then (K : ℝ≥0∞) / (j * (j + 1)) else 0 := by
  rcases lt_or_ge x 1 with hx | hx
  · rw [eBHTruncation_of_lt_one hx, ite_eq_right (not_le.2 hx), zero_add, eq_comm]
    refine sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ not_le.2 hx (le_trans ?_ h)
    rw [ENNReal.one_le_div (Nat.cast_ne_zero.2 (by grind)) (by finiteness), Nat.cast_le]
    exact (mem_Ico.1 hj).2.le
  have hKK : (K : ℝ≥0∞) / K = 1 := ENNReal.div_self (Nat.cast_ne_zero.2 hK) (by finiteness)
  -- `j₀` is the least `j ≥ 1` with `K / j ≤ x`, and `T x = K / j₀`.
  have hex : ∃ j : ℕ, 1 ≤ j ∧ (K : ℝ≥0∞) / j ≤ x := ⟨K, by omega, hKK.trans_le hx⟩
  classical
  obtain ⟨hj₀1, hj₀x⟩ : 1 ≤ Nat.find hex ∧ (K : ℝ≥0∞) / Nat.find hex ≤ x := Nat.find_spec hex
  have hj₀K : Nat.find hex ≤ K := Nat.find_min' hex ⟨by omega, hKK.trans_le hx⟩
  have hiff {j : ℕ} (hj : 1 ≤ j) : (K : ℝ≥0∞) / j ≤ x ↔ Nat.find hex ≤ j :=
    ⟨fun h ↦ Nat.find_min' hex ⟨hj, h⟩,
      fun h ↦ (ENNReal.div_le_div_left (Nat.cast_le.2 h) _).trans hj₀x⟩
  have hT : eBHTruncation K x = K / Nat.find hex := by
    refine le_antisymm ?_ (div_le_eBHTruncation hj₀1 hj₀K hj₀x)
    rcases eBHTruncation_eq_zero_or K x with h | ⟨j, hj, -, hle, h⟩
    · exact h.trans_le zero_le
    · exact h.trans_le (ENNReal.div_le_div_left (Nat.cast_le.2 ((hiff hj).1 hle)) _)
  rw [hT, ite_eq_left hx, ← sum_filter,
    ← ENNReal.sum_Ico_div_mul_add_one_add_div _ hj₀K, hKK, add_comm]
  congr 2
  ext j
  simp only [mem_filter, mem_Ico]
  exact ⟨fun ⟨h, hjK⟩ ↦ ⟨⟨hj₀1.trans h, hjK⟩, (hiff (hj₀1.trans h)).2 h⟩,
    fun ⟨⟨hj1, hjK⟩, h⟩ ↦ ⟨(hiff hj1).1 h, hjK⟩⟩

/-- **The layer-cake formula for the expected truncation** [WR22, proof of Proposition 4]: for
`K ≠ 0` and an a.e.-measurable `X`,
`𝔼[T X] = P (1 ≤ X) + ∑_{j=1}^{K-1} K / (j * (j + 1)) * P (K / j ≤ X)`. -/
theorem lintegral_eBHTruncation {P : Measure Ω} (hK : K ≠ 0) {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) :
    ∫⁻ ω, eBHTruncation K (X ω) ∂P = P {ω | 1 ≤ X ω} +
      ∑ j ∈ Ico 1 K, (K : ℝ≥0∞) / (j * (j + 1)) * P {ω | (K : ℝ≥0∞) / j ≤ X ω} := by
  -- Each term of the layer-cake formula is the indicator of a tail of `X`.
  have hind (a c : ℝ≥0∞) :
      (fun ω ↦ if a ≤ X ω then c else 0) = {ω | a ≤ X ω}.indicator (fun _ ↦ c) := by
    ext ω
    simp [Set.indicator_apply]
  have hnm (a : ℝ≥0∞) : NullMeasurableSet {ω | a ≤ X ω} P :=
    nullMeasurableSet_le aemeasurable_const hX
  simp_rw [eBHTruncation_eq_add_sum hK]
  rw [lintegral_add_left' (by rw [hind]; exact aemeasurable_const.indicator₀ (hnm 1)),
    lintegral_finsetSum' _ fun j _ ↦ by rw [hind]; exact aemeasurable_const.indicator₀ (hnm _)]
  simp_rw [hind, lintegral_indicator_const₀ (hnm _), one_mul]

section SelfConsistent

variable [Fintype ι] {e : ι → ℝ≥0∞} {α : ℝ≥0∞} {R : Finset ι} {k : ι}

/-! ### Truncated e-values -/

/-- **Truncating the e-values does not change the self-consistent sets** [RW, §9.1.3]: for `K`
hypotheses and a level `α ≠ ∞`, a set is self-consistent at level `α` for the truncated e-values
`T (α * e i) / α` exactly when it is for the e-values `e i`. -/
theorem isSelfConsistent_eBHTruncation_mul_div_iff (hα : α ≠ ∞) :
    IsSelfConsistent (fun i ↦ eBHTruncation (Fintype.card ι) (α * e i) / α) α R ↔
      IsSelfConsistent e α R := by
  simp only [isSelfConsistent_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp
  have hR₀ : (#R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem hi)
  -- both inequalities compare the grid point `K / #R` with `α * e i` or its truncation
  rw [mul_right_comm α _ (_ / α), mul_right_comm α _ (e i), ENNReal.mul_div_cancel hα₀ hα,
    ← ENNReal.div_le_iff hR₀ (by finiteness), ← ENNReal.div_le_iff hR₀ (by finiteness),
    div_le_eBHTruncation_iff (card_pos.2 ⟨i, hi⟩) (card_le_univ R)]

/-- **Truncating the e-values does not change the rejections of e-BH** [RW, §9.1.3]: for `K`
hypotheses and a level `α ≠ ∞`, e-BH at level `α` rejects the same hypotheses for the truncated
e-values `T (α * e i) / α` as for the e-values `e i`. -/
theorem eBH_eBHTruncation_mul_div (e : ι → ℝ≥0∞) (hα : α ≠ ∞) :
    eBH (fun i ↦ eBHTruncation (Fintype.card ι) (α * e i) / α) α = eBH e α := by
  ext i
  simp only [mem_eBH_iff_exists, isSelfConsistent_eBHTruncation_mul_div_iff hα]

/-! ### The false discovery rate of self-consistent procedures and of e-BH -/

/-- **A member of a self-consistent set is at least the truncated grid point** [WR22, proof of
Theorem 3]: if `R` is self-consistent at level `α` for the e-values `e` and `k ∈ R`, then
`K / #R ≤ T (α * e k)`. -/
theorem IsSelfConsistent.div_card_le_eBHTruncation (h : IsSelfConsistent e α R) (hk : k ∈ R) :
    (Fintype.card ι : ℝ≥0∞) / #R ≤ eBHTruncation (Fintype.card ι) (α * e k) := by
  refine div_le_eBHTruncation (card_pos.2 ⟨k, hk⟩) (card_le_univ R)
    (ENNReal.div_le_of_le_mul ?_)
  calc (Fintype.card ι : ℝ≥0∞) ≤ α * #R * e k := isSelfConsistent_iff.1 h k hk
    _ = α * e k * #R := by ring

/-- **The false discovery proportion of a self-consistent set through the truncation**
[WR22, proof of Theorem 3]: if `R` is self-consistent at level `α` for the e-values `e`, then for
every set `N` of hypotheses, `fdp N R ≤ (∑ k ∈ N, T (α * e k)) / K`. -/
theorem IsSelfConsistent.fdp_le_sum_eBHTruncation [DecidableEq ι] (h : IsSelfConsistent e α R)
    (N : Finset ι) :
    fdp N R ≤ (∑ k ∈ N, eBHTruncation (Fintype.card ι) (α * e k)) / Fintype.card ι := by
  rw [ENNReal.sum_div]
  refine fdp_le_sum_of_forall_inv_card_le fun k hk ↦ ?_
  have : Nonempty ι := ⟨k⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (Or.inl (by finiteness)), ← ENNReal.div_eq_inv_mul]
  exact h.div_card_le_eBHTruncation (mem_inter.1 hk).1

/-- **The false discovery rate of a self-consistent procedure through the truncation**
[WR22, proof of Theorem 3]: for statistics `E k` with any dependence, almost everywhere measurable
for a measure `P` for `k` in a set `N` of hypotheses, and rejection sets `D ω` self-consistent at
level `α`, the expected false discovery proportion for `N` is at most
`(∑ k ∈ N, 𝔼[T (α * E k)]) / K`. -/
theorem lintegral_fdp_le_sum_lintegral_eBHTruncation [DecidableEq ι] {P : Measure Ω}
    {E : ι → Ω → ℝ≥0∞} {D : Ω → Finset ι} {N : Finset ι} (hE : ∀ k ∈ N, AEMeasurable (E k) P)
    (hD : ∀ ω, IsSelfConsistent (E · ω) α (D ω)) :
    ∫⁻ ω, fdp N (D ω) ∂P ≤
      (∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * E k ω) ∂P) / Fintype.card ι :=
  (lintegral_mono fun ω ↦
    ((hD ω).fdp_le_sum_eBHTruncation N).trans_eq (ENNReal.sum_div ..)).trans_eq
    (lintegral_finsetSum_div (fun k hk ↦ (measurable_eBHTruncation _).comp_aemeasurable
      ((hE k hk).const_mul α)) _)

/-- **The false discovery rate of e-BH under arbitrary dependence** [WR22, Theorem 3]: for
statistics `E k` with any dependence, almost everywhere measurable for a measure `P` for `k` in a
set `N` of hypotheses, e-BH at every level `α` has expected false discovery proportion for `N` at
most `(∑ k ∈ N, 𝔼[T (α * E k)]) / K`. -/
theorem lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation [DecidableEq ι] {P : Measure Ω}
    {E : ι → Ω → ℝ≥0∞} {N : Finset ι} (hE : ∀ k ∈ N, AEMeasurable (E k) P) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤
      (∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * E k ω) ∂P) / Fintype.card ι :=
  lintegral_fdp_le_sum_lintegral_eBHTruncation hE fun _ ↦ isSelfConsistent_eBH

end SelfConsistent

end ProbabilityTheory
