/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH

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
  (`ProbabilityTheory.div_le_eBHTruncation`), and `T` is monotone and measurable.
* `ProbabilityTheory.eBHTruncation_eq_add_sum`, `ProbabilityTheory.lintegral_eBHTruncation`: the
  layer-cake formulas for `T x` and for `𝔼[T X]`, for `K ≠ 0`.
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

## References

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

theorem monotone_eBHTruncation (K : ℕ) : Monotone (eBHTruncation K) := fun x _ hxy ↦
  (isGreatest_eBHTruncation K _).2
    ⟨(isGreatest_eBHTruncation K x).1.1, (eBHTruncation_le K x).trans hxy⟩

@[fun_prop]
theorem measurable_eBHTruncation (K : ℕ) : Measurable (eBHTruncation K) :=
  (monotone_eBHTruncation K).measurable

/-- The grid points `K / j`, `1 ≤ j ≤ K`, are at least `1`. -/
private lemma one_le_div_of_le {j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) : 1 ≤ (K : ℝ≥0∞) / j := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 (by omega)))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact Nat.cast_le.2 hjK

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
  · exact absurd ((one_le_div_of_le hj hjK).trans hle) (not_le.2 hx)

/-- For no hypothesis, the truncation is `0`. -/
@[simp]
theorem eBHTruncation_zero_left (x : ℝ≥0∞) : eBHTruncation 0 x = 0 := by
  rcases eBHTruncation_eq_zero_or 0 x with h | ⟨j, hj, hjK, -⟩
  · exact h
  · omega

/-! ### The layer-cake formula -/

/-- The consecutive grid points `K / j` and `K / (j + 1)` differ by `K / (j * (j + 1))`. -/
private lemma div_mul_add_div_succ (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (K : ℝ≥0∞) / (j * (j + 1)) + K / (j + 1) = K / j := by
  have hj0 : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hj1 : (j : ℝ≥0∞) + 1 ≠ 0 := by positivity
  rw [← ENNReal.mul_div_mul_left (K : ℝ≥0∞) ((j : ℝ≥0∞) + 1) hj0 (ENNReal.natCast_ne_top _),
    ENNReal.div_add_div_same, ← ENNReal.mul_div_mul_left (K : ℝ≥0∞) (j : ℝ≥0∞) hj1
      (by finiteness)]
  congr 1 <;> ring

/-- The gaps between the grid points `K / j` for `a ≤ j < b` telescope. -/
private lemma sum_Ico_div_mul_add_div (K : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (K : ℝ≥0∞) / (j * (j + 1)) + K / b = K / a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, add_assoc, Nat.cast_add_one, div_mul_add_div_succ K (ha.trans hab),
      ih]

/-- **The layer-cake formula for the truncation** [WR22, proof of Proposition 4]: for `K ≠ 0`,
`T x = 𝟙{1 ≤ x} + ∑_{j=1}^{K-1} K / (j * (j + 1)) * 𝟙{K / j ≤ x}`. -/
theorem eBHTruncation_eq_add_sum (hK : K ≠ 0) (x : ℝ≥0∞) :
    eBHTruncation K x = (if 1 ≤ x then 1 else 0) +
      ∑ j ∈ Ico 1 K, if (K : ℝ≥0∞) / j ≤ x then (K : ℝ≥0∞) / (j * (j + 1)) else 0 := by
  rcases lt_or_ge x 1 with hx | hx
  · rw [eBHTruncation_of_lt_one hx, ite_eq_right (not_le.2 hx), zero_add, eq_comm]
    refine sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ ?_
    exact not_le.2 hx ((one_le_div_of_le (mem_Ico.1 hj).1 (mem_Ico.1 hj).2.le).trans h)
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
  rw [hT, ite_eq_left hx, ← sum_filter, ← sum_Ico_div_mul_add_div K hj₀1 hj₀K, hKK, add_comm]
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

/-! ### The false discovery rate of self-consistent procedures and of e-BH -/

section FDR

variable [Fintype ι] {e : ι → ℝ≥0∞} {α : ℝ≥0∞} {R : Finset ι} {k : ι}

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
  rw [fdp_eq_sum_inv_card, ENNReal.sum_div]
  refine (sum_le_sum fun k hk ↦ ?_).trans (sum_le_sum_of_subset inter_subset_right)
  have : Nonempty ι := ⟨k⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (Or.inl (by finiteness)),
    ← ENNReal.div_eq_inv_mul]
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

end FDR

end ProbabilityTheory
