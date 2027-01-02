/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Exchangeability.UniformRanks
public import LMLExplore.Probability.Process.ConditionalLaws
public import LMLExplore.Probability.Process.QuantileTree
import LMLExplore.MeasureTheory.Measure.Real
import LMLExplore.Probability.Exchangeability.Law
import LMLExplore.Probability.Martingale.ConditionalLaws
import LMLExplore.Probability.Quantile
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

/-!
# The trees of the quantiles of past observations are balanced

The tree of the quantiles of the first `n` observations
(`LMLExplore/Probability/Process/QuantileTree.lean`) has at most `2 ^ j` nonempty cells at the level
`j` and, if `2 ^ j` divides `n`, each of them contains at most `n / 2 ^ j` of these observations.
The tree is *balanced* for the next `N` observations if each cell of a level `j ≤ J` contains at
most `c N / 2 ^ j` of them (`ProbabilityTheory.IsBalancedQuantileTree`). This is the property of the
observations on which the size of the chaining bound of
`LMLExplore/Probability/Martingale/QuantileChaining.lean` depends: this bound holds for all
observations, and it is increasing in the numbers of the next observations in the links and in the
cells.

This file proves that the tree is balanced with a large probability in three cases: if the
conditional laws of the observations are comparable to a fixed law `ν`, if the observations are
exchangeable, and if their ranks are uniformly random. In the three cases `2 ^ J` is assumed to
divide `n`, and `n ≤ N`. Let `G s` be the conditional law of the observation of index `s`, and let
`j ≤ J`. If `κ ν ≤ G s` for the first `n` observations, then with a large probability each cell of
the level `j` has a `ν`-mass of at most `4 / (κ 2 ^ j)`, since an interval of larger mass contains
more than `n / 2 ^ j` of them. If moreover `G s ≤ K ν` for the next `N` observations, the
conditional probabilities of such a cell sum to at most `4 (K / κ) N / 2 ^ j`, and with a large
probability the cell contains at most twice as many of these observations. Each of the two
properties fails with a probability of the order of `2 ^ j exp (-n / 2 ^ j)`. I.i.d. observations
are the case `κ = K = 1`. By de Finetti's theorem the bound for them holds for exchangeable
observations, and it holds for uniformly random ranks since a balanced tree is a property of the
order of the observations.

## Main statements

* `ProbabilityTheory.HasCondLaws.measure_exists_lt_measureReal_quantileCell_le`
  [EVR26, Note 66, Lemma 3 (a)]: let `ν` be a probability measure on `ℝ`, `κ > 0`, and let `2 ^ j`
  divide `n`. If the conditional laws of the first `n` observations are at least `κ ν`, then all the
  cells of the level `j` have `ν`-mass at most `4 / (κ 2 ^ j)`, except with probability at most
  `2 * 2 ^ j exp (-n / 2 ^ j)`.
* `ProbabilityTheory.HasCondLaws.measure_not_isBalancedQuantileTree_le`
  [EVR26, Note 66, Lemma 3 and proof of Proposition 4′]: let moreover the conditional laws of the
  next `N` observations be at most `K ν`, let `2 ^ J` divide `n` and `n ≤ N`. Then the tree with the
  levels `j ≤ J` is balanced with the constant `8 K / κ` for these observations, except with
  probability at most `4 * 2 ^ J exp (-n / 2 ^ J)`.
* `TauCeti.Probability.Exchangeable.measure_not_isBalancedQuantileTree_le`: for an exchangeable
  sequence of real random variables, if `2 ^ J` divides `n` and `n ≤ N`, the tree is balanced with
  the constant `8`, except with probability at most `4 * 2 ^ J exp (-n / 2 ^ J)`.
* `ProbabilityTheory.HasUniformRanks.measure_not_isBalancedQuantileTree_le`: the same for a sequence
  with uniformly random ranks, with values in a second countable space with a closed order.

## Implementation notes

* The conditional laws are bounded below for the indices `s < n` only, and above for the indices
  `n ≤ s < n + N` only: the first observations make the tree, and the next ones are counted.
* This file is adapted from `EValuesResearch/Results/DistributionBands/Balanced.lean` and
  `EValuesResearch/Results/DistributionBands/Width.lean` in `RemyDegenne/evalues_research` at commit
  `d64e10e`. There the links of the tree are bounded separately, and the conditional laws are
  bounded at all times.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 66.
-/

public section

open MeasureTheory Set Real TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n J N : ℕ}

/-! ### Conditional laws comparable to a fixed law -/

section CondLaws

variable {X : ℕ → Ω → ℝ} {G : ℕ → Ω → Measure ℝ} {ℱ : Filtration ℕ mΩ} {ν : Measure ℝ}
  {κ K : ℝ≥0} {j : ℕ} {B : Set ℝ}

/-- For `n = 0`, the error probabilities of this file are at least `1`. -/
private lemma prob_le_ofReal_mul_exp_zero [IsProbabilityMeasure P] {c : ℝ} (hc : 1 ≤ c) (s : Set Ω)
    (j : ℕ) : P s ≤ ENNReal.ofReal (c * 2 ^ j * exp (-((0 : ℕ) / 2 ^ j))) := by
  have h : 1 ≤ c * 2 ^ j := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ one_le_two)
  exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (by simpa using h))

/-- Almost surely, a lower bound `κ • ν ≤ G s` for `s < n` bounds the real masses of all sets. -/
private lemma HasCondLaws.ae_forall_mul_measureReal_le (h : HasCondLaws X G ℱ P)
    (hκG : ∀ s < n, ∀ᵐ ω ∂P, κ • ν ≤ G s ω) :
    ∀ᵐ ω ∂P, ∀ s < n, ∀ B : Set ℝ, κ * ν.real B ≤ (G s ω).real B := by
  refine ae_all_iff.2 fun s ↦ ae_all_iff.2 fun hs ↦ ?_
  filter_upwards [hκG s hs, h.ae_isProbabilityMeasure s] with ω hω _ B
  rw [← measureReal_nnreal_smul_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hω B)

/-- If the conditional laws of the first `n ≠ 0` observations are at least `κ ν`, a fixed set of
`ν`-mass at least `7 / (2 κ 2 ^ j)` contains at most `n / 2 ^ j` of them with probability at most
`exp (-n / 2 ^ j)`. -/
private lemma HasCondLaws.measure_sum_indicator_le_div_two_pow_le (h : HasCondLaws X G ℱ P)
    (hκ : 0 < κ) (hκG : ∀ s < n, ∀ᵐ ω ∂P, κ • ν ≤ G s ω) (hn : 0 < n) (hB : MeasurableSet B)
    (hνB : 7 / 2 / κ / 2 ^ j ≤ ν.real B) :
    P {ω | ∑ s ∈ Finset.Ico 0 n, B.indicator 1 (X s ω) ≤ (n / 2 ^ j : ℝ)} ≤
      ENNReal.ofReal (exp (-(n / 2 ^ j))) := by
  have := h.isProbabilityMeasure
  have hκ' : (0 : ℝ) < κ := hκ
  set r : ℝ := n / 2 ^ j with hr_def
  have hr : 0 < r := by positivity
  have key := h.measure_inter_exists_sum_indicator_le_and_le_sum_le (m := 0) (s := univ)
    (B := fun _ _ ↦ B) (fun k _ ↦ measurable_snd hB) .univ hr (by linarith : r ≤ 7 / 2 * r)
  rw [univ_inter, measure_univ, mul_one] at key
  refine (measure_mono_ae ?_).trans (key.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  · filter_upwards [h.ae_forall_mul_measureReal_le hκG] with ω hω hωr
    refine ⟨n, n.zero_le, hωr, ?_⟩
    calc 7 / 2 * r
      _ = ∑ s ∈ Finset.Ico 0 n, κ * (7 / 2 / κ / 2 ^ j : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hr_def, Nat.sub_zero]
        field_simp
      _ ≤ ∑ s ∈ Finset.Ico 0 n, (G s ω).real B := by
        refine Finset.sum_le_sum fun s hs ↦ le_trans ?_ (hω s (Finset.mem_Ico.1 hs).2 B)
        gcongr
  · have hlog : -(3 / 2) ≤ log (r / (7 / 2 * r)) := by
      have h1 := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 : r / (7 / 2 * r) = (7 / 2)⁻¹ := by field_simp
      rw [h2, log_inv, neg_le_neg_iff, log_le_iff_le_exp (by norm_num)]
      linarith
    nlinarith

variable [IsProbabilityMeasure ν]

/-- **The cells have a small mass** [EVR26, Note 66, Lemma 3 (a)]. Let `X` be an adapted sequence of
real observations, and let the conditional laws of the first `n` ones be at least `κ ν`, for a
probability measure `ν` and `κ > 0`. If `2 ^ j` divides `n`, then all the cells of the level `j` of
the tree of the quantiles of the first `n` observations have `ν`-mass at most `4 / (κ 2 ^ j)`,
except with probability at most `2 * 2 ^ j exp (-n / 2 ^ j)`. -/
theorem HasCondLaws.measure_exists_lt_measureReal_quantileCell_le (h : HasCondLaws X G ℱ P)
    (hκ : 0 < κ) (hκG : ∀ s < n, ∀ᵐ ω ∂P, κ • ν ≤ G s ω) (hn : 2 ^ j ∣ n) :
    P {ω | ∃ i, 4 / κ / 2 ^ j < ν.real (quantileCell (X · ω) n j i)} ≤
      ENNReal.ofReal (2 * 2 ^ j * exp (-(n / 2 ^ j))) := by
  have := h.isProbabilityMeasure
  rcases n.eq_zero_or_pos with rfl | hn0
  · exact prob_le_ofReal_mul_exp_zero one_le_two _ j
  have hκ' : (0 : ℝ) < κ := hκ
  have hκ1 : (κ : ℝ) ≤ 1 := by
    obtain ⟨ω, hω, _⟩ :=
      ((h.ae_forall_mul_measureReal_le hκG).and (h.ae_isProbabilityMeasure 0)).exists
    simpa using hω 0 hn0 univ
  -- a cell of large mass contains one of finitely many fixed intervals
  obtain ⟨S, hScard, hSB, hS⟩ := ν.exists_finset_Icc_subset_of_lt_measureReal
    (M := 2 * 2 ^ j) (by positivity) (by positivity : 0 ≤ 7 / 2 / κ / 2 ^ j)
  have hthr : 7 / 2 / κ / 2 ^ j + 1 / (2 * 2 ^ j : ℕ) ≤ (4 / κ / 2 ^ j : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 / 2 / κ := le_div_self (by norm_num) hκ' hκ1
    calc (7 / 2 / κ / 2 ^ j + 1 / (2 * 2 ^ j : ℕ) : ℝ)
      _ = (7 / 2 / κ + 1 / 2) / 2 ^ j := by push_cast; field_simp
      _ ≤ (7 / 2 / κ + 1 / 2 / κ) / 2 ^ j := by gcongr
      _ = 4 / κ / 2 ^ j := by ring
  -- such an interval contains at most `n / 2 ^ j` of the first `n` observations
  have hsub : {ω | ∃ i, 4 / κ / 2 ^ j < ν.real (quantileCell (X · ω) n j i)} ⊆
      ⋃ B ∈ S, {ω | ∑ s ∈ Finset.Ico 0 n, B.indicator 1 (X s ω) ≤ (n / 2 ^ j : ℝ)} := by
    classical
    rintro ω ⟨i, hi⟩
    obtain ⟨B, hBS, hB⟩ := hS _ (ordConnected_quantileCell _ n j i) (hthr.trans_lt hi)
    refine mem_iUnion₂.2 ⟨B, hBS, ?_⟩
    calc ∑ s ∈ Finset.Ico 0 n, B.indicator 1 (X s ω)
      _ ≤ ∑ s ∈ Finset.range n, (quantileCell (X · ω) n j i).indicator (1 : ℝ → ℝ) (X s ω) := by
        rw [Finset.range_eq_Ico]
        gcongr
        exact zero_le_one
      _ ≤ (n / 2 ^ j : ℕ) := by
        simpa [indicator_apply, Finset.sum_boole] using
          card_filter_mem_quantileCell_le (x := (X · ω)) hn i
      _ ≤ n / 2 ^ j := by simpa using Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ j)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (exp (-(n / 2 ^ j)))) fun B hB ↦ ?_).trans ?_))
  · obtain ⟨⟨a, b, rfl⟩, hνB⟩ := hSB B hB
    exact h.measure_sum_indicator_le_div_two_pow_le hκ hκG hn0 measurableSet_Icc hνB
  · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact mod_cast hScard.le

/-- If the conditional laws of the first `n ≠ 0` observations are at least `κ ν` and those of the
next `N ≥ n` ones are at most `K ν`, then a cell of the level `j` has `ν`-mass at most
`4 / (κ 2 ^ j)` and contains at least `8 (K / κ) N / 2 ^ j` of the next `N` observations with
probability at most `exp (-n / 2 ^ j)`. -/
private lemma HasCondLaws.measure_measureReal_quantileCell_le_and_le_sum_indicator_le
    (h : HasCondLaws X G ℱ P) (hκ : 0 < κ) (hκG : ∀ s < n, ∀ᵐ ω ∂P, κ • ν ≤ G s ω)
    (hGK : ∀ s ∈ Finset.Ico n (n + N), ∀ᵐ ω ∂P, G s ω ≤ K • ν) (hn : 0 < n) (hnN : n ≤ N)
    (i : ℕ) :
    P {ω | ν.real (quantileCell (X · ω) n j i) ≤ 4 / κ / 2 ^ j ∧ 8 * (K / κ : ℝ) * N / 2 ^ j ≤
      ∑ s ∈ Finset.Ico n (n + N), (quantileCell (X · ω) n j i).indicator 1 (X s ω)} ≤
      ENNReal.ofReal (exp (-(n / 2 ^ j))) := by
  have := h.isProbabilityMeasure
  have hκ' : (0 : ℝ) < κ := hκ
  have hup : ∀ᵐ ω ∂P, ∀ s ∈ Finset.Ico n (n + N), ∀ B : Set ℝ, (G s ω).real B ≤ K * ν.real B := by
    refine ae_all_iff.2 fun s ↦ ae_all_iff.2 fun hs ↦ ?_
    filter_upwards [hGK s hs] with ω hω B using measureReal_le_mul_measureReal_of_le_smul hω
  have hκK : (κ : ℝ) ≤ K := by
    obtain ⟨ω, hω, hω', _, _⟩ := ((h.ae_forall_mul_measureReal_le hκG).and (hup.and
      ((h.ae_isProbabilityMeasure 0).and (h.ae_isProbabilityMeasure n)))).exists
    have h1 := hω 0 hn univ
    have h2 := hω' n (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩) univ
    simp only [probReal_univ, mul_one] at h1 h2
    exact h1.trans h2
  set a : ℝ := 4 * (K / κ) * N / 2 ^ j with ha_def
  have ha : 4 * (n / 2 ^ j : ℝ) ≤ a := by
    have h1 : (1 : ℝ) ≤ K / κ := (one_le_div hκ').2 hκK
    calc 4 * (n / 2 ^ j : ℝ) = 4 * 1 * n / 2 ^ j := by ring
      _ ≤ 4 * (K / κ) * N / 2 ^ j := by gcongr
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hX (s : ℕ) (hs : s < n) : Measurable[(ℱ n).prod inferInstance] fun q : Ω × ℝ ↦ X s q.1 :=
    ((h.measurable s).mono (ℱ.mono hs) le_rfl).comp measurable_fst
  have key := h.measure_inter_exists_le_sum_indicator_and_sum_le_le (s := univ)
    (B := fun _ ω ↦ quantileCell (X · ω) n j i) (fun k hk ↦ MeasurableSpace.prod_mono (ℱ.mono hk)
      le_rfl _ (measurableSet_mem_quantileCell hX measurable_snd j i)) .univ ha0
    (by linarith : a ≤ 2 * a)
  rw [univ_inter, measure_univ, mul_one, mul_div_cancel_right₀ _ ha0.ne'] at key
  refine (measure_mono_ae ?_).trans (key.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  · filter_upwards [hup] with ω hω ⟨hmass, hi⟩
    refine ⟨n + N, by omega, hi.trans' (le_of_eq (by rw [ha_def]; ring)), ?_⟩
    calc ∑ s ∈ Finset.Ico n (n + N), (G s ω).real (quantileCell (X · ω) n j i)
      _ ≤ ∑ s ∈ Finset.Ico n (n + N), K * (4 / κ / 2 ^ j : ℝ) :=
        Finset.sum_le_sum fun s hs ↦ (hω s hs _).trans (by gcongr)
      _ = a := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left, ha_def]
        ring
  · nlinarith [log_two_gt_d9]

/-- If the conditional laws of the first `n ≠ 0` observations are at least `κ ν`, those of the next
`N ≥ n` ones are at most `K ν` and `2 ^ j` divides `n`, then one of the cells of the level `j`
contains more than `8 (K / κ) N / 2 ^ j` of the next `N` observations with probability at most
`3 * 2 ^ j exp (-n / 2 ^ j)`. -/
private lemma HasCondLaws.measure_exists_lt_sum_indicator_quantileCell_le
    (h : HasCondLaws X G ℱ P) (hκ : 0 < κ) (hκG : ∀ s < n, ∀ᵐ ω ∂P, κ • ν ≤ G s ω)
    (hGK : ∀ s ∈ Finset.Ico n (n + N), ∀ᵐ ω ∂P, G s ω ≤ K • ν) (hn : 2 ^ j ∣ n) (hn0 : 0 < n)
    (hnN : n ≤ N) :
    P {ω | ∃ i, 8 * (K / κ : ℝ) * N / 2 ^ j <
      ∑ s ∈ Finset.Ico n (n + N), (quantileCell (X · ω) n j i).indicator 1 (X s ω)} ≤
      ENNReal.ofReal (3 * 2 ^ j * exp (-(n / 2 ^ j))) := by
  let E (i : ℕ) : Set Ω := {ω | ν.real (quantileCell (X · ω) n j i) ≤ 4 / κ / 2 ^ j ∧
    8 * (K / κ : ℝ) * N / 2 ^ j ≤
      ∑ s ∈ Finset.Ico n (n + N), (quantileCell (X · ω) n j i).indicator 1 (X s ω)}
  have hsub : {ω | ∃ i, 8 * (K / κ : ℝ) * N / 2 ^ j <
        ∑ s ∈ Finset.Ico n (n + N), (quantileCell (X · ω) n j i).indicator 1 (X s ω)} ⊆
      {ω | ∃ i, 4 / κ / 2 ^ j < ν.real (quantileCell (X · ω) n j i)} ∪
        ⋃ i ∈ Finset.range (2 ^ j), E i := by
    rintro ω ⟨i, hi⟩
    refine or_iff_not_imp_left.2 fun hsmall ↦ mem_iUnion₂.2
      ⟨i, Finset.mem_range.2 ?_, not_lt.1 fun hlt ↦ hsmall ⟨i, hlt⟩, hi.le⟩
    by_contra! hle
    rw [quantileCell_eq_empty_of_le _ _ hle] at hi
    simp only [indicator_empty, Finset.sum_const_zero] at hi
    exact hi.not_ge (by positivity)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * 2 ^ j * exp (-(n / 2 ^ j))) +
        ∑ i ∈ Finset.range (2 ^ j), ENNReal.ofReal (exp (-(n / 2 ^ j))) :=
      (measure_union_le _ _).trans (add_le_add
        (h.measure_exists_lt_measureReal_quantileCell_le hκ hκG hn)
        ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          h.measure_measureReal_quantileCell_le_and_le_sum_indicator_le hκ hκG hGK hn0 hnN i)))
    _ = ENNReal.ofReal (3 * 2 ^ j * exp (-(n / 2 ^ j))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring

/-- **The trees of the quantiles of past observations are balanced** [EVR26, Note 66, Lemma 3 and
proof of Proposition 4′]. Let `X` be an adapted sequence of real observations, `ν` a probability
measure and `κ > 0`. Let the conditional laws of the first `n` observations be at least `κ ν`, and
those of the next `N` ones at most `K ν`. If `2 ^ J` divides `n` and `n ≤ N`, then the tree of the
quantiles of the first `n` observations, with the levels `j ≤ J`, is balanced with the constant
`8 K / κ` for the next `N` ones, except with probability at most `4 * 2 ^ J exp (-n / 2 ^ J)`. -/
theorem HasCondLaws.measure_not_isBalancedQuantileTree_le (h : HasCondLaws X G ℱ P) (hκ : 0 < κ)
    (hκG : ∀ s < n, ∀ᵐ ω ∂P, κ • ν ≤ G s ω)
    (hGK : ∀ s ∈ Finset.Ico n (n + N), ∀ᵐ ω ∂P, G s ω ≤ K • ν) (hn : 2 ^ J ∣ n) (hnN : n ≤ N) :
    P {ω | ¬ IsBalancedQuantileTree (X · ω) n J N (8 * (K / κ))} ≤
      ENNReal.ofReal (4 * 2 ^ J * exp (-(n / 2 ^ J))) := by
  have := h.isProbabilityMeasure
  rcases n.eq_zero_or_pos with rfl | hn0
  · exact prob_le_ofReal_mul_exp_zero (by norm_num) _ J
  induction J with
  | zero =>
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((h.measure_exists_lt_sum_indicator_quantileCell_le hκ hκG hGK hn hn0 hnN).trans ?_)
    · simpa [isBalancedQuantileTree_iff] using hω
    · gcongr
      norm_num
  | succ J ih =>
    -- the error probabilities of the levels at most `J` are at most half of that of `J + 1`
    have hhalf : exp (-(n / 2 ^ J)) ≤ 1 / 2 * exp (-(n / 2 ^ (J + 1))) := by
      have hρ : (1 : ℝ) ≤ n / 2 ^ (J + 1) :=
        (one_le_div (by positivity)).2 (mod_cast Nat.le_of_dvd hn0 hn)
      have hsq : -(n / 2 ^ J : ℝ) = -(n / 2 ^ (J + 1)) + -(n / 2 ^ (J + 1)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [hsq, exp_add]
      gcongr
      exact (exp_le_exp.2 (neg_le_neg hρ)).trans exp_neg_one_lt_half.le
    calc P {ω | ¬ IsBalancedQuantileTree (X · ω) n (J + 1) N (8 * (K / κ))}
      _ ≤ P {ω | ¬ IsBalancedQuantileTree (X · ω) n J N (8 * (K / κ))} +
          P {ω | ∃ i, 8 * (K / κ : ℝ) * N / 2 ^ (J + 1) < ∑ s ∈ Finset.Ico n (n + N),
            (quantileCell (X · ω) n (J + 1) i).indicator 1 (X s ω)} := by
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
        rw [mem_ofPred_eq, isBalancedQuantileTree_add_one_iff, not_and_or] at hω
        simpa using hω
      _ ≤ ENNReal.ofReal (4 * 2 ^ J * exp (-(n / 2 ^ J))) +
          ENNReal.ofReal (3 * 2 ^ (J + 1) * exp (-(n / 2 ^ (J + 1)))) :=
        add_le_add (ih ((pow_dvd_pow 2 J.le_succ).trans hn))
          (h.measure_exists_lt_sum_indicator_quantileCell_le hκ hκG hGK hn hn0 hnN)
      _ ≤ ENNReal.ofReal (4 * 2 ^ J * (1 / 2 * exp (-(n / 2 ^ (J + 1)))) +
          3 * 2 ^ (J + 1) * exp (-(n / 2 ^ (J + 1)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr
      _ = ENNReal.ofReal (4 * 2 ^ (J + 1) * exp (-(n / 2 ^ (J + 1)))) := by
        congr 1
        ring

end CondLaws

/-! ### Exchangeable observations and uniformly random ranks -/

/-- **The trees of the quantiles of i.i.d. observations are balanced**: the case `κ = K = 1` of
`ProbabilityTheory.HasCondLaws.measure_not_isBalancedQuantileTree_le`. -/
private lemma infinitePi_not_isBalancedQuantileTree_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : 2 ^ J ∣ n) (hnN : n ≤ N) :
    Measure.infinitePi (fun _ : ℕ ↦ ν) {x | ¬ IsBalancedQuantileTree x n J N 8} ≤
      ENNReal.ofReal (4 * 2 ^ J * exp (-(n / 2 ^ J))) := by
  simpa using (hasCondLaws_infinitePi fun _ ↦ ν).measure_not_isBalancedQuantileTree_le (κ := 1)
    (K := 1) (ν := ν) one_pos (by simp) (by simp) hn hnN

/-- **The trees of the quantiles of exchangeable observations are balanced** [EVR26, Note 66]. Let
`X` be an exchangeable sequence of real random variables, for a probability measure `P`. If `2 ^ J`
divides `n` and `n ≤ N`, then the tree of the quantiles of the first `n` observations, with the
levels `j ≤ J`, is balanced with the constant `8` for the next `N` ones, except with probability at
most `4 * 2 ^ J exp (-n / 2 ^ J)`. -/
theorem _root_.TauCeti.Probability.Exchangeable.measure_not_isBalancedQuantileTree_le
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (h : Exchangeable P X)
    (hX : ∀ s, AEMeasurable (X s) P) (hn : 2 ^ J ∣ n) (hnN : n ≤ N) :
    P {ω | ¬ IsBalancedQuantileTree (X · ω) n J N 8} ≤
      ENNReal.ofReal (4 * 2 ^ J * exp (-(n / 2 ^ J))) := by
  have hX' : AEMeasurable (fun ω s ↦ X s ω) P := .of_eval hX
  have hmeas : MeasurableSet {x : ℕ → ℝ | ¬ IsBalancedQuantileTree x n J N 8} :=
    (measurableSet_isBalancedQuantileTree (fun s _ ↦ measurable_pi_apply s) J 8).compl
  have hlaw := (exchangeable_iff_exchangeableLaw_pathLaw hX).1 h
  rw [pathLaw_def] at hlaw
  have := (Measure.isProbabilityMeasure_map_iff hX').2 ‹_›
  exact (Measure.map_apply_of_aemeasurable hX' hmeas).symm.trans_le
    (hlaw.measure_le_of_forall_infinitePi_le hmeas fun ν _ ↦
      infinitePi_not_isBalancedQuantileTree_le ν hn hnN)

/-- **The trees of the quantiles of observations with uniformly random ranks are balanced**
[EVR26, Note 66]. Let `X` be a sequence of random variables with uniformly random ranks, with values
in a linear order with a closed order and a second countable topology, for which the open sets are
measurable. If `2 ^ J` divides `n` and `n ≤ N`, then the tree of the quantiles of the first `n`
observations, with the levels `j ≤ J`, is balanced with the constant `8` for the next `N` ones,
except with probability at most `4 * 2 ^ J exp (-n / 2 ^ J)`. -/
theorem HasUniformRanks.measure_not_isBalancedQuantileTree_le {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {X : ℕ → Ω → α} (h : HasUniformRanks X P)
    (hX : ∀ s < n + N, AEMeasurable (X s) P) (hn : 2 ^ J ∣ n) (hnN : n ≤ N) :
    P {ω | ¬ IsBalancedQuantileTree (X · ω) n J N 8} ≤
      ENNReal.ofReal (4 * 2 ^ J * exp (-(n / 2 ^ J))) := by
  -- it is the probability for i.i.d. uniform variables on `(0, 1]`
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  refine (h.measure_eq_of_forall_lt_iff (hasUniformRanks_infinitePi ν) (Finset.range (n + N))
    (fun s hs ↦ hX s (Finset.mem_range.1 hs)) (fun s _ ↦ (measurable_pi_apply s).aemeasurable)
    fun ω x hωx ↦ not_congr (isBalancedQuantileTree_congr fun i hi k hk ↦ ?_)).trans_le
      (infinitePi_not_isBalancedQuantileTree_le ν hn hnN)
  simpa using not_congr (hωx k (Finset.mem_range.2 hk) i (Finset.mem_range.2 hi))

end ProbabilityTheory
