/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.TimeMixture
public import LMLExplore.EValues.Null.PrefixBet
public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.ProductMeasure.Blocks
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.EVariable

/-!
# The bets of a countable family of block bets

Let `S₁` be a set of probability measures on a measurable space `𝓧` (the null). The observations
are the coordinates of `ℕ → 𝓧`, with the i.i.d. laws `Measure.infinitePi fun _ ↦ Q`. A countable
family `g` of functions `g i` of blocks of `len i` observations gives, for each `n`, a bet of `n`
observations (`ProbabilityTheory.familyBet len g n`): the mixture over `i`, with the weights
`2⁻¹ ^ (i + 1)`, of the products of `exp (g i)` over the `n / len i` complete blocks of `len i`
consecutive observations among the `n`.

When each `exp (g i)` is an e-variable for the `len i`-sample null, these bets are e-variables for
the `n`-sample nulls, products of e-variables over disjoint blocks. By the strong law of large
numbers along the blocks, almost surely under the i.i.d. law of `Q`, they grow at least at the
normalized mean `(∫ g i ∂Q ^ len i) / len i` of each member `g i` integrable under `Q ^ len i`.

As soon as a member `g i` on `len i ≥ 1` observations is integrable under `Q ^ len i` and has a
positive mean, the time mixture of the bets tends to `∞` under the i.i.d. law of `Q`; if that member
is moreover measurable and bounded, the probabilities that the bets are below `2` have a finite
sum. Along the blocks of a member `g i` and a function `v ≤ g i - δ` of positive mean, the time
mixture follows the random walk of the values of `v` up to a constant, so that by Wald's bound on
first passage times, the first time at which it reaches `α⁻¹` has expectation at most
`K + log (1/α) * B` for constants `K` and `B`. The first statements build the e-processes at the
bipolar rate in `LMLExplore.EValues.BipolarRate.AttainsRate`, the last ones the power-one tests in
`LMLExplore.EValues.PowerOne.FiniteBlock`.

## Main definitions

* `ProbabilityTheory.familyBet len g n`: the bet of `n` observations of a countable family `g` of
  functions of blocks of `len i` observations, the mixture over `i`, with the weights
  `2⁻¹ ^ (i + 1)`, of the products of `exp (g i)` over the complete blocks.

## Main statements

* `ProbabilityTheory.isEVar_familyBet`: the bets of a family whose members exponentiate to
  e-variables are e-variables for the sample nulls.
* `ProbabilityTheory.ae_le_liminf_log_familyBet`: almost surely, the bets grow at least at the
  normalized mean `(∫ g i ∂Q ^ len i) / len i` of each integrable member.
* `ProbabilityTheory.ae_tendsto_timeMixture_familyBet_top`: the time mixture of the bets tends to
  `∞` almost surely under the i.i.d. law of `Q` when a member on `len i ≥ 1` observations is
  integrable under `Q ^ len i` and has a positive mean.
* `ProbabilityTheory.tsum_measure_familyBet_lt_two_ne_top`: when a measurable bounded member on
  `len i ≥ 1` observations has a positive mean under `Q ^ len i`, the probabilities that the bets
  are below `2` have a finite sum.
* `ProbabilityTheory.toENNReal_hittingAfter_timeMixture_familyBet_le`: the time at which the time
  mixture reaches `α⁻¹` is at most `len i` times the time at which the walk of the values of a
  function `v ≤ g i - δ` on the blocks reaches a level.
* `ProbabilityTheory.lintegral_hittingAfter_timeMixture_familyBet_le`: Wald's bound on the expected
  time at which the time mixture reaches `α⁻¹`.
* `ProbabilityTheory.exists_lintegral_hittingAfter_timeMixture_familyBet_le`: that expected time
  is at most `A + log (1/α) * B` when a measurable member bounded from above has a positive mean
  [Ram26, proof of Corollary 3.2].

## Implementation notes

The definition of `ProbabilityTheory.familyBet` and its lemmas up to
`ProbabilityTheory.ae_le_liminf_log_familyBet` come from
`LMLExplore.EValues.BipolarRate.AttainsRate`, where they were private. The lemmas
`ProbabilityTheory.familyBet_pos`, `ProbabilityTheory.ae_tendsto_timeMixture_familyBet_top` and
`ProbabilityTheory.tsum_measure_familyBet_lt_two_ne_top` are adapted from
`ForLMLExplore/EValues/BipolarRate/FamilyBet.lean` (commit `0297fce`) in the paper project
`RemyDegenne/Ramdas2026Complete`. The pathwise bound on the time at which the time mixture reaches
a level comes from `LMLExplore.EValues.BipolarRate.AttainsRate`, where it was private;
`ProbabilityTheory.exists_lintegral_hittingAfter_timeMixture_familyBet_le` is adapted from
`ForLMLExplore/EValues/BipolarRate/FamilyBet.lean` (commit `8f331f5`) in the same paper project.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### The bets of `n` observations of a family of block bets -/

/-- The bet of `n` observations of the family `g` of functions of blocks of `len i` observations:
the mixture, with the weights `2⁻¹ ^ (i + 1)`, of the products of `exp (g i)` over the `n / len i`
complete blocks of `len i` consecutive observations among the `n`, the block `j` being the
observations `j * len i + l`, `l < len i` (`finProdFinEquiv`). -/
noncomputable def familyBet (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ) (n : ℕ)
    (x : Fin n → 𝓧) : ℝ≥0∞ :=
  ∑' i, 2⁻¹ ^ (i + 1) * ∏ j : Fin (n / len i), ENNReal.ofReal (Real.exp (g i fun l ↦
    x (Fin.castLE (Nat.div_mul_le_self n (len i)) (finProdFinEquiv (j, l)))))

variable {len : ℕ → ℕ} {g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ}

/-- The bet of `n` observations of the family, unfolded. -/
theorem familyBet_def (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ) (n : ℕ)
    (x : Fin n → 𝓧) :
    familyBet len g n x = ∑' i, 2⁻¹ ^ (i + 1) * ∏ j : Fin (n / len i),
      ENNReal.ofReal (Real.exp (g i fun l ↦
        x (Fin.castLE (Nat.div_mul_le_self n (len i)) (finProdFinEquiv (j, l))))) :=
  (rfl)

/-- At the first `n` observations of a sequence, the bet of the family is the mixture of the
products of `exp (g i)` over the first `n / len i` blocks of `len i` observations. -/
theorem familyBet_initSeg (n : ℕ) (ω : ℕ → 𝓧) :
    familyBet len g n (initSeg n ω) = ∑' i, 2⁻¹ ^ (i + 1) *
      seqBlockProd (len i) (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (n / len i) ω := by
  refine tsum_congr fun i ↦ ?_
  rw [seqBlockProd_def, ← Fin.prod_univ_eq_prod_range]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 3
  funext l
  rw [initSeg_apply, seqBlock_apply, Fin.val_castLE, finProdFinEquiv_apply_val, add_comm,
    mul_comm]

/-- The bet of the family is measurable if each `exp (g i)` is. -/
theorem measurable_familyBet
    (hg : ∀ i, Measurable fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (n : ℕ) :
    Measurable (familyBet len g n) :=
  Measurable.tsum fun i ↦ (Finset.measurable_prod _ fun _ _ ↦
    (hg i).comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)).const_mul _

/-- The bet of the family is positive. -/
theorem familyBet_pos (n : ℕ) (x : Fin n → 𝓧) : 0 < familyBet len g n x := by
  rw [familyBet_def]
  refine lt_of_lt_of_le ?_ (le_tsum _ 0)
  refine ENNReal.mul_pos (by simp) (Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- **The bets of the family are e-variables.** If `S₁` is a null of probability measures and each
`exp (g i)` is an e-variable for the `len i`-sample null, then for every `n` the bet of `n`
observations of the family is an e-variable for the `n`-sample null. -/
theorem isEVar_familyBet (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hge : ∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i)))
    (n : ℕ) :
    IsEVar (familyBet len g n) (sampleNull S₁ n) := by
  rw [← mapNull_initSeg_iidNull hS₁ n, isEVar_mapNull_iff (measurable_initSeg n)
    (measurable_familyBet (fun i ↦ (hge i).measurable) n)]
  convert isEVar_tsum_mul (fun i ↦ isEVar_seqBlockProd (hge i) (n / len i))
    (w := fun i ↦ (2⁻¹ : ℝ≥0∞) ^ (i + 1)) ENNReal.tsum_geometric_two_add_one.le using 1
  funext ω
  exact familyBet_initSeg n ω

/-- At the first `n` observations, the bet of the family is at least the exponential of the sum of
`g i` over the first `n / len i` blocks of `len i` observations minus `(i + 1) log 2`, the
logarithm of its weight. -/
theorem ofReal_exp_sum_sub_le_familyBet (i n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range (n / len i), g i (seqBlock (len i) j ω) -
      (i + 1) * Real.log 2)) ≤ familyBet len g n (initSeg n ω) := by
  rw [familyBet_initSeg]
  refine le_of_eq_of_le ?_ (le_tsum (fun i ↦ (2⁻¹ : ℝ≥0∞) ^ (i + 1) *
    seqBlockProd (len i) (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (n / len i) ω) i)
  rw [seqBlockProd_def, Real.exp_sub, Real.exp_sum,
    ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le, div_eq_mul_inv, mul_comm]
  congr 1
  have h : ((i : ℝ) + 1) * Real.log 2 = Real.log (2 ^ (i + 1)) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [h, Real.exp_log (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.inv_pow]

/-- At the first `n` observations, the logarithm of the bet of the family is at least the sum of
`g i` over the first `n / len i` blocks of `len i` observations minus `(i + 1) log 2`. -/
theorem le_log_familyBet (i n : ℕ) (ω : ℕ → 𝓧) :
    ((∑ j ∈ Finset.range (n / len i), g i (seqBlock (len i) j ω) - (i + 1) * Real.log 2 : ℝ) :
      EReal) ≤ ENNReal.log (familyBet len g n (initSeg n ω)) := by
  rw [← ENNReal.log_ofReal_exp]
  exact ENNReal.log_le_log (ofReal_exp_sum_sub_le_familyBet i n ω)

/-! ### The growth of the bets of the family -/

/-- **Growth of the bets of the family, almost surely.** If the member `g i` is integrable under
`Q ^ len i`, then almost surely under the i.i.d. law of `Q`, `(1/n)` times the logarithm of the bet
of the family at the first `n` observations has `liminf` at least the normalized mean
`(∫ g i ∂Q ^ len i) / len i` of that member. -/
theorem ae_le_liminf_log_familyBet (Q : Measure 𝓧) [IsProbabilityMeasure Q] (i : ℕ)
    (hint : Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ ENNReal.log (familyBet len g n (initSeg n ω)) / (n : EReal))
          atTop := by
  filter_upwards [strong_law_ae_seqBlock_nat_div Q hint] with ω hω
  set r : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.range (n / len i), g i (seqBlock (len i) j ω) - (i + 1) * Real.log 2
  have hlim : Tendsto (fun n : ℕ ↦ r n / n) atTop
      (𝓝 ((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i)) := by
    have h := hω.sub (tendsto_const_div_atTop_nhds_zero_nat ((i + 1) * Real.log 2))
    rw [sub_zero, smul_eq_mul, ← div_eq_inv_mul] at h
    refine h.congr fun n ↦ ?_
    simp only [r, smul_eq_mul, div_eq_inv_mul, mul_sub]
  calc (((∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / len i : ℝ) : EReal)
  _ = liminf (fun n : ℕ ↦ ((r n / n : ℝ) : EReal)) atTop :=
        ((continuous_coe_real_ereal.tendsto _).comp hlim).liminf_eq.symm
  _ ≤ liminf (fun n : ℕ ↦ ENNReal.log (familyBet len g n (initSeg n ω)) / (n : EReal)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n ↦ by
      rw [EReal.coe_div, EReal.coe_natCast]
      exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) (le_log_familyBet i n ω))

/-- **The time mixture of the bets tends to `∞`** almost surely under the i.i.d. law of `Q` as
soon as a member `g i` of the family, on `len i ≥ 1` observations and integrable under `Q ^ len i`,
has a positive mean. -/
theorem ae_tendsto_timeMixture_familyBet_top (Q : Measure 𝓧) [IsProbabilityMeasure Q] {i : ℕ}
    (hlen : 1 ≤ len i) (hint : Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q))
    (hpos : 0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n ↦ timeMixture (familyBet len g) n ω) atTop (𝓝 ∞) := by
  filter_upwards [ae_le_liminf_log_familyBet Q i hint] with ω hω
  refine ENNReal.tendsto_nhds_top_of_liminf_log_div_pos (lt_of_lt_of_le ?_
    (hω.trans (liminf_log_div_le_liminf_log_timeMixture_div _ ω)))
  exact EReal.coe_pos.2 (div_pos hpos (by exact_mod_cast hlen))

/-- **The bets of the family are rarely small.** If a measurable bounded member `g i` of the
family, on `len i ≥ 1` observations, has a positive mean under `Q ^ len i`, then under the i.i.d.
law of `Q` the probabilities that the bet of the family at the first `n` observations is below `2`
have a finite sum over `n`. -/
theorem tsum_measure_familyBet_lt_two_ne_top (Q : Measure 𝓧) [IsProbabilityMeasure Q] {i : ℕ}
    (hlen : 1 ≤ len i) (hg : Measurable (g i)) {B : ℝ} (hgB : ∀ x, |g i x| ≤ B)
    (hpos : 0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) :
    ∑' n : ℕ, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | familyBet len g n (initSeg n ω) < 2} ≠
      ∞ := by
  set μ := ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)
  have hm0 : (0 : ℝ) < len i := by exact_mod_cast hlen
  -- the sums of `g i` over the blocks are rarely below the line of slope `θ = μ / (2 len i)`
  set θ := μ / (2 * len i) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθμ : len i * θ < μ := by
    have : len i * θ = μ / 2 := by
      rw [hθ]
      field_simp
    linarith
  have hsum := tsum_measure_sum_seqBlock_lt_mul_ne_top Q (Nat.one_le_iff_ne_zero.1 hlen) hg hgB
    hθμ
  -- beyond `n₀`, `n θ - (i + 1) log 2 ≥ log 2`, so a sum above the line makes the bet at least `2`
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((i + 2) * Real.log 2 / θ)
  set P := Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hle (n : ℕ) : P {ω | familyBet len g n (initSeg n ω) < 2} ≤
      (if n < n₀ then 1 else 0) +
        P {ω | ∑ j ∈ Finset.range (n / len i), g i (seqBlock (len i) j ω) < n * θ} := by
    by_cases hn : n < n₀
    · simp only [hn, ite_true]
      exact prob_le_one.trans le_self_add
    simp only [hn, ite_false, zero_add]
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hge
    rw [not_lt] at hge
    refine (lt_irrefl (2 : ℝ≥0∞)) (hω.trans_le' ?_)
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log 2)) := by
      rw [Real.exp_log two_pos, ENNReal.ofReal_ofNat]
    rw [h2]
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (ofReal_exp_sum_sub_le_familyBet i n ω)
    have hnθ : (i + 2) * Real.log 2 ≤ n * θ := by
      rw [div_le_iff₀ hθ0] at hn₀
      exact hn₀.trans (by gcongr; exact_mod_cast not_lt.1 hn)
    nlinarith
  have hfin : ∑' n : ℕ, (if n < n₀ then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
    rw [tsum_eq_sum (s := Finset.range n₀) fun k hk ↦ by simpa using hk]
    exact ENNReal.sum_ne_top.2 fun k _ ↦ by split_ifs <;> simp
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hsum⟩) ?_
  rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  exact CompleteLattice.summable.tsum_le_tsum hle CompleteLattice.summable

/-! ### The expected time at which the time mixture reaches a level -/

/-- **The pathwise bound on the time at which the time mixture reaches a level.** Let `g i` be a
member of the family on `len i ≥ 1` observations, `δ > 0`, `v` a function of `len i` observations
with `v ≤ g i - δ`, and `L ≥ 0` with `log (1/α) ≤ L`. The first time at which the time mixture of
the bets of the family reaches `α⁻¹` is at most `len i` times the first time at which the sum of
the values of `v` over the blocks of `len i` observations reaches `L + A`, for the constant
`A = (i + 1) log 2 + 2 log (len i) + 2 δ + 2 log (2 / δ)`. -/
theorem toENNReal_hittingAfter_timeMixture_familyBet_le {i : ℕ} (hlen : 1 ≤ len i) {δ : ℝ}
    (hδ : 0 < δ) {v : (Fin (len i) → 𝓧) → ℝ} (hv : ∀ x, v x ≤ g i x - δ) {α : ℝ≥0∞} {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ENNReal.log α⁻¹ ≤ L) (ω : ℕ → 𝓧) :
    ENat.toENNReal (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω) ≤
      len i * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock (len i) j ω))
        (Set.Ici (L + ((i + 1) * Real.log 2 +
          (2 * Real.log (len i) + (2 * δ + 2 * Real.log (2 / δ)))))) 0 ω) := by
  set A := (i + 1) * Real.log 2 + (2 * Real.log (len i) + (2 * δ + 2 * Real.log (2 / δ)))
  set N := hittingAfter (fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock (len i) j ω))
    (Set.Ici (L + A)) 0 ω with hN
  rcases eq_or_ne N ⊤ with hNt | hNt
  · rw [ENat.toENNReal_eq_top.2 hNt,
      ENNReal.mul_top (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hlen))]
    exact le_top
  obtain ⟨k, hk⟩ := WithTop.exists_eq_natCast_of_ne_top hNt
  have hmem := hittingAfter_mem_set_of_ne_top hNt
  rw [← hN, hk, Set.mem_Ici, WithTop.untopA_natCast] at hmem
  -- `A > 0`, as `log (2 / δ) ≥ 1 - δ / 2`
  have hA : 0 < A := by
    have h1 : 0 < ((i : ℝ) + 1) * Real.log 2 := by positivity
    have h2 : 0 ≤ Real.log (len i) := Real.log_nonneg (by exact_mod_cast hlen)
    have h3 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 2 / δ)
    rw [inv_div] at h3
    linarith
  -- the walk starts at `0 < L + A`, so it reaches `L + A` after at least one block
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Finset.range_zero, Finset.sum_empty] at hmem
      linarith
    · exact hk0
  have hsum : L + A + δ * k ≤ ∑ j ∈ Finset.range k, g i (seqBlock (len i) j ω) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) ↦ hv (seqBlock (len i) j ω)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  -- after `k` blocks of `len i` observations, the time mixture has reached `α⁻¹`
  have hle : hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω ≤
      (k * len i : ℕ) := by
    refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
    rw [Set.mem_Ici, ← ENNReal.log_le_log_iff]
    refine hL.trans (le_trans ?_ (EReal.sub_le_of_le_add ((le_log_familyBet i (k * len i) ω).trans
      (log_le_log_timeMixture_add _ (Nat.mul_pos hk1 hlen).ne' ω))))
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, Nat.mul_div_cancel k hlen]
    linarith [Real.log_natCast_mul_add_one_le k (len i) hδ]
  calc ENat.toENNReal (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω)
  _ ≤ ENat.toENNReal ((k * len i : ℕ) : ℕ∞) := ENat.toENNReal_le.2 hle
  _ = len i * ENat.toENNReal N := by
    have h2 : ENat.toENNReal N = k := by
      rw [hk]
      exact ENat.toENNReal_coe k
    rw [h2, ENat.toENNReal_coe]
    push_cast
    ring

/-- **Wald's bound on the time at which the time mixture reaches a level.** Let `g i` be a member
of the family on `len i ≥ 1` observations, `δ > 0`, and `v` a measurable function of `len i`
observations, bounded above by `C`, with `v ≤ g i - δ` and mean at least `a > 0` under `Q ^ len i`.
Under the i.i.d. law of `Q`, for every `α`, the first time at which the time mixture of the bets of
the family reaches `α⁻¹` has expectation at most `K + log (1/α) * (len i / a)`, for the constant
`K = len i * (A + C) / a` with `A = (i + 1) log 2 + 2 log (len i) + 2 δ + 2 log (2 / δ)`; there
`log (1/α)` is replaced by `0` where it is negative, and the constants by their positive parts. -/
theorem lintegral_hittingAfter_timeMixture_familyBet_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {i : ℕ} (hlen : 1 ≤ len i) {δ : ℝ} (hδ : 0 < δ) {v : (Fin (len i) → 𝓧) → ℝ}
    (hv : Measurable v) {C : ℝ} (hvC : ∀ x, v x ≤ C) (hvg : ∀ x, v x ≤ g i x - δ) {a : ℝ}
    (ha : 0 < a) (hva : a ≤ ∫ x, v x ∂Measure.pi fun _ : Fin (len i) ↦ Q) (α : ℝ≥0∞) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      ENNReal.ofReal (len i * ((i + 1) * Real.log 2 +
          (2 * Real.log (len i) + (2 * δ + 2 * Real.log (2 / δ))) + C) / a) +
        (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal (len i / a) := by
  set A := (i + 1) * Real.log 2 + (2 * Real.log (len i) + (2 * δ + 2 * Real.log (2 / δ)))
  have hm0 : (0 : ℝ) < len i := by exact_mod_cast hlen
  -- at `α = 0` the bound is `∞`
  rcases eq_or_ne (ENNReal.log α⁻¹).toENNReal ⊤ with htop | htop
  · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top]
    exact le_top
  -- `L = log (1/α)`, or `0` where it is negative
  set L := ((ENNReal.log α⁻¹).toENNReal).toReal with hL
  have hLα : ENNReal.log α⁻¹ ≤ L := by
    rw [hL, EReal.coe_ennreal_toReal htop, EReal.coe_toENNReal_eq_max]
    exact le_max_right _ _
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ ≤ ∫⁻ ω, len i * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock (len i) j ω))
        (Set.Ici (L + A)) 0 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
    lintegral_mono (toENNReal_hittingAfter_timeMixture_familyBet_le hlen hδ hvg
      ENNReal.toReal_nonneg hLα)
  _ = len i * ∫⁻ ω, ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ j ∈ Finset.range k, v (seqBlock (len i) j ω))
        (Set.Ici (L + A)) 0 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (len i))
  _ ≤ len i * ENNReal.ofReal ((L + A + C) / a) := by
    gcongr
    exact lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q) hv hvC ha (fun _ ↦ hva) (L + A)
  _ = ENNReal.ofReal (len i * (A + C) / a + L * (len i / a)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm0.le]
    congr 1
    field_simp
    ring
  _ ≤ ENNReal.ofReal (len i * (A + C) / a) +
      (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal (len i / a) := by
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_add_le

/-- **Logarithmic expected time at which the time mixture reaches a level** [Ram26, proof of
Corollary 3.2]. Let `g i` be a measurable member of the family on `len i ≥ 1` observations,
bounded above, with a positive mean under `Q ^ len i`. There are real constants `A` and `B` such
that, under the i.i.d. law of `Q`, for every `α`, the first time at which the time mixture of the
bets of the family reaches `α⁻¹` has expectation at most `A + log (1/α) * B`, with `log (1/α)`
replaced by `0` where it is negative, and `A`, `B` by their positive parts. -/
theorem exists_lintegral_hittingAfter_timeMixture_familyBet_le (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {i : ℕ} (hlen : 1 ≤ len i) (hg : Measurable (g i)) {C : ℝ}
    (hgC : ∀ x, g i x ≤ C) (hpos : 0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) :
    ∃ A B : ℝ, ∀ α : ℝ≥0∞,
      ∫⁻ ω, ENat.toENNReal (hittingAfter (timeMixture (familyBet len g)) (Set.Ici α⁻¹) 0 ω)
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
        ENNReal.ofReal A + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal B := by
  -- `g i` has a positive integral, so it is integrable
  have hint : Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q) := by
    by_contra h
    rw [integral_undef h] at hpos
    exact lt_irrefl _ hpos
  -- the walk of the values of `g i - δ` on the blocks, for half the mean `δ`, has drift `δ`
  set δ := (∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) / 2 with hδ
  have hδ0 : 0 < δ := half_pos hpos
  have hva : δ ≤ ∫ x, (g i x - δ) ∂Measure.pi fun _ : Fin (len i) ↦ Q := by
    rw [integral_sub hint (integrable_const δ), integral_const, probReal_univ, one_smul]
    linarith
  exact ⟨_, _, lintegral_hittingAfter_timeMixture_familyBet_le Q hlen hδ0 (hg.sub_const δ)
    (C := C - δ) (fun x ↦ by linarith [hgC x]) (fun x ↦ le_rfl) hδ0 hva⟩

end ProbabilityTheory
