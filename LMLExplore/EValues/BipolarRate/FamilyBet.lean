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
sum. The first statements build the e-processes at the bipolar rate in
`LMLExplore.EValues.BipolarRate.AttainsRate`, the last ones the power-one tests in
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

## Implementation notes

The definition of `ProbabilityTheory.familyBet` and its lemmas up to
`ProbabilityTheory.ae_le_liminf_log_familyBet` come from
`LMLExplore.EValues.BipolarRate.AttainsRate`, where they were private. The lemmas
`ProbabilityTheory.familyBet_pos`, `ProbabilityTheory.ae_tendsto_timeMixture_familyBet_top` and
`ProbabilityTheory.tsum_measure_familyBet_lt_two_ne_top` are adapted from
`ForLMLExplore/EValues/BipolarRate/FamilyBet.lean` (commit `0297fce`) in the paper project
`RemyDegenne/Ramdas2026Complete`.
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

end ProbabilityTheory
