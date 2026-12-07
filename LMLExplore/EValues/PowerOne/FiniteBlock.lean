/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Data.Nat.Sqrt
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.Probability.Martingale.TestSupermartingale
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.EValues.BipolarRate.FamilyBet
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Pi
import LMLExplore.Topology.Instances.ENNReal.Lemmas

/-!
# Power-one sequential tests and finite-block events

Observations are i.i.d. on a measurable space `𝓧`, the coordinates of `ℕ → 𝓧` with the filtration
`Filtration.piLT`, under a null `S₁` of probability measures and the alternatives of a set `𝒬` of
measures; the conditions bear on the probability measures of `𝒬`. A *score* is a bounded
measurable function `h` of `n` observations whose mean under `P ^ n` is nonpositive for every
`P ∈ S₁`. Power-one sequential testing is characterized by countably many scores
[Ram26, Theorem 3.1]: the following are equivalent.

1. For some `α < 1`, a level-`α` sequential test has power one against every alternative.
2. For every `α ≠ 0`, a level-`α` sequential test has power one against every alternative.
3. Some e-process for the i.i.d. null tends to `∞` almost surely under every alternative.
4. Some e-process for the i.i.d. null has `limsup` equal to `∞` almost surely under every
   alternative.
5. Countably many measurable events `B m` of `n m` observations have
   `⨆ P ∈ S₁, P ^ n m (B m) < Q ^ n m (B m)` for some `m`, for every alternative `Q`.
6. The same with randomized tests `φ m` with values in `[0, 1]` and declared levels `q m`:
   `∫ φ m ∂P ^ n m ≤ q m` for every `P ∈ S₁`, and `q m < ∫ φ m ∂Q ^ n m` for some `m`.
7. The same with scores: `0 < ∫ h m ∂Q ^ n m` for some `m`.
8. The same with bounded estimable functionals `F m`, the means `R ↦ ∫ h ∂R ^ k` of bounded
   measurable symmetric kernels: `F m P ≤ 0` for every `P ∈ S₁` and `0 < F m Q` for some `m`.
9. For a monotone clock `t` with `t k ≤ k` and `t k / k → 1`, a test supermartingale for the
   i.i.d. null in the filtration sampled at the times `t k`, with initial value `1`, tends to `∞`
   almost surely under every alternative.

From countably many scores `h m`, the bets `log (1 + h m / (2 C (k + 1)))`, `k : ℕ`, of a score
bounded by `C` are bounded logarithms of e-variables for the sample nulls, and one of them has a
positive mean under `Q ^ n m` as soon as `h m` has. Two procedures are built from the bets of
`n` observations of this countable family (`ProbabilityTheory.familyBet`):

* their time mixture is an e-process for the i.i.d. null that tends to `∞` under the i.i.d. law
  of every such `Q`, and the first time at which it reaches `α⁻¹` has expectation at most
  `A + log (1/α) * B` under that law, for constants `A` and `B`
  (`ProbabilityTheory.exists_isEProcess_tendsto_top_and_lintegral_hittingAfter_le_of_scores`);
* the product of the bets on the consecutive blocks `[j ^ 2, (j + 1) ^ 2)` of observations
  (`ProbabilityTheory.sqBlockProd`) is a test supermartingale for the filtration sampled at the
  times `Nat.sqrt k ^ 2`, and tends to `∞` under the i.i.d. law of every such `Q`
  (`ProbabilityTheory.exists_isTestSupermartingale_tendsto_top_of_scores`).

The first times at which the time mixture reaches `α⁻¹` are therefore level-`α` power-one tests
with expected numbers of observations at most `A + log (1/α) * B` [Ram26, Corollary 3.2]. For a
simple null `{P₀}`, events of one observation suffice [Ram26, Corollary 3.6]: countably many
finite-block events are determined by countably many events `A j` of one observation
(`MeasureTheory.Measure.exists_seq_measurableSet_pi_apply_eq`), so that an alternative that
agreed with `P₀` on every `A j` would not be separated from `P₀`.

## Main definitions

* `ProbabilityTheory.sqBlockProd G k ω`: the product of the bets `G (2 j + 1)` on the blocks
  `[j ^ 2, (j + 1) ^ 2)` of observations, `j < Nat.sqrt k`.

## Main statements

* `ProbabilityTheory.exists_isEProcess_tendsto_top_and_lintegral_hittingAfter_le_of_scores`: one
  e-process tends to `∞`, and reaches `α⁻¹` after at most `A + log (1/α) * B` observations in
  expectation, under every alternative under which one of countably many scores has a positive
  mean [Ram26, proof of Theorem 3.1, (vi) ⇒ (iii), and proof of Corollary 3.2].
* `ProbabilityTheory.isTestSupermartingale_sqBlockProd`,
  `ProbabilityTheory.ae_tendsto_sqBlockProd_top`,
  `ProbabilityTheory.exists_isTestSupermartingale_tendsto_top_of_scores`: one test supermartingale
  on the clock `Nat.sqrt k ^ 2` does the same [Ram26, proof of Theorem 3.1, (vi) ⇒ (viii)].
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae`: the nine equivalent conditions
  [Ram26, Theorem 3.1].
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_scores`: power-one tests from scores
  indexed by any countable type [Ram26, Theorem 3.1, (vi) ⇒ (ii)].
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_pi_eq_zero`: power one against the
  laws that charge one event of `n` observations that no member of the null charges.
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_measure_eq_zero`: power one against
  the laws that charge a set no member of the null charges (a generalization of the first half of
  [Ram26, Example 3.21]).
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero`: power-one tests
  against every alternative under which one of countably many bounded scores of mean zero under the
  null has a nonzero mean.
* `ProbabilityTheory.exists_isLevelStoppingTime_lintegral_le_of_ae_lt_top`: under the nine
  conditions, level-`α` tests with expected numbers of observations at most `A + log (1/α) * B`
  [Ram26, Corollary 3.2].
* `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_singleton_tfae`: for a simple null,
  power one, countably many separating events of one observation, and the same with strict
  inequalities, are equivalent [Ram26, Corollary 3.6].

## Implementation notes

The paper's tests have `τ ≥ 1`. For a nonempty null and a level `α < 1`, every sequential test
for `Filtration.piLT` does: the event `{τ = 0}` is measurable for the σ-algebra of no observation,
so it is empty or everything. The paper's blocks have `n m ≥ 1` observations; blocks of no
observation are allowed here, and serve only when the null is empty. The paper states condition 6
with the size `⨆ P ∈ S₁, ∫ φ m ∂P ^ n m` of each test and remarks that rational declared levels
suffice; the declared levels `q m` here are real. For the clock of condition 9, [Ram26]
interleaves the blocks of the bets on the times `∑ i, ⌊k / (2 ^ i N i)⌋ N i`; the product of the
bets of the family on blocks of the growing lengths `2 j + 1` is simpler, and Borel–Cantelli
replaces the strong law of large numbers.

The paper's Corollary 3.2 states its tests for `α ∈ (0, 1)`; here they are the first times at
which one e-process reaches `α⁻¹`, and the bound holds at every level `α`, with
`(log (1/α)).toENNReal` equal to `0` for `α ≥ 1` and to `∞` for `α = 0`. The paper's Corollary 3.6
also states the condition with the one-observation scores `±(𝟙_{A j} - P₀ (A j))`; the strict
inequalities `P₀ (A j) < Q (A j)` are the corresponding events.

The statements and proofs are adapted from `ForLMLExplore/EValues/PowerOne/FiniteBlock.lean`,
`ForLMLExplore/EValues/BipolarRate/FamilyBet.lean` and `Ram2026/Theorem3_1.lean`
(commit `0297fce`), and from `Ram2026/Corollary3_2.lean` and `Ram2026/Corollary3_6.lean` (commit
`8f331f5`), in the paper project `RemyDegenne/Ramdas2026Complete`. The proof of Corollary 3.6
there goes through rectangles with countably many sides and the π-λ theorem; here it goes through
the factorization of countably many functions through Boolean coordinates
(`MeasurableSpace.exists_measurable_forall_eq_measurable_comp_piMap`). The power-one statements
from one event of a few observations are adapted from `Ramdas2026Complete/Ram2026/Example3_11.lean`
and `Ramdas2026Complete/Ram2026/Example3_21.lean` (commit `e49f1dd`) in the same paper project.
`exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero` is adapted from
`hasFiniteBlockCertificates_of_integral_ne_zero` in `Ram2026/Example5_2.lean` (commit `8f331f5`)
in the same paper project.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter Set
open TauCeti.Probability (shift shift_iterate_apply measurable_shift_iterate)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ 𝒬 : Set (Measure 𝓧)}

/-! ### Bets from bounded scores -/

section Score

variable {n : ℕ} {h : (Fin n → 𝓧) → ℝ} {C : ℝ}

/-- The ratio `h / (2 C (k + 1))` of a score bounded by `C > 0` is at most `1/2` in absolute
value. -/
private lemma abs_div_le_half (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C) (k : ℕ) (x : Fin n → 𝓧) :
    |h x / (2 * C * (k + 1))| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * C * ((k : ℝ) + 1)),
    div_le_iff₀ (by positivity)]
  have : C ≤ C * (k + 1) := le_mul_of_one_le_right hC.le (by linarith [k.cast_nonneg (α := ℝ)])
  linarith [hhC x]

/-- The bet `log (1 + h / (2 C (k + 1)))` of a score bounded by `C > 0` is at most `log 2` in
absolute value. -/
private lemma abs_log_one_add_div_le (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C) (k : ℕ)
    (x : Fin n → 𝓧) : |Real.log (1 + h x / (2 * C * (k + 1)))| ≤ Real.log 2 := by
  have hu := abs_le.1 (abs_div_le_half hC hhC k x)
  refine abs_le.2 ⟨?_, Real.log_le_log (by linarith) (by linarith)⟩
  rw [← Real.log_inv, ← one_div]
  exact Real.log_le_log (by norm_num) (by linarith)

/-- The bet `1 + h / (2 C (k + 1))` of a score `h` bounded by `C > 0`, with nonpositive means under
the null, is an e-variable for the `n`-sample null. -/
private lemma isEVar_exp_log_one_add_div (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hh : Measurable h) (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C)
    (hnull : ∀ P ∈ S₁, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0) (k : ℕ) :
    IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (Real.log (1 + h x / (2 * C * (k + 1))))))
      (sampleNull S₁ n) where
  measurable := by fun_prop
  lintegral_le_one := forall_mem_sampleNull.2 fun P hP ↦ by
    have := hS₁ P hP
    have hpos (x : Fin n → 𝓧) : 0 < 1 + h x / (2 * C * (k + 1)) := by
      linarith [(abs_le.1 (abs_div_le_half hC hhC k x)).1]
    simp_rw [Real.exp_log (hpos _)]
    have hhint : Integrable h (Measure.pi fun _ : Fin n ↦ P) :=
      Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ hhC)
    have hint : Integrable (fun x ↦ 1 + h x / (2 * C * (k + 1))) (Measure.pi fun _ : Fin n ↦ P) :=
      (integrable_const 1).add (hhint.div_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (hpos x).le),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (integrable_const _) (hhint.div_const _), integral_const, probReal_univ,
      one_smul, integral_div]
    have : (∫ x, h x ∂Measure.pi fun _ : Fin n ↦ P) / (2 * C * (k + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hnull P hP) (by positivity)
    linarith

/-- If a score `h` bounded by `C > 0` has a positive mean under `Q ^ n`, so has the bet
`log (1 + h / (2 C (k + 1)))` for some `k`. -/
private lemma exists_integral_log_one_add_div_pos (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hh : Measurable h) (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C)
    (hpos : 0 < ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)) :
    ∃ k : ℕ, 0 < ∫ x, Real.log (1 + h x / (2 * C * (k + 1)))
      ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  set μ := ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / μ)
  refine ⟨k, ?_⟩
  set c := 2 * C * ((k : ℝ) + 1)
  have hc : 0 < c := by positivity
  have hhint : Integrable h (Measure.pi fun _ : Fin n ↦ Q) :=
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ hhC)
  -- pointwise, `log (1 + h / c) ≥ h / c - (h / c) ^ 2 ≥ h / c - (C / c) ^ 2`
  have hpt (x : Fin n → 𝓧) : h x / c - (C / c) ^ 2 ≤ Real.log (1 + h x / c) := by
    have hu := abs_le.1 (abs_div_le_half hC hhC k x)
    refine le_trans ?_ (Real.sub_sq_le_log_one_add (by linarith [hu.1]))
    have : (h x / c) ^ 2 ≤ (C / c) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_right (sq_le_sq' (abs_le.1 (hhC x)).1 (abs_le.1 (hhC x)).2)
        (by positivity)
    linarith
  have hlint : Integrable (fun x ↦ Real.log (1 + h x / c)) (Measure.pi fun _ : Fin n ↦ Q) :=
    Integrable.of_bound
      (Real.measurable_log.comp (measurable_const.add (hh.div_const c))).aestronglyMeasurable
      (Real.log 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_log_one_add_div_le hC hhC k x)
  refine lt_of_lt_of_le ?_ (integral_mono (f := fun x ↦ h x / c - (C / c) ^ 2)
    ((hhint.div_const c).sub (integrable_const _)) hlint hpt)
  rw [integral_sub (hhint.div_const c) (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_div]
  -- `μ / c - C ^ 2 / c ^ 2 = (μ - C / (2 (k + 1))) / c > 0`
  have hCk : C / ((k : ℝ) + 1) < μ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hk
    nlinarith
  have heq : μ / c - (C / c) ^ 2 = (μ - C / (2 * ((k : ℝ) + 1))) / c := by
    simp only [c]
    field_simp
  rw [heq]
  refine div_pos ?_ hc
  have : C / (2 * ((k : ℝ) + 1)) ≤ C / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_left hC.le (by positivity) (by linarith)
  linarith

end Score

/-- **Bounded block bets from scores** [Ram26, proof of Theorem 3.1, (vi) ⇒ (iii)]. From
countably many measurable bounded functions `h m` of `N m` observations with nonpositive means
under the null, there is a countable family of measurable functions `g i` of `len i ≥ 1`
observations, bounded by `log 2`, with `exp (g i)` an e-variable for the `len i`-sample null, such
that whenever `0 < ∫ h m ∂Q ^ N m`, some `g i` has a positive mean under `Q ^ len i`. -/
private lemma exists_bets_of_scores (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {N : ℕ → ℕ}
    {h : (m : ℕ) → (Fin (N m) → 𝓧) → ℝ} (hh : ∀ m, Measurable (h m))
    (hb : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ P) ≤ 0) :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ),
      (∀ i, 1 ≤ len i) ∧ (∀ i, Measurable (g i)) ∧ (∀ i x, |g i x| ≤ Real.log 2) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (m : ℕ),
        0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ Q) →
          ∃ i, 0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q) := by
  choose C hC using hb
  -- Step 1: read each score on one more observation, so that it has at least one; the bound
  -- `C' m = max (C m) 1` is positive
  set C' : ℕ → ℝ := fun m ↦ max (C m) 1
  have hC'pos (m : ℕ) : 0 < C' m := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N', h', hh', hC', hint⟩ : ∃ (N' : ℕ → ℕ) (h' : (m : ℕ) → (Fin (N' m + 1) → 𝓧) → ℝ),
      (∀ m, Measurable (h' m)) ∧ (∀ m x, |h' m x| ≤ C' m) ∧
      ∀ m (R : Measure 𝓧) [IsProbabilityMeasure R],
        ∫ x, h' m x ∂Measure.pi (fun _ : Fin (N' m + 1) ↦ R) =
          ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ R) :=
    ⟨N, fun m x ↦ h m fun j ↦ x (Fin.castSucc j),
      fun m ↦ (hh m).comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _),
      fun m x ↦ (hC m _).trans (le_max_left _ _),
      fun m R _ ↦
        integral_pi_comp_embedding (fun _ ↦ R) Fin.castSuccEmb (hh m).aestronglyMeasurable⟩
  -- Step 2: the index `i` codes the score `(Nat.unpair i).1` and the scale `(Nat.unpair i).2`
  refine ⟨fun i ↦ N' (Nat.unpair i).1 + 1, fun i x ↦ Real.log (1 + h' (Nat.unpair i).1 x /
      (2 * C' (Nat.unpair i).1 * ((Nat.unpair i).2 + 1))), fun i ↦ Nat.le_add_left 1 _,
    fun i ↦ by have := hh' (Nat.unpair i).1; fun_prop,
    fun i x ↦ abs_log_one_add_div_le (hC'pos _) (hC' _) _ x,
    fun i ↦ isEVar_exp_log_one_add_div hS₁ (hh' _) (hC'pos _) (hC' _)
      (fun P hP ↦ by have := hS₁ P hP; rw [hint]; exact hnull _ P hP) _, ?_⟩
  intro Q _ m hm
  obtain ⟨k, hk⟩ := exists_integral_log_one_add_div_pos Q (hh' m) (hC'pos m) (hC' m)
    (by rwa [hint])
  refine ⟨Nat.pair m k, ?_⟩
  -- `Nat.unpair (Nat.pair m k) = (m, k)`, transported through the type of the block
  have key : ∀ p : ℕ × ℕ, p = (m, k) → 0 < ∫ x, Real.log (1 + h' p.1 x /
      (2 * C' p.1 * (p.2 + 1))) ∂Measure.pi (fun _ : Fin (N' p.1 + 1) ↦ Q) := by
    rintro p rfl
    exact hk
  exact key _ (Nat.unpair_pair m k)

/-! ### One e-process from scores -/

/-- **One e-process from countably many scores** [Ram26, proof of Theorem 3.1, (vi) ⇒ (iii), and
proof of Corollary 3.2]. Let `h m` be measurable bounded functions of `N m` observations with
nonpositive means under `P ^ N m` for every `P` of a null `S₁` of probability measures. There is
one e-process `E` for the i.i.d. null, in the filtration `Filtration.piLT` of the observations,
such that for every probability measure `Q` under which some `h m` has a positive mean:
* `E` tends to `∞` almost surely under the i.i.d. law of `Q`;
* for some real constants `A` and `B` and every `α`, the first time at which `E` reaches `α⁻¹`
  has expectation at most `A + log (1/α) * B` under the i.i.d. law of `Q`. -/
theorem exists_isEProcess_tendsto_top_and_lintegral_hittingAfter_le_of_scores
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {N : ℕ → ℕ} {h : (m : ℕ) → (Fin (N m) → 𝓧) → ℝ}
    (hh : ∀ m, Measurable (h m)) (hb : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ P) ≤ 0) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        (∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ Q)) →
          (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n ↦ E n ω) atTop (𝓝 ∞)) ∧
          ∃ A B : ℝ, ∀ α : ℝ≥0∞,
            ∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici α⁻¹) 0 ω)
                ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
              ENNReal.ofReal A + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal B := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hgpos⟩ := exists_bets_of_scores hS₁ hh hb hnull
  refine ⟨timeMixture (familyBet len g), isEProcess_timeMixture (isEVar_familyBet hS₁ hge),
    fun Q _ ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨i, hipos⟩ := hgpos Q m hm
  exact ⟨ae_tendsto_timeMixture_familyBet_top Q (hlen i)
      (Integrable.of_bound (hgm i).aestronglyMeasurable (Real.log 2) (ae_of_all _ (hgb i))) hipos,
    exists_lintegral_hittingAfter_timeMixture_familyBet_le Q (hlen i) (hgm i)
      (fun x ↦ (le_abs_self _).trans (hgb i x)) hipos⟩

/-! ### One test supermartingale on the clock `Nat.sqrt k ^ 2` -/

/-- The product of the bets `G (2 j + 1)` on the consecutive blocks `[j ^ 2, (j + 1) ^ 2)` of
observations, of lengths `2 j + 1`, over the blocks `j < Nat.sqrt k`: a function of the first
`Nat.sqrt k ^ 2` observations. -/
noncomputable def sqBlockProd (G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (k : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range (Nat.sqrt k), G (2 * j + 1) (initSeg (2 * j + 1) ((shift 𝓧)^[j ^ 2] ω))

variable {G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞}

/-- The product of the bets on the blocks `[j ^ 2, (j + 1) ^ 2)`, unfolded. -/
theorem sqBlockProd_def (G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (k : ℕ) (ω : ℕ → 𝓧) :
    sqBlockProd G k ω =
      ∏ j ∈ Finset.range (Nat.sqrt k), G (2 * j + 1) (initSeg (2 * j + 1) ((shift 𝓧)^[j ^ 2] ω)) :=
  (rfl)

/-- The product of the bets on no block is `1`. -/
@[simp]
theorem sqBlockProd_zero (G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (ω : ℕ → 𝓧) :
    sqBlockProd G 0 ω = 1 := by
  simp [sqBlockProd_def]

/-- From `k` to `k + 1`, the product of the bets gains the factor of the block `Nat.sqrt k` when
`Nat.sqrt (k + 1) = Nat.sqrt k + 1`, and is unchanged otherwise. -/
theorem sqBlockProd_succ (k : ℕ) (ω : ℕ → 𝓧) :
    sqBlockProd G (k + 1) ω = sqBlockProd G k ω *
      if Nat.sqrt (k + 1) = Nat.sqrt k + 1 then G (2 * Nat.sqrt k + 1)
        (initSeg (2 * Nat.sqrt k + 1) ((shift 𝓧)^[Nat.sqrt k ^ 2] ω)) else 1 := by
  have hle : Nat.sqrt (k + 1) ≤ Nat.sqrt k + 1 := Nat.sqrt_succ_le_succ_sqrt k
  have hge : Nat.sqrt k ≤ Nat.sqrt (k + 1) := Nat.sqrt_le_sqrt (Nat.le_succ k)
  split_ifs with h
  · rw [sqBlockProd_def, sqBlockProd_def, h, Finset.prod_range_succ]
  · rw [sqBlockProd_def, sqBlockProd_def, show Nat.sqrt (k + 1) = Nat.sqrt k by omega, mul_one]

/-- The product of the bets is measurable if the bets are. -/
@[fun_prop]
theorem measurable_sqBlockProd (hG : ∀ n, Measurable (G n)) (k : ℕ) :
    Measurable (sqBlockProd G k) := by
  simp_rw [funext (sqBlockProd_def G k)]
  exact Finset.measurable_prod _ fun _ _ ↦
    (hG _).comp ((measurable_initSeg _).comp (measurable_shift_iterate _))

/-- The product of the bets over the blocks `j < Nat.sqrt k` only depends on the first
`Nat.sqrt k ^ 2` observations. -/
theorem dependsOn_sqBlockProd (G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (k : ℕ) :
    DependsOn (sqBlockProd G k) (Set.Iio (Nat.sqrt k ^ 2)) := by
  intro ω ω' hωω'
  simp_rw [sqBlockProd_def]
  refine Finset.prod_congr rfl fun j hj ↦ congrArg _ ?_
  funext l
  simp only [initSeg_apply, shift_iterate_apply]
  refine hωω' _ ?_
  -- the block `j < Nat.sqrt k` ends at `(j + 1) ^ 2 ≤ Nat.sqrt k ^ 2`
  have h1 : (j + 1) ^ 2 ≤ Nat.sqrt k ^ 2 := Nat.pow_le_pow_left (Finset.mem_range.1 hj) 2
  have h2 : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  have hl := l.isLt
  rw [Set.mem_Iio]
  omega

/-- The product of the bets is adapted to the filtration of the observations sampled at the clock
`Nat.sqrt k ^ 2`. -/
theorem adapted_sqBlockProd (hG : ∀ n, Measurable (G n)) :
    Adapted ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp (Nat.sqrt_monotone.pow_const 2))
      (sqBlockProd G) :=
  fun k ↦ (Filtration.measurable_comp_iff _ _ k).2
    (Filtration.measurable_piLT_of_dependsOn (measurable_sqBlockProd hG k)
      (dependsOn_sqBlockProd G k))

/-- **The product of the bets on the blocks `[j ^ 2, (j + 1) ^ 2)` is a test supermartingale**
[Ram26, proof of Theorem 3.1, (vi) ⇒ (viii)]. If each `G n` is an e-variable for the `n`-sample
null of a null `S₁` of probability measures, the product of the bets `G (2 j + 1)` on the blocks
`[j ^ 2, (j + 1) ^ 2)`, `j < Nat.sqrt k`, is a test supermartingale for the i.i.d. null and the
filtration of the observations sampled at the clock `Nat.sqrt k ^ 2`. -/
theorem isTestSupermartingale_sqBlockProd (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hG : ∀ n, IsEVar (G n) (sampleNull S₁ n)) :
    IsTestSupermartingale (sqBlockProd G)
      ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp (Nat.sqrt_monotone.pow_const 2))
      (iidNull S₁) where
  adapted := adapted_sqBlockProd fun n ↦ (hG n).measurable
  setLIntegral_succ_le := forall_mem_iidNull.2 fun P hP k s hs ↦ by
    have := hS₁ P hP
    simp_rw [sqBlockProd_succ k]
    split_ifs with hk
    swap
    · simp
    -- the new block `Nat.sqrt k` starts after the first `Nat.sqrt k ^ 2` observations, which
    -- determine `s` and the product so far, so it is independent of them
    exact (hG _).setLIntegral_mul_comp_shift_iterate_le hP
      ((Filtration.measurable_comp_iff _ _ k).1 (adapted_sqBlockProd (fun n ↦ (hG n).measurable) k))
      ((Filtration.measurableSet_comp_iff _ _ k).1 hs)
  lintegral_zero_le := forall_mem_iidNull.2 fun P hP ↦ by
    have := hS₁ P hP
    simp

/-- **The product of the bets tends to `∞`** [Ram26, proof of Theorem 3.1, (vi) ⇒ (viii)]. Let
`G n` be nonzero measurable bets of `n` observations such that, under the i.i.d. law of `Q`, the
probabilities that the bet at the first `n` observations is below `2` have a finite sum over `n`.
Then almost surely the product of the bets on the blocks `[j ^ 2, (j + 1) ^ 2)` tends to `∞`. -/
theorem ae_tendsto_sqBlockProd_top (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hG : ∀ n, Measurable (G n)) (hG0 : ∀ n x, G n x ≠ 0)
    (hsum : ∑' n : ℕ, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | G n (initSeg n ω) < 2} ≠ ∞) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun k ↦ sqBlockProd G k ω) atTop (𝓝 ∞) := by
  -- by Borel–Cantelli, the bets on all but finitely many blocks are at least `2`
  set s : ℕ → Set (ℕ → 𝓧) := fun j ↦
    {ω | G (2 * j + 1) (initSeg (2 * j + 1) ((shift 𝓧)^[j ^ 2] ω)) < 2}
  have hs (j : ℕ) : Measure.infinitePi (fun _ : ℕ ↦ Q) (s j) =
      Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | G (2 * j + 1) (initSeg (2 * j + 1) ω) < 2} :=
    (measurePreserving_shift_iterate Q (j ^ 2)).measure_preimage
      (measurableSet_lt ((hG _).comp (measurable_initSeg _)) measurable_const).nullMeasurableSet
  have hsum' : ∑' j, Measure.infinitePi (fun _ : ℕ ↦ Q) (s j) ≠ ∞ := by
    simp_rw [hs]
    refine ne_top_of_le_ne_top hsum ?_
    exact tsum_comp_le_tsum_of_injective (f := fun j ↦ 2 * j + 1)
      (fun a b hab ↦ by simp only at hab; omega)
      (fun n ↦ Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | G n (initSeg n ω) < 2})
  filter_upwards [ae_eventually_notMem hsum'] with ω hω
  simp_rw [sqBlockProd_def]
  refine (ENNReal.tendsto_prod_range_nhds_top ENNReal.one_lt_two (fun j ↦ hG0 _ _) ?_).comp
    Nat.tendsto_sqrt_atTop
  filter_upwards [hω] with j hj
  simpa [s] using hj

/-- **One test supermartingale on the clock `Nat.sqrt k ^ 2` from countably many scores**
[Ram26, proof of Theorem 3.1, (vi) ⇒ (viii)]. Let `h m` be measurable bounded functions of
`N m` observations with nonpositive means under `P ^ N m` for every `P` of a null `S₁` of
probability measures. There is a process `M`, equal to `1` at time `0`, that is a test
supermartingale for the i.i.d. null and the filtration of the observations sampled at the clock
`Nat.sqrt k ^ 2`, and that tends to `∞` almost surely under the i.i.d. law of every probability
measure `Q` under which some `h m` has a positive mean. -/
theorem exists_isTestSupermartingale_tendsto_top_of_scores
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {N : ℕ → ℕ}
    {h : (m : ℕ) → (Fin (N m) → 𝓧) → ℝ} (hh : ∀ m, Measurable (h m))
    (hb : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ P) ≤ 0) :
    ∃ M : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsTestSupermartingale M
        ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp (Nat.sqrt_monotone.pow_const 2))
        (iidNull S₁) ∧ (∀ ω, M 0 ω = 1) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        (∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ Q)) →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun k ↦ M k ω) atTop (𝓝 ∞) := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hgpos⟩ := exists_bets_of_scores hS₁ hh hb hnull
  refine ⟨sqBlockProd (familyBet len g),
    isTestSupermartingale_sqBlockProd hS₁ (isEVar_familyBet hS₁ hge), sqBlockProd_zero _,
    fun Q _ ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨i, hipos⟩ := hgpos Q m hm
  exact ae_tendsto_sqBlockProd_top Q (measurable_familyBet fun i ↦ (hge i).measurable)
    (fun n x ↦ (familyBet_pos n x).ne')
    (tsum_measure_familyBet_lt_two_ne_top Q (hlen i) (hgm i) (hgb i) hipos)

/-! ### The finite-block characterization of power-one testing -/

/-- **The rejection events of a power-one test are finite-block events** [Ram26, proof of
Theorem 3.1, (i) ⇒ (iv)]. For a level-`α` sequential test `τ`, `α < 1`, finite almost surely under
the i.i.d. law of every alternative, the events `B m` of the first `m + 1` observations with
`{τ ≤ m + 1} = {(X 0, …, X m) ∈ B m}` separate every alternative from the null. -/
private lemma exists_measurableSet_lt_of_isLevelStoppingTime
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {α : ℝ≥0∞} (hα : α < 1) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α)
    (hτQ : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤) :
    ∃ (n : ℕ → ℕ) (B : (m : ℕ) → Set (Fin (n m) → 𝓧)), (∀ m, MeasurableSet (B m)) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        ∃ m, ⨆ P ∈ S₁, Measure.pi (fun _ : Fin (n m) ↦ P) (B m) <
          Measure.pi (fun _ : Fin (n m) ↦ Q) (B m) := by
  have hB (m : ℕ) : ∃ B : Set (Fin (m + 1) → 𝓧), MeasurableSet B ∧
      initSeg (m + 1) ⁻¹' B = {ω | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} := by
    have h := hτ.isStoppingTime (m + 1)
    rw [Filtration.piLT_eq_comap_initSeg] at h
    exact MeasurableSpace.measurableSet_comap.1 h
  choose B hBm hBτ using hB
  have hRB (R : Measure 𝓧) [IsProbabilityMeasure R] (m : ℕ) :
      Measure.pi (fun _ : Fin (m + 1) ↦ R) (B m) =
        Measure.infinitePi (fun _ : ℕ ↦ R) {ω | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} := by
    rw [← hBτ m, (measurePreserving_initSeg R (m + 1)).measure_preimage
      (hBm m).nullMeasurableSet]
  refine ⟨fun m ↦ m + 1, B, hBm, fun Q _ hQ ↦ ?_⟩
  -- under the i.i.d. law of `Q`, the probability of `{τ ≤ m + 1}` tends to that of `{τ < ⊤}`,
  -- which is `1 > α`
  have hmono : Monotone fun m : ℕ ↦ {ω : ℕ → 𝓧 | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} :=
    fun a b hab ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      exact hω.trans (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hU : ⋃ m : ℕ, {ω : ℕ → 𝓧 | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} = {ω | τ ω < ⊤} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨m, hm⟩ ↦ hm.trans_lt (WithTop.natCast_lt_top _), fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h.ne
    exact ⟨k, by rw [← hk, Nat.cast_withTop]; exact WithTop.coe_le_coe.2 (Nat.le_add_right k 1)⟩
  have hone : Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | τ ω < ⊤} = 1 := by
    rw [measure_congr (ae_eq_univ.2 (ae_iff.1 (hτQ Q hQ))), measure_univ]
  have hlim := tendsto_measure_iUnion_atTop (μ := Measure.infinitePi (fun _ : ℕ ↦ Q)) hmono
  rw [hU, hone] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds hα)).exists
  refine ⟨m, lt_of_le_of_lt (iSup₂_le fun P hP ↦ ?_) (by rwa [hRB])⟩
  have := hS₁ P hP
  rw [hRB]
  refine (measure_mono fun ω hω ↦ ?_).trans (hτ.measure_lt_top_le _ (infinitePi_mem_iidNull hP))
  simp only [mem_ofPred_eq] at hω ⊢
  exact hω.trans_lt (WithTop.natCast_lt_top _)

/-- **Tests from finite-block events** [Ram26, proof of Theorem 3.1, (iv) ⇒ (v)]. The indicators of
events `B m` of `n m` observations, at the declared levels `⨆ P ∈ S₁, P ^ n m (B m)`, are tests
whose power exceeds the declared level wherever the event separates the alternative from the
null. -/
private lemma exists_tests_of_measurableSet_lt (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {n : ℕ → ℕ} {B : (m : ℕ) → Set (Fin (n m) → 𝓧)} (hB : ∀ m, MeasurableSet (B m))
    (hBQ : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∃ m, ⨆ P ∈ S₁, Measure.pi (fun _ : Fin (n m) ↦ P) (B m) <
        Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)) :
    ∃ (φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ) (q : ℕ → ℝ), (∀ m, Measurable (φ m)) ∧
      (∀ m x, φ m x ∈ Icc (0 : ℝ) 1) ∧
      (∀ m, ∀ P ∈ S₁, ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ q m) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        ∃ m, q m < ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) := by
  have hsup (m : ℕ) : ⨆ P ∈ S₁, Measure.pi (fun _ : Fin (n m) ↦ P) (B m) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun P hP ↦ by
      have := hS₁ P hP
      exact prob_le_one)
  refine ⟨fun m ↦ (B m).indicator 1, fun m ↦ (⨆ P ∈ S₁, Measure.pi (fun _ ↦ P) (B m)).toReal,
    fun m ↦ measurable_const.indicator (hB m), fun m x ↦ ?_, fun m P hP ↦ ?_, fun Q _ hQ ↦ ?_⟩
  · by_cases hx : x ∈ B m <;> simp [hx]
  · rw [integral_indicator_one (hB m), measureReal_def]
    exact ENNReal.toReal_mono (hsup m)
      (le_iSup₂ (f := fun P (_ : P ∈ S₁) ↦ Measure.pi (fun _ : Fin (n m) ↦ P) (B m)) P hP)
  · obtain ⟨m, hm⟩ := hBQ Q hQ
    refine ⟨m, ?_⟩
    rw [integral_indicator_one (hB m), measureReal_def]
    exact ENNReal.toReal_strict_mono (measure_ne_top _ _) hm

/-- **Scores from tests** [Ram26, proof of Theorem 3.1, (v) ⇒ (vi)]. A test `φ m` with values in
`[0, 1]`, minus its declared level `q m`, is a score. -/
private lemma exists_scores_of_tests (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ℕ → ℕ}
    {φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ} {q : ℕ → ℝ} (hφ : ∀ m, Measurable (φ m))
    (hφ01 : ∀ m x, φ m x ∈ Icc (0 : ℝ) 1)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ q m)
    (hQ : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∃ m, q m < ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q)) :
    ∃ h : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ, (∀ m, Measurable (h m)) ∧
      (∀ m, ∃ C, ∀ x, |h m x| ≤ C) ∧
      (∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ 0) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        ∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) := by
  have hsub (m : ℕ) (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ x, (φ m x - q m) ∂Measure.pi (fun _ : Fin (n m) ↦ R) =
        ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ R) - q m := by
    have hint : Integrable (φ m) (Measure.pi fun _ : Fin (n m) ↦ R) :=
      Integrable.of_bound (hφ m).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 m x).1]
        exact (hφ01 m x).2)
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  refine ⟨fun m x ↦ φ m x - q m, fun m ↦ (hφ m).sub_const _, fun m ↦ ⟨1 + |q m|, fun x ↦ ?_⟩,
    fun m P hP ↦ ?_, fun Q _ hQm ↦ ?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hφ01 m x).1]
    linarith [(hφ01 m x).2]
  · have := hS₁ P hP
    rw [hsub m P]
    linarith [hnull m P hP]
  · obtain ⟨m, hm⟩ := hQ Q hQm
    exact ⟨m, by rw [hsub m Q]; linarith⟩

/-- **Ville's inequality on a sampled clock** [Ram26, proof of Theorem 3.1, (viii) ⇒ (ii)]. A test
supermartingale for the i.i.d. null and the filtration sampled along a monotone clock `t` gives,
for every `α ≠ 0`, a level-`α` sequential test with power one against the alternatives under
whose i.i.d. laws it tends to `∞`. -/
private lemma exists_isLevelStoppingTime_of_isTestSupermartingale
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {t : ℕ → ℕ} (ht : Monotone t)
    {M : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hM : IsTestSupermartingale M ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp ht) (iidNull S₁))
    (hMQ : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun k ↦ M k ω) atTop (𝓝 ∞))
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤ := by
  have hE := hM.isEProcess (forall_mem_iidNull.2 fun P hP ↦ by have := hS₁ P hP; infer_instance)
  obtain ⟨κ, hκ, hκQ⟩ := hE.exists_isLevelStoppingTime_ae_lt_top hα
  refine ⟨fun ω ↦ (κ ω).map t, hκ.map ht, fun Q _ hQ ↦ ?_⟩
  filter_upwards [hκQ _ ((hMQ Q hQ).mono fun ω hω ↦
    top_le_iff.1 (le_of_tendsto' hω fun k ↦ le_iSup (fun k ↦ M k ω) k))] with ω hω
  rw [lt_top_iff_ne_top, ne_eq, WithTop.map_eq_top_iff]
  exact hω.ne

/-- **The finite-block characterization of power-one testing** [Ram26, Theorem 3.1]. Let `S₁` be
a null of probability measures and `𝒬` a set of measures on a measurable space `𝓧`; the
observations are i.i.d., with the filtration `Filtration.piLT`, and the conditions bear on the
probability measures `Q ∈ 𝒬`. The following are equivalent:
1. for some `α < 1`, a level-`α` sequential test is finite almost surely under the i.i.d. law of
   every `Q`;
2. the same for every `α ≠ 0`;
3. some e-process for the i.i.d. null tends to `∞` almost surely under the i.i.d. law of every
   `Q`;
4. some e-process for the i.i.d. null has `limsup` equal to `∞` almost surely under the i.i.d. law
   of every `Q`;
5. countably many measurable events `B m` of `n m` observations have
   `⨆ P ∈ S₁, P ^ n m (B m) < Q ^ n m (B m)` for some `m`, for every `Q`;
6. countably many measurable tests `φ m` of `n m` observations with values in `[0, 1]` and
   real levels `q m`, with `∫ φ m ∂P ^ n m ≤ q m` for every `P ∈ S₁`, have
   `q m < ∫ φ m ∂Q ^ n m` for some `m`, for every `Q`;
7. countably many measurable bounded scores `h m` of `n m` observations, with
   `∫ h m ∂P ^ n m ≤ 0` for every `P ∈ S₁`, have `0 < ∫ h m ∂Q ^ n m` for some `m`, for every
   `Q`;
8. countably many bounded estimable functionals `F m`, each the mean `R ↦ ∫ h ∂R ^ k` over the
   probability measures `R` of a measurable bounded symmetric kernel `h` of some degree `k`, with
   `F m P ≤ 0` for every `P ∈ S₁`, have `0 < F m Q` for some `m`, for every `Q`;
9. for some monotone clock `t` with `t k ≤ k` and `t k / k → 1`, some test supermartingale for the
   i.i.d. null and the filtration sampled at the times `t k`, with initial value `1`, tends to `∞`
   almost surely under the i.i.d. law of every `Q`. -/
theorem exists_isLevelStoppingTime_ae_lt_top_tfae (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (𝒬 : Set (Measure 𝓧)) :
    List.TFAE [
      ∃ α : ℝ≥0∞, α < 1 ∧
        ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
            ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤,
      ∀ α : ℝ≥0∞, α ≠ 0 →
        ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
            ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
            ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n ↦ E n ω) atTop (𝓝 ∞),
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
        IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
            ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), limsup (fun n ↦ E n ω) atTop = ∞,
      ∃ (n : ℕ → ℕ) (B : (m : ℕ) → Set (Fin (n m) → 𝓧)), (∀ m, MeasurableSet (B m)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∃ m, ⨆ P ∈ S₁, Measure.pi (fun _ : Fin (n m) ↦ P) (B m) <
            Measure.pi (fun _ : Fin (n m) ↦ Q) (B m),
      ∃ (n : ℕ → ℕ) (φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ) (q : ℕ → ℝ),
        (∀ m, Measurable (φ m)) ∧ (∀ m x, φ m x ∈ Icc (0 : ℝ) 1) ∧
        (∀ m, ∀ P ∈ S₁, ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ q m) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∃ m, q m < ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q),
      ∃ (n : ℕ → ℕ) (h : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ),
        (∀ m, Measurable (h m)) ∧ (∀ m, ∃ C, ∀ x, |h m x| ≤ C) ∧
        (∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ 0) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q),
      ∃ F : ℕ → Measure 𝓧 → ℝ,
        (∀ m, ∃ (k : ℕ) (h : (Fin k → 𝓧) → ℝ), Measurable h ∧ (∃ C, ∀ x, |h x| ≤ C) ∧
          (∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → 𝓧), h (x ∘ σ) = h x) ∧
          ∀ (R : Measure 𝓧) [IsProbabilityMeasure R], F m R = ∫ x, h x ∂Measure.pi (fun _ ↦ R)) ∧
        (∀ m, ∀ P ∈ S₁, F m P ≤ 0) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → ∃ m, 0 < F m Q,
      ∃ (t : ℕ → ℕ) (ht : Monotone t) (M : ℕ → (ℕ → 𝓧) → ℝ≥0∞), (∀ k, t k ≤ k) ∧
        Tendsto (fun k ↦ (t k : ℝ) / k) atTop (𝓝 1) ∧
        IsTestSupermartingale M ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp ht) (iidNull S₁) ∧
        (∀ ω, M 0 ω = 1) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun k ↦ M k ω) atTop (𝓝 ∞)] := by
  tfae_have 3 → 4 := fun ⟨E, hE, hEQ⟩ ↦
    ⟨E, hE, fun Q _ hQ ↦ (hEQ Q hQ).mono fun ω hω ↦ hω.limsup_eq⟩
  tfae_have 4 → 2 := fun ⟨E, hE, hEQ⟩ α hα ↦ by
    obtain ⟨τ, hτ, hτQ⟩ := hE.exists_isLevelStoppingTime_ae_lt_top hα
    refine ⟨τ, hτ, fun Q _ hQ ↦ hτQ _ ?_⟩
    filter_upwards [hEQ Q hQ] with ω hω
    exact top_le_iff.1 (hω ▸ limsup_le_iSup)
  tfae_have 2 → 1 := fun h ↦
    ⟨2⁻¹, ENNReal.inv_lt_one.2 ENNReal.one_lt_two, h _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)⟩
  tfae_have 1 → 5 := fun ⟨α, hα, τ, hτ, hτQ⟩ ↦
    exists_measurableSet_lt_of_isLevelStoppingTime hS₁ hα hτ hτQ
  tfae_have 5 → 6 := fun ⟨n, B, hB, hBQ⟩ ↦
    let ⟨φ, q, hφ⟩ := exists_tests_of_measurableSet_lt hS₁ hB hBQ
    ⟨n, φ, q, hφ⟩
  tfae_have 6 → 7 := fun ⟨n, φ, q, hφ, hφ01, hnull, hQ⟩ ↦
    let ⟨h, hh⟩ := exists_scores_of_tests hS₁ hφ hφ01 hnull hQ
    ⟨n, h, hh⟩
  tfae_have 7 → 3 := fun ⟨n, h, hh, hb, hnull, hQ⟩ ↦
    let ⟨E, hE, hEQ⟩ :=
      exists_isEProcess_tendsto_top_and_lintegral_hittingAfter_le_of_scores hS₁ hh hb hnull
    ⟨E, hE, fun Q _ hQm ↦ (hEQ Q (hQ Q hQm)).1⟩
  tfae_have 7 → 8 := fun ⟨n, h, hh, hb, hnull, hQ⟩ ↦ by
    refine ⟨fun m R ↦ ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ R), fun m ↦ ?_, hnull, hQ⟩
    obtain ⟨C, hC⟩ := hb m
    obtain ⟨h', hh'm, hh'C, hh'σ, hh'R⟩ := exists_symmetric_integral_pi_eq (hh m) hC
    exact ⟨n m, h', hh'm, ⟨C, hh'C⟩, hh'σ, fun R _ ↦ (hh'R R).symm⟩
  tfae_have 8 → 7 := fun ⟨F, hF, hFP, hFQ⟩ ↦ by
    choose k h hh hb _ hR using hF
    refine ⟨k, h, hh, hb, fun m P hP ↦ ?_, fun Q _ hQ ↦ ?_⟩
    · have := hS₁ P hP
      rw [← hR m P]
      exact hFP m P hP
    · obtain ⟨m, hm⟩ := hFQ Q hQ
      exact ⟨m, by rwa [← hR m Q]⟩
  tfae_have 7 → 9 := fun ⟨n, h, hh, hb, hnull, hQ⟩ ↦ by
    obtain ⟨M, hM, hM0, hMQ⟩ := exists_isTestSupermartingale_tendsto_top_of_scores hS₁ hh hb
      hnull
    exact ⟨_, _, M, Nat.sqrt_le', LMLExplore.tendsto_sqrt_sq_div_atTop, hM, hM0,
      fun Q _ hQm ↦ hMQ Q (hQ Q hQm)⟩
  tfae_have 9 → 2 := fun ⟨t, ht, M, _, _, hM, _, hMQ⟩ α hα ↦
    exists_isLevelStoppingTime_of_isTestSupermartingale hS₁ ht hM hMQ hα
  tfae_finish

/-- **Power one from countably many scores** [Ram26, Theorem 3.1, (vi) ⇒ (ii)]. Let `h i` be
measurable bounded functions of `n i` observations, indexed by a countable type, with nonpositive
means under `P ^ n i` for every `P` of a null `S₁` of probability measures. If every probability
measure `Q ∈ 𝒬` gives some `h i` a positive mean under `Q ^ n i`, then for every `α ≠ 0` some
level-`α` sequential test for the i.i.d. null, in the filtration `Filtration.piLT`, is finite
almost surely under the i.i.d. law of every probability measure of `𝒬`. -/
theorem exists_isLevelStoppingTime_ae_lt_top_of_scores {ι : Type*} [Countable ι]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ι → ℕ} {h : (i : ι) → (Fin (n i) → 𝓧) → ℝ}
    (hh : ∀ i, Measurable (h i)) (hb : ∀ i, ∃ C, ∀ x, |h i x| ≤ C)
    (hnull : ∀ i, ∀ P ∈ S₁, ∫ x, h i x ∂Measure.pi (fun _ : Fin (n i) ↦ P) ≤ 0)
    (hQ : ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
      ∃ i, 0 < ∫ x, h i x ∂Measure.pi (fun _ : Fin (n i) ↦ Q))
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤ := by
  have h72 := (exists_isLevelStoppingTime_ae_lt_top_tfae hS₁ 𝒬).out 7 2
  refine h72.1 ?_ α hα
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- no score, hence no probability measure in `𝒬`: the zero scores serve
    refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ ↦ ⟨0, by simp⟩,
      fun _ _ _ ↦ by simp, fun Q _ hQm ↦ ?_⟩
    obtain ⟨i, -⟩ := hQ Q hQm
    exact hι.elim i
  · -- the scores along a surjection `ℕ → ι`
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨fun m ↦ n (e m), fun m ↦ h (e m), fun m ↦ hh (e m), fun m ↦ hb (e m),
      fun m ↦ hnull (e m), fun Q _ hQm ↦ ?_⟩
    obtain ⟨i, hi⟩ := hQ Q hQm
    obtain ⟨m, rfl⟩ := he i
    exact ⟨m, hi⟩

/-- **Power one from one event that the null does not charge.** Let `S₁` be a null of probability
measures and `B` a measurable event of `n` observations with `P ^ n (B) = 0` for every `P ∈ S₁`.
For every `α ≠ 0`, some level-`α` sequential test for the i.i.d. null is finite almost surely under
the i.i.d. law of every probability measure `Q` with `Q ^ n (B) ≠ 0`. -/
theorem exists_isLevelStoppingTime_ae_lt_top_of_pi_eq_zero
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ℕ} {B : Set (Fin n → 𝓧)} (hB : MeasurableSet B)
    (hB₀ : ∀ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) B = 0) {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Measure.pi (fun _ : Fin n ↦ Q) B ≠ 0 →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤ := by
  -- the constant family of the event `B` is a certificate (condition 5) of every such `Q`
  have hnull : ⨆ P ∈ S₁, Measure.pi (fun _ : Fin n ↦ P) B = 0 :=
    ENNReal.iSup_eq_zero.2 fun P ↦ ENNReal.iSup_eq_zero.2 (hB₀ P)
  have h52 := (exists_isLevelStoppingTime_ae_lt_top_tfae hS₁
    {Q | Measure.pi (fun _ : Fin n ↦ Q) B ≠ 0}).out 5 2
  obtain ⟨τ, hτ, hτQ⟩ := h52.1 ⟨fun _ ↦ n, fun _ ↦ B, fun _ ↦ hB, fun Q _ hQ ↦
    ⟨0, by
      beta_reduce
      rw [hnull]
      exact pos_iff_ne_zero.2 (mem_ofPred.1 hQ)⟩⟩ α hα
  exact ⟨τ, hτ, fun Q _ hQ ↦ hτQ Q (mem_ofPred.2 hQ)⟩

/-- **Power one against the laws that charge a set the null does not charge** (a generalization
of the first half of [Ram26, Example 3.21]). Let `S₁` be a null of probability measures and `A` a
measurable set with `P A = 0` for every `P ∈ S₁`. For every `α ≠ 0`, some level-`α` sequential
test for the i.i.d. null is finite almost surely under the i.i.d. law of every probability measure
`Q` with `Q A ≠ 0`. -/
theorem exists_isLevelStoppingTime_ae_lt_top_of_measure_eq_zero
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {A : Set 𝓧} (hA : MeasurableSet A)
    (hA₀ : ∀ P ∈ S₁, P A = 0) {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q A ≠ 0 →
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤ := by
  -- the event that the first of one observation lies in `A` has probability `P A` under `P`
  have hpi (P : Measure 𝓧) [IsProbabilityMeasure P] :
      Measure.pi (fun _ : Fin 1 ↦ P) (Function.eval 0 ⁻¹' A) = P A :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ P) 0).measure_preimage hA.nullMeasurableSet
  obtain ⟨τ, hτ, hτQ⟩ := exists_isLevelStoppingTime_ae_lt_top_of_pi_eq_zero hS₁
    (measurable_pi_apply 0 hA) (fun P hP ↦ by have := hS₁ P hP; rw [hpi, hA₀ P hP]) hα
  exact ⟨τ, hτ, fun Q _ hQ ↦ hτQ Q (by rwa [hpi])⟩

/-- **Power one from centered scores.** Let `h m`, for `m` in a countable type `ι`, be measurable
bounded functions of `n m` observations with mean zero under `P ^ n m` for every `P` of a null `S₁`
of probability measures. For every `α ≠ 0`, some level-`α` sequential test for the i.i.d. null, in
the filtration `Filtration.piLT`, is finite almost surely under the i.i.d. law of every probability
measure `Q` under which some `h m` has a nonzero mean. -/
theorem exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero {ι : Type*} [Countable ι]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {n : ι → ℕ} {h : (m : ι) → (Fin (n m) → 𝓧) → ℝ}
    (hh : ∀ m, Measurable (h m)) (hb : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) = 0)
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        (∃ m, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) ≠ 0) →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤ := by
  -- the scores `h m` and `-h m`, indexed by `(m, b) : ι × Bool`
  refine (exists_isLevelStoppingTime_ae_lt_top_of_scores (ι := ι × Bool)
    (𝒬 := {Q | ∃ m, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) ≠ 0}) hS₁
    (n := fun i ↦ n i.1) (h := fun i x ↦ (if i.2 then 1 else -1) * h i.1 x)
    (fun i ↦ (hh i.1).const_mul _) (fun i ↦ ?_) (fun i P hP ↦ ?_) (fun Q _ hQ ↦ ?_) hα).imp
    fun τ hτ ↦ ⟨hτ.1, fun Q _ hQ ↦ hτ.2 Q (by rwa [Set.mem_ofPred_eq])⟩
  · obtain ⟨m, b⟩ := i
    obtain ⟨C, hC⟩ := hb m
    exact ⟨C, fun x ↦ by cases b <;> simpa [abs_mul] using hC x⟩
  · obtain ⟨m, b⟩ := i
    cases b <;> simp [integral_neg, hnull m P hP]
  · rw [Set.mem_ofPred_eq] at hQ
    obtain ⟨m, hm⟩ := hQ
    rcases hm.lt_or_gt with hlt | hgt
    · exact ⟨(m, false), by simpa [integral_neg] using hlt⟩
    · exact ⟨(m, true), by simpa using hgt⟩

/-- **Logarithmic expected sample size** [Ram26, Corollary 3.2]. Let `S₁` be a null of
probability measures and `𝒬` a set of measures on a measurable space `𝓧`, with i.i.d. observations
and the filtration `Filtration.piLT`. If, for some `α < 1`, a level-`α` sequential test is finite
almost surely under the i.i.d. law of every probability measure `Q ∈ 𝒬` (the conditions of
`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae`), then there are level-`α`
sequential tests `τ α`, for every `α`, such that for every probability measure `Q ∈ 𝒬`, some real
constants `A` and `B` bound the expected number of observations of every `τ α` under the i.i.d.
law of `Q` by `A + log (1/α) * B`. -/
theorem exists_isLevelStoppingTime_lintegral_le_of_ae_lt_top
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (h : ∃ α : ℝ≥0∞, α < 1 ∧
      ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤) :
    ∃ τ : ℝ≥0∞ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ α, IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
        ∃ A B : ℝ, ∀ α : ℝ≥0∞,
          ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
            ENNReal.ofReal A + (ENNReal.log α⁻¹).toENNReal * ENNReal.ofReal B := by
  obtain ⟨n, h, hh, hb, hnull, hQ⟩ :=
    ((exists_isLevelStoppingTime_ae_lt_top_tfae hS₁ 𝒬).out 1 7).1 h
  obtain ⟨E, hE, hEQ⟩ :=
    exists_isEProcess_tendsto_top_and_lintegral_hittingAfter_le_of_scores hS₁ hh hb hnull
  exact ⟨fun α ↦ hittingAfter E (Ici α⁻¹) 0, hE.isLevelStoppingTime_hittingAfter,
    fun Q _ hQm ↦ (hEQ Q (hQ Q hQm)).2⟩

/-! ### A simple null -/

/-- **Power-one testing against a simple null** [Ram26, Corollary 3.6]. For a probability measure
`P₀` and a set `𝒬` of measures on a measurable space `𝓧`, with i.i.d. observations and the
filtration `Filtration.piLT`, the following are equivalent:
1. for some `α < 1`, a level-`α` sequential test for the i.i.d. null of `P₀` is finite almost
   surely under the i.i.d. law of every probability measure `Q ∈ 𝒬`;
2. countably many measurable sets `A j` of `𝓧` have `Q (A j) ≠ P₀ (A j)` for some `j`, for every
   probability measure `Q ∈ 𝒬`;
3. countably many measurable sets `A j` of `𝓧` have `P₀ (A j) < Q (A j)` for some `j`, for every
   probability measure `Q ∈ 𝒬`.

The third condition is the fifth condition of
`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae` with events of one observation. -/
theorem exists_isLevelStoppingTime_ae_lt_top_singleton_tfae (P₀ : Measure 𝓧)
    [IsProbabilityMeasure P₀] (𝒬 : Set (Measure 𝓧)) :
    List.TFAE [
      ∃ α : ℝ≥0∞, α < 1 ∧
        ∃ τ, IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull {P₀}) α ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 →
            ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), τ ω < ⊤,
      ∃ A : ℕ → Set 𝓧, (∀ j, MeasurableSet (A j)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → ∃ j, Q (A j) ≠ P₀ (A j),
      ∃ A : ℕ → Set 𝓧, (∀ j, MeasurableSet (A j)) ∧
        ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∈ 𝒬 → ∃ j, P₀ (A j) < Q (A j)] := by
  have hS : ∀ P ∈ ({P₀} : Set (Measure 𝓧)), IsProbabilityMeasure P := by
    rintro P rfl
    infer_instance
  have h15 := (exists_isLevelStoppingTime_ae_lt_top_tfae hS 𝒬).out 1 5
  simp only [iSup_singleton] at h15
  tfae_have 1 → 2 := fun h ↦ by
    -- finite-block events are determined by countably many events of one observation
    obtain ⟨n, B, hB, hBQ⟩ := h15.1 h
    obtain ⟨A, hA, hAB⟩ := Measure.exists_seq_measurableSet_pi_apply_eq hB
    refine ⟨A, hA, fun Q _ hQ ↦ ?_⟩
    by_contra! hQA
    obtain ⟨m, hm⟩ := hBQ Q hQ
    exact hm.ne (hAB Q P₀ hQA m).symm
  tfae_have 2 → 3 := fun ⟨A, hA, hAQ⟩ ↦ by
    -- the sets `A j` and their complements, at the even and odd indices
    refine ⟨fun k ↦ if k % 2 = 0 then A (k / 2) else (A (k / 2))ᶜ, fun k ↦ ?_, fun Q _ hQ ↦ ?_⟩
    · dsimp only
      split_ifs
      exacts [hA _, (hA _).compl]
    obtain ⟨j, hj⟩ := hAQ Q hQ
    rcases hj.lt_or_gt with hlt | hgt
    · -- `Q (A j) < P₀ (A j)`, so `P₀ (A j)ᶜ < Q (A j)ᶜ`, as both pairs sum to `1`
      have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * j + 1) / 2 = j := by omega
      refine ⟨2 * j + 1, ?_⟩
      simp only [h1, h2, ↓reduceIte]
      refine lt_of_add_lt_add_left (a := Q (A j)) ?_
      calc Q (A j) + P₀ (A j)ᶜ < P₀ (A j) + P₀ (A j)ᶜ :=
            ENNReal.add_lt_add_right (measure_ne_top _ _) hlt
      _ = Q (A j) + Q (A j)ᶜ := by rw [prob_add_prob_compl (hA j), prob_add_prob_compl (hA j)]
    · have h1 : 2 * j % 2 = 0 := by omega
      have h2 : 2 * j / 2 = j := by omega
      refine ⟨2 * j, ?_⟩
      simpa only [h1, h2, ↓reduceIte] using hgt
  tfae_have 3 → 1 := fun ⟨A, hA, hAQ⟩ ↦ by
    -- the events `{x | x 0 ∈ A j}` of one observation
    have hpi (R : Measure 𝓧) [IsProbabilityMeasure R] (j : ℕ) :
        Measure.pi (fun _ : Fin 1 ↦ R) (Function.eval 0 ⁻¹' A j) = R (A j) :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ R) 0).measure_preimage (hA j).nullMeasurableSet
    refine h15.2 ⟨fun _ ↦ 1, fun j ↦ Function.eval 0 ⁻¹' A j,
      fun j ↦ measurable_pi_apply 0 (hA j), fun Q _ hQ ↦ ?_⟩
    obtain ⟨j, hj⟩ := hAQ Q hQ
    exact ⟨j, by rwa [hpi, hpi]⟩
  tfae_finish

end ProbabilityTheory
