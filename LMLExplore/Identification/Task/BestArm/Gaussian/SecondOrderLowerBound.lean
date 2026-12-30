/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Excess
public import LMLExplore.Identification.Task.BestArm.VariationalLowerBound
import LMLExplore.Identification.Task.BestArm.Gaussian.ClosestAlternative

/-!
# The second-order lower bound of Gaussian best arm identification in the worst case

Consider best arm identification with `K ≥ 2` Gaussian arms `𝒩(μ c, v c)` of known variances
`v c ≠ 0`, with value `D*(μ) = 1 / T*(μ)`. The *excess* at `μ` of an algorithm with stopping time
`τ` is `D*(μ) E_μ[τ] - log (1 / δ)` (`IdentTask.excess`): what it loses, for the risk `δ`, beyond
the first order of the lower bounds on the expected number of observations. This file proves that on
a compact set `U` of vectors of means with a unique best arm, of positive volume, the largest excess
of a `δ`-correct algorithm is at least `(1 / 2) log log (1 / δ) - C`. This is a consequence of a
bound on average: if `μ` is drawn from a law on `U` with density at most `B`, then the average of
`D*(μ) E_μ[τ]` is at least `b + (1 / 2) log b - log B - C`, where `b = log (1 / δ)`
[EVR26, Note 67, Theorem 8].

## Main statements

In all the statements, `U` is a compact set of vectors of means with a unique best arm, the constant
`C` depends on the variances and on `U` only, `0 < δ ≤ exp (-1)`, and the algorithm is `δ`-correct
when it stops.

* `exists_le_lintegral_gameValue_mul_expectedStoppingTime_baiTask_gaussianReal`: for a probability
  measure `π` with `π`-almost every vector in `U` and density at most `B`,
  `∫ D*(μ) E_μ[τ] dπ(μ) ≥ log (1 / δ) + (1 / 2) log log (1 / δ) - log B - C`.
* `exists_mem_le_excess_baiTask_gaussianReal`: in every subset `S` of `U` of positive volume, the
  excess is at least `(1 / 2) log log (1 / δ) + log (volume S) - C` at some `μ ∈ S`.
* `exists_le_iInf_iSup_excess_baiTask_gaussianReal`: if `U` has positive volume, the infimum over
  the algorithms of the supremum of the excess on `U` is at least `(1 / 2) log log (1 / δ) - C`.
* `exists_volume_excess_baiTask_gaussianReal_le`: for every real `x`, the `μ ∈ U` at which the
  excess is at most `(1 / 2) log log (1 / δ) - x` have volume at most `C exp (-x)`.

## Implementation notes

The variational lower bound (`LMLExplore/Identification/Task/BestArm/VariationalLowerBound.lean`)
compares `μ` with one other vector of means `l`. For any number `m`, it gives a lower bound
`b + (K / 2) log b - m - O(1)`, with an error term `exp (-m) J_l(μ)`. If the best arm of `μ` is not
the unique best arm of `l`, the average of `J_l(μ)` over `μ` is bounded. The closest alternatives to
`μ` have the required cost, but they depend on `μ`. They are replaced by vectors that do not depend
on `μ`, at most `C b ^ ((K - 1) / 2)` of them, on grids of step `1 / √b` in the hyperplanes of the
vectors for which two arms are tied (`exists_finset_sum_mul_sq_sub_le`). The sum of the `J_l(μ)` for
all these `l` has an average of order `b ^ ((K - 1) / 2)`, so that the error is bounded for
`m = ((K - 1) / 2) log b + O(1)`, and `(1 / 2) log b` remains.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/LowerBound.lean`,
`EValuesResearch/Results/SecondOrderIdentification/Minimax.lean` and
`EValuesResearch/Results/SecondOrderIdentification/MinimaxLemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms have variance one and the closest
alternatives are replaced by random vectors around them.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Theorem 8 and Corollary 9.
-/

public section

open MeasureTheory ProbabilityTheory Learning Set

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {ν : (α → ℝ) → Kernel α ℝ} [∀ μ, IsMarkovKernel (ν μ)] {v : α → ℝ≥0} {A : IdentAlg Unit α ℝ α}
  {b ρ : ℝ}

/-! ### The variational lower bound for finitely many alternatives -/

section VariationalLowerBound

variable [DecidableEq α]

/-- The error term of the variational lower bound at the vector of means `μ`, for the bandit `κ`:
the expectation on `κ` of `exp (b 𝟙_E + G_μ)`, where `E` is the event that `A` stops and answers `a`
and `G_μ` is the estimation test of `μ`. -/
private noncomputable def testIntegral (A : IdentAlg Unit α ℝ α) (κ : Kernel α ℝ)
    [IsMarkovKernel κ] (ρ b : ℝ) (a : α) (μ : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp
    ({p | p.1 ∈ A.stopSet ∧ p.2 = a}.indicator (fun _ ↦ b) p + estimationTest ρ b μ p.1))
      ∂histOutputMeasure A (Environment.bandit κ)

/-- The error term is a measurable function of the vector of means. -/
@[fun_prop]
private lemma measurable_testIntegral (κ : Kernel α ℝ) [IsMarkovKernel κ] (a : α) :
    Measurable (testIntegral A κ ρ b a) :=
  (measurable_indicator_add_estimationTest
    (A.measurableSet_mem_stopSet_and_eq a)).exp.ennreal_ofReal.lintegral_prod_right'

/-- **The error terms on average.** Let `A` be `exp (-b)`-correct when it stops, for Gaussian arms
with variances `v c ≠ 0`, and let `ρ, b > 0`. For each arm `a`, let `Λ a` be a finite set of vectors
of means in which `a` is tied with another arm. For a measure `π` of mass at most `1` and density at
most `B`, the integral of the sum of the error terms for all `a` and `l ∈ Λ a` is at most the number
of these terms multiplied by `2 (1 + B (2 / ρ) ^ K)`. -/
private lemma lintegral_sum_sum_testIntegral_le
    (h : (baiTask ν id).IsDeltaCorrectOnStop A (Real.exp (-b)))
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hρ : 0 < ρ) (hb : 0 < b)
    {Λ : α → Finset (α → ℝ)} (hΛ : ∀ a, ∀ l ∈ Λ a, ∃ k ≠ a, l a = l k) {π : Measure (α → ℝ)}
    {B : ℝ≥0} (hπ : π univ ≤ 1) (hπB : π ≤ B • volume) :
    ∫⁻ μ, ∑ a, ∑ l ∈ Λ a, testIntegral A (ν l) ρ b a μ ∂π ≤
      ENNReal.ofReal (∑ a, (Λ a).card * (2 * (1 + B * (2 / ρ) ^ Fintype.card α))) := by
  have key (a : α) (l : α → ℝ) (hl : l ∈ Λ a) : ∫⁻ μ, testIntegral A (ν l) ρ b a μ ∂π ≤
      ENNReal.ofReal (2 * (1 + B * (2 / ρ) ^ Fintype.card α)) := by
    obtain ⟨k, hk, hlk⟩ := hΛ a l hl
    refine (lintegral_lintegral_exp_indicator_add_estimationTest_le (B := B) hρ hb hπ hπB
      prob_le_one (A.measurableSet_mem_stopSet_and_eq a)
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2
        (h.measureReal_histOutputMeasure_le_of_gaussianReal hν hv ⟨k, hk, hlk.le⟩))).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_pow (by positivity)]
    simp
  calc ∫⁻ μ, ∑ a, ∑ l ∈ Λ a, testIntegral A (ν l) ρ b a μ ∂π
  _ = ∑ a, ∑ l ∈ Λ a, ∫⁻ μ, testIntegral A (ν l) ρ b a μ ∂π := by
      rw [lintegral_finsetSum _ fun a _ ↦ by fun_prop]
      exact Finset.sum_congr rfl fun a _ ↦ lintegral_finsetSum _ fun l _ ↦ by fun_prop
  _ ≤ ∑ a, ∑ l ∈ Λ a, ENNReal.ofReal (2 * (1 + B * (2 / ρ) ^ Fintype.card α)) :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun l hl ↦ key a l hl
  _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity]
      simp [ENNReal.ofReal_mul]

omit mα [MeasurableSingletonClass α] [DecidableEq α] in
/-- For numbers of pulls `n c ≥ 0`, costs `x c` and `b > 0`, if `∑ c, n c x c` is at most
`D ∑ c, n c + (∑ c, n c / (2 v c)) / b`, then `∑ c, n c (x c + v c / (2 b))` is at most
`(D + (∑ c, (1 / (2 v c) + v c / 2)) / b) ∑ c, n c`. -/
private lemma sum_mul_add_div_le (hb : 0 < b) {n x : α → ℝ} (hn : ∀ c, 0 ≤ n c) {D : ℝ}
    (h : ∑ c, n c * x c ≤ D * ∑ c, n c + (∑ c, n c / (2 * v c)) / b) :
    ∑ c, n c * (x c + v c / (2 * b)) ≤
      (D + (∑ c, (1 / (2 * v c) + v c / 2 : ℝ)) / b) * ∑ c, n c := by
  set V : ℝ := ∑ c, (1 / (2 * v c) + v c / 2 : ℝ)
  have hV (c : α) : (1 / (2 * v c) + v c / 2 : ℝ) ≤ V :=
    Finset.single_le_sum (f := fun c ↦ (1 / (2 * v c) + v c / 2 : ℝ)) (fun c _ ↦ by positivity)
      (Finset.mem_univ c)
  calc ∑ c, n c * (x c + v c / (2 * b))
  _ = ∑ c, n c * x c + (∑ c, n c * (v c / 2)) / b := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by field_simp
  _ ≤ D * ∑ c, n c + (∑ c, n c / (2 * v c)) / b + (∑ c, n c * (v c / 2)) / b := by gcongr
  _ = D * ∑ c, n c + (∑ c, n c * (1 / (2 * v c) + v c / 2)) / b := by
      simp only [mul_add, Finset.sum_add_distrib, mul_one_div]
      ring
  _ ≤ D * ∑ c, n c + (∑ c, n c * V) / b := by
      gcongr with c
      · exact hn c
      · exact hV c
  _ = (D + V / b) * ∑ c, n c := by
      rw [← Finset.sum_mul]
      ring

/-- **The variational lower bound for a finite set of alternatives.** For at least two Gaussian arms
with variances `v c ≠ 0`, let `A` be `exp (-b)`-correct when it stops, with `b ≥ 1`, let `a` be the
unique best arm of `μ`, and let `ρ` be such that `2 ρ (μ c - μ c') ^ 2 ≤ v c` for all `c` and `c'`.
Let `Λ` be a finite set of vectors of means such that, for all numbers of pulls `n c ≥ 0`, some
`l ∈ Λ` has a cost `∑ c, n c (μ c - l c) ^ 2 / (2 v c)` at most
`D ∑ c, n c + (∑ c, n c / (2 v c)) / b`, for a number `D > 0`. Then for every real `m`,
`b + (K / 2) log b - K (K + 2) - m` is at most `(D + (∑ c, (1 / (2 v c) + v c / 2)) / b) E_μ[τ]`
plus `exp (-m)` times the sum of the error terms for all `l ∈ Λ`. -/
private lemma ofReal_le_mul_expectedStoppingTime_add [Nontrivial α]
    (h : (baiTask ν id).IsDeltaCorrectOnStop A (Real.exp (-b)))
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hb : 1 ≤ b) {μ : α → ℝ}
    {a : α} (ha : ∀ c ≠ a, μ c < μ a) (hρ : ∀ c c', 2 * ρ * (μ c - μ c') ^ 2 ≤ v c)
    {Λ : Finset (α → ℝ)} {D : ℝ} (hD : 0 < D)
    (hΛ : ∀ n : α → ℝ, (∀ c, 0 ≤ n c) → ∃ l ∈ Λ, ∑ c, n c * ((μ c - l c) ^ 2 / (2 * v c)) ≤
      D * ∑ c, n c + (∑ c, n c / (2 * v c)) / b) (m : ℝ) :
    ENNReal.ofReal (b + Fintype.card α * (Real.log b / 2) -
        Fintype.card α * (Fintype.card α + 2) - m) ≤
      ENNReal.ofReal (D + (∑ c, (1 / (2 * v c) + v c / 2 : ℝ)) / b) *
          expectedStoppingTime A (Environment.bandit (ν μ)) +
        ENNReal.ofReal (Real.exp (-m)) * ∑ l ∈ Λ, testIntegral A (ν l) ρ b a μ := by
  have hb0 : 0 < b := one_pos.trans_le hb
  set V : ℝ := ∑ c, (1 / (2 * v c) + v c / 2 : ℝ)
  have hV : 0 ≤ V := Finset.sum_nonneg fun c _ ↦ by positivity
  have hDV : 0 < D + V / b := by positivity
  by_cases hT : expectedStoppingTime A (Environment.bandit (ν μ)) = ∞
  · simp [hT, ENNReal.mul_top (ENNReal.ofReal_pos.2 hDV).ne']
  have hA := StopsAS.of_expectedStoppingTime_ne_top hT
  -- the expected numbers of pulls
  set N : α → ℝ≥0∞ := fun c ↦ ∫⁻ ω, (pullCount IT.action c
    (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
      ∂(trajMeasure A.alg (Environment.bandit (ν μ)))
  have hN (c : α) : N c ≠ ∞ :=
    ne_top_of_le_ne_top hT (lintegral_pullCount_le_expectedStoppingTime c)
  obtain ⟨l, hl, hle⟩ := hΛ (fun c ↦ (N c).toReal) fun c ↦ ENNReal.toReal_nonneg
  refine (h.ofReal_le_sum_mul_add_lintegral_exp_of_gaussianReal hν hv hb hA ha hρ l m).trans
    (add_le_add ?_ ?_)
  · calc ∑ c, N c * (ENNReal.ofReal ((μ c - l c) ^ 2 / (2 * v c)) + ENNReal.ofReal (v c / (2 * b)))
    _ = ENNReal.ofReal (∑ c, (N c).toReal * ((μ c - l c) ^ 2 / (2 * v c) + v c / (2 * b))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ ↦ by positivity]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hN c),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((D + V / b) * ∑ c, (N c).toReal) :=
        ENNReal.ofReal_le_ofReal (sum_mul_add_div_le hb0 (fun c ↦ ENNReal.toReal_nonneg) hle)
    _ = ENNReal.ofReal (D + V / b) * expectedStoppingTime A (Environment.bandit (ν μ)) := by
        rw [ENNReal.ofReal_mul hDV.le, ← ENNReal.toReal_sum fun c _ ↦ hN c,
          ← expectedStoppingTime_eq_sum_lintegral_pullCount hA, ENNReal.ofReal_toReal hT]
  · gcongr
    exact Finset.single_le_sum (f := fun l ↦ testIntegral A (ν l) ρ b a μ) (fun _ _ ↦ zero_le) hl

end VariationalLowerBound

/-! ### The lower bound on average -/

variable [Nontrivial α] {U : Set (α → ℝ)}

/-- **A lower bound at every point of a compact set, with an error bounded on average.** Let `U` be
a compact set of vectors of means with a unique best arm, for `K ≥ 2` Gaussian arms with variances
`v c ≠ 0`. There are constants `C₁ ≥ 0` and `C₂ ≥ 1` such that for all `b ≥ 1` and every algorithm
that is `exp (-b)`-correct when it stops, there is a measurable function `Φ ≥ 0` with the following
two properties. Its integral with respect to every measure of mass at most `1` and density at most
`B` is at most `C₂ √b ^ (K - 1) (1 + B)`. For all `μ ∈ U` and all real `m`,
`b + (K / 2) log b - K (K + 2) - m ≤ (1 + C₁ / b) D*(μ) E_μ[τ] + exp (-m) Φ μ`. -/
private lemma exists_forall_ofReal_le (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c))
    (hv : ∀ c, v c ≠ 0) (hU : IsCompact U) (hUM : U ⊆ (baiTask ν id).M) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 1, ∀ b ≥ 1, ∀ A : IdentAlg Unit α ℝ α,
      (baiTask ν id).IsDeltaCorrectOnStop A (Real.exp (-b)) →
      ∃ Φ : (α → ℝ) → ℝ≥0∞, Measurable Φ ∧
        (∀ (π : Measure (α → ℝ)) (B : ℝ≥0), π univ ≤ 1 → π ≤ B • volume →
          ∫⁻ μ, Φ μ ∂π ≤ ENNReal.ofReal (C₂ * √b ^ (Fintype.card α - 1) * (1 + B))) ∧
        ∀ μ ∈ U, ∀ m : ℝ, ENNReal.ofReal (b + Fintype.card α * (Real.log b / 2) -
            Fintype.card α * (Fintype.card α + 2) - m) ≤
          ENNReal.ofReal (1 + C₁ / b) * ((baiTask ν id).gameValue μ *
            expectedStoppingTime A (Environment.bandit (ν μ))) +
          ENNReal.ofReal (Real.exp (-m)) * Φ μ := by
  classical
  -- a bound `r` of the vectors of `U`, the parameter `ρ` of the estimation test, and a lower bound
  -- `d` of the value on `U`
  obtain ⟨r, hr0, hr⟩ := hU.isBounded.exists_pos_norm_le
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_forall_two_mul_mul_sq_sub_le hv r
  obtain ⟨d, hd0, hd⟩ := exists_pos_forall_le_toReal_gameValue_baiTask_gaussianReal hv hν hU hUM
  set V : ℝ := ∑ c, (1 / (2 * v c) + v c / 2 : ℝ)
  have hV : 0 ≤ V := Finset.sum_nonneg fun c _ ↦ by positivity
  set K : ℝ := (Fintype.card α : ℝ)
  have hK : 1 ≤ K := Nat.one_le_cast.2 Fintype.card_pos
  set q : ℝ := (2 / ρ) ^ Fintype.card α
  have hq : 0 ≤ q := by positivity
  refine ⟨V / d, by positivity, K * (K * (2 * r + 5) ^ (Fintype.card α - 1)) * (2 * (1 + q)), ?_,
    fun b hb A hA ↦ ?_⟩
  · have h1 : 1 ≤ (2 * r + 5) ^ (Fintype.card α - 1) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ 2 * (1 + q) := by linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (one_le_mul_of_one_le_of_one_le hK h1)) h2
  choose Λ hΛcard hΛmem hΛ using fun a ↦ exists_finset_sum_mul_sq_sub_le hv a hr0.le hb
  refine ⟨fun μ ↦ ∑ a, ∑ l ∈ Λ a, testIntegral A (ν l) ρ b a μ, by fun_prop,
    fun π B hπ hπB ↦ ?_, fun μ hμ m ↦ ?_⟩
  · refine (lintegral_sum_sum_testIntegral_le hA hν hv hρ (one_pos.trans_le hb) hΛmem hπ
      hπB).trans (ENNReal.ofReal_le_ofReal ?_)
    calc ∑ a, ((Λ a).card : ℝ) * (2 * (1 + B * q))
    _ ≤ ∑ _ : α, K * ((2 * r + 5) * √b) ^ (Fintype.card α - 1) * (2 * ((1 + q) * (1 + B))) := by
        gcongr with a
        · exact hΛcard a
        · nlinarith [B.coe_nonneg]
    _ = K * (K * (2 * r + 5) ^ (Fintype.card α - 1)) * (2 * (1 + q)) *
          √b ^ (Fintype.card α - 1) * (1 + B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
        ring
  · obtain ⟨a, ha⟩ : ∃ a, ∀ c ≠ a, μ c < μ a := by simpa using hUM hμ
    have hD := gaussianBaiValue_pos hv fun c hc ↦ (ha c hc).ne
    have hval := gameValue_baiTask_gaussianReal hv hν ha
    have hdD : d ≤ gaussianBaiValue v μ a := by
      simpa [hval, ENNReal.toReal_ofReal hD.le] using hd μ hμ
    refine (ofReal_le_mul_expectedStoppingTime_add hA hν hv hb ha (hρr μ (hr μ hμ)) hD
      (hΛ a μ (hr μ hμ) ha) m).trans (add_le_add ?_ ?_)
    · rw [hval, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      have h1 : V / b ≤ V / d / b * gaussianBaiValue v μ a := by
        rw [div_right_comm, div_mul_eq_mul_div, le_div_iff₀ hd0]
        gcongr
      linarith
    · gcongr
      exact Finset.single_le_sum (f := fun a ↦ ∑ l ∈ Λ a, testIntegral A (ν l) ρ b a μ)
        (fun _ _ ↦ zero_le) (Finset.mem_univ a)

omit [Fintype α] mα [MeasurableSingletonClass α] [Nontrivial α] in
/-- The choice of `m` in the lower bound of `exists_forall_ofReal_le`, integrated over `μ`: for
`m = log (C₂ √b ^ (k - 1) (1 + B))` the last term is `1`, and the factor `1 + C₁ / b` costs a
constant, since the lower bound is at most `2 b`. -/
private lemma ofReal_le_of_forall_ofReal_le {k : ℕ} (hk : k ≠ 0) (hb : 1 ≤ b) {C₀ C₁ C₂ B : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 1 ≤ C₂) (hB : 0 ≤ B) {I : ℝ≥0∞}
    (h : ∀ m : ℝ, ENNReal.ofReal (b + k * (Real.log b / 2) - C₀ - m) ≤
      ENNReal.ofReal (1 + C₁ / b) * I +
        ENNReal.ofReal (Real.exp (-m)) * ENNReal.ofReal (C₂ * √b ^ (k - 1) * (1 + B))) :
    ENNReal.ofReal (b + Real.log b / 2 - Real.log (1 + B) - (C₀ + Real.log C₂ + 1 + 2 * C₁)) ≤
      I := by
  have hb0 : 0 < b := one_pos.trans_le hb
  set P : ℝ := C₂ * √b ^ (k - 1) * (1 + B) with hP_def
  have hP : 0 < P := by positivity
  have hlogP : Real.log P =
      Real.log C₂ + (k * (Real.log b / 2) - Real.log b / 2) + Real.log (1 + B) := by
    rw [hP_def, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_sqrt hb0.le, Nat.cast_pred (Nat.pos_of_ne_zero hk)]
    ring
  -- with `m = log P`, the last term is `1`
  have h1 := h (Real.log P)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_neg, Real.exp_log hP,
    inv_mul_cancel₀ hP.ne'] at h1
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ zero_le_one, hlogP] at h1
  -- the factor `1 + C₁ / b` costs a constant
  by_cases hI : I = ∞
  · simp [hI]
  rw [← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hlogb : Real.log b ≤ b := (Real.log_le_sub_one_of_pos hb0).trans (by linarith)
  have h2 := Real.log_nonneg hC₂
  have h3 := Real.log_nonneg (le_add_of_nonneg_right hB : (1 : ℝ) ≤ 1 + B)
  rcases le_total I.toReal (2 * b) with h4 | h4
  · have h5 : C₁ / b * I.toReal ≤ 2 * C₁ := by
      calc C₁ / b * I.toReal
      _ ≤ C₁ / b * (2 * b) := by gcongr
      _ = 2 * C₁ := by field_simp
    linarith
  · linarith

/-- **The second-order lower bound of Gaussian best arm identification, on average over a prior**
[EVR26, Note 67, Theorem 8]. Let `U` be a compact set of vectors of means with a unique best arm,
for at least two Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`. There is a constant `C` such
that, for every probability measure `π` with `π`-almost every vector in `U` and density at most `B`,
every `0 < δ ≤ exp (-1)` and every algorithm that is `δ`-correct when it stops, the average over `π`
of `D*(μ) E_μ[τ]` is at least `b + (1 / 2) log b - log B - C`, with `b = log (1 / δ)`. -/
theorem exists_le_lintegral_gameValue_mul_expectedStoppingTime_baiTask_gaussianReal
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hU : IsCompact U)
    (hUM : U ⊆ (baiTask ν id).M) :
    ∃ C : ℝ, ∀ (π : Measure (α → ℝ)) [IsProbabilityMeasure π] (B : ℝ≥0), (∀ᵐ μ ∂π, μ ∈ U) →
      π ≤ B • volume → ∀ δ ∈ Ioc 0 (Real.exp (-1)), ∀ A : IdentAlg Unit α ℝ α,
      (baiTask ν id).IsDeltaCorrectOnStop A δ →
        ENNReal.ofReal (Real.log (1 / δ) + Real.log (Real.log (1 / δ)) / 2 - Real.log B - C) ≤
          ∫⁻ μ, (baiTask ν id).gameValue μ *
            expectedStoppingTime A (Environment.bandit (ν μ)) ∂π := by
  obtain ⟨C₁, hC₁, C₂, hC₂, h⟩ := exists_forall_ofReal_le hν hv hU hUM
  set K : ℝ := (Fintype.card α : ℝ)
  set W : ℝ := volume.real U
  refine ⟨K * (K + 2) + Real.log C₂ + 1 + 2 * C₁ + Real.log (1 + W),
    fun π _ B hπU hπ δ hδ A hA ↦ ?_⟩
  set b : ℝ := Real.log (1 / δ) with hb_def
  have hδb : δ = Real.exp (-b) := by rw [hb_def, one_div, Real.log_inv, neg_neg, Real.exp_log hδ.1]
  have hb : 1 ≤ b := by linarith [Real.exp_le_exp.1 (hδb ▸ hδ.2)]
  rw [hδb] at hA
  obtain ⟨Φ, hΦm, hΦ, hle⟩ := h b hb A hA
  -- the density `B` is at least `1 / W`, so `log (1 + B)` is `log B` up to a constant
  have hBW : 1 ≤ B * W := by
    have h1 : 1 ≤ B * volume U := by
      simpa [(mem_ae_iff_prob_eq_one hU.measurableSet).1 hπU] using hπ U
    simpa [W, measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hU.measure_ne_top) h1
  have hB : (0 : ℝ) < B := B.coe_nonneg.lt_of_ne' fun h0 ↦ by simp [h0] at hBW; linarith
  have hlogB : Real.log (1 + B) ≤ Real.log B + Real.log (1 + W) := by
    rw [← Real.log_mul hB.ne' (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (ofReal_le_of_forall_ofReal_le
    (Fintype.card_ne_zero (α := α)) hb (C₀ := K * (K + 2)) (by positivity) hC₁ hC₂ B.coe_nonneg
    fun m ↦ ?_)
  -- the integral over `π` of the lower bound at every `μ ∈ U`
  calc ENNReal.ofReal (b + K * (Real.log b / 2) - K * (K + 2) - m)
  _ = ∫⁻ _, ENNReal.ofReal (b + K * (Real.log b / 2) - K * (K + 2) - m) ∂π := by simp
  _ ≤ ∫⁻ μ, (ENNReal.ofReal (1 + C₁ / b) * ((baiTask ν id).gameValue μ *
        expectedStoppingTime A (Environment.bandit (ν μ))) +
          ENNReal.ofReal (Real.exp (-m)) * Φ μ) ∂π :=
      lintegral_mono_ae (hπU.mono fun μ hμ ↦ hle μ hμ m)
  _ ≤ _ := by
      rw [lintegral_add_right _ (hΦm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul _ hΦm]
      gcongr
      exact hΦ π B prob_le_one hπ

/-! ### The excess in the worst case -/

/-- **A large excess in every set of positive volume** [EVR26, Note 67, proof of Corollary 9]. Let
`U` be a compact set of vectors of means with a unique best arm, for at least two Gaussian arms
`𝒩(μ c, v c)` with variances `v c ≠ 0`. There is a constant `C` such that, for every
`0 < δ ≤ exp (-1)`, every algorithm that is `δ`-correct when it stops and every set `S ⊆ U` with
`volume S ≠ 0`, which need not be measurable, the excess of the algorithm is at least
`(1 / 2) log log (1 / δ) + log (volume S) - C` at some `μ ∈ S`. -/
theorem exists_mem_le_excess_baiTask_gaussianReal
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hU : IsCompact U)
    (hUM : U ⊆ (baiTask ν id).M) :
    ∃ C : ℝ, ∀ δ ∈ Ioc 0 (Real.exp (-1)), ∀ A : IdentAlg Unit α ℝ α,
      (baiTask ν id).IsDeltaCorrectOnStop A δ → ∀ S ⊆ U, volume S ≠ 0 →
        ∃ μ ∈ S, ((Real.log (Real.log (1 / δ)) / 2 + Real.log (volume.real S) - C : ℝ) : EReal) ≤
          (baiTask ν id).excess A δ μ := by
  obtain ⟨C, hC⟩ :=
    exists_le_lintegral_gameValue_mul_expectedStoppingTime_baiTask_gaussianReal hν hv hU hUM
  refine ⟨C + 1, fun δ hδ A hA S hSU hS ↦ ?_⟩
  have hS' : volume S ≠ ∞ := ne_top_of_le_ne_top hU.measure_ne_top (measure_mono hSU)
  -- the lower bound for the uniform law on `S`
  have := cond_isProbabilityMeasure_of_finite hS hS'
  have h1 := hC volume[|S] (volume S)⁻¹.toNNReal
    (Measure.ae_smul_measure (ae_restrict_of_ae_restrict_of_subset hSU
      (ae_restrict_mem hU.measurableSet)) _) ?_ δ hδ A hA
  swap
  · rw [ENNReal.smul_def, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hS)]
    exact smul_le_smul_left _ Measure.restrict_le_self
  rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_inv, Real.log_inv, ← measureReal_def] at h1
  by_contra! hlt
  set y : ℝ := Real.log (Real.log (1 / δ)) / 2 + Real.log (volume.real S) - (C + 1) with hy
  have h2 (μ : α → ℝ) (hμ : μ ∈ S) :
      (baiTask ν id).gameValue μ * expectedStoppingTime A (Environment.bandit (ν μ)) <
        ENNReal.ofReal (Real.log (1 / δ) + y) := by
    simpa [IdentTask.coe_le_excess_iff] using not_le.2 (hlt μ hμ)
  obtain ⟨μ₀, hμ₀⟩ := nonempty_of_measure_ne_zero hS
  have hy0 : 0 < Real.log (1 / δ) + y := ENNReal.ofReal_pos.1 (zero_le.trans_lt (h2 μ₀ hμ₀))
  have h3 : ENNReal.ofReal (Real.log (1 / δ) + y + 1) ≤
      ENNReal.ofReal (Real.log (1 / δ) + y) := by
    calc ENNReal.ofReal (Real.log (1 / δ) + y + 1)
    _ ≤ (volume S)⁻¹ * ∫⁻ μ in S, (baiTask ν id).gameValue μ *
          expectedStoppingTime A (Environment.bandit (ν μ)) := by
        rw [← smul_eq_mul, ← lintegral_smul_measure]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h1
    _ ≤ (volume S)⁻¹ * ∫⁻ _ in S, ENNReal.ofReal (Real.log (1 / δ) + y) :=
        mul_le_mul_right (setLIntegral_mono measurable_const fun μ hμ ↦ (h2 μ hμ).le) _
    _ = ENNReal.ofReal (Real.log (1 / δ) + y) := by
        rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hS hS', mul_one]
  linarith [(ENNReal.ofReal_le_ofReal_iff hy0.le).1 h3]

/-- **The worst-case excess of Gaussian best arm identification** [EVR26, Note 67, lower bound of
Corollary 9 (1)]. Let `U` be a compact set of vectors of means with a unique best arm, with
`volume U ≠ 0`, for at least two Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`. There is a
constant `C` such that for all `0 < δ ≤ exp (-1)`, the infimum over the algorithms that are
`δ`-correct when they stop of the supremum of the excess on `U` is at least
`(1 / 2) log log (1 / δ) - C`. -/
theorem exists_le_iInf_iSup_excess_baiTask_gaussianReal
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hU : IsCompact U)
    (hUM : U ⊆ (baiTask ν id).M) (hU0 : volume U ≠ 0) :
    ∃ C : ℝ, ∀ δ ∈ Ioc 0 (Real.exp (-1)),
      ((Real.log (Real.log (1 / δ)) / 2 - C : ℝ) : EReal) ≤
        ⨅ (A : IdentAlg Unit α ℝ α) (_ : (baiTask ν id).IsDeltaCorrectOnStop A δ),
          ⨆ μ ∈ U, (baiTask ν id).excess A δ μ := by
  obtain ⟨C, hC⟩ := exists_mem_le_excess_baiTask_gaussianReal hν hv hU hUM
  refine ⟨C - Real.log (volume.real U), fun δ hδ ↦ le_iInf₂ fun A hA ↦ ?_⟩
  obtain ⟨μ, hμ, h⟩ := hC δ hδ A hA U subset_rfl hU0
  exact ((EReal.coe_le_coe (by linarith)).trans h).trans
    (le_iSup₂ (f := fun μ (_ : μ ∈ U) ↦ (baiTask ν id).excess A δ μ) μ hμ)

/-- **The vectors of means with a small excess have a small volume** [EVR26, Note 67,
Corollary 9 (2)]. Let `U` be a compact set of vectors of means with a unique best arm, for at least
two Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`. There is a constant `C` such that, for
every `0 < δ ≤ exp (-1)`, every algorithm that is `δ`-correct when it stops and every real `x`, the
set of the `μ ∈ U` at which the excess of the algorithm is at most `(1 / 2) log log (1 / δ) - x` has
volume at most `C exp (-x)`. -/
theorem exists_volume_excess_baiTask_gaussianReal_le
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hv : ∀ c, v c ≠ 0) (hU : IsCompact U)
    (hUM : U ⊆ (baiTask ν id).M) :
    ∃ C : ℝ, ∀ δ ∈ Ioc 0 (Real.exp (-1)), ∀ A : IdentAlg Unit α ℝ α,
      (baiTask ν id).IsDeltaCorrectOnStop A δ → ∀ x : ℝ,
        volume {μ ∈ U | (baiTask ν id).excess A δ μ ≤
          ((Real.log (Real.log (1 / δ)) / 2 - x : ℝ) : EReal)} ≤
            ENNReal.ofReal (C * Real.exp (-x)) := by
  obtain ⟨C, hC⟩ := exists_mem_le_excess_baiTask_gaussianReal hν hv hU hUM
  refine ⟨Real.exp C, fun δ hδ A hA x ↦ ?_⟩
  set S := {μ ∈ U | (baiTask ν id).excess A δ μ ≤
    ((Real.log (Real.log (1 / δ)) / 2 - x : ℝ) : EReal)}
  have hSU : S ⊆ U := sep_subset U _
  by_cases hS : volume S = 0
  · simp [hS]
  have hS' : volume S ≠ ∞ := ne_top_of_le_ne_top hU.measure_ne_top (measure_mono hSU)
  obtain ⟨μ, hμ, h⟩ := hC δ hδ A hA S hSU hS
  have h1 := EReal.coe_le_coe_iff.1 (h.trans hμ.2)
  have hpos : 0 < volume.real S := ENNReal.toReal_pos hS hS'
  rw [← Real.exp_add, ← ofReal_measureReal hS']
  exact ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp hpos).1 (by linarith))

end LMLExplore.Identification
