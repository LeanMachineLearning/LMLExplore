/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Examples.BipolarRate.Circle
import LMLExplore.EValues.Examples.BipolarRate.Envelope
import LMLExplore.InformationTheory.KullbackLeibler.Mixture
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Group.AddCircle
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Partitions of blocks of a fixed length do not reach the bipolar rate

The bipolar rate of `Q` against the i.i.d. null of a set `S` is the supremum over the block lengths
`n` of the best rate of the finite partitions of the blocks of `n` observations, the quotient by `n`
of `blockPartitionDivergence Q S n`
(`ProbabilityTheory.bipolarRate_eq_iSup_blockPartitionDivergence_div`). This file computes these
best rates for the coset null of `LMLExplore.EValues.Examples.BipolarRate.Circle`, and shows that no
block length is enough: for `0 < ε < 1`, every one of them is less than the bipolar rate.

The coset null is the set of the mixtures `(1 - ε) U + ε volume` on the circle `UnitAddCircle`, with
`U` the uniform law on a finite coset `x₀ + (1 / N) ℤ`. For `ε ≤ 1` and every `n`,

  `blockPartitionDivergence volume S n = log (1 / (ε ^ n + n ε ^ (n - 1) (1 - ε)))`,

so that the best rate of the blocks of `n ≥ 1` observations is
`log (1 / ε) - (1 / n) log (1 + n (1 - ε) / ε)` for `0 < ε`, while the bipolar rate is
`log (1 / ε)`. One observation, `n = 1`, has the rate `0`. For `ε = 0`, two observations are enough:
the divergence is infinite for `n ≥ 2`. For `ε = 1`, the null is `{volume}` and all the rates are
`0`.

* The lower bound (`ProbabilityTheory.log_inv_le_blockPartitionDivergence_coset_mixtures`) is the
  partition in two cells given by the tuples with pairwise irrational differences.
* The upper bound holds for every measurable space, every probability measure `Q` and every null
  that contains mixtures `(1 - ε) U + ε Q` for probability measures `U` that meet every basic
  neighbourhood of `Q` for the topology of the integrals of bounded measurable functions. The coset
  laws do, at Lebesgue measure
  (`ProbabilityTheory.exists_coset_mixture_forall_abs_integral_sub_le`).

## Main statements

* `ProbabilityTheory.blockPartitionDivergence_le_log_inv_of_forall_exists_mixture`: the general
  upper bound.
* `ProbabilityTheory.blockPartitionDivergence_coset_mixtures`: the value for the coset null.
* `ProbabilityTheory.blockPartitionDivergence_coset_mixtures_div_lt_bipolarRate`: for `0 < ε < 1`,
  the best rate of the partitions of the blocks of `n` observations is less than the bipolar rate,
  for every `n`.

## Implementation notes

For the upper bound, the `n`-fold product of `(1 - ε) U + ε Q` is at least the sum of the terms of
its expansion with at most one factor `U` (`MeasureTheory.Measure.pi_add_sum_pi_update_le`). The
mass of a set `A` of tuples under the product with one factor `U` is the integral under `U` of a
bounded measurable function, the mass of a slice of `A`, whose integral under `Q` is `Q ^ n A`. A
finite partition has finitely many unions of cells, so for `c < 1` some `U` gives to all these
integrals at least `c` times their value under `Q`
(`MeasureTheory.exists_forall_mul_lintegral_le_lintegral`). The law of the cell under the null is
then at least `c (ε ^ n + n ε ^ (n - 1) (1 - ε))` times that under `Q ^ n`, and `c` tends to `1`.

The statements and proofs are adapted from `EValuesResearch/Results/ExplicitEProcesses/Blocks.lean`
and `EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` (commit `6db2ef6`) in the paper
project `RemyDegenne/evalues_research`. The source proves the upper bound for the coset null only,
and states the value for `0 < ε ≤ 1` and `n ≥ 1`, with the real logarithm and the division by `n`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {Q U : Measure 𝓧} {ε : ℝ≥0∞}

/-! ### Mixtures with laws that approach `Q` -/

/-- The `n`-fold product of `(1 - ε) U + ε Q` is at least the sum of the terms of its expansion with
at most one factor `U`. -/
private lemma smul_pi_add_sum_smul_pi_update_le (Q U : Measure 𝓧) (hε : ε ≤ 1) (n : ℕ) :
    ε ^ n • Measure.pi (fun _ : Fin n ↦ Q) + ∑ i, (ε ^ (n - 1) * (1 - ε)) •
        Measure.pi (Function.update (fun _ : Fin n ↦ Q) i U) ≤
      Measure.pi fun _ : Fin n ↦ (1 - ε) • U + ε • Q := by
  have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  simp_rw [add_comm ((1 - ε) • U)]
  refine le_of_eq_of_le ?_ (Measure.pi_add_sum_pi_update_le _ _)
  rw [Measure.pi_smul (fun _ ↦ hεt), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : Function.update (fun _ : Fin n ↦ ε • Q) i ((1 - ε) • U) =
      fun j ↦ Function.update (fun _ ↦ ε) i (1 - ε) j • Function.update (fun _ ↦ Q) i U j := by
    ext1 j
    exact (Function.apply_update₂ (fun _ (c : ℝ≥0∞) (μ : Measure 𝓧) ↦ c • μ) _ _ i _ _ j).symm
  rw [h, Measure.pi_smul fun j ↦ ?_, Finset.prod_update_of_mem (Finset.mem_univ i)]
  · simp [Finset.card_sdiff, mul_comm]
  · rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj]

/-- If the products of `Q` with one factor replaced by `U` give to a set `A` of `n`-tuples at least
`c` times its mass under `Q ^ n`, with `c ≤ 1`, then the `n`-fold product of `(1 - ε) U + ε Q` gives
to `A` at least `c (ε ^ n + n ε ^ (n - 1) (1 - ε))` times its mass under `Q ^ n`. -/
private lemma mul_measure_pi_le_measure_pi_mixture (hε : ε ≤ 1) {n : ℕ} {c : ℝ≥0∞}
    (hc : c ≤ 1) {A : Set (Fin n → 𝓧)}
    (h : ∀ i, c * Measure.pi (fun _ ↦ Q) A ≤ Measure.pi (Function.update (fun _ ↦ Q) i U) A) :
    c * (ε ^ n + n * ε ^ (n - 1) * (1 - ε)) * Measure.pi (fun _ ↦ Q) A ≤
      Measure.pi (fun _ ↦ (1 - ε) • U + ε • Q) A := by
  refine le_trans ?_ (smul_pi_add_sum_smul_pi_update_le Q U hε n _)
  simp only [add_apply, smul_apply, _root_.sum_apply, smul_eq_mul]
  calc c * (ε ^ n + n * ε ^ (n - 1) * (1 - ε)) * Measure.pi (fun _ ↦ Q) A
  _ = ε ^ n * (c * Measure.pi (fun _ ↦ Q) A) +
      ∑ _i : Fin n, ε ^ (n - 1) * (1 - ε) * (c * Measure.pi (fun _ ↦ Q) A) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  _ ≤ ε ^ n * Measure.pi (fun _ ↦ Q) A + ∑ i, ε ^ (n - 1) * (1 - ε) *
      Measure.pi (Function.update (fun _ ↦ Q) i U) A := by
    gcongr with i
    · exact mul_le_of_le_one_left' hc
    · exact h i

/-- **An upper bound on the best partitions of the blocks of `n` observations.** Let `Q` be a
probability measure, `ε ≤ 1` and `𝓤` a set of probability measures that meets every basic
neighbourhood of `Q`: for finitely many bounded measurable functions `g i` and `δ > 0`, some
`U ∈ 𝓤` has `|∫ g i ∂U - ∫ g i ∂Q| ≤ δ` for every `i`. If the null `S₁` contains the mixtures
`(1 - ε) U + ε Q`, `U ∈ 𝓤`, then the largest divergence on the cells of a partition of the blocks of
`n` observations is at most `log (1 / (ε ^ n + n ε ^ (n - 1) (1 - ε)))`. -/
theorem blockPartitionDivergence_le_log_inv_of_forall_exists_mixture [IsProbabilityMeasure Q]
    (hε : ε ≤ 1) {𝓤 : Set (Measure 𝓧)} (h𝓤 : ∀ U ∈ 𝓤, IsProbabilityMeasure U)
    (hS₁ : ∀ U ∈ 𝓤, (1 - ε) • U + ε • Q ∈ S₁)
    (h : ∀ (k : ℕ) (g : Fin k → 𝓧 → ℝ), (∀ i, Measurable (g i)) → (∀ i, ∃ C, ∀ x, |g i x| ≤ C) →
      ∀ δ, 0 < δ → ∃ U ∈ 𝓤, ∀ i, |∫ x, g i x ∂U - ∫ x, g i x ∂Q| ≤ δ) (n : ℕ) :
    blockPartitionDivergence Q S₁ n ≤
      ENNReal.log (ε ^ n + n * ε ^ (n - 1) * (1 - ε))⁻¹ := by
  refine blockPartitionDivergence_le_iff.2 fun r f hf ↦ ?_
  -- it is enough to prove the bound with a factor `c < 1` in the logarithm
  set b := ε ^ n + n * ε ^ (n - 1) * (1 - ε) with hb
  have hlim : Tendsto (fun c ↦ ENNReal.log (c * b)⁻¹) (𝓝[<] 1) (𝓝 (ENNReal.log b⁻¹)) := by
    have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
    have hbt : b ≠ ∞ := by finiteness
    have : Continuous fun c ↦ ENNReal.log (c * b)⁻¹ :=
      ENNReal.continuous_log.comp (continuous_inv.comp (ENNReal.continuous_mul_const hbt))
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun c (hc : c < 1) ↦ ?_)
  -- a law `U ∈ 𝓤` that gives to the slices of the unions of cells almost their mean masses
  have hs (s : Set (Fin r)) : MeasurableSet (f ⁻¹' s) := hf .of_discrete
  obtain ⟨U, hU, hUc⟩ := exists_forall_mul_lintegral_le_lintegral h
    (g := fun (q : Set (Fin r) × Fin n) y ↦
      Measure.pi (fun _ ↦ Q) ((Function.update · q.2 y) ⁻¹' (f ⁻¹' q.1)))
    (fun q ↦ measurable_measure_prodMk_right (measurable_update' (hs q.1)))
    (fun q ↦ ⟨1, ENNReal.one_ne_top, fun y ↦ prob_le_one⟩) hc
  have := h𝓤 U hU
  have hP : IsProbabilityMeasure ((1 - ε) • U + ε • Q) := ⟨by simp [tsub_add_cancel_of_le hε]⟩
  -- the law of the cells under the mixture is at least `c * b` times that under `Q ^ n`
  refine (iInf₂_le _ (hS₁ U hU)).trans (coe_klDiv_le_log_inv_of_smul_le (Measure.le_iff.2
    fun s _ ↦ ?_))
  rw [smul_apply, smul_eq_mul, Measure.map_apply hf .of_discrete, Measure.map_apply hf .of_discrete]
  refine mul_measure_pi_le_measure_pi_mixture hε hc.le fun i ↦ ?_
  simpa only [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_update_apply _ i _ (hs s),
    Function.update_eq_self] using hUc (s, i)

/-! ### The coset null -/

/-- **The best partitions of the blocks of `n` observations against the coset null**
[EVR26, Note 71, Theorem 5]. For `ε ≤ 1` and every `n`, at Lebesgue measure on the circle and
against the null of the mixtures `(1 - ε) U + ε volume`, with `U` uniform on a coset
`x₀ + (1 / N) ℤ`, the largest divergence on the cells of a partition of the blocks of `n`
observations is `log (1 / (ε ^ n + n ε ^ (n - 1) (1 - ε)))`. For `n ≥ 1`, the best rate of these
partitions is this value divided by `n`. It is `0` for `n = 1`. -/
theorem blockPartitionDivergence_coset_mixtures (hε : ε ≤ 1) (n : ℕ) :
    blockPartitionDivergence volume {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
        (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)} n =
      ENNReal.log (ε ^ n + n * ε ^ (n - 1) * (1 - ε))⁻¹ := by
  refine le_antisymm (blockPartitionDivergence_le_log_inv_of_forall_exists_mixture hε
    (𝓤 := {uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
      (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} | (x₀ : UnitAddCircle) (N : ℕ)}) ?_ ?_
    (fun k g hg hgb δ hδ ↦ ?_) n) (log_inv_le_blockPartitionDivergence_coset_mixtures hε n)
  · rintro _ ⟨x₀, N, rfl⟩
    exact isProbabilityMeasure_uniformOn (UnitAddCircle.finite_coset x₀ N) ⟨x₀, by simp⟩
  · rintro _ ⟨x₀, N, rfl⟩
    exact ⟨x₀, N, rfl⟩
  · simpa using exists_coset_mixture_forall_abs_integral_sub_le (ε := 0) zero_le_one hg hgb hδ

/-- **Blocks of a fixed length are not enough**, a part of [EVR26, Note 71, Theorem 5]. For
`0 < ε < 1` and every block length `n`, the best rate of the partitions of the blocks of `n`
observations, at Lebesgue measure on the circle and against the null of the mixtures
`(1 - ε) U + ε volume`, with `U` uniform on a coset `x₀ + (1 / N) ℤ`, is less than the bipolar rate,
which is `log (1 / ε)` (`ProbabilityTheory.bipolarRate_coset_mixtures`). For `n = 0`, the quotient
is `0`. -/
theorem blockPartitionDivergence_coset_mixtures_div_lt_bipolarRate (hε0 : ε ≠ 0) (hε : ε < 1)
    (n : ℕ) :
    blockPartitionDivergence volume {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
        (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)} n / n <
      bipolarRate volume {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
        (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using bipolarRate_coset_mixtures_pos hε
  rw [blockPartitionDivergence_coset_mixtures hε.le, bipolarRate_coset_mixtures hε.le,
    EReal.div_lt_iff (by exact_mod_cast hn) (EReal.natCast_ne_top n), mul_comm (ENNReal.log ε⁻¹),
    ← ENNReal.log_pow, ← ENNReal.inv_pow]
  refine ENNReal.log_strictMono (ENNReal.inv_lt_inv.2 (ENNReal.lt_add_right ?_ ?_))
  · finiteness
  · simp [hε0, hn.ne', tsub_eq_zero_iff_le, hε]

end ProbabilityTheory
