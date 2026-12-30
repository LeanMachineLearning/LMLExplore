/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Saturation.Basic
public import LMLExplore.Probability.ProductMeasure.Table
import LMLExplore.Analysis.SpecialFunctions.Pow.NNReal
import LMLExplore.EValues.BipolarRate.Design.Round

/-!
# The design saturation is a null for a round on a table of observations

Finitely many sources `a : α` produce observations in `𝓧`. A point is a pair `ω = (u, x)` of seeds
and of a table of observations, with the law `ProbabilityTheory.arrayLaw ρ ν` under the instance
`ν : α → Measure 𝓧`. A *round* reads a random shape `σ` of seeds and observations, determined by the
entries read, and has a payoff `V`, a function of these entries.

Let `S` be in the design saturation of a nonempty set `Λ` of instances of probability measures, with
`S a = (μ a).withDensity (g a)` for an instance `μ` of probability measures and measurable densities
`g a`. If the payoff of a round has expectation at most `1` under every instance of `Λ`, then the
payoff times the product of the densities `g a` over the observations that the round reads has
expectation at most `1` under `μ`. The components `S a` are not the laws of the sources of an
instance, since they may have mass less than `1`: the expectation of `V` under `S` is the integral
of `V` against this product of densities. The bound fails for `Λ = ∅`: every payoff then satisfies
the hypothesis, among them a constant greater than `1` for a round that reads no observation, and
the densities can be `g = 0`.

The design saturation is defined by the tables of the designs, which read a fixed number of
observations of each source. A round chooses adaptively which source to observe and when to stop.

## Main statements

* `ProbabilityTheory.lintegral_mul_tableProd_le_one_of_mem_designSaturation`: the case of a
  function of the seeds and of the table of a design.
* `ProbabilityTheory.lintegral_mul_tableProd_shape_le_one_of_mem_designSaturation`: the case of a
  round that reads at most `K` observations of each source.

## Implementation notes

Let `c` be the expectation of the payoff of a round times the product of the densities. The payoffs
and the products of `m` rounds, each restarted on the entries that the previous ones have not read,
are independent, hence `c ^ m` is the expectation of their product. The `m` rounds read at most
`m * K` observations of each source. For each of the `(m * K + 1) ^ |α|` possible vectors `n` of
numbers of observations, the bet `ProbabilityTheory.restartBet σ V m n` is a function of the seeds
and of the table of `n`, an e-variable, and at least half of the product of the payoffs when the `m`
rounds read the table of `n`. The case of the designs gives `c ^ m ≤ 2 * (m * K + 1) ^ |α|` for all
`m`, hence `c ≤ 1`.

The statements and proofs are adapted from
`EValuesResearch/Results/SingleLetterRate/StoppingTime.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the densities are those of the members of the saturation with respect to
the instance.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 6.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α 𝓤 𝓧 : Type*} [Fintype α] {m𝓤 : MeasurableSpace 𝓤} {m𝓧 : MeasurableSpace 𝓧}
  {Λ : Set (α → Measure 𝓧)} {g : α → 𝓧 → ℝ≥0∞}

/-- **The design saturation is a null for the tables of a design and the seeds.** Let `Λ` be a
nonempty set of instances of probability measures, `μ` an instance of probability measures and
`g a` measurable densities such that the family of the `(μ a).withDensity (g a)` is in the design
saturation of `Λ`. Let `Z` be a measurable function of the seeds and of the first `n a` observations
of each source `a`, with expectation at most `1` under the instances of `Λ`. The product of `Z` and
of the densities at these observations has expectation at most `1` under `μ`. -/
theorem lintegral_mul_tableProd_le_one_of_mem_designSaturation (ρ : Measure 𝓤)
    [IsProbabilityMeasure ρ] (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hΛne : Λ.Nonempty)
    (hg : ∀ a, Measurable (g a))
    (hS : (fun a ↦ (μ a).withDensity (g a)) ∈ designSaturation Λ) {n : α → ℕ}
    {Z : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} (hZ : Measurable Z)
    (hZn : ∀ ω ω' : (ℕ → 𝓤) × (ℕ → α → 𝓧), ω.1 = ω'.1 →
      (∀ a, ∀ i < n a, ω.2 i a = ω'.2 i a) → Z ω = Z ω')
    (h_null : ∀ ν ∈ Λ, ∫⁻ ω, Z ω ∂arrayLaw ρ ν ≤ 1) :
    ∫⁻ ω, Z ω * tableProd g n ω.2 ∂arrayLaw ρ μ ≤ 1 := by
  -- an empty space of tables carries only the zero measure
  rcases isEmpty_or_nonempty (ℕ → α → 𝓧) with hE | ⟨⟨x₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty (arrayLaw ρ μ), lintegral_zero_measure]
    exact zero_le
  have := (mem_designSaturation_iff.1 hS).1
  -- the mean `F` of `Z` over the seeds is an e-variable of the table of `n`
  have hF := isEVar_lintegral_arrayOfTable ρ hΛ x₀ hZ hZn h_null
  set F : ((Σ a, Fin (n a)) → 𝓧) → ℝ≥0∞ := fun y ↦
    ∫⁻ u, Z (u, arrayOfTable n x₀ y) ∂Measure.infinitePi fun _ : ℕ ↦ ρ
  calc ∫⁻ ω, Z ω * tableProd g n ω.2 ∂arrayLaw ρ μ
  _ = ∫⁻ y, (∏ p, g p.1 (y p)) * F y ∂designLaw μ n := by
    simp only [tableProd_eq_prod_tableOfArray]
    rw [lintegral_arrayLaw_eq_lintegral_designLaw ρ μ x₀ (by fun_prop) fun ω ω' h1 h2 ↦ ?_]
    · refine lintegral_congr fun y ↦ ?_
      simp only [tableOfArray_arrayOfTable]
      exact (lintegral_mul_const _ (hZ.comp (by fun_prop))).trans (mul_comm _ _)
    · have h : tableOfArray n ω.2 = tableOfArray n ω'.2 := by
        ext p
        simp only [tableOfArray_apply, h2 p.1 _ p.2.isLt]
      rw [hZn ω ω' h1 h2, h]
  _ = ∫⁻ y, F y ∂designLaw (fun a ↦ (μ a).withDensity (g a)) n := by
    rw [designLaw_withDensity μ hg,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF.measurable]
    simp only [Pi.mul_apply]
  _ ≤ 1 := mem_effectiveSet_iff.1
    (designLaw_mem_effectiveSet_of_mem_designSaturation hΛne hS n) F hF

variable {σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ)} {V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞}

/-- **The design saturation is a null for a round** [EVR26, Note 58, Proposition 5, for a bounded
stopping time]. Let `Λ` be a nonempty set of instances of probability measures, `μ` an instance of
probability measures and `g a` measurable densities such that the family of the
`(μ a).withDensity (g a)` is in the design saturation of `Λ`. Let `σ` be the measurable shape and
`V` the measurable payoff of a round, both determined by the entries below `σ`, with at most `K`
observations of each source. If the payoff has expectation at most `1` under the instances of `Λ`,
then the product of the payoff and of the densities at the observations that the round reads has
expectation at most `1` under `μ`. -/
theorem lintegral_mul_tableProd_shape_le_one_of_mem_designSaturation (ρ : Measure 𝓤)
    [IsProbabilityMeasure ρ] (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hΛne : Λ.Nonempty)
    (hg : ∀ a, Measurable (g a))
    (hS : (fun a ↦ (μ a).withDensity (g a)) ∈ designSaturation Λ)
    (hσm : Measurable σ) (hσ : DependsOnBelow σ σ) (hVm : Measurable V) (hV : DependsOnBelow σ V)
    {K : ℕ} (hσK : ∀ ω a, (σ ω).2 a ≤ K) (h_null : ∀ ν ∈ Λ, ∫⁻ ω, V ω ∂arrayLaw ρ ν ≤ 1) :
    ∫⁻ ω, V ω * tableProd g (σ ω).2 ω.2 ∂arrayLaw ρ μ ≤ 1 := by
  classical
  refine ENNReal.le_one_of_forall_pow_le_mul_pow (C := 2 * (K + 1) ^ Fintype.card α)
    (k := Fintype.card α) (by finiteness) fun m ↦ ?_
  -- the vectors of the numbers of observations that `m` rounds may read
  set I : Finset (α → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (m * K + 1) with hI
  have hbet (n : α → ℕ) : Measurable fun ω ↦ restartBet σ V m n ω * tableProd g n ω.2 :=
    (measurable_restartBet hσm hVm).mul ((measurable_tableProd hg n).comp measurable_snd)
  calc (∫⁻ ω, V ω * tableProd g (σ ω).2 ω.2 ∂arrayLaw ρ μ) ^ m
  _ = ∫⁻ ω, (∏ i ∈ Finset.range m, V (restartPoint σ i ω)) *
      tableProd g (restartShape σ m ω).2 ω.2 ∂arrayLaw ρ μ := by
    rw [← lintegral_prod_restartPoint_eq_pow ρ μ (V := fun ω ↦ V ω * tableProd g (σ ω).2 ω.2) hσm hσ
      (hVm.mul (measurable_tableProd_shape hg hσm))
      ((hV.prodMk (hσ.tableProd g)).comp fun p ↦ p.1 * p.2) m]
    simp only [Finset.prod_mul_distrib, prod_tableProd_restartPoint]
  _ ≤ ∫⁻ ω, ∑ n ∈ I, 2 * (restartBet σ V m n ω * tableProd g n ω.2) ∂arrayLaw ρ μ := by
    refine lintegral_mono fun ω ↦ ?_
    -- the term of the numbers of observations that the `m` rounds read
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
      (Fintype.mem_piFinset.2 fun a ↦ Finset.mem_range.2
        (Nat.lt_succ_of_le (restartShape_snd_le hσK m ω a))))
    rw [restartBet_of_le le_rfl, ← mul_assoc, mul_add, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    gcongr
    exact le_add_self
  _ ≤ ∑ n ∈ I, 2 := by
    rw [lintegral_finsetSum _ fun n _ ↦ (hbet n).const_mul 2]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [lintegral_const_mul _ (hbet n)]
    refine mul_le_of_le_one_right zero_le
      (lintegral_mul_tableProd_le_one_of_mem_designSaturation ρ μ hΛ hΛne hg hS
        (measurable_restartBet hσm hVm) (restartBet_congr hσ hV) fun ν hν ↦ ?_)
    have := hΛ ν hν
    exact lintegral_restartBet_le_one ρ ν hσm hσ hVm hV (h_null ν hν) m n
  _ = 2 * (m * K + 1) ^ Fintype.card α := by simp [hI, mul_comm]
  _ ≤ 2 * (K + 1) ^ Fintype.card α * (1 + m) ^ Fintype.card α := by
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact_mod_cast (by nlinarith : m * K + 1 ≤ (K + 1) * (1 + m))

end ProbabilityTheory
