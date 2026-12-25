/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Round

/-!
# Bets on the tables of a design, from a round on a table of observations

A *round* on a table of observations is a random shape `σ` and a payoff `V`, both determined by the
entries read (`LMLExplore.EValues.BipolarRate.Design.Round`): what an algorithm that chooses
adaptively which source to observe reads before it stops, and a function of what it has read. The
bet `ProbabilityTheory.restartBet σ V m n` on `m` rounds restarted within the table of a design `n`
is a function of the seeds of the algorithm and of this table. Its mean over the seeds, of law `ρ`,
is a function `ProbabilityTheory.restartTableBet ρ σ V m n x₀` of the table alone, which does not
depend on the laws of the sources: a bet on the observations of a fixed design. The bet on restarted
rounds is the one of the proof of the Wald inequality with a design [DS26, Theorem 6.3].

* **Validity.** If the payoff has expectation at most `1` under an instance `ν`, so has this bet
  under the law `designLaw ν n` of the table of `n`. If the payoff is an e-variable for a set of
  instances, so is the bet, for the laws of the table of `n` at these instances.
* **Growth.** Let the round read at most `K` observations of each source, with a payoff
  `V ≥ δ > 0`. If the design `n` observes each source a little more than `m` times as much as the
  round does in expectation under `μ`, then the expected logarithm of the bet under `designLaw μ n`
  is at least `m` times that of `V`, truncated at any level, minus a constant that does not depend
  on `m`. So if the expected logarithm of `V` exceeds `t` times the expected number of observations
  of the round, some bet on the table of a design exceeds `t` per observation.

For a payoff in `[δ, B]` with `B < ∞`, the bet on the table takes its values in
`[1/2, 1/2 + B ^ m / 2]`, so that its logarithm is bounded.

Throughout, there are finitely many sources, the laws of the sources and of the seeds are
probability measures, and the shape `σ` and the payoff `V` of a round are measurable and determined
by the entries that the round reads.

## Main definitions

* `ProbabilityTheory.restartTableBet ρ σ V m n x₀`: the mean, over the seeds of law `ρ`, of the bet
  on `m` rounds restarted within the table of the design `n`, as a function of this table.

## Main statements

* `ProbabilityTheory.restartTableBet_congr`: the bet on the table does not depend on the array `x₀`
  that completes the table.
* `ProbabilityTheory.lintegral_restartTableBet_le_one` and
  `ProbabilityTheory.isEVar_restartTableBet`: the bet on the table is an e-variable if the payoff of
  the round is.
* `ProbabilityTheory.eintegral_log_restartBet_le_eintegral_log_restartTableBet`: its expected
  logarithm is at least that of the bet on the seeds and the table.
* `ProbabilityTheory.mul_sub_le_eintegral_log_restartTableBet`: its expected logarithm is at least
  `m` times that of the payoff of the round, truncated, minus a constant that does not depend on
  `m`.
* `ProbabilityTheory.exists_mul_lt_eintegral_log_restartTableBet`: if the expected logarithm of the
  payoff, truncated, exceeds `t` times the expected number of observations of the round, then for
  some `m` and some design `n ≠ 0`, that of the bet on the table exceeds `t` times the number
  `∑ a, n a` of observations.

## Implementation notes

The definition and the proofs are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/RoundTableBet.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the real logarithm of the bet is defined,
for a bounded payoff.

The rounds of an identification algorithm stopped at a bounded time give in this way the experts of
`LMLExplore.Identification.Task.Expert.OfAlgorithm`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory
open ENNReal (truncLog)
open scoped ENNReal

namespace ProbabilityTheory

variable {α 𝓤 𝓧 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓧 : MeasurableSpace 𝓧}
  {σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ)}
  {V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞} {m : ℕ} {n : α → ℕ} {x₀ : ℕ → α → 𝓧}

/-! ### The bet on a table -/

/-- The bet on `m` rounds restarted within the table of the design `n`, as a function of this table:
the mean of `restartBet σ V m n` over the seeds, which are independent with law `ρ`. The array `x₀`
completes the table; if the shape `σ` and the payoff `V` are determined by the entries that the
round reads, the bet does not depend on it (`ProbabilityTheory.restartTableBet_congr`). -/
noncomputable def restartTableBet (ρ : Measure 𝓤) (σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ))
    (V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞) (m : ℕ) (n : α → ℕ) (x₀ : ℕ → α → 𝓧)
    (y : (Σ a, Fin (n a)) → 𝓧) : ℝ≥0∞ :=
  ∫⁻ u, restartBet σ V m n (u, arrayOfTable n x₀ y) ∂Measure.infinitePi fun _ : ℕ ↦ ρ

/-- The definition of the bet on the table of a design. -/
lemma restartTableBet_def (ρ : Measure 𝓤) (σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ))
    (V : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞) (m : ℕ) (n : α → ℕ) (x₀ : ℕ → α → 𝓧)
    (y : (Σ a, Fin (n a)) → 𝓧) :
    restartTableBet ρ σ V m n x₀ y =
      ∫⁻ u, restartBet σ V m n (u, arrayOfTable n x₀ y) ∂Measure.infinitePi fun _ : ℕ ↦ ρ :=
  (rfl)

/-- If the shape and the payoff of a round are determined by the entries that it reads, the bet on
the table of a design does not depend on the array that completes the table. -/
lemma restartTableBet_congr (ρ : Measure 𝓤) (hσ : DependsOnBelow σ σ) (hV : DependsOnBelow σ V)
    (x₀ x₀' : ℕ → α → 𝓧) (y : (Σ a, Fin (n a)) → 𝓧) :
    restartTableBet ρ σ V m n x₀ y = restartTableBet ρ σ V m n x₀' y := by
  simp_rw [restartTableBet_def]
  exact lintegral_congr fun u ↦ restartBet_congr hσ hV _ _ rfl fun a i hi ↦ by simp [hi]

/-- If the shape and the payoff of a round are determined by the entries that it reads, the bet on
the table of the design `n` read in the infinite table `x` is the mean over the seeds of the bet on
the restarted rounds at `x`. -/
lemma restartTableBet_tableOfArray (ρ : Measure 𝓤) (hσ : DependsOnBelow σ σ)
    (hV : DependsOnBelow σ V) (x₀ x : ℕ → α → 𝓧) :
    restartTableBet ρ σ V m n x₀ (tableOfArray n x) =
      ∫⁻ u, restartBet σ V m n (u, x) ∂Measure.infinitePi fun _ : ℕ ↦ ρ := by
  rw [restartTableBet_def]
  exact lintegral_congr fun u ↦
    apply_arrayOfTable_tableOfArray (restartBet_congr hσ hV) x₀ (u, x)

variable {ρ : Measure 𝓤} [IsProbabilityMeasure ρ]

/-- The bet on the table of a design is measurable. -/
@[fun_prop]
lemma measurable_restartTableBet [Finite α] (hσm : Measurable σ) (hVm : Measurable V) :
    Measurable (restartTableBet ρ σ V m n x₀) := by
  simp_rw [funext (restartTableBet_def ρ σ V m n x₀)]
  exact (measurable_restartBet hσm hVm).lintegral_prodMk_arrayOfTable _ n x₀

/-- The bet on the table of a design is at least `1 / 2`. -/
lemma inv_two_le_restartTableBet (y : (Σ a, Fin (n a)) → 𝓧) :
    2⁻¹ ≤ restartTableBet ρ σ V m n x₀ y := by
  calc (2⁻¹ : ℝ≥0∞) = ∫⁻ _, 2⁻¹ ∂Measure.infinitePi fun _ : ℕ ↦ ρ := by simp
  _ ≤ restartTableBet ρ σ V m n x₀ y := by
    rw [restartTableBet_def]
    exact lintegral_mono fun u ↦ inv_two_le_restartBet _

/-- If the payoff is at most `B`, the bet on `m` restarted rounds, as a function of the table of a
design, is at most `1 / 2 + B ^ m / 2`. -/
lemma restartTableBet_le {B : ℝ≥0∞} (hVB : ∀ ω, V ω ≤ B) (y : (Σ a, Fin (n a)) → 𝓧) :
    restartTableBet ρ σ V m n x₀ y ≤ 2⁻¹ + 2⁻¹ * B ^ m := by
  calc restartTableBet ρ σ V m n x₀ y
  _ ≤ ∫⁻ _, 2⁻¹ + 2⁻¹ * B ^ m ∂Measure.infinitePi fun _ : ℕ ↦ ρ := by
    rw [restartTableBet_def]
    exact lintegral_mono fun u ↦ restartBet_le hVB _
  _ = 2⁻¹ + 2⁻¹ * B ^ m := by simp

/-! ### Validity -/

section Validity

variable [Fintype α]

/-- **The bet on the table of a design is an e-variable**, for one instance. If the payoff of a
round has expectation at most `1` under the instance `ν`, so has the bet on `m` restarted rounds
under the law of the table of the design `n`. -/
theorem lintegral_restartTableBet_le_one (ρ : Measure 𝓤) [IsProbabilityMeasure ρ]
    (ν : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (ν a)] (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) (hV : DependsOnBelow σ V)
    (h_null : ∫⁻ ω, V ω ∂arrayLaw ρ ν ≤ 1) (m : ℕ) (n : α → ℕ) (x₀ : ℕ → α → 𝓧) :
    ∫⁻ y, restartTableBet ρ σ V m n x₀ y ∂designLaw ν n ≤ 1 := by
  simp_rw [restartTableBet_def]
  rw [← lintegral_arrayLaw_eq_lintegral_designLaw ρ ν x₀ (measurable_restartBet hσm hVm)
    (restartBet_congr hσ hV)]
  exact lintegral_restartBet_le_one ρ ν hσm hσ hVm hV h_null m n

/-- **The bet on the table of a design is an e-variable.** If the payoff of a round has expectation
at most `1` under every instance of `Λ`, then the bet on `m` restarted rounds is an e-variable for
the laws of the table of the design `n` at the instances of `Λ`. -/
theorem isEVar_restartTableBet (ρ : Measure 𝓤) [IsProbabilityMeasure ρ] {Λ : Set (α → Measure 𝓧)}
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) (hV : DependsOnBelow σ V)
    (h_null : ∀ ν ∈ Λ, ∫⁻ ω, V ω ∂arrayLaw ρ ν ≤ 1) (m : ℕ) (n : α → ℕ) (x₀ : ℕ → α → 𝓧) :
    IsEVar (restartTableBet ρ σ V m n x₀) ((fun ν ↦ designLaw ν n) '' Λ) := by
  refine ⟨measurable_restartTableBet hσm hVm, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have := hΛ ν hν
  exact lintegral_restartTableBet_le_one ρ ν hσm hσ hVm hV (h_null ν hν) m n x₀

end Validity

/-! ### Growth -/

section Growth

variable [Fintype α] (ρ : Measure 𝓤) [IsProbabilityMeasure ρ] (μ : α → Measure 𝓧)
  [∀ a, IsProbabilityMeasure (μ a)]

/-- The expected logarithm of the bet on `m` restarted rounds, a function of the seeds and of the
table, is at most that of its mean over the seeds, a function of the table of the design `n`. -/
theorem eintegral_log_restartBet_le_eintegral_log_restartTableBet (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) (hV : DependsOnBelow σ V) (m : ℕ) (n : α → ℕ)
    (x₀ : ℕ → α → 𝓧) :
    ∫ᵉ ω, ENNReal.log (restartBet σ V m n ω) ∂arrayLaw ρ μ ≤
      ∫ᵉ y, ENNReal.log (restartTableBet ρ σ V m n x₀ y) ∂designLaw μ n := by
  simp_rw [restartTableBet_def]
  exact eintegral_log_le_eintegral_log_lintegral_arrayOfTable ρ μ x₀
    (measurable_restartBet hσm hVm) (restartBet_congr hσ hV)

/-- **The growth of the bet on the table of a design.** Let a round read at most `K` observations of
each source, and `x a` of the source `a` in expectation under the instance `μ`, with a payoff
`V ≥ δ > 0`. Let the design `n` have `n a ≥ m (x a + ε)` for every source with `x a ≠ 0`, with
`ε > 0`. Then the expected logarithm of the bet on `m` restarted rounds, under the law of the table
of `n`, is at least `m` times the expected logarithm of `V`, truncated at `c`, minus the constant
`log 2 + max |log δ| |c| * (|α| K² / ε²)`, which does not depend on `m`. -/
theorem mul_sub_le_eintegral_log_restartTableBet (hσm : Measurable σ) (hσ : DependsOnBelow σ σ)
    (hVm : Measurable V) (hV : DependsOnBelow σ V) {K : ℕ} (hσK : ∀ ω a, (σ ω).2 a ≤ K) {δ : ℝ}
    (hδ : 0 < δ) (hVδ : ∀ ω, ENNReal.ofReal δ ≤ V ω) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hn : ∀ a, ∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ ≠ 0 →
      m * (∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ + ε) ≤ n a) (x₀ : ℕ → α → 𝓧) :
    ((m * ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ - (Real.log 2 + max |Real.log δ| |c| *
        (Fintype.card α * (K : ℝ) ^ 2 / ε ^ 2)) : ℝ) : EReal) ≤
      ∫ᵉ y, ENNReal.log (restartTableBet ρ σ V m n x₀ y) ∂designLaw μ n :=
  (mul_sub_le_eintegral_log_restartBet ρ μ hσm hσ hVm hσK hδ hVδ c hε hn).trans
    (eintegral_log_restartBet_le_eintegral_log_restartTableBet ρ μ hσm hσ hVm hV m n x₀)

/-- **Bets on fixed designs do as well as a round.** Let there be at least one source, and let a
round read at most `K` observations of each source, with a payoff `V ≥ δ > 0`. If the expected
logarithm of `V` under the instance `μ`, truncated at `c`, is greater than `t` times the expected
number of observations of the round, then for some `m` and some design `n ≠ 0`, the expected
logarithm of the bet on `m` restarted rounds, under the law of the table of `n`, is greater than `t`
times the number of observations of `n`. -/
theorem exists_mul_lt_eintegral_log_restartTableBet [Nonempty α] (hσm : Measurable σ)
    (hσ : DependsOnBelow σ σ) (hVm : Measurable V) (hV : DependsOnBelow σ V) {K : ℕ}
    (hσK : ∀ ω a, (σ ω).2 a ≤ K) {δ : ℝ} (hδ : 0 < δ) (hVδ : ∀ ω, ENNReal.ofReal δ ≤ V ω) (c : ℝ)
    {t : ℝ}
    (ht : t * ∑ a, ∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ < ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ)
    (x₀ : ℕ → α → 𝓧) :
    ∃ (m : ℕ) (n : α → ℕ), n ≠ 0 ∧ ((t * (∑ a, n a : ℕ) : ℝ) : EReal) <
      ∫ᵉ y, ENNReal.log (restartTableBet ρ σ V m n x₀ y) ∂designLaw μ n := by
  set x : α → ℝ := fun a ↦ ∫ ω, ((σ ω).2 a : ℝ) ∂arrayLaw ρ μ
  set L := ∫ ω, truncLog c (V ω) ∂arrayLaw ρ μ
  set N : ℝ := (Fintype.card α : ℝ)
  set Δ := L - t * ∑ a, x a with hΔ_def
  have hΔ : 0 < Δ := sub_pos.2 ht
  -- the margin `ε` of the design: `|t| ε N ≤ Δ / 2`
  set ε : ℝ := Δ / (2 * (|t| * N + 1))
  have hε : 0 < ε := by positivity
  have htε : |t| * ε * N ≤ Δ / 2 := by
    have h : ε * (2 * (|t| * N + 1)) = Δ := div_mul_cancel₀ _ (by positivity)
    linarith
  -- a number `m` of rounds for which `m Δ / 2` exceeds the constants
  set C := Real.log 2 + max |Real.log δ| |c| * (N * (K : ℝ) ^ 2 / ε ^ 2)
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg one_le_two) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (C + |t| * N) / Δ)
  have hmr : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  rw [div_lt_iff₀ hΔ] at hm
  -- the design `⌈m (x + ε)⌉`
  have hx (a : α) : 0 ≤ x a := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hn := abs_sum_ceil_mul_add_sub_le hx m hε.le
  refine ⟨m, _, ceil_mul_add_ne_zero (hx (Classical.arbitrary α)) (Nat.cast_pos.1 hmr).ne' hε,
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_)
    (mul_sub_le_eintegral_log_restartTableBet ρ μ hσm hσ hVm hV hσK hδ hVδ c hε
      (fun a _ ↦ Nat.le_ceil _) x₀)⟩
  -- its number of observations `S` has `t S ≤ t m ∑ a, x a + |t| (m ε + 1) N`
  set S : ℝ := ((∑ a, ⌈(m : ℝ) * (x a + ε)⌉₊ : ℕ) : ℝ)
  have h1 : t * (S - m * ∑ a, x a) ≤ |t| * ((m * ε + 1) * N) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr))
  have h2 : m * (|t| * ε * N) ≤ m * (Δ / 2) := by gcongr
  have h3 : m * Δ = m * L - m * (t * ∑ a, x a) := by rw [hΔ_def]; ring
  linarith

end Growth

end ProbabilityTheory
