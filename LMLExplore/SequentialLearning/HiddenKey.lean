/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.DivergenceDecomposition

import LMLExplore.Analysis.Real.Sqrt
import LMLExplore.SequentialLearning.Pinsker

/-!
# Finding a hidden key

Each action `a` of a stationary environment has a key `k a` in a finite type `ι`, for a measurable
map `k`. In the base environment, with feedback kernel `κ`, all keys look alike. For each key `i`,
the feedback kernel `κ' i` differs from `κ` only on the actions with key `i`, where the relative
entropy `KL(κ a ‖ κ' i a)` is at most `c`. An algorithm that does not know `i` cannot play the key
`i` often in all of these environments: if `N_i(n)` is the number of rounds before `n` whose action
has the key `i`, then

`∑ i, E_i[N_i(n)] ≤ n + n √(#ι n c / 2)`,

where `E_i` is the expectation in a run against `κ' i`. If `#ι ≥ 2`, `n ≥ 1` and `c ≤ C #ι / n` for
a constant `C < 1 / 2`, the average over `i` of the expected fraction `E_i[N_i(n)] / n` of the
rounds that play the key `i` is thus at most `1 / #ι + √(C / 2) < 1`. This is the averaging argument
behind minimax lower bounds whose hard instances hide one good option among many equivalent ones, as
the bandits of [ACFS02] and the episodic MDPs of [DMKV21].

Pinsker's inequality and the divergence decomposition bound the increase of `E[N_i(n)]` from the
base environment to the environment of `i` (`integral_pullCount_comp_le_add`). In the base
environment the numbers `E[N_i(n)]` add up to `n`, and the Cauchy–Schwarz inequality sums the
square roots.

## Main statements

* `Learning.IsAlgEnvSeq.integral_pullCount_comp_le_add`:
  `E_i[N_i(n)] ≤ E[N_i(n)] + n √(E[N_i(n)] c / 2)`.
* `Learning.IsAlgEnvSeq.sum_integral_pullCount_comp_le`: the bound on the sum over the keys.
* `Learning.IsAlgEnvSeq.exists_integral_pullCount_comp_le`: for a nonempty `ι`, some key `i` has
  `E_i[N_i(n)] ≤ n (1 / #ι + √(n c / (2 #ι)))`.

## References

* [ACFS02] P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The nonstochastic
  multiarmed bandit problem*, SIAM J. Comput. 32(1), 2002, proof of Theorem 5.1.
* [DMKV21] O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning
  in finite MDPs: minimax lower bounds revisited*, ALT 2021, arXiv:2010.03531, proof of Theorem 9.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Real LMLExplore

namespace Learning.IsAlgEnvSeq

variable {𝓐 𝓨 ι : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {mι : MeasurableSpace ι} [MeasurableSpace.CountablyGenerated 𝓨] [DecidableEq ι]
  [MeasurableSingletonClass ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}
  {alg : Algorithm Unit 𝓐 𝓨} {κ : Kernel 𝓐 𝓨} [IsMarkovKernel κ] {k : 𝓐 → ι} {c : ℝ}

/-- Let `k` be a measurable map from the actions to a type of keys, and let `c ≥ 0`. Run one
algorithm against two stationary environments with feedback kernels `κ` and `κ'`, which agree on the
actions whose key is not `i` and satisfy `KL(κ a ‖ κ' a) ≤ c` for every action `a` with key `i`.
Then the expected number `E'[N_i(n)]` of rounds before `n` whose action has key `i`, in the run
against `κ'`, is at most `E[N_i(n)] + n √(E[N_i(n)] c / 2)`, with the expectations `E` in the run
against `κ`. -/
theorem integral_pullCount_comp_le_add {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {O' : ℕ → Ω' → Unit} {A' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓨}
    {κ' : Kernel 𝓐 𝓨} [IsMarkovKernel κ'] (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (Environment.bandit κ') P') (hk : Measurable k) {i : ι}
    (hκ : ∀ a, k a ≠ i → κ a = κ' a) (hc0 : 0 ≤ c)
    (hc : ∀ a, k a = i → klDiv (κ a) (κ' a) ≤ ENNReal.ofReal c) (n : ℕ) :
    ∫ ω, (pullCount (fun t ω ↦ k (A' t ω)) i n ω : ℝ) ∂P' ≤
      ∫ ω, (pullCount (fun t ω ↦ k (A t ω)) i n ω : ℝ) ∂P +
        n * √((∫ ω, (pullCount (fun t ω ↦ k (A t ω)) i n ω : ℝ) ∂P) * c / 2) := by
  have hkA (t : ℕ) : Measurable fun ω ↦ k (A t ω) := hk.comp (h.measurable_action t)
  have hkA' (t : ℕ) : Measurable fun ω ↦ k (A' t ω) := hk.comp (h'.measurable_action t)
  have hs : MeasurableSet (k ⁻¹' {i}) := hk (measurableSet_singleton i)
  have hkl := h.klDiv_map_history_le_ofReal_integral_pullCount_comp_mul h' hk hκ hc n
  set N := ∫ ω, (pullCount (fun t ω ↦ k (A t ω)) i n ω : ℝ) ∂P with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  -- Pinsker's inequality for the indicators of the key `i` and of the other keys
  have hp := mul_one_sub_sqrt_klDiv_map_history_le_sum (c := 1)
    (f := (k ⁻¹' {i}).indicator 1) (g := (k ⁻¹' {i}ᶜ).indicator 1) (h.measurable_history n)
    (h'.measurable_history n) (measurable_one.indicator hs) (measurable_one.indicator hs.compl)
    (fun t ↦ (integrable_const (1 : ℝ)).indicator (h.measurable_action t hs))
    (fun t ↦ (integrable_const (1 : ℝ)).indicator (h'.measurable_action t hs.compl))
    (Set.indicator_nonneg fun _ _ ↦ zero_le_one) (Set.indicator_nonneg fun _ _ ↦ zero_le_one)
    zero_le_one (fun a ↦ by by_cases ha : k a = i <;> simp [ha])
    (hkl.trans_lt ENNReal.ofReal_lt_top).ne
  have hf (t : ℕ) : ∫ ω, (k ⁻¹' {i}).indicator (1 : 𝓐 → ℝ) (A t ω) ∂P =
      P.real ((fun ω ↦ k (A t ω)) ⁻¹' {i}) :=
    integral_indicator_one (h.measurable_action t hs)
  have hg (t : ℕ) : ∫ ω, (k ⁻¹' {i}ᶜ).indicator (1 : 𝓐 → ℝ) (A' t ω) ∂P' =
      P'.real ((fun ω ↦ k (A' t ω)) ⁻¹' {i}ᶜ) :=
    integral_indicator_one (h'.measurable_action t hs.compl)
  simp_rw [hf, hg] at hp
  rw [← integral_pullCount_eq_sum hkA, ← hN,
    sum_probReal_preimage_compl_eq_sub_integral_pullCount hkA', one_mul] at hp
  have hsqrt : √((klDiv (P.map (history O A Y n)) (P'.map (history O' A' Y' n))).toReal / 2) ≤
      √(N * c / 2) := by
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hkl
  have := mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- **Finding a hidden key.** Let `k` be a measurable map from the actions to a finite type `ι` of
keys, and let `c ≥ 0`. Let the feedback kernels `κ' i`, for a key `i`, agree with `κ` on the actions
whose key is not `i` and satisfy `KL(κ a ‖ κ' i a) ≤ c` for every action `a` with key `i`. Run one
algorithm against `κ` and against each `κ' i`. Then the expected numbers `E_i[N_i(n)]` of rounds
before `n` whose action has key `i`, in the run against `κ' i`, add up to at most
`n + n √(#ι n c / 2)`. -/
theorem sum_integral_pullCount_comp_le [Fintype ι] {Ω' : ι → Type*}
    {mΩ' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)}
    [∀ i, IsProbabilityMeasure (P' i)] {O' : ∀ i, ℕ → Ω' i → Unit} {A' : ∀ i, ℕ → Ω' i → 𝓐}
    {Y' : ∀ i, ℕ → Ω' i → 𝓨} {κ' : ι → Kernel 𝓐 𝓨} [∀ i, IsMarkovKernel (κ' i)]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (h' : ∀ i, IsAlgEnvSeq (O' i) (A' i) (Y' i) alg (Environment.bandit (κ' i)) (P' i))
    (hk : Measurable k) (hκ : ∀ i a, k a ≠ i → κ a = κ' i a) (hc0 : 0 ≤ c)
    (hc : ∀ i a, k a = i → klDiv (κ a) (κ' i a) ≤ ENNReal.ofReal c) (n : ℕ) :
    ∑ i, ∫ ω, (pullCount (fun t ω ↦ k (A' i t ω)) i n ω : ℝ) ∂(P' i) ≤
      n + n * √(Fintype.card ι * (n * c / 2)) := by
  have hsum := sum_integral_pullCount (P := P) (fun t ↦ hk.comp (h.measurable_action t)) n
  set N : ι → ℝ := fun i ↦ ∫ ω, (pullCount (fun t ω ↦ k (A t ω)) i n ω : ℝ) ∂P
  have hN0 (i : ι) : 0 ≤ N i := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hN : ∑ i, N i = n := hsum
  calc ∑ i, ∫ ω, (pullCount (fun t ω ↦ k (A' i t ω)) i n ω : ℝ) ∂(P' i)
      ≤ ∑ i, (N i + n * √(N i * c / 2)) :=
        sum_le_sum fun i _ ↦ h.integral_pullCount_comp_le_add (h' i) hk (hκ i) hc0 (hc i) n
    _ = n + n * ∑ i, √(N i * c / 2) := by rw [sum_add_distrib, hN, mul_sum]
    _ ≤ n + n * √(Fintype.card ι * (n * c / 2)) := by
        have hCS := Real.sum_sqrt_le_sqrt_card_mul_sum (s := univ) (g := fun i ↦ N i * c / 2)
          fun i _ ↦ by have := hN0 i; positivity
        rw [← sum_div, ← sum_mul, hN, card_univ] at hCS
        gcongr

/-- **Some hidden key is hard to find.** Under the assumptions of `sum_integral_pullCount_comp_le`
and for a nonempty type of keys, there is a key `i` whose expected number `E_i[N_i(n)]` of plays
before `n`, in the run against `κ' i`, is at most `n (1 / #ι + √(n c / (2 #ι)))`. -/
theorem exists_integral_pullCount_comp_le [Fintype ι] [Nonempty ι] {Ω' : ι → Type*}
    {mΩ' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)}
    [∀ i, IsProbabilityMeasure (P' i)] {O' : ∀ i, ℕ → Ω' i → Unit} {A' : ∀ i, ℕ → Ω' i → 𝓐}
    {Y' : ∀ i, ℕ → Ω' i → 𝓨} {κ' : ι → Kernel 𝓐 𝓨} [∀ i, IsMarkovKernel (κ' i)]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit κ) P)
    (h' : ∀ i, IsAlgEnvSeq (O' i) (A' i) (Y' i) alg (Environment.bandit (κ' i)) (P' i))
    (hk : Measurable k) (hκ : ∀ i a, k a ≠ i → κ a = κ' i a) (hc0 : 0 ≤ c)
    (hc : ∀ i a, k a = i → klDiv (κ a) (κ' i a) ≤ ENNReal.ofReal c) (n : ℕ) :
    ∃ i, ∫ ω, (pullCount (fun t ω ↦ k (A' i t ω)) i n ω : ℝ) ∂(P' i) ≤
      n * (1 / Fintype.card ι + √(n * c / (2 * Fintype.card ι))) := by
  set m := (Fintype.card ι : ℝ) with hm_def
  have hm : 0 < m := Nat.cast_pos.2 Fintype.card_pos
  have hsqrt : √(m * (n * c / 2)) = m * √(n * c / (2 * m)) := by
    rw [show m * (n * c / 2) = m ^ 2 * (n * c / (2 * m)) by field_simp,
      Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  have hsum : (n + n * √(m * (n * c / 2)) : ℝ) =
      ∑ _i : ι, n * (1 / m + √(n * c / (2 * m))) := by
    rw [hsqrt, sum_const, card_univ, nsmul_eq_mul, ← hm_def]
    field_simp
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le univ_nonempty
    ((h.sum_integral_pullCount_comp_le h' hk hκ hc0 hc n).trans_eq hsum)
  exact ⟨i, hi⟩

end Learning.IsAlgEnvSeq
