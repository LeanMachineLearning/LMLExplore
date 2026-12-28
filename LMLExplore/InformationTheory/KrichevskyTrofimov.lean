/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import LMLExplore.InformationTheory.MethodOfTypes
public import LMLExplore.MeasureTheory.Measure.Weighted
public import LMLExplore.Probability.Distributions.Beta
public import LMLExplore.Analysis.SpecialFunctions.Log.NegMulLog
public import LMLExplore.Probability.Distributions.Dirichlet
import LMLExplore.Analysis.MeanInequalities
import LMLExplore.Analysis.SpecialFunctions.Gamma.Inequalities
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.InformationTheory.Laplace.Mixture
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.Real
import LMLExplore.SequentialLearning.FiniteActions
import Mathlib.Probability.Independence.InfinitePi

/-!
# The Krichevsky–Trofimov mixture

The *Krichevsky–Trofimov distribution* [KT81] on `{0, 1} ^ n` mixes the likelihoods
`p_u(x) = u ^ k (1 - u) ^ m` of the Bernoulli laws, where `k` and `m` are the numbers of ones and
zeros of `x`, over the arcsine law `Beta(1/2, 1/2)` of the mean `u`:
`kt(x) = ∫ u ^ k (1 - u) ^ m d Beta(1/2, 1/2)(u)`. It is a universal distribution: it approximates
every Bernoulli likelihood within a factor `√(π (n + 1/2))`, and within a factor `2 √n` for `n ≥ 1`
[GK16, Lemma 11], uniformly in the sequence `x`.
In the form of log-likelihood ratios, `n d(k / n, p) ≤ log (2 √n kt(k, m) / (p ^ k (1 - p) ^ m))`
for every `p ∈ (0, 1)`, where `d` is the binary relative entropy: this is what turns the mixture of
the likelihood ratios of the Bernoulli laws into a deviation inequality for the empirical mean of
Bernoulli observations, and the informational threshold of the GLRT for Bernoulli arms
[GK16, Theorem 10].

On a finite alphabet of `m` letters, the arcsine law is replaced by the Dirichlet law with all
parameters `1/2`: a word with `k a` occurrences of each letter `a` has the probability
`KT(k) = ∫ ∏ a, u a ^ k a d Dir(1/2, …, 1/2)(u)`. It is the product of the probabilities
`(j + 1/2) / (i + m/2)` of the successive letters, where `i` is the number of previous letters and
`j` the number of those equal to the new one, and it is at most the maximum likelihood
`∏ a, (k a / n) ^ k a` of the word, of length `n`, and at least this maximum likelihood divided by
`√π Γ(n + m/2) / (Γ(m/2) Γ(n + 1/2))`, which grows like `n ^ ((m - 1)/2)`. The logarithm of this
factor is the *regret* of the mixture, attained by the words with one letter only. In particular the
mixture and the maximum likelihood have the same exponential growth rate.

These are the probabilities of the words `z : κ → α` under one probability measure for each finite
type `κ` of positions: the law of the words whose letters are drawn independently from a law `u`,
which itself has the Dirichlet law. The letters read at some of the positions of such a word have
the law of the words on these positions.

## Main definitions

* `LMLExplore.krichevskyTrofimovMixture`: the Krichevsky–Trofimov mixture on a finite alphabet, as a
  function of the counts of the letters.
* `LMLExplore.krichevskyTrofimovRegret m n`: the regret of the mixture on `m` letters for the words
  of length `n`, `log (√π Γ(n + m/2) / (Γ(m/2) Γ(n + 1/2)))`.
* `LMLExplore.krichevskyTrofimovMeasure κ α`: the Krichevsky–Trofimov law of the words `κ → α`.

## Main statements

* `LMLExplore.krichevskyTrofimovMixture_eq_Gamma`, `LMLExplore.krichevskyTrofimovMixture_eq_prod`:
  the mixture in closed form, the second one on a nonempty alphabet.
* `LMLExplore.krichevskyTrofimovMixture_le`,
  `LMLExplore.prod_div_pow_le_mul_krichevskyTrofimovMixture`: it is at most the maximum likelihood,
  and at least the maximum likelihood divided by `√π Γ(n + m/2) / (Γ(m/2) Γ(n + 1/2))`.
* `LMLExplore.prod_range_typeCount_add_half_div`: it is the likelihood of the sequential predictor
  that gives a letter seen `j` times among the first `i` ones the probability
  `(j + 1/2) / (i + m/2)`.
* `LMLExplore.log_prod_div_krichevskyTrofimovMixture_mem_Icc`,
  `LMLExplore.log_prod_div_krichevskyTrofimovMixture_single`: the logarithm of the ratio of the
  maximum likelihood to the mixture is between `0` and the regret, which the words with one letter
  only attain [KT81; EVR26, Note 71].
* `LMLExplore.krichevskyTrofimovRegret_le`: on `m ≥ 1` letters, the regret is at most
  `((m - 1)/2) log (n + m/2) + log 2` [KT81; EVR26, Note 71].
* `LMLExplore.tendsto_log_krichevskyTrofimovMixture_div`: its exponential growth rate along counts
  whose frequencies converge.
* `LMLExplore.measureReal_krichevskyTrofimovMeasure_singleton`,
  `LMLExplore.sum_krichevskyTrofimovMixture_typeCount`: a word `z` has the probability
  `KT(typeCount z)` under the Krichevsky–Trofimov law, and on a nonempty alphabet these
  probabilities have sum one.
* `LMLExplore.map_krichevskyTrofimovMeasure_of_injective`: the letters at the positions `e i`, for
  an injective `e`, have the Krichevsky–Trofimov law.
* `LMLExplore.krichevskyTrofimovMixture_fin_two`: on two letters, the mixture is `kt`.
* `LMLExplore.pow_mul_one_sub_pow_le_sqrt_mul_integral_betaMeasure`: for every `u ∈ [0, 1]`,
  `u ^ k (1 - u) ^ m ≤ √(π (n + 1/2)) kt(k, m)`, for every `n = k + m`.
* `LMLExplore.div_pow_mul_div_pow_le_two_mul_sqrt_mul_integral_betaMeasure`: the maximum
  likelihood `(k / n) ^ k (m / n) ^ m` is at most `2 √n kt(k, m)`, for `n ≥ 1` [GK16, Lemma 11].
* `LMLExplore.pow_mul_one_sub_pow_le_two_mul_sqrt_mul_integral_betaMeasure`: for every
  `u ∈ [0, 1]`, `u ^ k (1 - u) ^ m ≤ 2 √n kt(k, m)`, for `n ≥ 1` [GK16, Lemma 11].
* `LMLExplore.mul_klBerReal_div_le_log_two_mul_sqrt_mul_integral_betaMeasure_div`: the bound in the
  form `n d(k / n, p) ≤ log (2 √n kt(k, m) / (p ^ k (1 - p) ^ m))` of a log-likelihood ratio, for
  `n ≥ 1` and `p ∈ (0, 1)`.

## Implementation notes

The bound for a finite alphabet is the vertex lemma for the Gamma function
(`Real.prod_div_pow_le_sqrt_pi_div_Gamma_mul_prod_Gamma_add_half_div`) in terms of the mixture. On
two letters its factor is `√π Γ(n + 1) / Γ(n + 1/2)`, the ratio of the maximum likelihood to `kt`
for the words with one letter only, and the factors `√(π (n + 1/2))` and `2 √n` are upper bounds of
it: the first one is equivalent to it as `n` tends to infinity, so the constant `√π` is sharp, and
the second one is equal to it for `n = 1`. The proof of the bound with `2 √n` in [WST95, Appendix]
is an induction on `n` instead.

The bounds with the factor `2 √n` are adapted from `InformationTheory/KrichevskyTrofimov.lean` of
the formalization in RemyDegenne/Garivier2016Optimal (commit 53ac67e4, directory `ForLMLExplore/`).
The sum over the words and the bound with the constant `√π` are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KrichevskyTrofimovWords.lean` and
`EValuesResearch/ForLMLExplore/InformationTheory/KrichevskyTrofimovBinary.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and the regret from
`EValuesResearch/Results/ExplicitEProcesses/Basic.lean` in the same project at the same commit.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589v2.
* [KT81] R. Krichevsky and V. Trofimov, *The performance of universal encoding*, IEEE Trans.
  Inform. Theory 27 (1981).
* [WST95] F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The context-tree weighting
  method: basic properties*, IEEE Trans. Inform. Theory 41 (1995).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set Filter Topology

namespace LMLExplore

/-! ### Finite alphabets -/

section FiniteAlphabet

variable {α : Type*} [Fintype α]

/-- The **Krichevsky–Trofimov mixture on a finite alphabet** `α`: the probability
`∫ ∏ a, u a ^ k a d Dir(1/2, …, 1/2)(u)` of a word with `k a` occurrences of each letter `a`, when
its letters are drawn independently from a law `u` which itself has the Dirichlet law with all
parameters `1/2`. -/
noncomputable def krichevskyTrofimovMixture (k : α → ℕ) : ℝ :=
  ∫ u, ∏ a, u a ^ k a ∂dirichletMeasurePi fun _ : α ↦ 1 / 2

lemma krichevskyTrofimovMixture_def (k : α → ℕ) :
    krichevskyTrofimovMixture k = ∫ u, ∏ a, u a ^ k a ∂dirichletMeasurePi fun _ : α ↦ 1 / 2 :=
  (rfl)

/-- The Krichevsky–Trofimov probability of a word in terms of the Gamma function: with `m` the
number of letters and `n` the length of the word,
`Γ(m / 2) / Γ(m / 2 + n) * ∏ a, Γ(1 / 2 + k a) / Γ(1 / 2)`. -/
theorem krichevskyTrofimovMixture_eq_Gamma (k : α → ℕ) :
    krichevskyTrofimovMixture k =
      Gamma (Fintype.card α / 2) / Gamma (Fintype.card α / 2 + (∑ a, k a : ℕ)) *
        ∏ a, Gamma (1 / 2 + k a) / Gamma (1 / 2) := by
  rw [krichevskyTrofimovMixture_def,
    integral_prod_pow_dirichletMeasurePi (fun _ ↦ one_half_pos) k]
  simp [div_eq_mul_inv]

/-- The Krichevsky–Trofimov probability of a word over a nonempty alphabet is the product of the
probabilities `(j + 1 / 2) / (i + m / 2)` of its successive letters, where `m` is the number of
letters of the alphabet, `i` the number of previous letters and `j` the number of those equal to the
new one. -/
theorem krichevskyTrofimovMixture_eq_prod [Nonempty α] (k : α → ℕ) :
    krichevskyTrofimovMixture k = (∏ a, ∏ j ∈ Finset.range (k a), ((j : ℝ) + 1 / 2)) /
      ∏ i ∈ Finset.range (∑ a, k a), ((i : ℝ) + Fintype.card α / 2) := by
  rw [krichevskyTrofimovMixture_def,
    integral_prod_pow_dirichletMeasurePi_eq_prod fun _ ↦ one_half_pos]
  simp [add_comm, div_eq_mul_inv]

/-- The Krichevsky–Trofimov probability of the empty word over a nonempty alphabet is `1`. -/
@[simp]
lemma krichevskyTrofimovMixture_zero [Nonempty α] :
    krichevskyTrofimovMixture (0 : α → ℕ) = 1 := by
  simp [krichevskyTrofimovMixture_eq_prod]

/-- The Krichevsky–Trofimov probability of a word over a nonempty alphabet is positive. -/
lemma krichevskyTrofimovMixture_pos [Nonempty α] (k : α → ℕ) :
    0 < krichevskyTrofimovMixture k := by
  rw [krichevskyTrofimovMixture_eq_prod]
  positivity

/-- **The Krichevsky–Trofimov rule** [KT81]: over an alphabet of `m` letters, adding a letter `a` to
a word of length `n` with `k a` occurrences of `a` multiplies its Krichevsky–Trofimov probability by
`(k a + 1 / 2) / (n + m / 2)`. -/
theorem krichevskyTrofimovMixture_add_single [DecidableEq α] (k : α → ℕ) (a : α) :
    krichevskyTrofimovMixture (k + Pi.single a 1) =
      krichevskyTrofimovMixture k * ((k a + 1 / 2) / ((∑ b, k b : ℕ) + Fintype.card α / 2)) := by
  have : Nonempty α := ⟨a⟩
  have hsum : ∑ b, (k + Pi.single a 1 : α → ℕ) b = ∑ b, k b + 1 := by
    simp [Finset.sum_add_distrib]
  have hprod : ∏ b, ∏ j ∈ Finset.range ((k + Pi.single a 1 : α → ℕ) b), ((j : ℝ) + 1 / 2) =
      (∏ b, ∏ j ∈ Finset.range (k b), ((j : ℝ) + 1 / 2)) * (k a + 1 / 2) := by
    rw [← Fintype.prod_ite_eq' a fun b ↦ (k b : ℝ) + 1 / 2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases hb : b = a
    · simp [hb, Finset.prod_range_succ]
    · simp [hb]
  rw [krichevskyTrofimovMixture_eq_prod, krichevskyTrofimovMixture_eq_prod, hsum, hprod,
    Finset.prod_range_succ, mul_div_mul_comm]

/-- **The Krichevsky–Trofimov probability of a word is the likelihood of a sequential predictor**:
over an alphabet of `m` letters, it is the product, over the letters `z t` of the word
`z 0, …, z (n - 1)`, of the predictions `(N_t + 1 / 2) / (t + m / 2)`, where `N_t` is the number of
occurrences of `z t` among the previous letters `z 0, …, z (t - 1)`. -/
theorem prod_range_typeCount_add_half_div [DecidableEq α] (z : ℕ → α) (n : ℕ) :
    ∏ t ∈ Finset.range n, ((typeCount (fun i : Fin t ↦ z i) (z t) : ℝ) + 1 / 2) /
        (t + Fintype.card α / 2) =
      krichevskyTrofimovMixture (typeCount fun i : Fin n ↦ z i) := by
  have : Nonempty α := ⟨z 0⟩
  -- the counts of the letters are the counts of the actions `z 0, z 1, …`
  have hcount (t : ℕ) (a : α) : typeCount (fun i : Fin t ↦ z i) a =
      Learning.pullCount (fun s (y : ℕ → α) ↦ y s) a t z :=
    typeCount_eq_pullCount (ξ := fun s (y : ℕ → α) ↦ y s) t z a
  rw [krichevskyTrofimovMixture_eq_prod, sum_typeCount, Fintype.card_fin, Finset.prod_div_distrib]
  simp_rw [hcount]
  congr 1
  exact prod_comp_pullCount (A := fun s (y : ℕ → α) ↦ y s) (fun j ↦ (j : ℝ) + 1 / 2) n z

/-- The Krichevsky–Trofimov probability of a word is at most its maximum likelihood
`∏ a, (k a / n) ^ k a`, where `n` is the length of the word. -/
theorem krichevskyTrofimovMixture_le (k : α → ℕ) :
    krichevskyTrofimovMixture k ≤ ∏ a, ((k a : ℝ) / (∑ b, k b : ℕ)) ^ k a := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [krichevskyTrofimovMixture_eq_Gamma]
  have := isProbabilityMeasure_dirichletMeasurePi (ι := α) (a := fun _ ↦ 1 / 2)
    fun _ ↦ one_half_pos
  rw [krichevskyTrofimovMixture_def]
  refine (integral_mono_of_nonneg ?_
    (integrable_const (∏ a, ((k a : ℝ) / (∑ b, k b : ℕ)) ^ k a)) ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  · filter_upwards [ae_mem_simplex_dirichletMeasurePi _] with u hu
    rw [mem_simplex_iff] at hu
    exact Finset.prod_nonneg fun a _ ↦ pow_nonneg (hu.1 a) _
  · filter_upwards [ae_mem_simplex_dirichletMeasurePi _] with u hu
    rw [mem_simplex_iff] at hu
    simpa [Nat.cast_sum] using Real.prod_rpow_le_prod_div_sum_rpow Finset.univ
      (x := fun a ↦ (k a : ℝ)) (fun a _ ↦ Nat.cast_nonneg _) (fun a _ ↦ hu.1 a) hu.2.le

/-- **The Krichevsky–Trofimov mixture is universal**: the maximum likelihood
`∏ a, (k a / n) ^ k a` of a word of length `n` over an alphabet of `m ≥ 1` letters is at
most `√π Γ(n + m / 2) / (Γ(m / 2) Γ(n + 1 / 2))` times its Krichevsky–Trofimov probability. -/
theorem prod_div_pow_le_mul_krichevskyTrofimovMixture [Nonempty α] (k : α → ℕ) :
    ∏ a, ((k a : ℝ) / (∑ b, k b : ℕ)) ^ k a ≤
      √π * Gamma ((∑ a, k a : ℕ) + Fintype.card α / 2) /
        (Gamma (Fintype.card α / 2) * Gamma ((∑ a, k a : ℕ) + 1 / 2)) *
          krichevskyTrofimovMixture k := by
  refine (prod_div_pow_le_sqrt_pi_div_Gamma_mul_prod_Gamma_add_half_div Finset.univ k).trans_eq ?_
  rw [krichevskyTrofimovMixture_eq_Gamma, Gamma_one_half_eq, add_comm (Fintype.card α / 2 : ℝ)]
  simp_rw [add_comm (1 / 2 : ℝ)]
  have h₁ := (Gamma_pos_of_pos (by positivity : (0 : ℝ) < Fintype.card α / 2)).ne'
  have h₂ := (Gamma_pos_of_pos
    (by positivity : 0 < ((∑ a, k a : ℕ) : ℝ) + Fintype.card α / 2)).ne'
  field_simp

/-! ### The regret of the mixture -/

/-- The **regret of the Krichevsky–Trofimov mixture** on `m` letters, for the words of length `n`:
`log (√π Γ(n + m / 2) / (Γ(m / 2) Γ(n + 1 / 2)))`. For `m ≥ 1`, it is the largest logarithm of the
ratio of the maximum likelihood of a word of length `n` to its Krichevsky–Trofimov probability
(`log_prod_div_krichevskyTrofimovMixture_mem_Icc`), attained by the words with one letter only
(`log_prod_div_krichevskyTrofimovMixture_single`). -/
noncomputable def krichevskyTrofimovRegret (m n : ℕ) : ℝ :=
  log (√π * Gamma (n + m / 2) / (Gamma (m / 2) * Gamma (n + 1 / 2)))

lemma krichevskyTrofimovRegret_def (m n : ℕ) : krichevskyTrofimovRegret m n =
    log (√π * Gamma (n + m / 2) / (Gamma (m / 2) * Gamma (n + 1 / 2))) := (rfl)

/-- The regret on an empty alphabet vanishes, by the convention `Γ 0 = 0`. -/
@[simp]
lemma krichevskyTrofimovRegret_zero_left (n : ℕ) : krichevskyTrofimovRegret 0 n = 0 := by
  simp [krichevskyTrofimovRegret_def, Gamma_zero]

/-- The regret for the empty word vanishes. -/
@[simp]
lemma krichevskyTrofimovRegret_zero_right (m : ℕ) : krichevskyTrofimovRegret m 0 = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hG : 0 < Gamma (m / 2) := Gamma_pos_of_pos (by positivity)
  have hpi : 0 < √π := sqrt_pos.2 pi_pos
  rw [krichevskyTrofimovRegret_def, Nat.cast_zero, zero_add, zero_add, Gamma_one_half_eq,
    mul_comm √π, div_self (by positivity), log_one]

/-- **The regret of the Krichevsky–Trofimov mixture on a word** [KT81; EVR26, Note 71]: for counts
`k` on `m` letters, of sum `n`, the logarithm of the ratio of the maximum likelihood
`∏ a, (k a / n) ^ k a` to the Krichevsky–Trofimov probability is between `0` and
`krichevskyTrofimovRegret m n`. -/
theorem log_prod_div_krichevskyTrofimovMixture_mem_Icc (k : α → ℕ) :
    log ((∏ a, ((k a : ℝ) / (∑ b, k b : ℕ)) ^ k a) / krichevskyTrofimovMixture k) ∈
      Icc 0 (krichevskyTrofimovRegret (Fintype.card α) (∑ a, k a)) := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [krichevskyTrofimovMixture_eq_Gamma]
  have hpos := krichevskyTrofimovMixture_pos k
  have hle := krichevskyTrofimovMixture_le k
  exact ⟨log_nonneg ((one_le_div hpos).2 hle), log_le_log (div_pos (hpos.trans_le hle) hpos)
    ((div_le_iff₀ hpos).2 (prod_div_pow_le_mul_krichevskyTrofimovMixture k))⟩

/-- **The words with one letter only have the largest regret** [KT81; EVR26, Note 71]: for the word
of length `n` whose letters are all equal to `a`, the logarithm of the ratio of the maximum
likelihood to the Krichevsky–Trofimov probability is `krichevskyTrofimovRegret m n`, where `m` is
the number of letters of the alphabet. -/
theorem log_prod_div_krichevskyTrofimovMixture_single [DecidableEq α] (a : α) (n : ℕ) :
    log ((∏ b, (((Pi.single a n : α → ℕ) b : ℝ) / n) ^ (Pi.single a n : α → ℕ) b) /
      krichevskyTrofimovMixture (Pi.single a n : α → ℕ)) =
        krichevskyTrofimovRegret (Fintype.card α) n := by
  have : Nonempty α := ⟨a⟩
  have hG {x : ℝ} (hx : 0 < x) : Gamma x ≠ 0 := (Gamma_pos_of_pos hx).ne'
  have hmax : ∏ b, (((Pi.single a n : α → ℕ) b : ℝ) / n) ^ (Pi.single a n : α → ℕ) b = 1 := by
    rw [Fintype.prod_eq_single a fun b hb ↦ by simp [hb]]
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  have hGamma : ∏ b, Gamma (1 / 2 + (Pi.single a n : α → ℕ) b) / Gamma (1 / 2) =
      Gamma (1 / 2 + n) / Gamma (1 / 2) := by
    rw [Fintype.prod_eq_single a fun b hb ↦ by
      rw [Pi.single_eq_of_ne hb, Nat.cast_zero, add_zero, div_self (hG one_half_pos)],
      Pi.single_eq_same]
  rw [hmax, krichevskyTrofimovMixture_eq_Gamma, hGamma, krichevskyTrofimovRegret_def]
  have h1 := hG (by positivity : (0 : ℝ) < Fintype.card α / 2)
  have h2 := hG (by positivity : (0 : ℝ) < Fintype.card α / 2 + n)
  have h3 := hG (by positivity : (0 : ℝ) < 1 / 2 + n)
  simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Gamma_one_half_eq,
    add_comm (n : ℝ)]
  field_simp

/-- The regret of the Krichevsky–Trofimov mixture is nonnegative. -/
lemma krichevskyTrofimovRegret_nonneg (m n : ℕ) : 0 ≤ krichevskyTrofimovRegret m n := by
  cases m with
  | zero => simp
  | succ m =>
    have h := log_prod_div_krichevskyTrofimovMixture_mem_Icc (Pi.single 0 n : Fin (m + 1) → ℕ)
    simpa using h.1.trans h.2

/-- **The regret of the Krichevsky–Trofimov mixture is logarithmic** [KT81; EVR26, Note 71]: on
`m ≥ 1` letters, it is at most `((m - 1) / 2) log (n + m / 2) + log 2`. -/
theorem krichevskyTrofimovRegret_le {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    krichevskyTrofimovRegret m n ≤ ((m : ℝ) - 1) / 2 * log (n + m / 2) + log 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hG1 : 0 < Gamma ((m : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Gamma ((n : ℝ) + m / 2) := Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Gamma ((n : ℝ) + 1 / 2) := Gamma_pos_of_pos (by positivity)
  have hbase : 0 < (n : ℝ) + m / 2 := by positivity
  have h1 : Gamma (n + m / 2) ≤ ((n : ℝ) + m / 2) ^ (((m : ℝ) - 1) / 2) * Gamma (n + 1 / 2) := by
    have h := Gamma_add_le_add_rpow_mul_Gamma (x := (n : ℝ) + 1 / 2) (s := ((m : ℝ) - 1) / 2)
      (by positivity) (by linarith)
    rwa [show (n : ℝ) + 1 / 2 + ((m : ℝ) - 1) / 2 = n + m / 2 by ring] at h
  rw [krichevskyTrofimovRegret_def, ← log_rpow hbase, ← log_mul (by positivity) two_ne_zero]
  refine log_le_log (by positivity) ((div_le_iff₀ (by positivity)).2 ?_)
  calc √π * Gamma (n + m / 2)
  _ ≤ 2 * Gamma (m / 2) * (((n : ℝ) + m / 2) ^ (((m : ℝ) - 1) / 2) * Gamma (n + 1 / 2)) := by
    gcongr
    exact sqrt_pi_le_two_mul_Gamma_natCast_div_two hm
  _ = _ := by ring

/-- **The regret of the Krichevsky–Trofimov mixture is sublinear**: if `s n / n` converges, then the
regret for the words of length `s n`, divided by `n`, tends to `0`. -/
theorem tendsto_krichevskyTrofimovRegret_div (m : ℕ) {s : ℕ → ℕ} {x : ℝ}
    (hs : Tendsto (fun n : ℕ ↦ (s n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ krichevskyTrofimovRegret m (s n) / n) atTop (𝓝 0) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hlog := tendsto_log_add_one_div_natCast (u := fun n ↦ (s n : ℝ) + m / 2)
    (fun n ↦ by positivity)
    (by simpa [add_div] using hs.add (tendsto_const_div_atTop_nhds_zero_nat ((m : ℝ) / 2)))
  have hup := (hlog.const_mul (((m : ℝ) - 1) / 2)).add
    (tendsto_const_div_atTop_nhds_zero_nat (log 2))
  rw [mul_zero, add_zero] at hup
  refine squeeze_zero (fun n ↦ div_nonneg (krichevskyTrofimovRegret_nonneg _ _) n.cast_nonneg)
    (fun n ↦ ?_) hup
  rw [← mul_div_assoc, ← add_div]
  gcongr
  refine (krichevskyTrofimovRegret_le hm _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) _)
  exact log_le_log (by positivity) (by linarith)

/-- **The growth rate of the Krichevsky–Trofimov mixture**: if the frequencies `k n a / n` converge
to `x a`, then `log KT(k n) / n` converges to `negMulLog (∑ a, x a) - ∑ a, negMulLog (x a)`, the
growth rate of the maximum likelihood. -/
theorem tendsto_log_krichevskyTrofimovMixture_div {k : ℕ → α → ℕ} {x : α → ℝ}
    (hk : ∀ a, Tendsto (fun n : ℕ ↦ (k n a : ℝ) / n) atTop (𝓝 (x a))) :
    Tendsto (fun n : ℕ ↦ log (krichevskyTrofimovMixture (k n)) / n) atTop
      (𝓝 (negMulLog (∑ a, x a) - ∑ a, negMulLog (x a))) := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [krichevskyTrofimovMixture_eq_Gamma]
  have hmax := tendsto_log_prod_natCast_div_sum_pow_div Finset.univ fun a _ ↦ hk a
  have hregret := tendsto_krichevskyTrofimovRegret_div (Fintype.card α)
    (s := fun n ↦ ∑ a, k n a) (x := ∑ a, x a) (by
      simp_rw [Nat.cast_sum, Finset.sum_div]
      exact tendsto_finsetSum _ fun a _ ↦ hk a)
  have hlow := hmax.sub hregret
  rw [sub_zero] at hlow
  -- the logarithm of the mixture is that of the maximum likelihood up to the regret
  have h (n : ℕ) := log_prod_div_krichevskyTrofimovMixture_mem_Icc (k n)
  simp_rw [log_div (prod_natCast_div_sum_pow_pos Finset.univ (k _)).ne'
    (krichevskyTrofimovMixture_pos (k _)).ne', mem_Icc, sub_nonneg, sub_le_comm] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hmax (fun n ↦ ?_) fun n ↦ ?_
  · exact (sub_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right (h n).2 n.cast_nonneg)
  · exact div_le_div_of_nonneg_right (h n).1 n.cast_nonneg

end FiniteAlphabet

/-! ### The law of the words -/

section Words

variable {κ κ' α : Type*} [Fintype κ] [Fintype κ'] [Fintype α]

section Measure

variable [MeasurableSpace α]

variable (κ α) in
/-- The **Krichevsky–Trofimov law** of the words `z : κ → α` whose letters are indexed by a finite
type `κ`, for instance `Fin n` for the words of length `n`: the letters are drawn independently from
a law `u` on the alphabet, which itself has the Dirichlet law with all parameters `1/2`. A word `z`
has the probability `krichevskyTrofimovMixture (typeCount z)`
(`measureReal_krichevskyTrofimovMeasure_singleton`). -/
noncomputable def krichevskyTrofimovMeasure : Measure (κ → α) :=
  (dirichletMeasurePi fun _ : α ↦ 1 / 2).bind fun u ↦ Measure.pi fun _ : κ ↦ weightedMeasure u

variable (κ α) in
lemma krichevskyTrofimovMeasure_def : krichevskyTrofimovMeasure κ α =
    (dirichletMeasurePi fun _ : α ↦ 1 / 2).bind
      fun u ↦ Measure.pi fun _ : κ ↦ weightedMeasure u := (rfl)

/-- The law of independent letters depends almost everywhere measurably on the vector of their
probabilities. -/
private lemma aemeasurable_pi_weightedMeasure (ν : Measure (α → ℝ)) :
    AEMeasurable (fun u ↦ Measure.pi fun _ : κ ↦ weightedMeasure u) ν :=
  Measure.aemeasurable_pi (fun _ ↦ measurable_weightedMeasure) fun _ ↦ .of_forall inferInstance

/-- The Krichevsky–Trofimov law of the words over a nonempty alphabet is a probability measure. -/
instance isProbabilityMeasure_krichevskyTrofimovMeasure [Nonempty α] :
    IsProbabilityMeasure (krichevskyTrofimovMeasure κ α) := by
  have := isProbabilityMeasure_dirichletMeasurePi (ι := α) fun _ ↦ one_half_pos
  refine isProbabilityMeasure_bind (aemeasurable_pi_weightedMeasure _) ?_
  filter_upwards [ae_mem_simplex_dirichletMeasurePi _] with u hu
  have := isProbabilityMeasure_weightedMeasure hu
  infer_instance

/-- **The Krichevsky–Trofimov mixture is a law of words**: under the Krichevsky–Trofimov law, a
word `z` has the probability `krichevskyTrofimovMixture (typeCount z)`, a function of the numbers
of occurrences of the letters in `z`. -/
@[simp]
theorem measureReal_krichevskyTrofimovMeasure_singleton [MeasurableSingletonClass α]
    [DecidableEq α] (z : κ → α) :
    (krichevskyTrofimovMeasure κ α).real {z} = krichevskyTrofimovMixture (typeCount z) := by
  have hm := aemeasurable_pi_weightedMeasure (κ := κ) (dirichletMeasurePi fun _ : α ↦ 1 / 2)
  have hz : AEMeasurable (fun u ↦ Measure.pi (fun _ : κ ↦ weightedMeasure u) {z})
      (dirichletMeasurePi fun _ : α ↦ 1 / 2) :=
    (Measure.measurable_coe (.singleton z)).comp_aemeasurable hm
  rw [measureReal_def, krichevskyTrofimovMeasure_def, Measure.bind_apply (.singleton z) hm,
    ← integral_toReal hz (.of_forall fun _ ↦ measure_lt_top _ _)]
  rw [krichevskyTrofimovMixture_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_simplex_dirichletMeasurePi _] with u hu
  rw [mem_simplex_iff] at hu
  simp [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hu.1 _), prod_comp_eq_prod_pow_typeCount]

/-- **The Krichevsky–Trofimov laws are consistent and exchangeable**: for an injective map
`e : κ' → κ`, the word `i ↦ z (e i)` read at the positions `e i` in a word `z : κ → α` drawn from
the Krichevsky–Trofimov law has the Krichevsky–Trofimov law. With `e = Fin.castSucc`, the first `n`
letters of a word of length `n + 1` have the law of the words of length `n`, and with a permutation
`e`, the law is invariant under the permutations of the letters. -/
theorem map_krichevskyTrofimovMeasure_of_injective {e : κ' → κ} (he : Function.Injective e) :
    (krichevskyTrofimovMeasure κ α).map (fun z i ↦ z (e i)) = krichevskyTrofimovMeasure κ' α := by
  rw [krichevskyTrofimovMeasure_def, krichevskyTrofimovMeasure_def, Measure.map_bind
    (aemeasurable_pi_weightedMeasure _) (Measurable.aemeasurable (by fun_prop))]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_mem_simplex_dirichletMeasurePi _] with u hu
  have := isProbabilityMeasure_weightedMeasure hu
  simp_rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj he

end Measure

/-- **The Krichevsky–Trofimov probabilities of the words have sum one**: over a nonempty alphabet,
`∑ z : κ → α, krichevskyTrofimovMixture (typeCount z) = 1` for every finite type `κ` of positions,
where `typeCount z` is the vector of the numbers of occurrences of the letters in `z`. -/
theorem sum_krichevskyTrofimovMixture_typeCount [Nonempty α] [DecidableEq κ] [DecidableEq α] :
    ∑ z : κ → α, krichevskyTrofimovMixture (typeCount z) = 1 := by
  let _ : MeasurableSpace α := ⊤
  simp_rw [← measureReal_krichevskyTrofimovMeasure_singleton]
  exact sum_measureReal_singleton_eq_one _

end Words

/-! ### Two letters -/

/-- **The Krichevsky–Trofimov mixture on two letters** is the mixture over the arcsine law
`Beta(1/2, 1/2)`: a word with the counts `k 0` and `k 1` of the two letters has the probability
`∫ v ^ k 0 (1 - v) ^ k 1 d Beta(1/2, 1/2)(v)`. -/
theorem krichevskyTrofimovMixture_fin_two (k : Fin 2 → ℕ) :
    krichevskyTrofimovMixture k =
      ∫ v, v ^ k 0 * (1 - v) ^ k 1 ∂betaMeasure (1 / 2) (1 / 2) := by
  rw [krichevskyTrofimovMixture_def, dirichletMeasurePi_fin_two fun _ ↦ one_half_pos,
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))]
  simp [Fin.prod_univ_two]

/-- The maximum likelihood `(k / n) ^ k (m / n) ^ m` of a sequence of `n = k + m` observations with
`k` ones and `m` zeros is at most `c` times its Krichevsky–Trofimov probability, if
`√π Γ(n + 1) ≤ c Γ(n + 1/2)`. -/
private lemma div_pow_mul_div_pow_le_mul_integral_betaMeasure {k m n : ℕ} (hkm : k + m = n) {c : ℝ}
    (hc : √π * Gamma (n + 1) ≤ c * Gamma (n + 1 / 2)) :
    ((k : ℝ) / n) ^ k * ((m : ℝ) / n) ^ m ≤
      c * ∫ u, u ^ k * (1 - u) ^ m ∂betaMeasure (1 / 2) (1 / 2) := by
  have hcard : (Fintype.card (Fin 2) : ℝ) / 2 = 1 := by simp
  have h := prod_div_pow_le_mul_krichevskyTrofimovMixture (α := Fin 2) ![k, m]
  simp only [krichevskyTrofimovMixture_fin_two, Fin.prod_univ_two, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hkm, hcard, Gamma_one, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (integral_pow_mul_one_sub_pow_betaMeasure_pos one_half_pos one_half_pos k m).le)
  rwa [div_le_iff₀ (Gamma_pos_of_pos (by positivity))]

/-- **The Krichevsky–Trofimov bound with the constant `√π`**: for every `u ∈ [0, 1]`, the
likelihood `u ^ k (1 - u) ^ m` of a sequence of `n = k + m` observations with `k` ones and `m` zeros
under the Bernoulli law of mean `u` is at most `√(π (n + 1/2))`, hence at most `√(π (n + 1))`, times
its Krichevsky–Trofimov probability `kt(k, m) = ∫ v ^ k (1 - v) ^ m d Beta(1/2, 1/2)(v)`. The factor
`2 √n` of [GK16, Lemma 11]
(`pow_mul_one_sub_pow_le_two_mul_sqrt_mul_integral_betaMeasure`) is smaller for `n = 1`, and larger
for `n ≥ 2`. -/
theorem pow_mul_one_sub_pow_le_sqrt_mul_integral_betaMeasure {k m n : ℕ} (hkm : k + m = n) {u : ℝ}
    (hu : u ∈ Icc 0 1) :
    u ^ k * (1 - u) ^ m ≤
      √(π * (n + 1 / 2)) * ∫ v, v ^ k * (1 - v) ^ m ∂betaMeasure (1 / 2) (1 / 2) := by
  have hn : -(1 / 2) < (n : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  exact (pow_mul_one_sub_pow_le_div_pow_mul_div_pow hkm hu).trans
    (div_pow_mul_div_pow_le_mul_integral_betaMeasure hkm
      (sqrt_pi_mul_Gamma_add_one_le_sqrt_pi_mul hn))

/-- **The Krichevsky–Trofimov bound** [GK16, Lemma 11]: the maximum likelihood
`(k / n) ^ k (m / n) ^ m` of a sequence of `n = k + m ≥ 1` observations with `k` ones and `m` zeros
is at most `2 √n` times its Krichevsky–Trofimov probability
`kt(k, m) = ∫ u ^ k (1 - u) ^ m d Beta(1/2, 1/2)(u)`. -/
theorem div_pow_mul_div_pow_le_two_mul_sqrt_mul_integral_betaMeasure {k m n : ℕ}
    (hkm : k + m = n) (hn : 0 < n) :
    ((k : ℝ) / n) ^ k * ((m : ℝ) / n) ^ m ≤
      2 * √(n : ℝ) * ∫ u, u ^ k * (1 - u) ^ m ∂betaMeasure (1 / 2) (1 / 2) :=
  div_pow_mul_div_pow_le_mul_integral_betaMeasure hkm (sqrt_pi_mul_Gamma_natCast_add_one_le hn.ne')

/-- **The Krichevsky–Trofimov bound for the log-likelihood ratio** [GK16, Lemma 11]: for a
sequence of `n = k + m ≥ 1` observations with `k` ones and `m` zeros and `p ∈ (0, 1)`,
`n d(k / n, p) ≤ log (2 √n kt(k, m) / (p ^ k (1 - p) ^ m))`, where
`kt(k, m) / (p ^ k (1 - p) ^ m)` is the likelihood ratio of the Krichevsky–Trofimov mixture against
the Bernoulli law of mean `p`. -/
theorem mul_klBerReal_div_le_log_two_mul_sqrt_mul_integral_betaMeasure_div {k m n : ℕ}
    (hkm : k + m = n) (hn : 0 < n) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (n : ℝ) * klBerReal (k / n) p ≤
      log (2 * √(n : ℝ) * ((∫ u, u ^ k * (1 - u) ^ m ∂betaMeasure (1 / 2) (1 / 2)) /
        (p ^ k * (1 - p) ^ m))) := by
  rw [mul_klBerReal_div_eq_log hkm hn hp, ← mul_div_assoc]
  have hq : 0 < p ^ k * (1 - p) ^ m := mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.2 hp.2) _)
  exact log_le_log (div_pos (div_pow_mul_div_pow_pos k m hn) hq)
    (div_le_div_of_nonneg_right (div_pow_mul_div_pow_le_two_mul_sqrt_mul_integral_betaMeasure
      hkm hn) hq.le)

/-- **The Krichevsky–Trofimov bound** [GK16, Lemma 11]: for every `u ∈ [0, 1]`, the likelihood
`u ^ k (1 - u) ^ m` of a sequence of `n = k + m ≥ 1` observations with `k` ones and `m` zeros under
the Bernoulli law of mean `u` is at most `2 √n` times its Krichevsky–Trofimov probability
`kt(k, m) = ∫ v ^ k (1 - v) ^ m d Beta(1/2, 1/2)(v)`. -/
theorem pow_mul_one_sub_pow_le_two_mul_sqrt_mul_integral_betaMeasure {k m n : ℕ}
    (hkm : k + m = n) (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc 0 1) :
    u ^ k * (1 - u) ^ m ≤
      2 * √(n : ℝ) * ∫ v, v ^ k * (1 - v) ^ m ∂betaMeasure (1 / 2) (1 / 2) :=
  (pow_mul_one_sub_pow_le_div_pow_mul_div_pow hkm hu).trans
    (div_pow_mul_div_pow_le_two_mul_sqrt_mul_integral_betaMeasure hkm hn)

end LMLExplore
