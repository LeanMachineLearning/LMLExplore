/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Dynamics.PrefixProd
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.Instances.Matrix
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.Operations
import LMLExplore.Data.Matrix.Mul
import LMLExplore.Dynamics.BirkhoffSum.Subadditive
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import LMLExplore.MeasureTheory.OuterMeasure.AE
import LMLExplore.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# The top Lyapunov exponent of nonnegative matrices along a stationary sequence

Let `M a` be a square matrix with nonnegative entries for each letter `a` of a finite alphabet `A`,
and let `Q` be a stationary law on the sequences of letters. The logarithm of the sum of the entries
of `M (ω 0) * ⋯ * M (ω (n - 1))` is subadditive in `n` along the shift. Its mean divided by `n`
converges to a limit in `[-∞, ∞)`, the **top Lyapunov exponent** of `M` under `Q`, and by Kingman's
theorem [Kin68] the logarithm itself divided by `n` converges to it almost surely if `Q` is ergodic.
The growth of products of random matrices is the subject of [FK60].

The entries of the products are monotone in the entries of the factors. This has two consequences,
for all the families `M` of nonnegative matrices, with no condition of irreducibility or positivity:

* the exponent is a continuous function of the matrices, with values in `[-∞, ∞)`;
* the almost sure convergence holds for all the families of matrices at once, with one null set, and
  it is locally uniform in the matrices.

This applies to the likelihood of a hidden Markov model with finitely many hidden states, initial
law `μ`, transition kernel `T` and emission kernel `B`, a sum over the hidden paths
(`ProbabilityTheory.wordProb_hiddenMarkovLaw_eq_tsum`). It is `∑ s, ∑ s', μ {s} * P s s'`, where `P`
is such a product for the matrices with entries `B s {a} * T s {s'}`. It is at most the sum of the
entries of `P` and, if `μ` charges every hidden state, at least a positive constant times this sum,
which does not depend on the word.

## Main definitions

* `MeasureTheory.logSumPrefixProd M n ω`: the logarithm of the sum of the entries of
  `M (ω 0) * ⋯ * M (ω (n - 1))`, in `[-∞, ∞)`.
* `MeasureTheory.topLyapunovExponent Q M`: the infimum over `n ≥ 1` of the means under `Q` of
  `logSumPrefixProd M n`, divided by `n`.

## Main statements

The alphabet `A` is finite with measurable singletons, and the matrices are indexed by a finite
type.

* `MeasureTheory.tendsto_eintegral_logSumPrefixProd_div`: for a finite measure `Q` preserved by the
  shift, the means of `logSumPrefixProd M n`, divided by `n`, converge to the exponent.
* `MeasureTheory.continuous_topLyapunovExponent`: for a probability measure `Q`, the exponent is a
  continuous function of `M`.
* `MeasureTheory.ae_tendsto_logSumPrefixProd_div`: for a probability measure `Q` for which the shift
  is ergodic and one family `M`, `logSumPrefixProd M n / n` converges to the exponent `Q`-almost
  surely.
* `MeasureTheory.ae_forall_tendsto_logSumPrefixProd_div`: under the same assumptions on `Q`,
  for `Q`-almost every `ω`, for all `M`, `logSumPrefixProd N n ω / n` tends to the exponent of
  `M` when `n → ∞` and `N → M`.

## Implementation notes

The size of a matrix with nonnegative entries is measured by the sum of its entries, which is
monotone in the entries and submultiplicative (`Matrix.sum_sum_mul_apply_le`).

The continuity uses two comparisons with a fixed family. A family near `M` has entries at most those
of `M` plus `δ`, whose exponent tends to that of `M` when `δ → 0`, by the reverse Fatou lemma for
one `n`. It has entries at least `r` times those of `M`, for a given `r < 1`, and the exponent of
`r • M` is that of `M` plus `log r`. The same comparisons give the locally uniform convergence from
the convergence for countably many families.

The proof is adapted from `EValuesResearch/Results/DependentNulls/HiddenRate.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. It is stated there for hidden Markov
likelihoods and with lower semicontinuity only, from suprema over neighbourhoods of the parameters.

## References

* [FK60] H. Furstenberg and H. Kesten, *Products of random matrices*, Annals of Mathematical
  Statistics 31, 1960.
* [Kin68] J. F. C. Kingman, *The ergodic theory of subadditive stochastic processes*, Journal of the
  Royal Statistical Society Series B 30, 1968.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, for the likelihoods of hidden Markov models.
-/

public section

open Filter LMLExplore TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {A S : Type*} [Fintype S] [DecidableEq S] {M N : A → Matrix S S ℝ≥0}

/-! ### The logarithm of the sum of the entries of a product -/

/-- The logarithm of the sum of the entries of the product `M (ω 0) * ⋯ * M (ω (n - 1))` of
matrices with nonnegative entries, in `[-∞, ∞)`. It is `-∞` if the product is `0`. -/
noncomputable def logSumPrefixProd (M : A → Matrix S S ℝ≥0) (n : ℕ) (ω : ℕ → A) : EReal :=
  ENNReal.log ((∑ i, ∑ j, prefixProd M n ω i j : ℝ≥0) : ℝ≥0∞)

/-- Unfolding lemma for `logSumPrefixProd`. -/
lemma logSumPrefixProd_def (M : A → Matrix S S ℝ≥0) (n : ℕ) (ω : ℕ → A) :
    logSumPrefixProd M n ω = ENNReal.log ((∑ i, ∑ j, prefixProd M n ω i j : ℝ≥0) : ℝ≥0∞) := (rfl)

/-- For `n = 0` the product is the identity matrix, and the logarithm of the sum of its entries is
the logarithm of the number of its rows. -/
@[simp]
lemma logSumPrefixProd_zero (M : A → Matrix S S ℝ≥0) (ω : ℕ → A) :
    logSumPrefixProd M 0 ω = ENNReal.log (Fintype.card S) := by
  simp [logSumPrefixProd_def, Matrix.one_apply]

/-- The logarithm of the sum of the entries of the product is `-∞` if and only if the product is
`0`. -/
@[simp]
lemma logSumPrefixProd_eq_bot_iff {n : ℕ} {ω : ℕ → A} :
    logSumPrefixProd M n ω = ⊥ ↔ prefixProd M n ω = 0 := by
  simp [logSumPrefixProd_def, ← Matrix.ext_iff]

/-- The logarithm of the sum of the entries of the product is not `∞`. -/
@[simp]
lemma logSumPrefixProd_ne_top (M : A → Matrix S S ℝ≥0) (n : ℕ) (ω : ℕ → A) :
    logSumPrefixProd M n ω ≠ ⊤ := by
  rw [logSumPrefixProd_def, Ne, ENNReal.log_eq_top_iff]
  exact ENNReal.coe_ne_top

/-- The logarithm of the sum of the entries of the products is subadditive along the shift. -/
lemma logSumPrefixProd_add_le (M : A → Matrix S S ℝ≥0) (m n : ℕ) (ω : ℕ → A) :
    logSumPrefixProd M (m + n) ω ≤
      logSumPrefixProd M m ω + logSumPrefixProd M n ((shift A)^[m] ω) := by
  simp only [logSumPrefixProd_def, prefixProd_add, ← ENNReal.log_mul_add]
  exact ENNReal.log_le_log (by exact_mod_cast Matrix.sum_sum_mul_apply_le _ _)

/-- The logarithm of the sum of the entries of the products is monotone in the entries of the
factors. -/
lemma logSumPrefixProd_mono (h : ∀ a i j, M a i j ≤ N a i j) (n : ℕ) (ω : ℕ → A) :
    logSumPrefixProd M n ω ≤ logSumPrefixProd N n ω := by
  simp only [logSumPrefixProd_def]
  gcongr with i _ j _
  exact prefixProd_apply_le_prefixProd_apply h n ω i j

/-- Multiplying every matrix by `c` adds `n * log c` to the logarithm of the sum of the entries of
the product of `n` matrices. -/
lemma logSumPrefixProd_smul (c : ℝ≥0) (M : A → Matrix S S ℝ≥0) (n : ℕ) (ω : ℕ → A) :
    logSumPrefixProd (c • M) n ω = logSumPrefixProd M n ω + n * ENNReal.log c := by
  simp only [logSumPrefixProd_def, prefixProd_smul, ← ENNReal.log_pow, ← ENNReal.log_mul_add,
    Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  push_cast
  rw [mul_comm]

/-- The logarithm of the sum of the entries of the product along the first `n` letters is a
continuous function of the matrices. -/
@[fun_prop]
lemma continuous_logSumPrefixProd (n : ℕ) (ω : ℕ → A) :
    Continuous fun M : A → Matrix S S ℝ≥0 ↦ logSumPrefixProd M n ω := by
  simp only [logSumPrefixProd_def]
  exact ENNReal.continuous_log.comp (ENNReal.continuous_coe.comp (by fun_prop))

/-- On a countable alphabet with measurable singletons, the logarithm of the sum of the entries of
the product along the first `n` letters is a measurable function of the sequence. -/
@[fun_prop]
lemma measurable_logSumPrefixProd [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (M : A → Matrix S S ℝ≥0) (n : ℕ) : Measurable (logSumPrefixProd M n) := by
  refine DependsOn.measurable_of_countable (Set.finite_Iio n) fun ω ω' h ↦ ?_
  simp only [logSumPrefixProd_def, dependsOn_prefixProd M n h]

/-- On a finite alphabet, the logarithm of the sum of the entries of the product along the first `n`
letters is bounded above by a real number, for each `n`. -/
lemma exists_forall_logSumPrefixProd_le [Finite A] (M : A → Matrix S S ℝ≥0) (n : ℕ) :
    ∃ C : ℝ, ∀ ω, logSumPrefixProd M n ω ≤ C := by
  -- the entries are at most `c`, and the product of `n` constant matrices does not depend on `ω`
  obtain ⟨c, hc⟩ := (Set.finite_range fun p : A × S × S ↦ M p.1 p.2.1 p.2.2).bddAbove
  set P : Matrix S S ℝ≥0 := .of fun _ _ ↦ c
  refine ⟨(∑ i, ∑ j, (P ^ n) i j : ℝ≥0) - 1, fun ω ↦ ?_⟩
  calc logSumPrefixProd M n ω ≤ logSumPrefixProd (fun _ ↦ P) n ω :=
        logSumPrefixProd_mono (fun a i j ↦ hc ⟨(a, i, j), rfl⟩) n ω
    _ ≤ _ := by
        rw [logSumPrefixProd_def, prefixProd_const]
        exact (ENNReal.log_le_sub_one _).trans_eq (by
          rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_sub, EReal.coe_one])

/-! ### The top Lyapunov exponent -/

section Lyapunov

variable [MeasurableSpace A] {Q : Measure (ℕ → A)}

/-- The **top Lyapunov exponent**, under a law `Q` of sequences of letters, of matrices `M a` with
nonnegative entries indexed by the letters: the infimum over `n ≥ 1` of the means under `Q` of the
logarithms of the sums of the entries of `M (ω 0) * ⋯ * M (ω (n - 1))`, divided by `n`. For a
stationary `Q` and a finite alphabet it is the limit of these quotients
(`MeasureTheory.tendsto_eintegral_logSumPrefixProd_div`). -/
noncomputable def topLyapunovExponent (Q : Measure (ℕ → A)) (M : A → Matrix S S ℝ≥0) : EReal :=
  ⨅ n : ℕ, (∫ᵉ ω, logSumPrefixProd M (n + 1) ω ∂Q) / ((n + 1 : ℕ) : EReal)

/-- Unfolding lemma for `topLyapunovExponent`. -/
lemma topLyapunovExponent_def (Q : Measure (ℕ → A)) (M : A → Matrix S S ℝ≥0) :
    topLyapunovExponent Q M =
      ⨅ n : ℕ, (∫ᵉ ω, logSumPrefixProd M (n + 1) ω ∂Q) / ((n + 1 : ℕ) : EReal) := (rfl)

/-- For `n ≠ 0`, the top Lyapunov exponent is at most the mean of the logarithm of the sum of the
entries of the product of `n` matrices, divided by `n`. -/
lemma topLyapunovExponent_le_eintegral_div (Q : Measure (ℕ → A)) (M : A → Matrix S S ℝ≥0) {n : ℕ}
    (hn : n ≠ 0) : topLyapunovExponent Q M ≤ (∫ᵉ ω, logSumPrefixProd M n ω ∂Q) / n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact iInf_le _ n

/-- The top Lyapunov exponent is monotone in the entries of the matrices. -/
lemma topLyapunovExponent_mono (Q : Measure (ℕ → A)) (h : ∀ a i j, M a i j ≤ N a i j) :
    topLyapunovExponent Q M ≤ topLyapunovExponent Q N :=
  iInf_mono fun _ ↦ EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _)
    (eintegral_mono fun ω ↦ logSumPrefixProd_mono h _ ω)

/-- **The top Lyapunov exponent of `c • M`** is that of `M` plus `log c`, for a probability measure
on the sequences of letters of a countable alphabet with measurable singletons. Both sides are `-∞`
if `c = 0`. -/
theorem topLyapunovExponent_smul [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure Q]
    (c : ℝ≥0) (M : A → Matrix S S ℝ≥0) :
    topLyapunovExponent Q (c • M) = topLyapunovExponent Q M + ENNReal.log c := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- the mean for `n = 1` is already `-∞`
    refine (eq_bot_iff.2 ?_).trans (by simp)
    have h1 (ω : ℕ → A) : logSumPrefixProd (0 : A → Matrix S S ℝ≥0) 1 ω = ⊥ := by
      simp [prefixProd_succ]
    exact (topLyapunovExponent_le_eintegral_div Q _ one_ne_zero).trans_eq (by simp [h1])
  obtain ⟨l, hl⟩ : ∃ l : ℝ, ENNReal.log c = l :=
    ⟨_, ENNReal.log_pos_real (by simpa using hc) ENNReal.coe_ne_top⟩
  rw [topLyapunovExponent_def, topLyapunovExponent_def, hl, ← EReal.iInf_add_coe]
  refine iInf_congr fun n ↦ ?_
  have hn : ((n + 1 : ℕ) : EReal) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hnl : ((n + 1 : ℕ) : EReal) * l = ((n + 1 : ℕ) * l : ℝ) := by
    rw [EReal.coe_mul, EReal.coe_natCast]
  simp_rw [logSumPrefixProd_smul, hl, hnl]
  rw [eintegral_add_const (measurable_logSumPrefixProd _ _).aemeasurable (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _), EReal.add_div_of_nonneg_right (Nat.cast_nonneg' _), ← hnl, mul_comm]
  rw [← EReal.mul_div, EReal.div_self (EReal.natCast_ne_bot _) (EReal.natCast_ne_top _) hn,
    mul_one]

variable [Finite A]

/-- The top Lyapunov exponent is not `∞`, for a finite measure on the sequences of letters of a
finite alphabet. -/
lemma topLyapunovExponent_ne_top (Q : Measure (ℕ → A)) [IsFiniteMeasure Q]
    (M : A → Matrix S S ℝ≥0) : topLyapunovExponent Q M ≠ ⊤ := by
  obtain ⟨C, hC⟩ := exists_forall_logSumPrefixProd_le M 1
  refine ((topLyapunovExponent_le_eintegral_div Q M one_ne_zero).trans_lt ?_).ne
  simpa using eintegral_lt_top_of_le (.of_forall hC) (EReal.coe_ne_top C)

/-- The positive part of the logarithm of the sum of the entries of the product along the first `n`
letters of a finite alphabet has a finite integral under a finite measure. -/
private lemma lintegral_toENNReal_logSumPrefixProd_ne_top [IsFiniteMeasure Q]
    (M : A → Matrix S S ℝ≥0) (n : ℕ) :
    ∫⁻ ω, (logSumPrefixProd M n ω).toENNReal ∂Q ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_forall_logSumPrefixProd_le M n
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (hC ω))
  simp [ENNReal.mul_eq_top]

variable [MeasurableSingletonClass A]

/-- **The mean convergence to the top Lyapunov exponent.** For a finite measure `Q` preserved by the
shift, on the sequences of letters of a finite alphabet with measurable singletons, the means under
`Q` of the logarithms of the sums of the entries of `M (ω 0) * ⋯ * M (ω (n - 1))`, divided by `n`,
converge to the top Lyapunov exponent. -/
theorem tendsto_eintegral_logSumPrefixProd_div [IsFiniteMeasure Q]
    (hQ : MeasurePreserving (shift A) Q Q) (M : A → Matrix S S ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (∫ᵉ ω, logSumPrefixProd M n ω ∂Q) / n) atTop
      (𝓝 (topLyapunovExponent Q M)) :=
  hQ.tendsto_eintegral_div_of_subadditive
    (fun n _ ↦ (measurable_logSumPrefixProd M n).aemeasurable)
    (lintegral_toENNReal_logSumPrefixProd_ne_top M 1)
    fun m _ n _ ↦ .of_forall (logSumPrefixProd_add_le M m n)

/-! ### Continuity in the matrices -/

/-- If the top Lyapunov exponent of `M` is less than `c`, so is that of the matrices obtained by
adding some `δ > 0` to every entry, for a finite measure on the sequences of letters of a finite
alphabet with measurable singletons. -/
private lemma exists_pos_topLyapunovExponent_add_lt [IsFiniteMeasure Q] {c : EReal}
    (h : topLyapunovExponent Q M < c) :
    ∃ δ : ℝ≥0, 0 < δ ∧ topLyapunovExponent Q (fun a ↦ M a + .of fun _ _ ↦ δ) < c := by
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 h
  have hn0 : (0 : EReal) < (n + 1 : ℕ) := by exact_mod_cast n.succ_pos
  rw [EReal.div_lt_iff hn0 (EReal.natCast_ne_top _)] at hn
  -- for this `n`, the logarithms for `δ = 1 / (k + 1)` converge when `k → ∞`, with a common bound
  set δ : ℕ → ℝ≥0 := fun k ↦ 1 / ((k : ℝ≥0) + 1)
  set P : ℝ≥0 → A → Matrix S S ℝ≥0 := fun δ a ↦ M a + .of fun _ _ ↦ δ
  obtain ⟨C, hC⟩ := exists_forall_logSumPrefixProd_le (P 1) (n + 1)
  have hP (ω : ℕ → A) : Tendsto (fun k ↦ logSumPrefixProd (P (δ k)) (n + 1) ω) atTop
      (𝓝 (logSumPrefixProd M (n + 1) ω)) := by
    have h1 : Continuous fun δ ↦ logSumPrefixProd (P δ) (n + 1) ω :=
      (continuous_logSumPrefixProd _ _).comp (by fun_prop)
    have h0 : P 0 = M := by
      ext a i j
      simp [P]
    have h2 := (h1.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [h0] at h2
  have h1 : limsup (fun k ↦ ∫ᵉ ω, logSumPrefixProd (P (δ k)) (n + 1) ω ∂Q) atTop ≤
      ∫ᵉ ω, logSumPrefixProd M (n + 1) ω ∂Q := by
    refine (limsup_eintegral_le_of_le_const (fun k ↦ measurable_logSumPrefixProd _ _)
      fun k ↦ .of_forall fun ω ↦ (logSumPrefixProd_mono (fun a i j ↦ ?_) _ _).trans (hC ω)).trans_eq
      (eintegral_congr fun ω ↦ (hP ω).limsup_eq)
    simp only [P, Matrix.add_apply, Matrix.of_apply]
    gcongr
    exact div_le_one_of_le₀ (by simp) (by simp)
  obtain ⟨k, hk⟩ := (eventually_lt_of_limsup_lt (h1.trans_lt hn)).exists
  exact ⟨δ k, by positivity, (topLyapunovExponent_le_eintegral_div Q _ n.succ_ne_zero).trans_lt
    ((EReal.div_lt_iff hn0 (EReal.natCast_ne_top _)).2 hk)⟩

/-- If the top Lyapunov exponent of `M` is greater than `b`, so is that of `r • M` for some
`r < 1`, for a probability measure on the sequences of letters of a finite alphabet with measurable
singletons. -/
private lemma exists_lt_one_lt_topLyapunovExponent_smul [IsProbabilityMeasure Q] {b : EReal}
    (h : b < topLyapunovExponent Q M) :
    ∃ r : ℝ≥0, r < 1 ∧ b < topLyapunovExponent Q (r • M) := by
  obtain ⟨c, hbc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨d, hbd, hdc⟩ := EReal.lt_iff_exists_real_btwn.1 hbc
  have hdc : d < c := EReal.coe_lt_coe_iff.1 hdc
  refine ⟨(Real.exp (d - c)).toNNReal, ?_, ?_⟩
  · rw [Real.toNNReal_lt_one]
    exact Real.exp_lt_one_iff.2 (by linarith)
  · rw [topLyapunovExponent_smul, ← ENNReal.ofReal, ENNReal.log_ofReal_exp]
    calc b < d := hbd
      _ = c + ((d - c : ℝ) : EReal) := by rw [← EReal.coe_add, add_sub_cancel]
      _ ≤ _ := by gcongr

/-- **The top Lyapunov exponent of nonnegative matrices is continuous in the matrices**, as a
function with values in the extended reals, for a probability measure `Q` on the sequences of
letters of a finite alphabet with measurable singletons. The measure need not be stationary. -/
theorem continuous_topLyapunovExponent (Q : Measure (ℕ → A)) [IsProbabilityMeasure Q] :
    Continuous fun M : A → Matrix S S ℝ≥0 ↦ topLyapunovExponent Q M := by
  refine continuous_iff_continuousAt.2 fun M ↦ tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r, hr, hrb⟩ := exists_lt_one_lt_topLyapunovExponent_smul hb
    filter_upwards [Matrix.eventually_forall_mul_apply_le M hr] with N hN
    exact hrb.trans_le (topLyapunovExponent_mono Q (by simpa using hN))
  · obtain ⟨δ, hδ, hδb⟩ := exists_pos_topLyapunovExponent_add_lt hb
    filter_upwards [Matrix.eventually_forall_apply_le_add M hδ] with N hN
    exact (topLyapunovExponent_mono Q (by simpa using hN)).trans_lt hδb

/-! ### The almost sure convergence, locally uniform in the matrices -/

variable [IsProbabilityMeasure Q]

/-- **The almost sure convergence to the top Lyapunov exponent.** Let `Q` be a probability measure
on the sequences of letters of a finite alphabet with measurable singletons, for which the shift is
ergodic. For one family `M` of matrices with nonnegative entries indexed by the letters, for
`Q`-almost every `ω`, the logarithm of the sum of the entries of `M (ω 0) * ⋯ * M (ω (n - 1))`,
divided by `n`, tends to the top Lyapunov exponent of `M`. -/
theorem ae_tendsto_logSumPrefixProd_div (hQ : Ergodic (shift A) Q)
    (M : A → Matrix S S ℝ≥0) :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦ logSumPrefixProd M n ω / n) atTop
      (𝓝 (topLyapunovExponent Q M)) :=
  hQ.ae_tendsto_div_of_subadditive (fun n _ ↦ (measurable_logSumPrefixProd M n).aemeasurable)
    (lintegral_toENNReal_logSumPrefixProd_ne_top M 1)
    fun m _ n _ ↦ .of_forall (logSumPrefixProd_add_le M m n)

/-- **The almost sure convergence to the top Lyapunov exponent, locally uniform in the matrices.**
Let `Q` be a probability measure on the sequences of letters of a finite alphabet with measurable
singletons, for which the shift is ergodic. For `Q`-almost every `ω`, for all the families `M` of
matrices with nonnegative entries indexed by the letters, the logarithm of the sum of the entries of
`N (ω 0) * ⋯ * N (ω (n - 1))`, divided by `n`, tends to the top Lyapunov exponent of `M` when `n`
tends to infinity and the family `N` tends to `M`. The null set does not depend on `M`. -/
theorem ae_forall_tendsto_logSumPrefixProd_div (hQ : Ergodic (shift A) Q) :
    ∀ᵐ ω ∂Q, ∀ M : A → Matrix S S ℝ≥0,
      Tendsto (fun q : ℕ × (A → Matrix S S ℝ≥0) ↦ logSumPrefixProd q.2 q.1 ω / q.1)
        (atTop ×ˢ 𝓝 M) (𝓝 (topLyapunovExponent Q M)) := by
  -- Step 1: the upper bounds `c`, for one `c`, by comparison with `M + δ` near `M`
  have h1 (c : ℚ) : ∀ᵐ ω ∂Q, ∀ M ∈ {M : A → Matrix S S ℝ≥0 | topLyapunovExponent Q M < (c : ℝ)},
      ∀ᶠ q : ℕ × (A → Matrix S S ℝ≥0) in atTop ×ˢ 𝓝 M,
        logSumPrefixProd q.2 q.1 ω / q.1 < (c : ℝ) := by
    refine ae_forall_mem_eventually_prod_nhds
      (p := fun ω (n : ℕ) (N : A → Matrix S S ℝ≥0) ↦ logSumPrefixProd N n ω / n < (c : ℝ))
      fun M hM ↦ ?_
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_topLyapunovExponent_add_lt hM
    refine ⟨_, Matrix.eventually_forall_apply_le_add M hδ,
      (ae_tendsto_logSumPrefixProd_div hQ fun a ↦ M a + .of fun _ _ ↦ δ).mono fun ω hω ↦ ?_⟩
    filter_upwards [hω.eventually_lt_const hδc] with n hn N hN
    exact (EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
      (logSumPrefixProd_mono (by simpa using hN) n ω)).trans_lt hn
  -- Step 2: the lower bounds `c`, for one `c`, by comparison with `r • M` near `M`
  have h2 (c : ℚ) : ∀ᵐ ω ∂Q, ∀ M ∈ {M : A → Matrix S S ℝ≥0 | (c : ℝ) < topLyapunovExponent Q M},
      ∀ᶠ q : ℕ × (A → Matrix S S ℝ≥0) in atTop ×ˢ 𝓝 M,
        (c : ℝ) < logSumPrefixProd q.2 q.1 ω / q.1 := by
    refine ae_forall_mem_eventually_prod_nhds
      (p := fun ω (n : ℕ) (N : A → Matrix S S ℝ≥0) ↦ (c : ℝ) < logSumPrefixProd N n ω / n)
      fun M hM ↦ ?_
    obtain ⟨r, hr, hrc⟩ := exists_lt_one_lt_topLyapunovExponent_smul hM
    refine ⟨_, Matrix.eventually_forall_mul_apply_le M hr,
      (ae_tendsto_logSumPrefixProd_div hQ (r • M)).mono fun ω hω ↦ ?_⟩
    filter_upwards [hω.eventually_const_lt hrc] with n hn N hN
    exact hn.trans_le (EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
      (logSumPrefixProd_mono (by simpa using hN) n ω))
  -- Step 3: the rational bounds determine the limit
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with ω h1 h2 M
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, hbc, hc⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
    exact (h2 c M hc).mono fun _ h ↦ hbc.trans h
  · obtain ⟨c, hc, hcb⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
    exact (h1 c M hc).mono fun _ h ↦ h.trans hcb

end Lyapunov

end MeasureTheory
