/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.Ville.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.Probability.Distributions.Bernoulli
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Topology.Algebra.InfiniteSum.Real
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Ville's inequality for monotonic lower bounds and thresholds

Let `f` and `g` be nondecreasing on `ℕ` with `-f 0 < g 0`, that is, `0 < g 0 + f 0`. For a
supermartingale `M` bounded below by the nonincreasing curve `-f`, the probability that `M` ever
reaches the nondecreasing threshold `g` is at most
`1 - (g 0 - 𝔼[M 0]) / (g 0 + f 0) * ∏ n ≥ 1, (g n + f (n - 1)) / (g n + f n)`,
and this bound is attained by a martingale [KPL25, Theorem 2.1]. For a constant lower bound `0`
and a constant threshold `c`, the product is `1` and the bound is Ville's inequality
`𝔼[M 0] / c`.

The infinite product is `floorHuggerSurvival f g 0`. The floor-hugging martingale starts at
`-f 0` or at `g 0`; while it is on the floor `-f n`, it jumps to `g (n + 1)` with probability
`(f (n + 1) - f n) / (g (n + 1) + f (n + 1))`, the probability that makes it a martingale, and
otherwise stays on the floor `-f (n + 1)`; once it has jumped, it is constant.
`floorHuggerSurvival f g n` is the probability that it never jumps when it starts on the floor at
time `n`.

## Main definitions

* `ProbabilityTheory.floorHuggerSurvival f g n`: the product over `t ≥ n` of
  `(g (t + 1) + f t) / (g (t + 1) + f (t + 1))`.

## Main statements

* `ProbabilityTheory.hasProd_floorHuggerSurvival`: the product converges to
  `floorHuggerSurvival f g n`.
* `ProbabilityTheory.floorHuggerSurvival_const`: for a constant lower bound `c` and
  `g t + c ≠ 0` for `t > n`, `floorHuggerSurvival (fun _ ↦ c) g n = 1`.
* `ProbabilityTheory.floorHuggerSurvival_eq_mul`: `floorHuggerSurvival f g n` is the factor of
  time `n` times `floorHuggerSurvival f g (n + 1)`; `floorHuggerSurvival_nonneg` and
  `floorHuggerSurvival_le_one`: it lies in `[0, 1]`.
* `MeasureTheory.Supermartingale.measure_exists_le_le_of_monotone`: for a supermartingale `M`
  under a probability measure with `-f n ≤ M n` almost surely for every `n`,
  `P {∃ n, g n ≤ M n} ≤ 1 - (g 0 - 𝔼[M 0]) / (g 0 + f 0) * floorHuggerSurvival f g 0`
  [KPL25, Theorem 2.1(a)].
* `ProbabilityTheory.exists_martingale_measure_exists_le_eq`: for every `m ∈ [-f 0, g 0]` there
  are a probability measure on `ℕ → Bool` and a martingale `M` for its filtration
  `Filtration.piLE` with `-f n ≤ M n`, `𝔼[M 0] = m` and equality in the bound
  [KPL25, Theorem 2.1(b)].

## Implementation notes

The bound is Ville's inequality `MeasureTheory.Supermartingale.measure_exists_le_le` for the
nonnegative supermartingale `1 - (g n - M n) / (g n + f n) * floorHuggerSurvival f g n`
[KPL25, Lemma 2.2], which is at least `1` when `g n ≤ M n`. The floor-hugging martingale is built
from independent coins, the coin of time `0` choosing the starting point and the coin of time
`n + 1` the jump at time `n + 1`; the coin of time `n + 1` is independent of the first `n + 1`
coins (`ProbabilityTheory.setIntegral_comp_eval_succ_infinitePi`).

## References

* [KPL25] W. M. Koolen, M. F. Pérez-Ortiz and T. Lardy, *A generalisation of Ville's inequality
  to monotonic lower bounds and thresholds*, arXiv:2502.16019v1, 2025.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped ENNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

variable {f g : ℕ → ℝ}

/-! ### The survival probability of the floor-hugging martingale -/

/-- The probability that the floor-hugging martingale, started at time `n` on the floor `-f n`,
never reaches the threshold `g` [KPL25, (6)]: the product over `t ≥ n` of
`(g (t + 1) + f t) / (g (t + 1) + f (t + 1))`. -/
noncomputable def floorHuggerSurvival (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏' t, (g (t + n + 1) + f (t + n)) / (g (t + n + 1) + f (t + n + 1))

/-- `floorHuggerSurvival f g n` is the product over `t ≥ n` of
`(g (t + 1) + f t) / (g (t + 1) + f (t + 1))`, indexed from `0`. -/
lemma floorHuggerSurvival_def (f g : ℕ → ℝ) (n : ℕ) :
    floorHuggerSurvival f g n =
      ∏' t, (g (t + n + 1) + f (t + n)) / (g (t + n + 1) + f (t + n + 1)) :=
  (rfl)

/-- For a constant lower bound `c`, `floorHuggerSurvival (fun _ ↦ c) g n = 1` as soon as
`g t + c ≠ 0` for every `t > n`. -/
theorem floorHuggerSurvival_const (c : ℝ) {g : ℕ → ℝ} {n : ℕ} (hg : ∀ t, n < t → g t + c ≠ 0) :
    floorHuggerSurvival (fun _ ↦ c) g n = 1 := by
  rw [floorHuggerSurvival_def]
  exact (tprod_congr fun t ↦ div_self (hg (t + n + 1) (by omega))).trans tprod_one

/-- For nondecreasing `f` and `g` with `0 < g 0 + f 0`, every `g i + f j` is positive. -/
private lemma add_pos_of_monotone (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (i j : ℕ) : 0 < g i + f j :=
  h0.trans_le (add_le_add (hg (Nat.zero_le i)) (hf (Nat.zero_le j)))

/-- The factor of time `k` of `floorHuggerSurvival` is nonnegative. -/
private lemma factor_nonneg (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0) (k : ℕ) :
    0 ≤ (g (k + 1) + f k) / (g (k + 1) + f (k + 1)) :=
  div_nonneg (add_pos_of_monotone hf hg h0 _ _).le (add_pos_of_monotone hf hg h0 _ _).le

/-- The factor of time `k` of `floorHuggerSurvival` is at most `1`. -/
private lemma factor_le_one (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0) (k : ℕ) :
    (g (k + 1) + f k) / (g (k + 1) + f (k + 1)) ≤ 1 :=
  div_le_one_of_le₀ (by linarith [hf k.le_succ]) (add_pos_of_monotone hf hg h0 _ _).le

/-- The product defining `floorHuggerSurvival f g n` converges to it: its factors lie in
`[0, 1]`. -/
theorem hasProd_floorHuggerSurvival (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (n : ℕ) :
    HasProd (fun t ↦ (g (t + n + 1) + f (t + n)) / (g (t + n + 1) + f (t + n + 1)))
      (floorHuggerSurvival f g n) :=
  (Real.multipliable_of_nonneg_of_le_one (fun t ↦ factor_nonneg hf hg h0 (t + n))
    fun t ↦ factor_le_one hf hg h0 (t + n)).hasProd

/-- `floorHuggerSurvival f g n` is nonnegative. -/
theorem floorHuggerSurvival_nonneg (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (n : ℕ) : 0 ≤ floorHuggerSurvival f g n :=
  ge_of_tendsto' (hasProd_floorHuggerSurvival hf hg h0 n) fun _ ↦
    prod_nonneg fun t _ ↦ factor_nonneg hf hg h0 (t + n)

/-- `floorHuggerSurvival f g n` is at most `1`. -/
theorem floorHuggerSurvival_le_one (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (n : ℕ) : floorHuggerSurvival f g n ≤ 1 :=
  le_of_tendsto' (hasProd_floorHuggerSurvival hf hg h0 n) fun _ ↦
    prod_le_one₀ (fun t _ ↦ factor_nonneg hf hg h0 (t + n)) fun t _ ↦
      factor_le_one hf hg h0 (t + n)

/-- `floorHuggerSurvival f g n` is the factor of time `n` times `floorHuggerSurvival f g (n + 1)`
[KPL25, (6)]. -/
theorem floorHuggerSurvival_eq_mul (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (n : ℕ) :
    floorHuggerSurvival f g n =
      (g (n + 1) + f n) / (g (n + 1) + f (n + 1)) * floorHuggerSurvival f g (n + 1) := by
  have h := (hasProd_floorHuggerSurvival hf hg h0 (n + 1)).multipliable
  simp_rw [floorHuggerSurvival_def]
  rw [tprod_eq_zero_mul' (by simpa only [add_right_comm _ 1 n, add_assoc] using h)]
  simp only [zero_add, add_right_comm _ 1 n, add_assoc]

end ProbabilityTheory

/-! ### The bound -/

namespace MeasureTheory.Supermartingale

open ProbabilityTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {M : ℕ → Ω → ℝ} {f g : ℕ → ℝ}

/-- **Ville's inequality for monotonic lower bounds and thresholds** [KPL25, Theorem 2.1(a)]: for
nondecreasing `f` and `g` with `0 < g 0 + f 0` and a supermartingale `M` under a probability
measure with `-f n ≤ M n` almost surely for every `n`, the probability that `M n` reaches `g n`
at some time `n` is at most
`1 - (g 0 - 𝔼[M 0]) / (g 0 + f 0) * floorHuggerSurvival f g 0`. -/
theorem measure_exists_le_le_of_monotone [IsProbabilityMeasure μ] (hM : Supermartingale M 𝒢 μ)
    (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (hMf : ∀ n, ∀ᵐ ω ∂μ, -f n ≤ M n ω) :
    μ {ω | ∃ n, g n ≤ M n ω} ≤
      ENNReal.ofReal (1 - (g 0 - μ[M 0]) / (g 0 + f 0) * floorHuggerSurvival f g 0) := by
  have hpos := add_pos_of_monotone hf hg h0
  set s := floorHuggerSurvival f g
  -- `K n = 1 - (g n - M n) * a n` is the nonnegative supermartingale of [KPL25, (7)].
  set a : ℕ → ℝ := fun n ↦ s n / (g n + f n) with ha_def
  set K : ℕ → Ω → ℝ := fun n ω ↦ 1 - (g n - M n ω) * a n with hK_def
  have ha (n : ℕ) : 0 ≤ a n := div_nonneg (floorHuggerSurvival_nonneg hf hg h0 n) (hpos n n).le
  -- Step 1: the affine maps of `M` defining `K` decrease from time `n` to time `n + 1`.
  have hstep (n : ℕ) {x : ℝ} (hx : -f n ≤ x) :
      1 - (g (n + 1) - x) * a (n + 1) ≤ 1 - (g n - x) * a n := by
    have key : (g n - x) * (g (n + 1) + f n) ≤ (g (n + 1) - x) * (g n + f n) := by
      nlinarith [hg n.le_succ]
    have h : (g n - x) * a n =
        (g n - x) * (g (n + 1) + f n) / (g n + f n) * a (n + 1) := by
      simp only [ha_def, s, floorHuggerSurvival_eq_mul hf hg h0 n]
      field_simp
    rw [h]
    gcongr
    · exact ha _
    · exact (div_le_iff₀ (hpos n n)).2 key
  -- Step 2: the integrals of the affine maps of `M`.
  have haff_int (k : ℕ) (c b : ℝ) : Integrable (fun ω ↦ 1 - (c - M k ω) * b) μ :=
    (integrable_const 1).sub (((integrable_const c).sub (hM.integrable k)).mul_const b)
  have haff (A : Set Ω) (k : ℕ) (c b : ℝ) :
      ∫ ω in A, (1 - (c - M k ω) * b) ∂μ = μ.real A * (1 - c * b) + b * ∫ ω in A, M k ω ∂μ := by
    have h : (fun ω ↦ 1 - (c - M k ω) * b) = fun ω ↦ (1 - c * b) + b * M k ω := by
      ext ω
      ring
    rw [h, integral_add (integrable_const _) ((hM.integrable k).integrableOn.const_mul _),
      setIntegral_const, integral_const_mul, smul_eq_mul]
  -- Step 3: `K` is a supermartingale.
  have hK : Supermartingale K 𝒢 μ := by
    refine supermartingale_of_setIntegral_succ_le (fun n ↦ ?_) (fun n ↦ haff_int n _ _)
      fun n A hA ↦ ?_
    · exact stronglyMeasurable_const.sub
        ((stronglyMeasurable_const.sub (hM.stronglyAdapted n)).mul stronglyMeasurable_const)
    calc ∫ ω in A, K (n + 1) ω ∂μ
        = μ.real A * (1 - g (n + 1) * a (n + 1)) + a (n + 1) * ∫ ω in A, M (n + 1) ω ∂μ :=
          haff A (n + 1) _ _
      _ ≤ μ.real A * (1 - g (n + 1) * a (n + 1)) + a (n + 1) * ∫ ω in A, M n ω ∂μ :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hM.setIntegral_le n.le_succ hA) (ha _)) _
      _ = ∫ ω in A, (1 - (g (n + 1) - M n ω) * a (n + 1)) ∂μ := (haff A n _ _).symm
      _ ≤ ∫ ω in A, K n ω ∂μ :=
          setIntegral_mono_ae (haff_int n _ _).integrableOn (haff_int n _ _).integrableOn
            (by filter_upwards [hMf n] with ω hω using hstep n hω)
  -- Step 4: `K` is nonnegative, and at least `1` where `M` reaches `g`.
  have hK0 (n : ℕ) : 0 ≤ᵐ[μ] K n := by
    filter_upwards [hMf n] with ω hω
    have h1 : (g n + f n) * a n ≤ 1 := by
      rw [ha_def, mul_div_cancel₀ _ (hpos n n).ne']
      exact floorHuggerSurvival_le_one hf hg h0 n
    have h2 : (g n - M n ω) * a n ≤ (g n + f n) * a n :=
      mul_le_mul_of_nonneg_right (by linarith) (ha n)
    simp only [Pi.zero_apply, hK_def, sub_nonneg]
    linarith
  calc μ {ω | ∃ n, g n ≤ M n ω}
      ≤ μ {ω | ∃ n, 1 ≤ K n ω} := measure_mono fun ω ⟨n, hn⟩ ↦
        ⟨n, by nlinarith [ha n]⟩
    _ ≤ ENNReal.ofReal (μ[K 0] / 1) := hK.measure_exists_le_le hK0 one_pos
    _ = ENNReal.ofReal (1 - (g 0 - μ[M 0]) / (g 0 + f 0) * s 0) := by
        rw [div_one, ← setIntegral_univ, haff, setIntegral_univ, probReal_univ, ha_def]
        congr 1
        ring

end MeasureTheory.Supermartingale

/-! ### The floor-hugging martingale -/

namespace ProbabilityTheory

variable {f g : ℕ → ℝ} {m : ℝ}

/-- The probability that the coin of time `k` of the floor-hugging martingale shows `true`: the
probability `(m + f 0) / (g 0 + f 0)` to start at `g 0` rather than on the floor `-f 0`, and at
time `k + 1` the probability `(f (k + 1) - f k) / (g (k + 1) + f (k + 1))` to jump from the floor
to `g (k + 1)` [KPL25, (5)]. -/
private noncomputable def coinProb (f g : ℕ → ℝ) (m : ℝ) : ℕ → ℝ
  | 0 => (m + f 0) / (g 0 + f 0)
  | k + 1 => (f (k + 1) - f k) / (g (k + 1) + f (k + 1))

/-- The law of the coin of time `k` of the floor-hugging martingale. -/
private noncomputable abbrev coinLaw (f g : ℕ → ℝ) (m : ℝ) (k : ℕ) : Measure Bool :=
  Ber(true, false, Set.projIcc 0 1 zero_le_one (coinProb f g m k))

/-- The floor-hugging martingale, as a function of the coins: it starts at `g 0` or `-f 0`
according to the coin of time `0`; while it is on the floor, it jumps at time `n + 1` to
`g (n + 1)` if the coin of time `n + 1` shows `true`, and otherwise stays on the floor
`-f (n + 1)`; once it has jumped, it is constant. -/
private noncomputable def floorHugger (f g : ℕ → ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0, ω => if ω 0 then g 0 else -f 0
  | n + 1, ω =>
    if ∀ k ≤ n, ω k = false then (if ω (n + 1) then g (n + 1) else -f (n + 1))
    else floorHugger f g n ω

private lemma floorHugger_zero (ω : ℕ → Bool) :
    floorHugger f g 0 ω = if ω 0 then g 0 else -f 0 :=
  (rfl)

private lemma floorHugger_succ (n : ℕ) (ω : ℕ → Bool) :
    floorHugger f g (n + 1) ω =
      if ∀ k ≤ n, ω k = false then (if ω (n + 1) then g (n + 1) else -f (n + 1))
      else floorHugger f g n ω :=
  (rfl)

/-- On the floor up to time `n`, the floor-hugging martingale at time `n + 1` is read off the coin
of time `n + 1`. -/
private lemma floorHugger_succ_of_forall {n : ℕ} {ω : ℕ → Bool} (h : ∀ k ≤ n, ω k = false) :
    floorHugger f g (n + 1) ω = if ω (n + 1) then g (n + 1) else -f (n + 1) := by
  rw [floorHugger_succ, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Off the floor at time `n`, the floor-hugging martingale is constant from time `n` on. -/
private lemma floorHugger_succ_of_not_forall {n : ℕ} {ω : ℕ → Bool}
    (h : ¬∀ k ≤ n, ω k = false) : floorHugger f g (n + 1) ω = floorHugger f g n ω := by
  rw [floorHugger_succ, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The coin probabilities lie in `[0, 1]`. -/
private lemma coinProb_mem_Icc (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (hm : m ∈ Set.Icc (-f 0) (g 0)) (k : ℕ) : coinProb f g m k ∈ Set.Icc 0 1 := by
  have hpos := add_pos_of_monotone hf hg h0
  cases k with
  | zero =>
    exact ⟨div_nonneg (by linarith [hm.1]) h0.le, div_le_one_of_le₀ (by linarith [hm.2]) h0.le⟩
  | succ k =>
    refine ⟨div_nonneg (by linarith [hf k.le_succ]) (hpos _ _).le, div_le_one_of_le₀ ?_
      (hpos _ _).le⟩
    linarith [hpos (k + 1) k]

/-- The expectation of a function of a coin. -/
private lemma integral_coinLaw (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (hm : m ∈ Set.Icc (-f 0) (g 0)) (k : ℕ) (φ : Bool → ℝ) :
    ∫ b, φ b ∂coinLaw f g m k = coinProb f g m k * φ true + (1 - coinProb f g m k) * φ false := by
  rw [integral_bernoulliMeasure, Set.projIcc_of_mem _ (coinProb_mem_Icc hf hg h0 hm k)]
  simp only [smul_eq_mul]

/-- The real mass of `false` under the coin of time `k`. -/
private lemma measureReal_coinLaw_false (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (hm : m ∈ Set.Icc (-f 0) (g 0)) (k : ℕ) :
    (coinLaw f g m k).real {false} = 1 - coinProb f g m k := by
  simp [Set.projIcc_of_mem _ (coinProb_mem_Icc hf hg h0 hm k)]

/-- On the floor up to time `n`, the floor-hugging martingale is `-f n`. -/
private lemma floorHugger_of_forall {n : ℕ} {ω : ℕ → Bool} (hω : ∀ k ≤ n, ω k = false) :
    floorHugger f g n ω = -f n := by
  induction n with
  | zero => simp [floorHugger_zero, hω 0 le_rfl]
  | succ n ih =>
    rw [floorHugger_succ_of_forall fun k hk ↦ hω k (hk.trans n.le_succ), hω (n + 1) le_rfl]
    simp

/-- The floor-hugging martingale stays above the floor. -/
private lemma neg_le_floorHugger (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (n : ℕ) (ω : ℕ → Bool) : -f n ≤ floorHugger f g n ω := by
  have hpos := add_pos_of_monotone hf hg h0
  induction n with
  | zero =>
    rw [floorHugger_zero]
    split_ifs <;> linarith [hpos 0 0]
  | succ n ih =>
    rw [floorHugger_succ]
    split_ifs
    · linarith [hpos (n + 1) (n + 1)]
    · exact le_rfl
    · linarith [hf n.le_succ]

/-- The floor-hugging martingale stays below the threshold. -/
private lemma floorHugger_le (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (n : ℕ) (ω : ℕ → Bool) : floorHugger f g n ω ≤ g n := by
  have hpos := add_pos_of_monotone hf hg h0
  induction n with
  | zero =>
    rw [floorHugger_zero]
    split_ifs <;> linarith [hpos 0 0]
  | succ n ih =>
    rw [floorHugger_succ]
    split_ifs
    · exact le_rfl
    · linarith [hpos (n + 1) (n + 1)]
    · linarith [hg n.le_succ]

/-- Off the floor at time `n`, the floor-hugging martingale has jumped to the threshold at some
time `k ≤ n`. -/
private lemma exists_floorHugger_eq {n : ℕ} {ω : ℕ → Bool} (hω : ¬∀ k ≤ n, ω k = false) :
    ∃ k ≤ n, floorHugger f g k ω = g k := by
  induction n with
  | zero =>
    have h : ω 0 = true := by simpa using hω
    exact ⟨0, le_rfl, by simp [floorHugger_zero, h]⟩
  | succ n ih =>
    by_cases hn : ∀ k ≤ n, ω k = false
    · have h : ω (n + 1) = true := by
        by_contra h
        refine hω fun k hk ↦ ?_
        rcases Nat.le_succ_iff.1 hk with hk | rfl
        · exact hn k hk
        · simpa using h
      exact ⟨n + 1, le_rfl, by simp [floorHugger_succ_of_forall hn, h]⟩
    · obtain ⟨k, hk, h⟩ := ih hn
      exact ⟨k, hk.trans n.le_succ, h⟩

/-- The event that the floor-hugging martingale reaches the threshold is the event that one of the
coins shows `true`. -/
private lemma setOf_exists_le_floorHugger (hf : Monotone f) (hg : Monotone g)
    (h0 : 0 < g 0 + f 0) :
    {ω | ∃ n, g n ≤ floorHugger f g n ω} = {ω | ∀ n, ω n = false}ᶜ := by
  have hpos := add_pos_of_monotone hf hg h0
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  constructor
  · rintro ⟨n, hn⟩ hω
    rw [floorHugger_of_forall fun k _ ↦ hω k] at hn
    linarith [hpos n n]
  · intro hω
    push Not at hω
    obtain ⟨n, hn⟩ := hω
    obtain ⟨k, -, hk⟩ := exists_floorHugger_eq (f := f) (g := g) (n := n) fun h ↦ hn (h n le_rfl)
    exact ⟨k, hk.ge⟩

/-- The event that the coins `0, …, n` show `false` is measurable at time `n` of
`Filtration.piLE`. -/
private lemma measurableSet_piLE_forall_eq_false (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool) n] {ω | ∀ k ≤ n, ω k = false} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
    Filtration.measurable_piLE_apply (X := fun _ : ℕ ↦ Bool) hk (measurableSet_singleton false)

/-- The floor-hugging martingale is adapted to `Filtration.piLE`. -/
private lemma measurable_piLE_floorHugger (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Bool) n] (floorHugger f g n) := by
  induction n with
  | zero =>
    have h : floorHugger f g 0 = (fun b : Bool ↦ if b then g 0 else -f 0) ∘ fun ω ↦ ω 0 :=
      funext floorHugger_zero
    rw [h]
    exact Measurable.of_discrete.comp (Filtration.measurable_piLE_apply le_rfl)
  | succ n ih =>
    have h : floorHugger f g (n + 1) = fun ω ↦
        if ∀ k ≤ n, ω k = false then (if ω (n + 1) then g (n + 1) else -f (n + 1))
        else floorHugger f g n ω :=
      funext (floorHugger_succ n)
    rw [h]
    refine Measurable.ite (Filtration.mono _ n.le_succ _ (measurableSet_piLE_forall_eq_false n))
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then g (n + 1) else -f (n + 1))).comp
        (Filtration.measurable_piLE_apply le_rfl)) ?_
    exact ih.mono (Filtration.mono _ n.le_succ) le_rfl

/-- The floor-hugging martingale is a martingale for the product of the coin laws. -/
private lemma martingale_floorHugger (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    Martingale (floorHugger f g) (Filtration.piLE (X := fun _ : ℕ ↦ Bool))
      (Measure.infinitePi (coinLaw f g m)) := by
  have hpos := add_pos_of_monotone hf hg h0
  have hmeas (n : ℕ) : Measurable (floorHugger f g n) :=
    (measurable_piLE_floorHugger n).mono (Filtration.le _ n) le_rfl
  have hint (n : ℕ) : Integrable (floorHugger f g n) (Measure.infinitePi (coinLaw f g m)) :=
    LMLExplore.integrable_of_abs_le (hmeas n) (fun ω ↦ abs_le_max_abs_abs
      (neg_le_floorHugger hf hg h0 n ω) (floorHugger_le hf hg h0 n ω)) _
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (measurable_piLE_floorHugger n).stronglyMeasurable) hint fun n A hA ↦ ?_
  set L : Set (ℕ → Bool) := {ω | ∀ k ≤ n, ω k = false}
  set φ : Bool → ℝ := fun b ↦ (if b then g (n + 1) else -f (n + 1)) + f n
  -- Step 1: the increment of time `n + 1` is `φ` of the coin of time `n + 1` on the floor.
  have hsucc : floorHugger f g (n + 1) = fun ω ↦ floorHugger f g n ω + L.indicator
      (fun ω ↦ φ (ω (n + 1))) ω := by
    ext ω
    by_cases hω : ∀ k ≤ n, ω k = false
    · rw [Set.indicator_of_mem hω, floorHugger_succ_of_forall hω, floorHugger_of_forall hω]
      ring
    · rw [Set.indicator_of_notMem hω, add_zero, floorHugger_succ_of_not_forall hω]
  -- Step 2: the coin of time `n + 1` is independent of time `n`, and `φ` has mean zero.
  have hφ : ∫ b, φ b ∂coinLaw f g m (n + 1) = 0 := by
    rw [integral_coinLaw hf hg h0 hm]
    simp only [φ, coinProb, ite_true, Bool.false_eq_true, ite_false]
    field_simp [(hpos (n + 1) (n + 1)).ne']
    ring
  have hL : MeasurableSet L := Filtration.le _ n _ (measurableSet_piLE_forall_eq_false n)
  have hφint : Integrable (L.indicator fun ω ↦ φ (ω (n + 1)))
      (Measure.infinitePi (coinLaw f g m)) :=
    (LMLExplore.integrable_of_abs_le (B := max |φ true| |φ false|)
      ((Measurable.of_discrete (f := φ)).comp (measurable_pi_apply (n + 1)))
      (fun ω ↦ by
        rw [Function.comp_apply]
        cases ω (n + 1)
        exacts [le_max_right (|φ true|) _, le_max_left _ (|φ false|)]) _).indicator hL
  rw [hsucc, integral_add (hint n).integrableOn hφint.integrableOn, setIntegral_indicator hL,
    setIntegral_comp_eval_succ_infinitePi (coinLaw f g m)
      Measurable.of_discrete.aestronglyMeasurable
      (hA.inter (measurableSet_piLE_forall_eq_false n)), hφ, smul_zero, add_zero]

/-- The floor-hugging martingale starts with mean `m`. -/
private lemma integral_floorHugger_zero (hf : Monotone f) (hg : Monotone g) (h0 : 0 < g 0 + f 0)
    (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    ∫ ω, floorHugger f g 0 ω ∂Measure.infinitePi (coinLaw f g m) = m := by
  have h := integral_map (μ := Measure.infinitePi (coinLaw f g m))
    (measurable_pi_apply 0).aemeasurable
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then g 0 else -f 0)).aestronglyMeasurable
  rw [(measurePreserving_eval_infinitePi (coinLaw f g m) 0).map_eq,
    integral_coinLaw hf hg h0 hm] at h
  simp only [floorHugger_zero, ← h, coinProb, ite_true, Bool.false_eq_true, ite_false]
  field_simp [h0.ne']
  ring

/-- The probability that the coins `0, …, n` all show `false`. -/
private lemma measureReal_forall_lt_eq_false (hf : Monotone f) (hg : Monotone g)
    (h0 : 0 < g 0 + f 0) (hm : m ∈ Set.Icc (-f 0) (g 0)) (N : ℕ) :
    (Measure.infinitePi (coinLaw f g m)).real {ω | ∀ k < N + 1, ω k = false} =
      (g 0 - m) / (g 0 + f 0) *
        ∏ k ∈ range N, (g (k + 1) + f k) / (g (k + 1) + f (k + 1)) := by
  have hpos := add_pos_of_monotone hf hg h0
  have h : {ω : ℕ → Bool | ∀ k < N + 1, ω k = false} =
      Set.pi (range (N + 1) : Finset ℕ) fun _ ↦ {false} := by
    ext ω
    simp
  rw [h, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod, prod_range_succ', mul_comm]
  simp only [← measureReal_def, measureReal_coinLaw_false hf hg h0 hm]
  congr 1
  · simp only [coinProb]
    field_simp [h0.ne']
    ring
  · refine prod_congr rfl fun k _ ↦ ?_
    simp only [coinProb]
    field_simp [(hpos (k + 1) (k + 1)).ne']
    ring

/-- The floor-hugging martingale reaches the threshold with probability
`1 - (g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0`. -/
private lemma measure_exists_le_floorHugger (hf : Monotone f) (hg : Monotone g)
    (h0 : 0 < g 0 + f 0) (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    Measure.infinitePi (coinLaw f g m) {ω | ∃ n, g n ≤ floorHugger f g n ω} =
      ENNReal.ofReal (1 - (g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0) := by
  set B : ℕ → Set (ℕ → Bool) := fun N ↦ {ω | ∀ k < N + 1, ω k = false}
  have hB (N : ℕ) : MeasurableSet (B N) :=
    Filtration.le _ N _ (by simpa only [B, Nat.lt_succ_iff] using
      measurableSet_piLE_forall_eq_false N)
  have hBinter : ⋂ N, B N = {ω | ∀ n, ω n = false} := by
    ext ω
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h n ↦ h n n n.lt_succ_self, fun h N k _ ↦ h k⟩
  -- The probabilities of the events `B N` decrease to the probability that no coin shows `true`.
  have h1 : Tendsto (fun N ↦ (Measure.infinitePi (coinLaw f g m)).real (B N)) atTop
      (𝓝 ((Measure.infinitePi (coinLaw f g m)).real {ω | ∀ n, ω n = false})) := by
    rw [← hBinter]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (fun N ↦ (hB N).nullMeasurableSet)
      (fun N N' hNN' ω hω k hk ↦ hω k (hk.trans_le (Nat.succ_le_succ hNN'))) ⟨0, by finiteness⟩)
  have h2 : Tendsto (fun N ↦ (Measure.infinitePi (coinLaw f g m)).real (B N)) atTop
      (𝓝 ((g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0)) := by
    simp only [B, measureReal_forall_lt_eq_false hf hg h0 hm]
    refine ((hasProd_floorHuggerSurvival hf hg h0 0).tendsto_prod_nat).const_mul _ |>.congr ?_
    intro N
    simp only [add_zero]
  rw [setOf_exists_le_floorHugger hf hg h0, ← ofReal_measureReal, probReal_compl_eq_one_sub
    (by simpa only [← hBinter] using MeasurableSet.iInter hB), tendsto_nhds_unique h1 h2]

/-- **Ville's inequality for monotonic lower bounds and thresholds is sharp**
[KPL25, Theorem 2.1(b)]: for nondecreasing `f` and `g` with `0 < g 0 + f 0` and every
`m ∈ [-f 0, g 0]`, there are a probability measure on `ℕ → Bool` and a martingale `M` for its
filtration `Filtration.piLE` with `-f n ≤ M n` everywhere for every `n` and `𝔼[M 0] = m`, for
which the probability that `M n` reaches `g n` at some time `n` is
`1 - (g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0`. -/
theorem exists_martingale_measure_exists_le_eq (hf : Monotone f) (hg : Monotone g)
    (h0 : 0 < g 0 + f 0) (hm : m ∈ Set.Icc (-f 0) (g 0)) :
    ∃ (P : Measure (ℕ → Bool)) (M : ℕ → (ℕ → Bool) → ℝ), IsProbabilityMeasure P ∧
      Martingale M (Filtration.piLE (X := fun _ : ℕ ↦ Bool)) P ∧ (∀ n ω, -f n ≤ M n ω) ∧
      P[M 0] = m ∧
      P {ω | ∃ n, g n ≤ M n ω} =
        ENNReal.ofReal (1 - (g 0 - m) / (g 0 + f 0) * floorHuggerSurvival f g 0) :=
  ⟨Measure.infinitePi (coinLaw f g m), floorHugger f g, inferInstance,
    martingale_floorHugger hf hg h0 hm, neg_le_floorHugger hf hg h0,
    integral_floorHugger_zero hf hg h0 hm, measure_exists_le_floorHugger hf hg h0 hm⟩

end ProbabilityTheory
