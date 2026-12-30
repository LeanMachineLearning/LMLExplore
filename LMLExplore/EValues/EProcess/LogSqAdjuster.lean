/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Adjuster
public import Mathlib.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.Asymptotics.ExpGrowth.PartialSups
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The adjuster `x ↦ 2 x / (2 + log x) ^ 2`

An adjuster `A` turns the running maximum of an e-process `E` into the e-process
`A (max 1 (partialSups E n))` (`ProbabilityTheory.IsEProcess.isEProcess_comp_max_partialSups`). The
function `x ↦ 2 x / (2 + log x) ^ 2` is an admissible adjuster. In logarithm it costs only
`2 log (2 + log x) - log 2`, so it keeps the exponential rates of the sequences that are at least
`1`. So the adjusted running maximum of a process has the exponential rate `ℓ` of the process, for
`ℓ ≥ 0` and if an infinite value of the process forces `ℓ = ∞`.

## Main definitions

* `ProbabilityTheory.logSqAdjuster`: the function `x ↦ 2 x / (2 + log x) ^ 2` on `[0, ∞]`, with
  value `∞` at `∞`.

## Main statements

* `ProbabilityTheory.isAdmissibleAdjuster_logSqAdjuster`: it is an admissible adjuster.
* `ProbabilityTheory.inv_two_le_logSqAdjuster`: on `[1, ∞]` it is at least its value `1 / 2` at `1`.
* `ProbabilityTheory.expGrowthInf_logSqAdjuster`, `ProbabilityTheory.expGrowthSup_logSqAdjuster`:
  it keeps the lower and the upper exponential growth, the lower and the upper limits of
  `log (v n) / n`, of a sequence `v` that is eventually at least `1`.
* `ProbabilityTheory.tendsto_log_logSqAdjuster_max_one_partialSups_div`: if `log (M k) / k` tends to
  `ℓ ∈ [0, ∞]` and an infinite value of `M` forces `ℓ = ∞`, then the adjusted running maximum of `M`
  up to the index `n / m` has the rate `ℓ / m` in `n`, for `m ≠ 0` [EVR26, Note 71].

## Implementation notes

The running maximum `partialSups M n = ⨆ k ≤ n, M k` is taken with `1`, as in the lifting of
e-processes, so that nothing is assumed on `M 0`; for `1 ≤ M 0` it is `partialSups M n` itself. The
condition on the infinite values of `M` holds when `M` has none, and when they are absorbing. It
cannot be removed: the sequence `∞, 1, 1, …` has the rate `0`, and its running maximum is `∞` at all
times.

Adapted from `EValuesResearch/ForLMLExplore/EValues/EProcess/LogSqAdjuster.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 71, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open MeasureTheory Filter Set ExpGrowth
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {x : ℝ≥0∞} {v M : ℕ → ℝ≥0∞} {ℓ : EReal}

/-! ### The adjuster -/

/-- The **logarithmic adjuster** `x ↦ 2 x / (2 + log x) ^ 2`, with value `∞` at `∞`. An adjuster is
applied on `[1, ∞]`: the values below `1` play no role. -/
noncomputable def logSqAdjuster (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ∞ then ∞ else ENNReal.ofReal (2 * x.toReal / (2 + Real.log x.toReal) ^ 2)

/-- The value of the logarithmic adjuster at `∞` is `∞`. -/
@[simp]
lemma logSqAdjuster_top : logSqAdjuster ∞ = ∞ := by
  simp [logSqAdjuster]

/-- The value of the logarithmic adjuster at a finite argument. -/
lemma logSqAdjuster_of_ne_top (hx : x ≠ ∞) :
    logSqAdjuster x = ENNReal.ofReal (2 * x.toReal / (2 + Real.log x.toReal) ^ 2) := by
  simp [logSqAdjuster, hx]

/-- The value of the logarithmic adjuster at a nonnegative real number. -/
lemma logSqAdjuster_ofReal {x : ℝ} (hx : 0 ≤ x) :
    logSqAdjuster (ENNReal.ofReal x) = ENNReal.ofReal (2 * x / (2 + Real.log x) ^ 2) := by
  rw [logSqAdjuster_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

/-- The value of the logarithmic adjuster at `1` is `1 / 2`. -/
@[simp]
lemma logSqAdjuster_one : logSqAdjuster 1 = 2⁻¹ := by
  rw [← ENNReal.ofReal_one, logSqAdjuster_ofReal zero_le_one, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos two_pos]
  norm_num

/-- The logarithmic adjuster is measurable. -/
@[fun_prop]
lemma measurable_logSqAdjuster : Measurable logSqAdjuster := by
  unfold logSqAdjuster
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

/-- The function `x ↦ 2 x / (2 + log x) ^ 2` is monotone on `[1, ∞)`. -/
private lemma monotoneOn_two_mul_div_two_add_log_sq :
    MonotoneOn (fun x : ℝ ↦ 2 * x / (2 + Real.log x) ^ 2) (Ici 1) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  -- `log (y / x) = 2 log s ≤ 2 (s - 1)` for `s = √(y / x) ≥ 1`
  set s := √(y / x) with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 hxy)
  have hsq : s ^ 2 * x = y := by
    rw [hs, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by linarith)]
  have h_log : Real.log y = 2 * Real.log s + Real.log x := by
    rw [← hsq, Real.log_mul (by positivity) (by linarith), Real.log_pow, Nat.cast_ofNat]
  have h_le : 2 + Real.log y ≤ (2 + Real.log x) * s := by
    nlinarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hs1)]
  beta_reduce
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 2 * x * (2 + Real.log y) ^ 2 ≤ 2 * x * ((2 + Real.log x) * s) ^ 2 := by gcongr
    _ = 2 * y * (2 + Real.log x) ^ 2 := by rw [← hsq]; ring

/-- The logarithmic adjuster is monotone on `[1, ∞]`. -/
private lemma monotoneOn_logSqAdjuster : MonotoneOn logSqAdjuster (Ici 1) := by
  intro x hx y hy hxy
  rcases eq_or_ne y ∞ with rfl | hyt
  · simp
  have hxt : x ≠ ∞ := ne_top_of_le_ne_top hyt hxy
  rw [mem_Ici] at hx hy
  rw [logSqAdjuster_of_ne_top hxt, logSqAdjuster_of_ne_top hyt]
  refine ENNReal.ofReal_le_ofReal (monotoneOn_two_mul_div_two_add_log_sq ?_ ?_
    (ENNReal.toReal_mono hyt hxy))
  · simpa using ENNReal.toReal_mono hxt hx
  · simpa using ENNReal.toReal_mono hyt hy

/-- The logarithmic adjuster is at least `1 / 2`, its value at `1`, on `[1, ∞]`. -/
lemma inv_two_le_logSqAdjuster (hx : 1 ≤ x) : 2⁻¹ ≤ logSqAdjuster x :=
  logSqAdjuster_one ▸ monotoneOn_logSqAdjuster self_mem_Ici hx hx

/-- The logarithmic adjuster is continuous at every point of `[1, ∞]`. -/
lemma continuousAt_logSqAdjuster (hx : 1 ≤ x) : ContinuousAt logSqAdjuster x := by
  rcases eq_or_ne x ∞ with rfl | hxt
  · -- unfold `ContinuousAt` to a limit: `A (exp (t - 2)) = 2 exp (-2) exp t / t ^ 2` tends to `∞`
    -- with `t`, and `A` is monotone
    rw [ContinuousAt, logSqAdjuster_top, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro c
    obtain ⟨t, htc, ht⟩ := (((Real.tendsto_mul_exp_add_div_pow_atTop (2 * Real.exp (-2)) 0 2
      (by positivity)).eventually_gt_atTop (c : ℝ)).and (eventually_ge_atTop 2)).exists
    have h1 : 1 ≤ ENNReal.ofReal (Real.exp (t - 2)) := by simpa using ht
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := Real.exp (t - 2)))] with y hy
    rw [mem_Ioi] at hy
    refine lt_of_lt_of_le ?_ (monotoneOn_logSqAdjuster h1 (h1.trans hy.le) hy.le)
    rw [logSqAdjuster_ofReal (Real.exp_pos _).le, Real.log_exp, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.coe_nonneg).2 (htc.trans_eq ?_)
    rw [sub_eq_neg_add, Real.exp_add]
    ring
  · have hx1 : 1 ≤ x.toReal := by simpa using ENNReal.toReal_mono hxt hx
    have h_log := Real.log_nonneg hx1
    have h := ENNReal.continuousAt_toReal hxt
    have h_cont : ContinuousAt
        (fun y : ℝ≥0∞ ↦ ENNReal.ofReal (2 * y.toReal / (2 + Real.log y.toReal) ^ 2)) x :=
      ENNReal.continuous_ofReal.continuousAt.comp ((h.const_mul 2).div
        ((continuousAt_const.add (h.log (by linarith))).pow 2) (by positivity))
    refine h_cont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hxt] with y hy using (logSqAdjuster_of_ne_top hy).symm

/-- The integral `∫₁^∞ A x / x ^ 2 dx` of the logarithmic adjuster is `1`. -/
private lemma setLIntegral_logSqAdjuster :
    ∫⁻ x in Ioi (1 : ℝ), logSqAdjuster (ENNReal.ofReal x) / ENNReal.ofReal (x ^ 2) = 1 := by
  -- `-2 / (2 + log x)` is a primitive of `2 / (x (2 + log x) ^ 2)`
  have hderiv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt (fun x ↦ -(2 / (2 + Real.log x)))
      (2 / (x * (2 + Real.log x) ^ 2)) x := by
    intro x hx
    rw [mem_Ici] at hx
    have h0 : 2 + Real.log x ≠ 0 := by linarith [Real.log_nonneg hx]
    have hx0 : x ≠ 0 := by linarith
    convert ((hasDerivAt_const x (2 : ℝ)).div ((Real.hasDerivAt_log hx0).const_add 2) h0).neg
      using 1
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ 2 / (x * (2 + Real.log x) ^ 2) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans (mem_Ioi.1 hx)
    positivity
  have hlim : Tendsto (fun x ↦ -(2 / (2 + Real.log x))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ (2 : ℝ) Real.tendsto_log_atTop) (a := (2 : ℝ))).neg
  calc ∫⁻ x in Ioi (1 : ℝ), logSqAdjuster (ENNReal.ofReal x) / ENNReal.ofReal (x ^ 2)
      = ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (2 / (x * (2 + Real.log x) ^ 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := zero_lt_one.trans (mem_Ioi.1 hx)
        rw [logSqAdjuster_ofReal hx0.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp
    _ = ENNReal.ofReal (∫ x in Ioi (1 : ℝ), 2 / (x * (2 + Real.log x) ^ 2)) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim) ?_).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hpos x hx
    _ = 1 := by
        rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
        simp

/-- **The logarithmic adjuster is an admissible adjuster.** -/
theorem isAdmissibleAdjuster_logSqAdjuster : IsAdmissibleAdjuster logSqAdjuster where
  monotoneOn := monotoneOn_logSqAdjuster
  lintegral_le_one := setLIntegral_logSqAdjuster.le
  continuousWithinAt_Ioi _ hx := (continuousAt_logSqAdjuster hx).continuousWithinAt
  apply_top := logSqAdjuster_top
  lintegral_eq_one := setLIntegral_logSqAdjuster

/-! ### Exponential rates -/

/-- If `s < r`, then for large `n` the logarithmic adjuster is at least `exp (s n)` at every
`x ≥ 1` with `x ≥ exp (r n)`. -/
private lemma eventually_exp_mul_le_logSqAdjuster {r s : EReal} (hsr : s < r) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 1 ≤ x → EReal.exp (r * n) ≤ x →
      EReal.exp (s * n) ≤ logSqAdjuster x := by
  -- replace `s` and `r` by reals `s' < q`, with `q ≥ 0`
  obtain ⟨s', hs, hs'⟩ := EReal.lt_iff_exists_real_btwn.1 hsr
  obtain ⟨r', hr', hr⟩ := EReal.lt_iff_exists_real_btwn.1 hs'
  rw [EReal.coe_lt_coe_iff] at hr'
  set q := max r' 0
  have hq0 : 0 ≤ q := le_max_right _ _
  have hqs : 0 < (q - s') / 2 := half_pos (sub_pos.2 (hr'.trans_le (le_max_left _ _)))
  have h_exp (t : ℝ) (n : ℕ) : EReal.exp (t * n) = ENNReal.ofReal (Real.exp (t * n)) := by
    rw [← EReal.exp_coe, EReal.coe_mul, EReal.coe_natCast]
  -- `log (2 + q n) = o(n)`
  have h_log : Tendsto (fun n : ℕ ↦ Real.log (1 + q * n + 1) / n) atTop (𝓝 0) := by
    refine Real.tendsto_log_add_one_div_natCast (x := q) (fun n ↦ by positivity) ?_
    simpa using LMLExplore.tendsto_div_natCast_of_abs_sub_mul_le (u := fun n ↦ 1 + q * n) (c := 1)
      fun n ↦ by simp [mul_comm]
  filter_upwards [h_log.eventually_le_const hqs, eventually_gt_atTop 0] with n hn hn0 x hx1 hx
  have h_qx : ENNReal.ofReal (Real.exp (q * n)) ≤ x := by
    rcases le_total r' 0 with h0 | h0
    · simpa [q, max_eq_right h0] using hx1
    · rw [← h_exp, show q = r' from max_eq_left h0]
      exact le_trans (by gcongr) hx
  calc EReal.exp (s * n) ≤ EReal.exp (s' * n) := by gcongr
    _ = ENNReal.ofReal (Real.exp (s' * n)) := h_exp s' n
    _ ≤ logSqAdjuster (ENNReal.ofReal (Real.exp (q * n))) := by
      rw [logSqAdjuster_ofReal (Real.exp_pos _).le, Real.log_exp]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_sq : (2 + q * n) ^ 2 ≤ Real.exp ((q - s') * n) := by
        rw [div_le_iff₀ (by exact_mod_cast hn0), Real.log_le_iff_le_exp (by positivity)] at hn
        calc (2 + q * n) ^ 2 = (1 + q * n + 1) ^ 2 := by ring
          _ ≤ Real.exp ((q - s') / 2 * n) ^ 2 := by gcongr
          _ = Real.exp ((q - s') * n) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (s' * n) * (2 + q * n) ^ 2
          ≤ Real.exp (s' * n) * Real.exp ((q - s') * n) := by gcongr
        _ = Real.exp (q * n) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.exp (q * n) := by linarith [Real.exp_pos (q * n)]
    _ ≤ logSqAdjuster x :=
      monotoneOn_logSqAdjuster (by simpa using (by positivity : 0 ≤ q * n)) hx1 h_qx

/-- **The logarithmic adjuster keeps the lower exponential growth** of a sequence that is
eventually at least `1`. -/
theorem expGrowthInf_logSqAdjuster (hv : ∀ᶠ n in atTop, 1 ≤ v n) :
    expGrowthInf (fun n ↦ logSqAdjuster (v n)) = expGrowthInf v := by
  refine le_antisymm (expGrowthInf_eventually_monotone ?_) (le_expGrowthInf_iff.2 fun s hs ↦ ?_)
  · filter_upwards [hv] with n hn
    exact isAdmissibleAdjuster_logSqAdjuster.le_self hn
  · obtain ⟨r, hsr, hr⟩ := exists_between hs
    filter_upwards [hv, eventually_exp_le hr, eventually_exp_mul_le_logSqAdjuster hsr]
      with n h1 hn h using h _ h1 hn

/-- **The logarithmic adjuster keeps the upper exponential growth** of a sequence that is
eventually at least `1`. -/
theorem expGrowthSup_logSqAdjuster (hv : ∀ᶠ n in atTop, 1 ≤ v n) :
    expGrowthSup (fun n ↦ logSqAdjuster (v n)) = expGrowthSup v := by
  refine le_antisymm (expGrowthSup_eventually_monotone ?_) (le_expGrowthSup_iff.2 fun s hs ↦ ?_)
  · filter_upwards [hv] with n hn
    exact isAdmissibleAdjuster_logSqAdjuster.le_self hn
  · obtain ⟨r, hsr, hr⟩ := exists_between hs
    exact ((frequently_exp_le hr).and_eventually
      (hv.and (eventually_exp_mul_le_logSqAdjuster hsr))).mono fun n h ↦ h.2.2 _ h.2.1 h.1

/-- **The adjusted running maximum keeps the exponential rate** [EVR26, Note 71]. If
`log (M k) / k` tends to `ℓ ∈ [0, ∞]` and `M` has an infinite value only when `ℓ = ∞`, then, for
`m ≠ 0`, the logarithmic adjuster of the running maximum of `M` up to the index `n / m`, taken with
`1`, has the exponential rate `ℓ / m` in `n`. -/
theorem tendsto_log_logSqAdjuster_max_one_partialSups_div (htop : ∀ k, M k = ∞ → ℓ = ⊤)
    (hℓ : 0 ≤ ℓ) (h : Tendsto (fun k : ℕ ↦ ENNReal.log (M k) / k) atTop (𝓝 ℓ)) {m : ℕ}
    (hm : m ≠ 0) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (logSqAdjuster (max 1 (partialSups M (n / m)))) / n) atTop
      (𝓝 (ℓ / m)) := by
  have h_max := tendsto_log_max_one_partialSups_div htop h
  rw [max_eq_right hℓ] at h_max
  have h_mono : Monotone fun k ↦ max 1 (partialSups M k) :=
    monotone_const.max (partialSups M).monotone
  have h_one : ∀ᶠ n in atTop, 1 ≤ max 1 (partialSups M (n / m)) :=
    .of_forall fun n ↦ le_max_left _ _
  have h_div : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : EReal) / n) atTop (𝓝 ((m : ℝ)⁻¹ : ℝ)) :=
    (EReal.tendsto_coe.2 LMLExplore.tendsto_nat_div_div_atTop).congr fun n ↦ by
      rw [EReal.coe_div, EReal.coe_natCast, EReal.coe_natCast]
  have h_inv0 : (((m : ℝ)⁻¹ : ℝ) : EReal) ≠ 0 := by simpa using hm
  have h_inv : (((m : ℝ)⁻¹ : ℝ) : EReal) * ℓ = ℓ / m := by
    rw [EReal.coe_inv, EReal.coe_natCast, ← EReal.div_eq_inv_mul]
  rw [← h_inv]
  -- the adjuster keeps the growth of the running maximum, read at the times `n / m`
  refine tendsto_of_le_liminf_of_limsup_le (Eq.ge ?_) (Eq.le ?_)
  · exact (expGrowthInf_logSqAdjuster h_one).trans
      ((h_mono.expGrowthInf_comp h_div h_inv0 (EReal.coe_ne_top _)).trans
        (congrArg _ h_max.liminf_eq))
  · exact (expGrowthSup_logSqAdjuster h_one).trans
      ((h_mono.expGrowthSup_comp h_div h_inv0 (EReal.coe_ne_top _)).trans
        (congrArg _ h_max.limsup_eq))

end ProbabilityTheory
