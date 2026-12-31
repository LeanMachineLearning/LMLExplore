/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Martingale.OptionalStopping
public import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
public import Mathlib.Algebra.Order.Ring.Finset
import LMLExplore.Probability.Process.HittingTime

/-!
# E-detectors and sequential change detection

In sequential change detection, observations follow a pre-change law until an unknown time and
another law afterwards, and a detection rule is a stopping time `τ` at which an alarm is raised.
Under a pre-change law the alarm is false, and the expected time `∫⁻ τ` to a false alarm (the
average run length) should be large. An **e-detector** for a pre-change null `S` and a filtration
`ℱ` is an adapted `ℝ≥0∞`-valued process `M` whose expectation at every stopping time `τ` is at
most the expected value of `τ` itself, under every member of the null [SRR24, Definition 2.2]:
where an e-process has at most one unit of expected evidence in total, an e-detector gains at
most one unit per observation. The first time an e-detector reaches `α⁻¹` has expected value at
least `α⁻¹` under every pre-change law [SRR24, Theorem 2.4]: thresholding an e-detector at
`α⁻¹` controls the average run length at `α⁻¹`, as thresholding an e-process controls the
probability of a false rejection at `α`.

E-detectors are built from **e-processes from a time `j`** [SRR24, Definition 2.5], the
e-processes that test whether the observations from time `j` on are explained by the null: their
value at every stopping time `τ ≥ j` is a conditional e-variable given `ℱ j`. The
**Shiryaev–Roberts** e-detector `n ↦ ∑ j < n, Λ j n` and the **CUSUM** e-detector
`n ↦ max_{j < n} Λ j n` of a family of e-processes `Λ j` from time `j` are e-detectors
[SRR24, Definition 2.6]: the term of index `j` bets on a change after the first `j` observations.
For `ℱ (k + 1)`-measurable conditional e-variables `F k` given `ℱ k`, for instance the likelihood
ratios of a post-change alternative to a pre-change law at each observation, the products
`∏ k ∈ [j, n), F k` are e-processes from time `j`, and their Shiryaev–Roberts and CUSUM
e-detectors are the classical procedures, with the recursions `R (n + 1) = (R n + 1) * F n` and
`W (n + 1) = max (W n) 1 * F n`.

The null is an arbitrary set of measures, with no dominating measure, and the filtration is
arbitrary. The definitions ask their bounds at the stopping times that are finite everywhere. The
bounded stopping times suffice [Ram26, Lemma 4.2], and the bound of an e-detector extends to every
stopping time, with the value `stoppedValueLimsup` at infinity. The first time `T` from a time `n`
on at which an e-detector reaches a level `c` is such a stopping time, and it is valid at every
stopping horizon `σ`: `c * P {T ≤ σ, T < ∞} ≤ 𝔼_P σ`.

## Main definitions

* `ProbabilityTheory.IsEDetector M ℱ S`: `M` is an e-detector for the null `S` and the filtration
  `ℱ`.
* `ProbabilityTheory.IsEProcessFrom E j ℱ S`: `E` is an e-process from time `j`.
* `ProbabilityTheory.shiryaevRoberts Λ`, `ProbabilityTheory.cusum Λ`: the Shiryaev–Roberts and
  CUSUM processes of a family `Λ` of processes indexed by their starting times.
* `ProbabilityTheory.calibrateDetector ρ M`: the process `n ↦ (1 - ρ) M n + ρ n`.

## Main statements

* `ProbabilityTheory.IsEDetector.of_lintegral_le`: the bound of an e-detector at the bounded
  stopping times gives it at every stopping time [Ram26, Lemma 4.2], through
  `MeasureTheory.lintegral_stoppedValueLimsup_le_of_bounded`.
* `ProbabilityTheory.IsEDetector.lintegral_stoppedValueLimsup_le`: the bound of an e-detector at
  every stopping time with values in `WithTop ℕ`.
* `ProbabilityTheory.IsEDetector.mul_measure_hittingAfter_le_lintegral`: the first time `T` an
  e-detector reaches a level `c` satisfies `c * P {T ≤ σ, T < ∞} ≤ 𝔼_P σ` at every stopping time
  `σ`.
* `ProbabilityTheory.IsEDetector.inv_mul_le_lintegral_hittingAfter`,
  `ProbabilityTheory.IsEDetector.inv_le_lintegral_hittingAfter`: the first time an e-detector
  reaches `α⁻¹` has expectation at least `α⁻¹` under every pre-change probability measure
  [SRR24, Theorem 2.4].
* `ProbabilityTheory.convex_isEDetector`, `ProbabilityTheory.isEDetector_tsum_mul`: the
  e-detectors for a null form a convex set, and countable mixtures of e-detectors are e-detectors
  [SRR24, Proposition 2.3].
* `ProbabilityTheory.IsEProcessFrom.isEProcess`: an e-process from time `0` is an e-process.
* `ProbabilityTheory.IsEProcessFrom.extend`: an e-process from time `0` for the filtration
  sampled at the block ends `t k`, set to `0` off the block ends, is an e-process from time `t 0`.
* `ProbabilityTheory.IsENNSupermartingale.isEProcessFrom`,
  `ProbabilityTheory.isEProcessFrom_prod_Ico`: a supermartingale under every member of the null
  whose value at time `j` is a conditional e-variable given `ℱ j` is an e-process from time `j`;
  in particular so are the products of conditional e-variables from time `j` on.
* `ProbabilityTheory.isEDetector_shiryaevRoberts`, `ProbabilityTheory.isEDetector_cusum`: the
  Shiryaev–Roberts and CUSUM processes of e-processes from each time are e-detectors
  [SRR24, Definition 2.6]; `ProbabilityTheory.isEDetector_shiryaevRoberts_prod_Ico`: in particular
  the Shiryaev–Roberts process of the products of conditional e-variables.
* `ProbabilityTheory.shiryaevRoberts_prod_Ico_succ`, `ProbabilityTheory.cusum_prod_Ico_succ`: the
  recursions of the Shiryaev–Roberts and CUSUM processes of products.
* `ProbabilityTheory.isEDetector_natCast`, `ProbabilityTheory.IsEDetector.calibrateDetector`: the
  clock `n ↦ n` is an e-detector, and so is the calibrated process `(1 - ρ) M n + ρ n` of an
  e-detector `M`, for `ρ ≤ 1` [Ram26, Remark 4.13].
* `ProbabilityTheory.hittingAfter_calibrateDetector_le_of_le_mul`: the first time from `n` on at
  which the calibrated process reaches a level `c` is at most every time `t ≥ n` with `c ≤ ρ t`
  [Ram26, Remark 4.13]; `ProbabilityTheory.toENNReal_hittingAfter_calibrateDetector_le`: for
  `n ≠ 0`, it is at most `c / ρ + n`.

## Implementation notes

[SRR24, Definition 2.5] asks an e-process from time `j` (their `e_{j+1}`-process, with
observations indexed from `1`) to be `1` up to time `j` and to have conditional expectation at
most `1` given `ℱ j` at every stopping time. Only its values from time `j` on enter the
Shiryaev–Roberts and CUSUM processes, so `ProbabilityTheory.IsEProcessFrom` constrains only the
stopping times `τ ≥ j`, and its value at time `j` need not be `1`.

`ProbabilityTheory.IsEDetector.of_lintegral_le` and
`ProbabilityTheory.IsEDetector.mul_measure_hittingAfter_le_lintegral` are adapted from the
declarations of the same names in `Ramdas2026Complete/ForLMLExplore/EValues/Detection/Basic.lean`.
The form of [Ram26, Lemma 4.2] in `ProbabilityTheory.IsEDetector.of_lintegral_le` is adapted from
`lemma_4_2` in `Ramdas2026Complete/Ram2026/Lemma4_2.lean`. Both files are in
`RemyDegenne/Ramdas2026Complete`, at commit `ed1af87c3ae391e09d9ada4de0975748bf890269`.

The calibration of an e-detector by the deterministic clock `n ↦ n` is the one of [Ram26,
Remark 4.13]; the proof of [Ram26, Theorem 4.6] calibrates by an exponential clock, which needs an
auxiliary randomization. The clock and the calibrated process are adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/Detection/Basic.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `9770e47`, and the bound `c / ρ + n` on the alarm time
from `Ramdas2026Complete/Ram2026/Theorem4_6.lean` in the same project at commit
`8021b21f454e6fbeca5799b3fe91e6641be177b9`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2, §4.
* [SRR24] J. Shin, A. Ramdas and A. Rinaldo, *E-detectors: a nonparametric framework for
  sequential change detection*, New England J. Statist. Data Sci. 2 (2024), arXiv:2203.03532v4,
  §2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S T : Set (Measure Ω)}
  {P : Measure Ω} {M N E F : ℕ → Ω → ℝ≥0∞} {Λ : ℕ → ℕ → Ω → ℝ≥0∞} {j : ℕ}

/-! ### E-detectors -/

/-- `M : ℕ → Ω → ℝ≥0∞` is an **e-detector** for the pre-change null `S` and the filtration `ℱ`: it
is adapted and, for every stopping time `τ` that is finite everywhere and every `P ∈ S`, its
expectation at `τ` is at most the expectation of `τ` [SRR24, Definition 2.2]. -/
structure IsEDetector (M : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω)) :
    Prop where
  adapted : Adapted ℱ M
  lintegral_le : ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≠ ⊤) →
    ∀ P ∈ S, ∫⁻ ω, stoppedValue M τ ω ∂P ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P

namespace IsEDetector

/-- Each value of an e-detector is measurable. -/
theorem measurable (hM : IsEDetector M ℱ S) (n : ℕ) : Measurable (M n) :=
  hM.adapted.measurable

/-- **E-detectors from bounded stopping times** [Ram26, Lemma 4.2]. An adapted process whose
expectation at every bounded stopping time `σ` is at most `𝔼 σ`, under every member of the null,
is an e-detector. -/
theorem of_lintegral_le (hM : Adapted ℱ M)
    (h : ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ → (∃ N : ℕ, ∀ ω, σ ω ≤ N) → ∀ P ∈ S,
      ∫⁻ ω, stoppedValue M σ ω ∂P ≤ ∫⁻ ω, ENat.toENNReal (σ ω) ∂P) :
    IsEDetector M ℱ S := by
  refine ⟨hM, fun τ hτ hτ_top P hP ↦ ?_⟩
  rw [← stoppedValueLimsup_of_forall_ne_top M hτ_top]
  exact lintegral_stoppedValueLimsup_le_of_bounded (fun _ ↦ hM.measurable)
    (fun σ hσ hσN ↦ h σ hσ hσN P hP) hτ

/-- An e-detector for `T` is one for every subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hM : IsEDetector M ℱ T) : IsEDetector M ℱ S :=
  ⟨hM.adapted, fun τ hτ hτ_top P hP ↦ hM.lintegral_le τ hτ hτ_top P (hST hP)⟩

/-- **Domination.** An adapted process quasi-surely at most an e-detector at every time is an
e-detector. -/
theorem mono_ae (hM : IsEDetector M ℱ S) (hN : Adapted ℱ N)
    (hNM : ∀ n, N n ≤ᶠ[quasiSure S] M n) : IsEDetector N ℱ S := by
  refine ⟨hN, fun τ hτ hτ_top P hP ↦
    (lintegral_mono_ae ?_).trans (hM.lintegral_le τ hτ hτ_top P hP)⟩
  filter_upwards [ae_all_iff.2 fun n ↦ ae_of_eventually_quasiSure (hNM n) hP] with ω hω
    using hω _

/-- **Domination.** An adapted process that is at most an e-detector is an e-detector. -/
theorem mono (hM : IsEDetector M ℱ S) (hN : Adapted ℱ N) (hNM : N ≤ M) : IsEDetector N ℱ S :=
  hM.mono_ae hN fun n ↦ .of_forall (hNM n)

/-- An e-detector vanishes at time `0`, almost surely under every member of the null. -/
theorem apply_zero_ae_eq_zero (hM : IsEDetector M ℱ S) (hP : P ∈ S) : M 0 =ᵐ[P] 0 := by
  have h : ∫⁻ ω, stoppedValue M (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂P ≤
      ∫⁻ _, ENat.toENNReal (0 : WithTop ℕ) ∂P :=
    hM.lintegral_le _ (isStoppingTime_natCast 0) (fun _ ↦ WithTop.natCast_ne_top 0) P hP
  rw [stoppedValue_natCast, ENat.toENNReal_withTop_zero, lintegral_zero, nonpos_iff_eq_zero] at h
  exact (lintegral_eq_zero_iff (hM.measurable 0)).1 h

/-- The bound of an e-detector at every stopping time `τ` with values in `WithTop ℕ`, with the value
`stoppedValueLimsup M τ` where `τ` is infinite: the expectation of `M` at `τ` is at most the
expectation of `τ`. -/
theorem lintegral_stoppedValueLimsup_le (hM : IsEDetector M ℱ S) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (hP : P ∈ S) :
    ∫⁻ ω, stoppedValueLimsup M τ ω ∂P ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P :=
  lintegral_stoppedValueLimsup_le_of_bounded hM.measurable (fun σ hσ ⟨_, hσN⟩ ↦
    hM.lintegral_le σ hσ (fun ω ↦ WithTop.ne_top_of_le_natCast (hσN ω)) P hP) hτ

/-- **The threshold rule of an e-detector is valid at every stopping horizon.** Let `T` be the
first time from time `n` on at which an e-detector reaches a level `c`. At every stopping time
`σ`, `c * P {T ≤ σ, T < ⊤} ≤ 𝔼 σ`, under every member `P` of the null. -/
theorem mul_measure_hittingAfter_le_lintegral (hM : IsEDetector M ℱ S) (hP : P ∈ S) (c : ℝ≥0∞)
    (n : ℕ) {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) :
    c * P {ω | Function.hittingAfter (M · ω) (Ici c) n ≤ σ ω ∧
      Function.hittingAfter (M · ω) (Ici c) n < ⊤} ≤
      ∫⁻ ω, ENat.toENNReal (σ ω) ∂P :=
  mul_measure_hittingAfter_le_of_forall_isStoppingTime hM.adapted hσ (fun τ hτ ⟨_, hτN⟩ hτσ ↦
    (hM.lintegral_le τ hτ (fun ω ↦ WithTop.ne_top_of_le_natCast (hτN ω)) P hP).trans
      (lintegral_mono fun ω ↦ ENat.toENNReal_le.2 (hτσ ω))) c n

/-- **Average run length** [SRR24, Theorem 2.4]. The first time
`Function.hittingAfter (M · ω) (Ici α⁻¹) 0` at which an e-detector reaches `α⁻¹` has expectation at
least `α⁻¹ * P univ` under every member `P` of the null, at every level `α`. [SRR24] searches from
time `1`; since an e-detector vanishes at time `0` almost surely
(`ProbabilityTheory.IsEDetector.apply_zero_ae_eq_zero`), this gives the same time almost surely for
`α ≠ ∞`. -/
theorem inv_mul_le_lintegral_hittingAfter (hM : IsEDetector M ℱ S) (hP : P ∈ S) (α : ℝ≥0∞) :
    α⁻¹ * P univ ≤ ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (M · ω) (Ici α⁻¹) 0) ∂P := by
  have hτ : IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (M · ω) (Ici α⁻¹) 0) :=
    hM.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  -- the threshold rule at the horizon `σ = τ`
  exact mul_measure_univ_le_lintegral_toENNReal_of_le_self hτ.measurable'.aemeasurable
    (hM.mul_measure_hittingAfter_le_lintegral hP α⁻¹ 0 hτ)

/-- **Average run length** [SRR24, Theorem 2.4]. The first time at which an e-detector reaches
`α⁻¹` has expectation at least `α⁻¹` under every pre-change probability measure. -/
theorem inv_le_lintegral_hittingAfter (hM : IsEDetector M ℱ S) (hP : P ∈ S)
    [IsProbabilityMeasure P] (α : ℝ≥0∞) :
    α⁻¹ ≤ ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (M · ω) (Ici α⁻¹) 0) ∂P := by
  simpa using hM.inv_mul_le_lintegral_hittingAfter hP α

end IsEDetector

/-- **Countable mixtures of e-detectors** [SRR24, Proposition 2.3]. For e-detectors `M i`, `i` in a
countable type, and weights `w i` with `∑' i, w i ≤ 1`, the mixture `n ↦ ∑' i, w i * M i n` is an
e-detector. -/
theorem isEDetector_tsum_mul {ι : Type*} [Countable ι] {M : ι → ℕ → Ω → ℝ≥0∞}
    (hM : ∀ i, IsEDetector (M i) ℱ S) {w : ι → ℝ≥0∞} (hw : ∑' i, w i ≤ 1) :
    IsEDetector (fun n ω ↦ ∑' i, w i * M i n ω) ℱ S := by
  -- `Measurable.tsum` takes the σ-algebra as an anonymous instance, so `ℱ n` is installed as one
  refine ⟨fun n ↦ letI := ℱ n; Measurable.tsum fun i ↦ ((hM i).adapted n).const_mul (w i),
    fun τ hτ hτ_top P hP ↦ ?_⟩
  -- the mixture at `τ` is the mixture of the values at `τ`, by definition of `stoppedValue`
  have h_eq : stoppedValue (fun n ω ↦ ∑' i, w i * M i n ω) τ =
      fun ω ↦ ∑' i, w i * stoppedValue (M i) τ ω := rfl
  rw [h_eq]
  exact lintegral_tsum_mul_le (fun i ↦ (measurable_stoppedValue_of_countable (hM i).measurable
    hτ.measurable').aemeasurable) (fun i ↦ (hM i).lintegral_le τ hτ hτ_top P hP) hw

/-- The e-detectors for a null form a convex set: a convex combination `a • M + b • N`, with
`a + b = 1`, of two e-detectors is an e-detector. This is the case of finite mixtures of
[SRR24, Proposition 2.3]. -/
theorem convex_isEDetector (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω)) :
    Convex ℝ≥0∞ {M : ℕ → Ω → ℝ≥0∞ | IsEDetector M ℱ S} := by
  intro M hM N hN a b _ _ hab
  have h := isEDetector_tsum_mul (ι := Fin 2) (M := ![M, N]) (Fin.forall_fin_two.2 ⟨hM, hN⟩)
    (w := ![a, b]) (by simp [tsum_fintype, Fin.sum_univ_two, hab])
  -- `a • M + b • N` is the mixture of `M` and `N` with the weights `a` and `b`
  have h_eq : a • M + b • N = fun n ω ↦ ∑' i, ![a, b] i * ![M, N] i n ω := by
    ext n ω
    simp [tsum_fintype, Fin.sum_univ_two]
  rw [h_eq]
  exact h

/-! ### E-processes from a time -/

/-- `E : ℕ → Ω → ℝ≥0∞` is an **e-process from time `j`** for the null `S` and the filtration `ℱ`:
it is adapted and, for every stopping time `τ ≥ j` that is finite everywhere, its value
`stoppedValue E τ` at `τ` is a conditional e-variable given `ℱ j` [SRR24, Definition 2.5]. -/
structure IsEProcessFrom (E : ℕ → Ω → ℝ≥0∞) (j : ℕ) (ℱ : Filtration ℕ mΩ)
    (S : Set (Measure Ω)) : Prop where
  adapted : Adapted ℱ E
  isCondEVar_stoppedValue : ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≠ ⊤) →
    (∀ ω, (j : WithTop ℕ) ≤ τ ω) → IsCondEVar (stoppedValue E τ) (ℱ j) S

namespace IsEProcessFrom

/-- Each value of an e-process from a time is measurable. -/
theorem measurable (hE : IsEProcessFrom E j ℱ S) (n : ℕ) : Measurable (E n) :=
  hE.adapted.measurable

/-- An e-process from time `j` has set integral at most `P s` at every stopping time `τ` that is
finite everywhere, over every `ℱ j`-measurable set `s` on which `j ≤ τ`. -/
theorem setLIntegral_le (hE : IsEProcessFrom E j ℱ S) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ ω, τ ω ≠ ⊤) (hP : P ∈ S) {s : Set Ω}
    (hs : MeasurableSet[ℱ j] s) (hsτ : s ⊆ {ω | (j : WithTop ℕ) ≤ τ ω}) :
    ∫⁻ ω in s, stoppedValue E τ ω ∂P ≤ P s := by
  -- on `s`, `τ` agrees with the stopping time `max τ j ≥ j`
  have hτj : IsStoppingTime ℱ fun ω ↦ max (τ ω) j := hτ.max (isStoppingTime_natCast j)
  have hτj_top (ω : Ω) : max (τ ω) j ≠ ⊤ := max_ne_top (hτ_top ω) (WithTop.natCast_ne_top j)
  refine le_of_eq_of_le (setLIntegral_congr_fun (ℱ.le j _ hs) fun ω hω ↦ ?_)
    ((hE.isCondEVar_stoppedValue _ hτj hτj_top fun _ ↦ le_max_right _ _).setLIntegral_le P hP s
      hs)
  rw [stoppedValue, stoppedValue, max_eq_left (hsτ hω)]

/-- An e-process from time `j` for `T` is one for every subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hE : IsEProcessFrom E j ℱ T) : IsEProcessFrom E j ℱ S :=
  ⟨hE.adapted, fun τ hτ hτ_top hjτ ↦ (hE.isCondEVar_stoppedValue τ hτ hτ_top hjτ).anti_set hST⟩

/-- **Domination.** An adapted process quasi-surely at most an e-process from time `j` at every
time is an e-process from time `j`. -/
theorem mono_ae (hE : IsEProcessFrom E j ℱ S) (hF : Adapted ℱ F)
    (hFE : ∀ n, F n ≤ᶠ[quasiSure S] E n) : IsEProcessFrom F j ℱ S := by
  refine ⟨hF, fun τ hτ hτ_top hjτ ↦ ⟨measurable_stoppedValue_of_countable
    (fun _ ↦ hF.measurable) hτ.measurable', fun P hP s hs ↦ ?_⟩⟩
  refine (lintegral_mono_ae (ae_restrict_of_ae ?_)).trans
    ((hE.isCondEVar_stoppedValue τ hτ hτ_top hjτ).setLIntegral_le P hP s hs)
  filter_upwards [ae_all_iff.2 fun n ↦ ae_of_eventually_quasiSure (hFE n) hP] with ω hω
    using hω _

/-- **Domination.** An adapted process that is at most an e-process from time `j` is an e-process
from time `j`. -/
theorem mono (hE : IsEProcessFrom E j ℱ S) (hF : Adapted ℱ F) (hFE : F ≤ E) :
    IsEProcessFrom F j ℱ S :=
  hE.mono_ae hF fun n ↦ .of_forall (hFE n)

/-- An e-process from time `0`, for a null of measures of mass at most `1`, is an e-process. -/
theorem isEProcess (hS : ∀ P ∈ S, P univ ≤ 1) (hE : IsEProcessFrom E 0 ℱ S) :
    IsEProcess E ℱ S :=
  .of_lintegral_le_one hE.adapted fun τ hτ N hτN P hP ↦ by
    simpa using (hE.setLIntegral_le hτ
      (fun ω ↦ WithTop.ne_top_of_le_natCast (hτN ω)) hP MeasurableSet.univ
      fun ω _ ↦ by simp).trans (hS P hP)

/-- **Lifting a blockwise e-process from time `0`.** For a strictly increasing sequence `t` of
block ends and an e-process `E` from time `0` for the reduced filtration `ℱ.comp ht.monotone`,
whose time `k` is `ℱ (t k)`, the lifted process `Function.extend t E 0`, equal to `E k` at the time
`t k` and to `0` at every other time, is an e-process from time `t 0` for `ℱ`. -/
theorem extend {t : ℕ → ℕ} (ht : StrictMono t) (hE : IsEProcessFrom E 0 (ℱ.comp ht.monotone) S) :
    IsEProcessFrom (Function.extend t E 0) (t 0) ℱ S := by
  have hadapted : Adapted ℱ (Function.extend t E 0) := hE.adapted.extend ht
  refine ⟨hadapted, fun τ hτ hτ_top _ ↦ ?_⟩
  -- the index `κ ≤ τ` of the first block end after `τ`
  obtain ⟨κ, hκ, hκτ, hle⟩ := hτ.exists_isStoppingTime_comp_stoppedValue_extend_le ht hτ_top
  have h := hE.isCondEVar_stoppedValue κ hκ
    (fun ω ↦ ne_top_of_le_ne_top (hτ_top ω) ((hκτ ω).trans tsub_le_self)) fun ω ↦ by simp
  rw [Filtration.comp_apply] at h
  exact h.mono_ae (measurable_stoppedValue_of_countable (fun _ ↦ hadapted.measurable)
    hτ.measurable') (.of_forall (hle E))

end IsEProcessFrom

/-- A supermartingale under every member of the null whose value at time `j` is a conditional
e-variable given `ℱ j` is an e-process from time `j`. -/
theorem IsENNSupermartingale.isEProcessFrom (hM : IsENNSupermartingale M ℱ S)
    (hj : IsCondEVar (M j) (ℱ j) S) : IsEProcessFrom M j ℱ S :=
  ⟨hM.adapted, fun _ hτ hτ_top hjτ ↦ ⟨measurable_stoppedValue_of_countable
    (fun _ ↦ hM.adapted.measurable) hτ.measurable', fun P hP _ hs ↦
    (hM.setLIntegral_stoppedValue_le hP hτ hτ_top hjτ hs).trans (hj.setLIntegral_le P hP _ hs)⟩⟩

/-- **Products from a time.** For factors `F k`, `k ≥ j`, that are `ℱ (k + 1)`-measurable
conditional e-variables given `ℱ k`, for instance likelihood ratios of the observations, the
products `n ↦ ∏ k ∈ [j, n), F k` form an e-process from time `j`. -/
theorem isEProcessFrom_prod_Ico (j : ℕ) (hF_meas : ∀ k, j ≤ k → Measurable[ℱ (k + 1)] (F k))
    (hF : ∀ k, j ≤ k → IsCondEVar (F k) (ℱ k) S) :
    IsEProcessFrom (fun n ω ↦ ∏ k ∈ Finset.Ico j n, F k ω) j ℱ S := by
  -- the factors set to `1` before `j` have the products `∏ k ∈ [j, n), F k` from time `0`
  have h_eq (n : ℕ) (ω : Ω) :
      ∏ k ∈ Finset.range n, (if j ≤ k then F k ω else 1) = ∏ k ∈ Finset.Ico j n, F k ω := by
    rw [← Finset.prod_filter, Finset.range_eq_Ico, Finset.Ico_filter_le, Nat.zero_max]
  -- and these products form a supermartingale
  have hM := isENNSupermartingale_mul_prod (ℱ := ℱ) (S := S) (M₀ := 1) measurable_const
    (F := fun k ω ↦ if j ≤ k then F k ω else 1)
    (fun k ↦ by by_cases hjk : j ≤ k <;> simp [hjk, hF_meas k])
    (fun k ↦ by by_cases hjk : j ≤ k <;> simp [hjk, hF k, ← Pi.one_def])
  simp only [Pi.one_apply, one_mul, h_eq] at hM
  exact hM.isEProcessFrom (by simp [← Pi.one_def])

/-! ### The Shiryaev–Roberts and CUSUM e-detectors -/

/-- The **Shiryaev–Roberts** process `n ↦ ∑ j < n, Λ j n` of a family of processes `Λ j` indexed
by their starting times: at time `n`, the sum over the `n` possible change times before `n`
[SRR24, Definition 2.6]. -/
noncomputable def shiryaevRoberts (Λ : ℕ → ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n, Λ j n ω

/-- The **CUSUM** process `n ↦ max_{j < n} Λ j n` of a family of processes `Λ j` indexed by their
starting times, `0` at time `0` [SRR24, Definition 2.6]. -/
noncomputable def cusum (Λ : ℕ → ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (Finset.range n).sup fun j ↦ Λ j n ω

/-- The value of the Shiryaev–Roberts process at time `n`. -/
theorem shiryaevRoberts_apply (Λ : ℕ → ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    shiryaevRoberts Λ n ω = ∑ j ∈ Finset.range n, Λ j n ω := by
  rw [shiryaevRoberts]

/-- The value of the CUSUM process at time `n`. -/
theorem cusum_apply (Λ : ℕ → ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    cusum Λ n ω = (Finset.range n).sup fun j ↦ Λ j n ω := by
  rw [cusum]

/-- The Shiryaev–Roberts process vanishes at time `0`. -/
@[simp]
theorem shiryaevRoberts_zero (Λ : ℕ → ℕ → Ω → ℝ≥0∞) : shiryaevRoberts Λ 0 = 0 := by
  ext ω
  simp [shiryaevRoberts_apply]

/-- The CUSUM process vanishes at time `0`. -/
@[simp]
theorem cusum_zero (Λ : ℕ → ℕ → Ω → ℝ≥0∞) : cusum Λ 0 = 0 := by
  ext ω
  simp [cusum_apply]

/-- The CUSUM process is at most the Shiryaev–Roberts process. -/
theorem cusum_le_shiryaevRoberts (Λ : ℕ → ℕ → Ω → ℝ≥0∞) : cusum Λ ≤ shiryaevRoberts Λ :=
  fun n ω ↦ Finset.sup_le fun _ hj ↦
    Finset.single_le_sum (f := fun j ↦ Λ j n ω) (fun _ _ ↦ zero_le) hj

/-- The Shiryaev–Roberts process of adapted processes is adapted. -/
theorem adapted_shiryaevRoberts (hΛ : ∀ j, Adapted ℱ (Λ j)) : Adapted ℱ (shiryaevRoberts Λ) :=
  fun n ↦ Finset.measurable_sum _ fun j _ ↦ hΛ j n

/-- The CUSUM process of adapted processes is adapted. -/
theorem adapted_cusum (hΛ : ∀ j, Adapted ℱ (Λ j)) : Adapted ℱ (cusum Λ) := by
  intro n
  have h : cusum Λ n = (Finset.range n).sup fun j ↦ Λ j n := by
    ext ω
    rw [cusum_apply, Finset.sup_apply]
  rw [h]
  exact Finset.sup_induction measurable_const (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun j _ ↦ hΛ j n

/-- **The Shiryaev–Roberts e-detector** [SRR24, Definition 2.6]. For e-processes `Λ j` from each
time `j`, the Shiryaev–Roberts process `n ↦ ∑ j < n, Λ j n` is an e-detector. -/
theorem isEDetector_shiryaevRoberts (hΛ : ∀ j, IsEProcessFrom (Λ j) j ℱ S) :
    IsEDetector (shiryaevRoberts Λ) ℱ S := by
  refine ⟨adapted_shiryaevRoberts fun j ↦ (hΛ j).adapted, fun τ' hτ' hτ_top P hP ↦ ?_⟩
  -- `τ'` is finite, so it is the cast of the time `τ` with values in `ℕ`
  obtain ⟨τ, rfl⟩ := WithTop.exists_eq_natCast_of_forall_ne_top hτ_top
  have hτ_meas : Measurable τ := by
    simpa only [WithTop.untopA_natCast] using hτ'.measurable'.untopA
  simp only [stoppedValue_natCast]
  -- the sum over `j < τ` is the sum over all `j` of the restrictions to `{j < τ}`
  have hset (j : ℕ) : MeasurableSet[ℱ j] {ω | j < τ ω} := by
    simpa using hτ'.measurableSet_natCast_lt j
  have hsum (g : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
      ∑ j ∈ Finset.range (τ ω), g j ω = ∑' j, {ω | j < τ ω}.indicator (g j) ω := by
    rw [tsum_eq_sum (s := Finset.range (τ ω)) fun j hj ↦
      indicator_of_notMem (by simpa using hj) _]
    exact Finset.sum_congr rfl fun j hj ↦ (indicator_of_mem (by simpa using hj) _).symm
  have hmeas (j : ℕ) : MeasurableSet {ω | j < τ ω} := ℱ.le j _ (hset j)
  calc ∫⁻ ω, shiryaevRoberts Λ (τ ω) ω ∂P
      = ∫⁻ ω, ∑' j, {ω | j < τ ω}.indicator (fun ω ↦ Λ j (τ ω) ω) ω ∂P :=
        lintegral_congr fun ω ↦ hsum (fun j ω ↦ Λ j (τ ω) ω) ω
    _ = ∑' j, ∫⁻ ω in {ω | j < τ ω}, Λ j (τ ω) ω ∂P := by
        rw [lintegral_tsum fun j ↦ ((measurable_apply_of_countable (hΛ j).measurable
          hτ_meas).indicator (hmeas j)).aemeasurable]
        exact tsum_congr fun j ↦ lintegral_indicator (hmeas j) _
    _ ≤ ∑' j, P {ω | j < τ ω} := tsum_le_tsum fun j ↦ by
        simpa only [stoppedValue_natCast] using
          (hΛ j).setLIntegral_le hτ' hτ_top hP (hset j)
            fun _ hω ↦ mem_ofPred.2 (Nat.cast_le.2 (mem_ofPred.1 hω).le)
    _ = ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P := by
        -- the tail-sum formula for the expectation of `τ`
        simpa using (lintegral_toENNReal_eq_tsum_measure_lt (μ := P)
          (f := fun ω ↦ (τ ω : WithTop ℕ)) hτ'.measurable'.aemeasurable).symm

/-- **The Shiryaev–Roberts e-detector of products.** For factors `F k` that are
`ℱ (k + 1)`-measurable conditional e-variables given `ℱ k`, for instance likelihood ratios of the
observations, the Shiryaev–Roberts process `n ↦ ∑ j < n, ∏ k ∈ [j, n), F k` of their products is an
e-detector. It satisfies the recursion `ProbabilityTheory.shiryaevRoberts_prod_Ico_succ`. -/
theorem isEDetector_shiryaevRoberts_prod_Ico (hF_meas : ∀ k, Measurable[ℱ (k + 1)] (F k))
    (hF : ∀ k, IsCondEVar (F k) (ℱ k) S) :
    IsEDetector (shiryaevRoberts fun j n ω ↦ ∏ k ∈ Finset.Ico j n, F k ω) ℱ S :=
  isEDetector_shiryaevRoberts fun j ↦
    isEProcessFrom_prod_Ico j (fun k _ ↦ hF_meas k) fun k _ ↦ hF k

/-- **The CUSUM e-detector** [SRR24, Definition 2.6]. For e-processes `Λ j` from each time `j`, the
CUSUM process `n ↦ max_{j < n} Λ j n` is an e-detector. -/
theorem isEDetector_cusum (hΛ : ∀ j, IsEProcessFrom (Λ j) j ℱ S) : IsEDetector (cusum Λ) ℱ S :=
  (isEDetector_shiryaevRoberts hΛ).mono (adapted_cusum fun j ↦ (hΛ j).adapted)
    (cusum_le_shiryaevRoberts Λ)

/-- **The Shiryaev–Roberts recursion.** For the products `∏ k ∈ [j, n), F k`, the
Shiryaev–Roberts process satisfies `R (n + 1) = (R n + 1) * F n`. -/
theorem shiryaevRoberts_prod_Ico_succ (F : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    shiryaevRoberts (fun j n ω ↦ ∏ k ∈ Finset.Ico j n, F k ω) (n + 1) ω =
      (shiryaevRoberts (fun j n ω ↦ ∏ k ∈ Finset.Ico j n, F k ω) n ω + 1) * F n ω := by
  simp only [shiryaevRoberts_apply, Finset.sum_range_succ, Nat.Ico_succ_singleton,
    Finset.prod_singleton, add_mul, one_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦
    Finset.prod_Ico_succ_top (Finset.mem_range.1 hj).le _

/-- **The CUSUM recursion.** For the products `∏ k ∈ [j, n), F k`, the CUSUM process satisfies
`W (n + 1) = max (W n) 1 * F n`. -/
theorem cusum_prod_Ico_succ (F : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    cusum (fun j n ω ↦ ∏ k ∈ Finset.Ico j n, F k ω) (n + 1) ω =
      max (cusum (fun j n ω ↦ ∏ k ∈ Finset.Ico j n, F k ω) n ω) 1 * F n ω := by
  rw [cusum_apply, cusum_apply, Finset.range_add_one, Finset.sup_insert, Nat.Ico_succ_singleton,
    Finset.prod_singleton, max_mul, one_mul, Finset.sup_mul₀, max_comm]
  congr 1
  exact Finset.sup_congr rfl fun j hj ↦ Finset.prod_Ico_succ_top (Finset.mem_range.1 hj).le _

/-! ### The clock and its calibration -/

/-- **The clock is an e-detector**: the process `n ↦ n` is equal to `τ` at every stopping time `τ`
that is finite everywhere. -/
theorem isEDetector_natCast : IsEDetector (fun n _ ↦ (n : ℝ≥0∞)) ℱ S := by
  refine ⟨fun _ ↦ measurable_const, fun τ _ hτ_top P _ ↦ le_of_eq (lintegral_congr fun ω ↦ ?_)⟩
  obtain ⟨k, hk⟩ := WithTop.exists_eq_natCast_of_ne_top (hτ_top ω)
  simp only [stoppedValue, hk, WithTop.untopA_natCast, ENat.toENNReal_withTop_natCast]

/-- **The calibrated process** of a process `M` [Ram26, Remark 4.13]: the mixture
`n ↦ (1 - ρ) M n + ρ n` of `M` with the clock `n ↦ n`. -/
noncomputable def calibrateDetector (ρ : ℝ≥0∞) (M : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (1 - ρ) * M n ω + ρ * n

/-- The value of the calibrated process. -/
@[simp]
theorem calibrateDetector_apply (ρ : ℝ≥0∞) (M : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    calibrateDetector ρ M n ω = (1 - ρ) * M n ω + ρ * n :=
  (rfl)

/-- **The calibrated e-detector** [Ram26, Remark 4.13]: for `ρ ≤ 1`, the calibrated process
`n ↦ (1 - ρ) M n + ρ n` of an e-detector `M` is an e-detector. -/
theorem IsEDetector.calibrateDetector (hM : IsEDetector M ℱ S) {ρ : ℝ≥0∞} (hρ : ρ ≤ 1) :
    IsEDetector (calibrateDetector ρ M) ℱ S := by
  have h_eq : ProbabilityTheory.calibrateDetector ρ M =
      (1 - ρ) • M + ρ • fun (n : ℕ) (_ : Ω) ↦ (n : ℝ≥0∞) := by
    ext n ω
    simp
  rw [h_eq]
  exact convex_isEDetector ℱ S hM isEDetector_natCast zero_le zero_le (tsub_add_cancel_of_le hρ)

/-- **The clock bounds the alarm time** [Ram26, Remark 4.13]: the first time from `n` on at which
the calibrated process reaches `c` is at most every time `t ≥ n` with `c ≤ ρ t`. -/
theorem hittingAfter_calibrateDetector_le_of_le_mul {ρ c : ℝ≥0∞} {n t : ℕ} (hnt : n ≤ t)
    (hct : c ≤ ρ * t) (ω : Ω) :
    Function.hittingAfter (calibrateDetector ρ M · ω) (Ici c) n ≤ t :=
  Function.hittingAfter_le_of_mem hnt (by
    rw [Set.mem_Ici, calibrateDetector_apply]
    exact hct.trans le_add_self)

/-- **The clock bounds the alarm time by `c / ρ + n`** [Ram26, Remark 4.13]: the first time from
`n ≠ 0` on at which the calibrated process reaches `c` is at most `c / ρ + n`. -/
theorem toENNReal_hittingAfter_calibrateDetector_le {n : ℕ} (hn : n ≠ 0) (ρ c : ℝ≥0∞) (ω : Ω) :
    ENat.toENNReal (Function.hittingAfter (calibrateDetector ρ M · ω) (Ici c) n) ≤ c / ρ + n := by
  rcases eq_or_ne (c / ρ) ⊤ with htop | htop
  · simp [htop]
  -- the clock `ρ t` has reached `c` at the time `t = max n ⌈c / ρ⌉`
  set r := (c / ρ).toNNReal
  have hr : (r : ℝ≥0∞) = c / ρ := ENNReal.coe_toNNReal htop
  have hct : c ≤ ρ * (max n ⌈r⌉₊ : ℕ) := by
    have h : c / ρ ≤ (max n ⌈r⌉₊ : ℕ) := by
      rw [← hr]
      exact_mod_cast (Nat.le_ceil r).trans (Nat.cast_le.2 (le_max_right _ _))
    refine (ENNReal.div_le_iff_le_mul (.inr (ENNReal.natCast_ne_top _)) (.inr ?_)).1 h |>.trans_eq
      (mul_comm _ _)
    exact_mod_cast (Nat.pos_of_ne_zero hn).trans_le (le_max_left _ _) |>.ne'
  refine (ENat.toENNReal_le.2 (hittingAfter_calibrateDetector_le_of_le_mul (le_max_left _ _) hct
    ω)).trans ?_
  rw [ENat.toENNReal_withTop_natCast, ← hr]
  have h : ((max n ⌈r⌉₊ : ℕ) : ℝ≥0) ≤ r + n := by
    rw [Nat.cast_max]
    refine max_le le_add_self ((Nat.ceil_lt_add_one (zero_le (a := r))).le.trans ?_)
    gcongr
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  exact_mod_cast h

end ProbabilityTheory
