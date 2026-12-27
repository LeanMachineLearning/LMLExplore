/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.TestSupermartingale.ForkConvex
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import LMLExplore.Probability.Martingale.CompositeSnellEnvelope

/-!
# E-processes dominated by one test supermartingale

An e-process for a null `S` of probability measures is dominated, under each member `P` of `S`, by a
test supermartingale for `P`, which may depend on `P`. This file characterizes the e-processes
dominated by a single process that is a test supermartingale for every member of `S`: for a set `S`
of finite measures dominated by one measure on the σ-algebra of every time, they are the e-processes
for the closed fork-convex hull of `S` [RRLK22, Corollary 16].

So an e-process for `S` that has power against a law of the closed fork-convex hull is dominated by
no test supermartingale for `S`. For the i.i.d. laws on a finite alphabet, whose closed fork-convex
hull contains every law, the e-processes dominated by a test supermartingale are at most `1`
everywhere, while there are e-processes with power for these laws.

## Main statements

* `ProbabilityTheory.IsEProcess.localTVClosure`: an e-process for `S` is one for the closure of `S`
  in total variation at each time.
* `ProbabilityTheory.isEProcess_closedForkConvexHull_iff`: the e-processes for the fork-convex hull
  of a set of finite measures are those for its closed fork-convex hull.
* `ProbabilityTheory.IsTestSupermartingale.isEProcess_closedForkConvexHull_of_le`: an adapted
  process dominated by a test supermartingale for a set of finite measures is an e-process for its
  closed fork-convex hull.
* `ProbabilityTheory.IsEProcess.exists_isTestSupermartingale_of_isForkConvex`: an e-process for a
  fork-convex and locally dominated null is dominated by a test supermartingale for the null.
* `ProbabilityTheory.exists_isTestSupermartingale_iff_isEProcess_closedForkConvexHull`: an adapted
  process is dominated by a test supermartingale for a locally dominated null exactly when it is an
  e-process for the closed fork-convex hull of the null.
* `ProbabilityTheory.exists_isTestSupermartingale_iidNull_iff_le_one`: on a finite alphabet, an
  adapted process is dominated by a test supermartingale for the i.i.d. laws exactly when it is at
  most `1` everywhere.

## Implementation notes

The dominating test supermartingale is the composite Snell envelope of the process for the
fork-convex hull. [RRLK22] takes it for the closed fork-convex hull. The fork-convexity of the hull
is enough, and the closure is only needed to state the converse for the largest set of laws.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {R : Measure Ω} {E : ℕ → Ω → ℝ≥0∞}

/-- An e-process for `S` is an e-process for the closure of `S` in total variation at each time. -/
theorem IsEProcess.localTVClosure (hE : IsEProcess E ℱ S) :
    IsEProcess E ℱ (localTVClosure ℱ S) := by
  refine .of_lintegral_le_one hE.adapted fun τ hτ N hτN P hP ↦ ?_
  obtain ⟨Q, hQ, hQP⟩ := exists_seq_tendsto_measure_of_mem_localTVClosure hP
  -- the value at a stopping time bounded by `N` is known at time `N`
  have h_meas : Measurable[ℱ N] (stoppedValue E τ) :=
    (hE.adapted.measurable_stoppedValue hτ).mono (hτ.measurableSpace_le_of_le_const hτN) le_rfl
  exact lintegral_le_of_tendsto_measure (ℱ.le N) (hQP N) h_meas
    (.of_forall fun k ↦ (hE.isEVar_stoppedValue_of_le hτ hτN).lintegral_le_one (hQ k))

/-- For a set `S` of finite measures, the e-processes for the closed fork-convex hull of `S` are the
e-processes for its fork-convex hull. -/
theorem isEProcess_closedForkConvexHull_iff (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    IsEProcess E ℱ (closedForkConvexHull ℱ S) ↔ IsEProcess E ℱ (forkConvexHull ℱ S) :=
  ⟨.anti_set (forkConvexHull_subset_closedForkConvexHull hS),
    fun hE ↦ by rw [closedForkConvexHull_def]; exact hE.localTVClosure⟩

/-- **Domination by a test supermartingale extends to the closed fork-convex hull**, one direction
of [RRLK22, Corollary 16]. An adapted process that is quasi-surely dominated by a test
supermartingale for a set `S` of finite measures is an e-process for the closed fork-convex hull of
`S`. No domination of `S` is needed. -/
theorem IsTestSupermartingale.isEProcess_closedForkConvexHull_of_le {M : ℕ → Ω → ℝ≥0∞}
    (hM : IsTestSupermartingale M ℱ S) (hS : ∀ P ∈ S, IsFiniteMeasure P) (hE : Adapted ℱ E)
    (hEM : ∀ n, E n ≤ᶠ[quasiSure S] M n) : IsEProcess E ℱ (closedForkConvexHull ℱ S) := by
  refine ((isTestSupermartingale_closedForkConvexHull_iff hS).2 hM).isEProcess.mono_ae hE fun n ↦
    eventuallyLE_quasiSure_iff.2 fun P hP ↦ ?_
  exact measure_eq_zero_of_mem_closedForkConvexHull hP
    (measurableSet_le (hE n) (hM.adapted n)).compl (eventuallyLE_quasiSure_iff.1 (hEM n))

/-- **E-processes for fork-convex nulls**, a consequence of [RRLK22, Theorem 14].
Let `S` be a fork-convex set of finite measures, dominated by `R` on the σ-algebra of every time.
Every e-process for `S` is quasi-surely dominated by one process that is a test supermartingale
for `S`. -/
theorem IsEProcess.exists_isTestSupermartingale_of_isForkConvex [SigmaFiniteFiltration R ℱ]
    (hE : IsEProcess E ℱ S) (hS : IsForkConvex ℱ S) (hfin : ∀ P ∈ S, IsFiniteMeasure P)
    (hSR : ∀ P ∈ S, ∀ n, P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)) :
    ∃ M, IsTestSupermartingale M ℱ S ∧ ∀ n, E n ≤ᶠ[quasiSure S] M n := by
  refine ⟨compositeSnellEnvelope E ℱ S R, isTestSupermartingale_compositeSnellEnvelope hS hfin
    hE.measurable hSR fun P hP τ hτ ↦ ?_, fun n ↦ eventuallyLE_quasiSure_iff.2 fun P hP ↦ ?_⟩
  · obtain ⟨hτ, -, N, hτN⟩ := mem_boundedStoppingTimesFrom_iff.1 hτ
    exact (hE.isEVar_stoppedValue_of_le hτ hτN).lintegral_le_one hP
  · have := hfin P hP
    exact ae_le_compositeSnellEnvelope hE.adapted hP (hSR P hP n)

/-- **The e-processes dominated by one test supermartingale** [RRLK22, Corollary 16]. Let `S` be a
set of finite measures, dominated by `R` on the σ-algebra of every time. An adapted process is
quasi-surely dominated by a test supermartingale for `S` exactly when it is an e-process for the
closed fork-convex hull of `S`. -/
theorem exists_isTestSupermartingale_iff_isEProcess_closedForkConvexHull
    [SigmaFiniteFiltration R ℱ] (hE : Adapted ℱ E) (hS : ∀ P ∈ S, IsFiniteMeasure P)
    (hSR : ∀ P ∈ S, ∀ n, P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)) :
    (∃ M, IsTestSupermartingale M ℱ S ∧ ∀ n, E n ≤ᶠ[quasiSure S] M n) ↔
      IsEProcess E ℱ (closedForkConvexHull ℱ S) := by
  refine ⟨fun ⟨M, hM, hEM⟩ ↦ hM.isEProcess_closedForkConvexHull_of_le hS hE hEM, fun hE' ↦ ?_⟩
  obtain ⟨M, hM, hEM⟩ := ((isEProcess_closedForkConvexHull_iff hS).1
    hE').exists_isTestSupermartingale_of_isForkConvex (R := R) (isForkConvex_forkConvexHull ℱ S)
    (isFiniteMeasure_of_mem_forkConvexHull hS) fun P hP ↦
      forkConvexHull_min (T := {P | ∀ n, P.trim (ℱ.le n) ≪ R.trim (ℱ.le n)}) hSR
        (isForkConvex_setOf_trim_absolutelyContinuous R) hP
  have h_sub := subset_forkConvexHull ℱ S
  exact ⟨M, hM.anti_set h_sub, fun n ↦ (hEM n).filter_mono (quasiSure_mono h_sub)⟩

/-- **Processes dominated by a test supermartingale for the i.i.d. laws are powerless.** On a finite
alphabet with measurable singletons, let `N` be a set of probability measures that contains every
probability measure that charges every point. An adapted process for `Filtration.piLT` is
quasi-surely dominated by a test supermartingale for the i.i.d. laws of the members of `N` exactly
when it is at most `1` everywhere. -/
theorem exists_isTestSupermartingale_iidNull_iff_le_one {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}
    [MeasurableSingletonClass 𝓧] [Finite 𝓧] {N : Set (Measure 𝓧)} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hN : ∀ q ∈ N, IsProbabilityMeasure q)
    (h_full : ∀ q : Measure 𝓧, IsProbabilityMeasure q → (∀ x, q {x} ≠ 0) → q ∈ N)
    (hE : Adapted Filtration.piLT E) :
    (∃ M, IsTestSupermartingale M Filtration.piLT (iidNull N) ∧
      ∀ n, E n ≤ᶠ[quasiSure (iidNull N)] M n) ↔ E ≤ 1 := by
  have hN' := isProbabilityMeasure_of_mem_iidNull hN
  refine ⟨fun ⟨M, hM, hEM⟩ n ω ↦ ?_, fun h ↦ ⟨1, (isTestMartingale_one fun P hP ↦ ?_)
    |>.isTestSupermartingale, fun n ↦ .of_forall (h n)⟩⟩
  · have h := hM.isEProcess_closedForkConvexHull_of_le
      (fun P hP ↦ have := hN' P hP; inferInstance) hE hEM
    rw [closedForkConvexHull_iidNull_eq_setOf_isProbabilityMeasure hN h_full] at h
    simpa [lintegral_dirac' ω (h.measurable n)] using
      (h.isEVar n).lintegral_le_one (Measure.dirac.isProbabilityMeasure (x := ω))
  · have := hN' P hP
    exact prob_le_one

end ProbabilityTheory
