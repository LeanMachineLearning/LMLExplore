/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Process.ForkConvex
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Measure.SetwiseConvergence
import LMLExplore.MeasureTheory.Measure.Trim
import LMLExplore.MeasureTheory.Measure.WithDensity

/-!
# Supermartingales see only the closed fork-convex hull of a null

A process that is a nonnegative supermartingale under every member of a set `S` of finite measures
is one under every member of the closed fork-convex hull of `S` [RRLK22, Theorem 13]. The same holds
for test supermartingales. So no test supermartingale for a null has power against a law of its
closed fork-convex hull.

The proof has two parts. The finite measures under which a given process `M` is a nonnegative
supermartingale form a fork-convex set [RRLK22, Lemma 12]: up to the time of the fork, a combination
agrees with one of its laws, and after it, it has densities known at the time of the fork with
respect to the other two. And they are stable under limits along which the laws of the past converge
setwise at every time. No domination is assumed, and `M` need not be integrable.

## Main statements

* `ProbabilityTheory.isForkConvex_setOf_isENNSupermartingale`,
  `ProbabilityTheory.isForkConvex_setOf_isTestSupermartingale`: the finite measures under which a
  process is a nonnegative supermartingale, or a test supermartingale, form a fork-convex set.
* `ProbabilityTheory.IsENNSupermartingale.of_tendsto_measure`,
  `ProbabilityTheory.IsTestSupermartingale.of_tendsto_measure`: the property passes to a finite
  measure that is a setwise limit on the σ-algebra of every time.
* `ProbabilityTheory.IsENNSupermartingale.localTVClosure`,
  `ProbabilityTheory.IsTestSupermartingale.localTVClosure`: it passes to the local closure in total
  variation.
* `ProbabilityTheory.isENNSupermartingale_closedForkConvexHull_iff`,
  `ProbabilityTheory.isTestSupermartingale_closedForkConvexHull_iff`: the supermartingales, and the
  test supermartingales, of a set of finite measures are those of its closed fork-convex hull.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {P : Measure Ω} {M : ℕ → Ω → ℝ≥0∞}

/-! ### Fork-convex combinations -/

/-- A process that is a supermartingale under three laws `P`, `P'` and `P''` is one under every
finite combination of them that agrees with `P` up to time `n` and has `ℱ n`-measurable densities
with respect to `P'` and `P''`. -/
private lemma IsENNSupermartingale.withDensity_add {n : ℕ} {g' g'' : Ω → ℝ≥0∞} {P' P'' : Measure Ω}
    (hP : IsENNSupermartingale M ℱ {P}) (hP' : IsENNSupermartingale M ℱ {P'})
    (hP'' : IsENNSupermartingale M ℱ {P''}) (hg' : Measurable[ℱ n] g') (hg'' : Measurable[ℱ n] g'')
    (h_trim : (P'.withDensity g' + P''.withDensity g'').trim (ℱ.le n) = P.trim (ℱ.le n)) :
    IsENNSupermartingale M ℱ {P'.withDensity g' + P''.withDensity g''} := by
  refine ⟨hP.adapted, ?_⟩
  rintro _ rfl k s hs
  rcases Nat.lt_or_ge k n with hkn | hnk
  · -- up to time `n`, the combination agrees with `P`
    have hs' : MeasurableSet[ℱ n] s := ℱ.mono hkn.le s hs
    have h_eq (j : ℕ) (hj : j ≤ n) :
        ∫⁻ ω in s, M j ω ∂(P'.withDensity g' + P''.withDensity g'') = ∫⁻ ω in s, M j ω ∂P := by
      have hMj : Measurable[ℱ n] (M j) := (hP.adapted j).mono (ℱ.mono hj) le_rfl
      rw [← setLIntegral_trim (ℱ.le n) hMj hs', h_trim, setLIntegral_trim (ℱ.le n) hMj hs']
    rw [h_eq _ hkn, h_eq _ hkn.le]
    exact hP.setLIntegral_succ_le P rfl k s hs
  · -- after time `n`, the densities are known
    have h_part {Q : Measure Ω} (hQ : IsENNSupermartingale M ℱ {Q}) {g : Ω → ℝ≥0∞}
        (hg : Measurable[ℱ n] g) :
        ∫⁻ ω in s, M (k + 1) ω ∂Q.withDensity g ≤ ∫⁻ ω in s, M k ω ∂Q.withDensity g := by
      have hg_meas : Measurable g := hg.mono (ℱ.le n) le_rfl
      have hs_meas := ℱ.le k s hs
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas (hQ.measurable _) hs_meas,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas (hQ.measurable _) hs_meas]
      exact setLIntegral_mul_le_setLIntegral_mul_of_forall_setLIntegral_le (ℱ.le k)
        (hQ.measurable _).aemeasurable (hQ.measurable _).aemeasurable
        (hQ.setLIntegral_succ_le Q rfl k) (hg.mono (ℱ.mono hnk) le_rfl) hs
    simp only [Measure.restrict_add, lintegral_add_measure]
    exact add_le_add (h_part hP' hg') (h_part hP'' hg'')

/-- **The laws under which a process is a supermartingale form a fork-convex set**
[RRLK22, Lemma 12]: the finite measures under which `M` is a nonnegative supermartingale are stable
under fork-convex combinations. -/
theorem isForkConvex_setOf_isENNSupermartingale (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ≥0∞) :
    IsForkConvex ℱ {P | IsFiniteMeasure P ∧ IsENNSupermartingale M ℱ {P}} := by
  refine (isForkConvex_iff_withDensity_add_mem fun _ ↦ And.left).2 ?_
  rintro P ⟨hP, hPM⟩ P' ⟨_, hP'M⟩ P'' ⟨_, hP''M⟩ n g' g'' hg' hg'' h_trim
  have := (isFiniteMeasure_trim_iff _).1 (h_trim ▸ (isFiniteMeasure_trim_iff (ℱ.le n)).2 hP)
  exact ⟨this, hPM.withDensity_add hP'M hP''M hg' hg'' h_trim⟩

/-- **The laws under which a process is a test supermartingale form a fork-convex set**: the finite
measures under which `M` is a nonnegative supermartingale with `∫⁻ M 0 ≤ 1` are stable under
fork-convex combinations. -/
theorem isForkConvex_setOf_isTestSupermartingale (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ≥0∞) :
    IsForkConvex ℱ {P | IsFiniteMeasure P ∧ IsTestSupermartingale M ℱ {P}} := by
  refine (isForkConvex_iff_withDensity_add_mem fun _ ↦ And.left).2 ?_
  rintro P ⟨hP, hPM⟩ P' ⟨_, hP'M⟩ P'' ⟨_, hP''M⟩ n g' g'' hg' hg'' h_trim
  have := (isFiniteMeasure_trim_iff _).1 (h_trim ▸ (isFiniteMeasure_trim_iff (ℱ.le n)).2 hP)
  refine ⟨this, hPM.withDensity_add
    hP'M.toIsENNSupermartingale hP''M.toIsENNSupermartingale hg' hg'' h_trim, ?_⟩
  rintro _ rfl
  have hM0 : Measurable[ℱ n] (M 0) := (hPM.adapted 0).mono (ℱ.mono n.zero_le) le_rfl
  rw [← lintegral_trim (ℱ.le n) hM0, h_trim, lintegral_trim (ℱ.le n) hM0]
  exact hPM.lintegral_zero_le P rfl

/-! ### Limits -/

/-- **Supermartingales and local setwise limits of laws.** Let `M` be a nonnegative supermartingale
under every member of `S`, and let members `Q i` of `S` converge to a finite measure `P` setwise on
the σ-algebra `ℱ n` of every time `n`. Then `M` is a supermartingale under `P`. -/
theorem IsENNSupermartingale.of_tendsto_measure {ι : Type*} {l : Filter ι} [l.NeBot]
    [IsFiniteMeasure P] (hM : IsENNSupermartingale M ℱ S) {Q : ι → Measure Ω}
    (hQ : ∀ᶠ i in l, Q i ∈ S)
    (hQP : ∀ n s, MeasurableSet[ℱ n] s → Tendsto (fun i ↦ Q i s) l (𝓝 (P s))) :
    IsENNSupermartingale M ℱ {P} := by
  refine ⟨hM.adapted, ?_⟩
  rintro _ rfl n s hs
  -- work on the σ-algebra of time `n + 1`, on which the laws converge setwise
  have hm := ℱ.le (n + 1)
  have hs' : MeasurableSet[ℱ (n + 1)] s := ℱ.mono n.le_succ s hs
  have hMn : Measurable[ℱ (n + 1)] (M n) := (hM.adapted n).mono (ℱ.mono n.le_succ) le_rfl
  rw [← setLIntegral_trim hm (hM.adapted _) hs', ← setLIntegral_trim hm hMn hs']
  refine setLIntegral_le_setLIntegral_of_tendsto_measure (μs := fun i ↦ (Q i).trim hm)
    (fun t ht ↦ by simpa only [trim_measurableSet_eq hm ht] using hQP _ t ht)
    (hM.adapted _) hMn hs' fun c ↦ ?_
  have hc : MeasurableSet[ℱ n] (s ∩ {ω | M n ω ≤ c}) :=
    hs.inter (measurableSet_le (hM.adapted n) measurable_const)
  have hc' := ℱ.mono n.le_succ _ hc
  filter_upwards [hQ] with i hi
  rw [setLIntegral_trim hm (hM.adapted _) hc', setLIntegral_trim hm hMn hc']
  exact hM.setLIntegral_succ_le _ hi n _ hc

/-- **Test supermartingales and local setwise limits of laws.** Let `M` be a test supermartingale
for `S`, and let members `Q i` of `S` converge to a finite measure `P` setwise on the σ-algebra
`ℱ n` of every time `n`. Then `M` is a test supermartingale for `P`. -/
theorem IsTestSupermartingale.of_tendsto_measure {ι : Type*} {l : Filter ι} [l.NeBot]
    [IsFiniteMeasure P] (hM : IsTestSupermartingale M ℱ S) {Q : ι → Measure Ω}
    (hQ : ∀ᶠ i in l, Q i ∈ S)
    (hQP : ∀ n s, MeasurableSet[ℱ n] s → Tendsto (fun i ↦ Q i s) l (𝓝 (P s))) :
    IsTestSupermartingale M ℱ {P} := by
  refine ⟨hM.toIsENNSupermartingale.of_tendsto_measure hQ hQP, ?_⟩
  intro P' hP'
  rw [mem_singleton_iff.1 hP']
  have hm := ℱ.le 0
  calc ∫⁻ ω, M 0 ω ∂P = ∫⁻ ω, M 0 ω ∂P.trim hm := (lintegral_trim hm (hM.adapted 0)).symm
    _ ≤ liminf (fun i ↦ ∫⁻ ω, M 0 ω ∂(Q i).trim hm) l :=
      lintegral_le_liminf_lintegral_of_forall_measurableSet_measure_le_liminf_measure (hM.adapted 0)
        fun t ht ↦ by simpa only [trim_measurableSet_eq hm ht] using (hQP _ t ht).liminf_eq.ge
    _ ≤ 1 := by
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [hQ] with i hi
      exact (lintegral_trim hm (hM.adapted 0)).trans_le (hM.lintegral_zero_le _ hi)

/-- Along a sequence that converges to `P` in total variation on the σ-algebra of every time, the
measures converge setwise on these σ-algebras. -/
private lemma tendsto_measure_of_tendsto_etvDist_trim {Q : ℕ → Measure Ω}
    (h : ∀ n, Tendsto (fun k ↦ etvDist ((Q k).trim (ℱ.le n)) (P.trim (ℱ.le n))) atTop (𝓝 0))
    (n : ℕ) (s : Set Ω) (hs : MeasurableSet[ℱ n] s) :
    Tendsto (fun k ↦ Q k s) atTop (𝓝 (P s)) := by
  simpa only [trim_measurableSet_eq (ℱ.le n) hs] using tendsto_measure_of_tendsto_etvDist (h n) hs

/-- A nonnegative supermartingale under every member of `S` is one under every member of the closure
of `S` in total variation at each time. -/
theorem IsENNSupermartingale.localTVClosure (hM : IsENNSupermartingale M ℱ S) :
    IsENNSupermartingale M ℱ (localTVClosure ℱ S) := by
  refine ⟨hM.adapted, fun P hP ↦ ?_⟩
  have := isFiniteMeasure_of_mem_localTVClosure hP
  obtain ⟨Q, hQ, hQP⟩ := mem_localTVClosure_iff_exists_seq.1 hP
  exact (hM.of_tendsto_measure (.of_forall hQ)
    (tendsto_measure_of_tendsto_etvDist_trim hQP)).setLIntegral_succ_le P rfl

/-- A test supermartingale for `S` is one for the closure of `S` in total variation at each time. -/
theorem IsTestSupermartingale.localTVClosure (hM : IsTestSupermartingale M ℱ S) :
    IsTestSupermartingale M ℱ (localTVClosure ℱ S) := by
  refine ⟨hM.toIsENNSupermartingale.localTVClosure, fun P hP ↦ ?_⟩
  have := isFiniteMeasure_of_mem_localTVClosure hP
  obtain ⟨Q, hQ, hQP⟩ := mem_localTVClosure_iff_exists_seq.1 hP
  exact (hM.of_tendsto_measure (.of_forall hQ)
    (tendsto_measure_of_tendsto_etvDist_trim hQP)).lintegral_zero_le P rfl

/-! ### The closed fork-convex hull -/

/-- **Supermartingales see only the closed fork-convex hull** [RRLK22, Theorem 13]: for a set `S`
of finite measures, a process is a nonnegative supermartingale under every member of `S` exactly
when it is one under every member of the closed fork-convex hull of `S`. -/
theorem isENNSupermartingale_closedForkConvexHull_iff (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    IsENNSupermartingale M ℱ (closedForkConvexHull ℱ S) ↔ IsENNSupermartingale M ℱ S := by
  refine ⟨.anti_set (subset_closedForkConvexHull hS), fun hM ↦ ?_⟩
  have h_sub : forkConvexHull ℱ S ⊆ {P | IsFiniteMeasure P ∧ IsENNSupermartingale M ℱ {P}} :=
    forkConvexHull_min (fun P hP ↦ ⟨hS P hP, hM.anti_set (singleton_subset_iff.2 hP)⟩)
      (isForkConvex_setOf_isENNSupermartingale ℱ M)
  have hM' : IsENNSupermartingale M ℱ (forkConvexHull ℱ S) :=
    ⟨hM.adapted, fun P hP ↦ (h_sub hP).2.setLIntegral_succ_le P rfl⟩
  exact closedForkConvexHull_def ℱ S ▸ hM'.localTVClosure

/-- **Test supermartingales see only the closed fork-convex hull** [RRLK22, Theorem 13]: for a set
`S` of finite measures, a process is a test supermartingale for `S` exactly when it is one for the
closed fork-convex hull of `S`. -/
theorem isTestSupermartingale_closedForkConvexHull_iff (hS : ∀ P ∈ S, IsFiniteMeasure P) :
    IsTestSupermartingale M ℱ (closedForkConvexHull ℱ S) ↔ IsTestSupermartingale M ℱ S := by
  refine ⟨.anti_set (subset_closedForkConvexHull hS), fun hM ↦ ?_⟩
  have h_sub : forkConvexHull ℱ S ⊆ {P | IsFiniteMeasure P ∧ IsTestSupermartingale M ℱ {P}} :=
    forkConvexHull_min (fun P hP ↦ ⟨hS P hP, hM.anti_set (singleton_subset_iff.2 hP)⟩)
      (isForkConvex_setOf_isTestSupermartingale ℱ M)
  have hM' : IsTestSupermartingale M ℱ (forkConvexHull ℱ S) :=
    ⟨⟨hM.adapted, fun P hP ↦ (h_sub hP).2.setLIntegral_succ_le P rfl⟩,
      fun P hP ↦ (h_sub hP).2.lintegral_zero_le P rfl⟩
  exact closedForkConvexHull_def ℱ S ▸ hM'.localTVClosure

end ProbabilityTheory
