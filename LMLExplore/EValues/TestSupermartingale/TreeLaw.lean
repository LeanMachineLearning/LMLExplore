/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.TestSupermartingale.SequentialNull

/-!
# Laws of finite trees in a sequential null

Observe a sequence `ω : ℕ → 𝓧` with the filtration `Filtration.piLT` of the strict past, against a
one-step null `H` of laws on `𝓧`. The *tree laws* of `H` after a history `ω` of length `n`
(`ProbabilityTheory.IsTreeLaw H ν n ω`) are the laws of the sequences that agree with `ω` before
round `n`, then draw finitely many observations, each from a finitely supported law of `H` that may
depend on the previous ones, and then independent observations of law `ν`. They are the simplest
laws that continue the history with conditional laws in `H`
(`ProbabilityTheory.IsTreeLaw.mem_sequentialNull`), and the only ones under which the domination of
e-processes by products of one-step e-variables needs their validity
(`LMLExplore.EValues.EProcess.FinitaryEnvelope`). For the null of a conditional mean, [Cle26b, §4]
works with all the laws of the sequential null, and [Cle26b, Appendix F] reduces the supremum of the
means over these laws to laws on finite trees, with supports of bounded cardinality.

The results on the paths and on the conditional laws of a tree law (`IsTreeLaw.ae_forall_lt_eq`,
`IsTreeLaw.exists_measure_compl_finset_eq_zero` and `IsTreeLaw.mem_sequentialNull`) assume that the
singletons of `𝓧` are measurable (`[MeasurableSingletonClass 𝓧]`).

## Main definitions

* `ProbabilityTheory.IsTreeLaw H ν n ω Q`: `Q` is a tree law of `H` after the first `n` terms of
  `ω`, continued by independent observations of law `ν`.

## Main statements

* `ProbabilityTheory.IsTreeLaw.congr_of_forall_lt`: the tree laws after the first `n` terms of `ω`
  only depend on these terms.
* `ProbabilityTheory.IsTreeLaw.ae_forall_lt_eq`: a tree law continued by a probability measure `ν`
  agrees almost surely with the history.
* `ProbabilityTheory.IsTreeLaw.mem_sequentialNull`: for a set `H` of probability measures and
  `ν ∈ H`, the conditional laws of a tree law after a history of length `n` lie in `H` from round
  `n` on. After the empty history, a tree law belongs to the sequential null of `H`.
* `ProbabilityTheory.IsTreeLaw.exists_measure_compl_finset_eq_zero`: when the observations are
  continued by a constant, `ν = δ x`, a tree law is carried by finitely many sequences.

## Implementation notes

The tree laws are adapted from `FinitaryStrategy.law` of
`Clerico2025Optimality/ForLMLExplore/EValues/EProcess/TreeLaw.lean` in
`RemyDegenne/Clerico2025Optimality` at commit `f7d0286826ba7fa71e003c4fc23028230e5e2140`, as an
inductive predicate instead of the law of a strategy. So is
`ProbabilityTheory.finsetSum_smul_mem_sequentialNull`, which gives the inductive step.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)} {ν : Measure 𝓧} {n : ℕ}
  {ω : ℕ → 𝓧} {Q : Measure (ℕ → 𝓧)}

/-- The **tree laws** of a set `H` of measures on `𝓧` after the first `n` terms of `ω`, continued by
`ν`: the laws on sequences obtained from the law of the sequence equal to `ω` before `n` with
independent terms of law `ν` from `n` on, by drawing the term `y` of index `n` from a finitely
supported law of `H` and following a tree law after the history `ω` updated with `y`, finitely many
times. -/
inductive IsTreeLaw (H : Set (Measure 𝓧)) (ν : Measure 𝓧) :
    ℕ → (ℕ → 𝓧) → Measure (ℕ → 𝓧) → Prop
  /-- The sequence equal to `ω` before `n`, with independent terms of law `ν` from `n` on. -/
  | infinitePi (n : ℕ) (ω : ℕ → 𝓧) : IsTreeLaw H ν n ω
      (Measure.infinitePi fun i ↦ if i < n then Measure.dirac (ω i) else ν)
  /-- The term of index `n` is drawn from `∑ y ∈ s, p y • δ y`, and the sequence follows the tree
  law `Q y` after `y`. -/
  | finsetSum_smul {n : ℕ} {ω : ℕ → 𝓧} {s : Finset 𝓧} {p : 𝓧 → ℝ≥0∞} {Q : 𝓧 → Measure (ℕ → 𝓧)}
      (hp : ∑ y ∈ s, p y • Measure.dirac y ∈ H)
      (hQ : ∀ y ∈ s, IsTreeLaw H ν (n + 1) (Function.update ω n y) (Q y)) :
      IsTreeLaw H ν n ω (∑ y ∈ s, p y • Q y)

/-- The tree laws of a set of measures are tree laws of every larger set. -/
lemma IsTreeLaw.mono {H' : Set (Measure 𝓧)} (hQ : IsTreeLaw H ν n ω Q) (hH : H ⊆ H') :
    IsTreeLaw H' ν n ω Q := by
  induction hQ with
  | infinitePi n ω => exact .infinitePi n ω
  | finsetSum_smul hp _ ih => exact .finsetSum_smul (hH hp) ih

/-- The tree laws after the first `n` terms of a sequence only depend on these terms: a tree law
after `ω` is a tree law after every `ω'` that agrees with `ω` before `n`. -/
lemma IsTreeLaw.congr_of_forall_lt {ω' : ℕ → 𝓧} (h : ∀ i < n, ω i = ω' i)
    (hQ : IsTreeLaw H ν n ω Q) : IsTreeLaw H ν n ω' Q := by
  induction hQ generalizing ω' with
  | infinitePi n ω =>
    have hlaw : (fun i ↦ if i < n then Measure.dirac (ω i) else ν) =
        fun i ↦ if i < n then Measure.dirac (ω' i) else ν := by grind
    rw [hlaw]
    exact .infinitePi n ω'
  | finsetSum_smul hp _ ih =>
    exact .finsetSum_smul hp fun y hy ↦ ih y hy (by grind [Function.update_apply])

variable [MeasurableSingletonClass 𝓧]

/-- On a space with measurable singletons, a tree law after the first `n` terms of `ω`, continued by
a probability measure `ν`, agrees almost surely with `ω` before `n`. -/
lemma IsTreeLaw.ae_forall_lt_eq [IsProbabilityMeasure ν] (hQ : IsTreeLaw H ν n ω Q) :
    ∀ᵐ ω' ∂Q, ∀ i < n, ω' i = ω i := by
  induction hQ with
  | infinitePi n ω =>
    refine ae_all_iff.2 fun i ↦ Filter.eventually_imp_distrib_left.2 fun hi ↦ ?_
    refine ae_of_ae_map (f := fun ω' : ℕ → 𝓧 ↦ ω' i) (p := (· = ω i))
      (measurable_pi_apply i).aemeasurable ?_
    simp [Measure.infinitePi_map_eval, hi, ae_dirac_eq]
  | finsetSum_smul _ _ ih =>
    refine ae_finsetSum_measure_iff.2 fun y hy ↦ Measure.ae_smul_measure ?_ _
    filter_upwards [ih y hy] with ω' h i hi
    rw [h i (by omega), Function.update_of_ne (by omega)]

/-- On a space with measurable singletons, a tree law continued by a constant `x` is carried by
finitely many sequences. -/
lemma IsTreeLaw.exists_measure_compl_finset_eq_zero {x : 𝓧}
    (hQ : IsTreeLaw H (Measure.dirac x) n ω Q) : ∃ T : Finset (ℕ → 𝓧), Q (↑T)ᶜ = 0 := by
  classical
  induction hQ with
  | infinitePi n ω =>
    refine ⟨{fun i ↦ if i < n then ω i else x}, ?_⟩
    simp_rw [← apply_ite Measure.dirac, Measure.infinitePi_dirac]
    simp
  | @finsetSum_smul _ _ s _ _ _ _ ih =>
    choose! T hT using ih
    refine ⟨s.biUnion T, ?_⟩
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [smul_apply, measure_mono_null (compl_subset_compl.2 (Finset.coe_subset.2
      (Finset.subset_biUnion_of_mem T hy))) (hT y hy), smul_zero]

/-- **Tree laws have conditional laws in the one-step null.** For a set `H` of probability measures
on a space with measurable singletons and `ν ∈ H`, under a tree law of `H` after the first `n` terms
of `ω`, every observation from round `n` on has a conditional distribution given the strict past
that lies in `H` almost surely. For `n = 0`, the tree law is a member of the sequential null of
`H`. -/
lemma IsTreeLaw.mem_sequentialNull (hH : ∀ μ ∈ H, IsProbabilityMeasure μ) (hν : ν ∈ H)
    (hQ : IsTreeLaw H ν n ω Q) :
    Q ∈ sequentialNull (fun i _ ↦ {μ | n ≤ i → μ ∈ H}) (fun i ω ↦ ω i) Filtration.piLT := by
  have := hH ν hν
  induction hQ with
  | infinitePi n ω =>
    refine infinitePi_mem_sequentialNull fun i ↦ .of_forall fun _ hi ↦ ?_
    simpa [not_lt.2 hi] using hν
  | @finsetSum_smul n ω s p Q hp hQ ih =>
    have : IsProbabilityMeasure (∑ y ∈ s, p y • Q y) := by
      have h := (hH _ hp).measure_univ
      refine ⟨Eq.trans ?_ h⟩
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [(isProbabilityMeasure_of_mem_sequentialNull (ih y hy)).measure_univ]
    exact finsetSum_smul_mem_sequentialNull hp ih fun y hy ↦ (hQ y hy).ae_forall_lt_eq

end ProbabilityTheory
