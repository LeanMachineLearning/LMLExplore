/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Classical
public import LMLExplore.Identification.Task.Continuity
public import LMLExplore.Identification.Task.PairCost
public import LMLExplore.Identification.Task.TopTwo.Basic
public import LMLExplore.Order.Basic
public import LMLExplore.Order.CompleteLattice.Basic
import LMLExplore.Data.Fintype.Lattice
import LMLExplore.Topology.Order.OrderClosed

/-!
# The alternatives of best arm identification and the cost of the alternatives

For best arm identification on vectors of means (`baiTask ν id`), the alternatives to an arm `a`
are the vectors of means with a unique best arm `b ≠ a` (`mem_alt_baiTask_iff`, for any mean
functional). This set is not closed: its limits include the vectors where `a` ties with another
best arm, which have no correct answer. The cost of the alternatives
`D(μ, w, ¬a) = inf_{λ ∈ ¬a} ∑ b, w b KL(ν_b(μ), ν_b(λ))` is an infimum over this set, and the
analysis of best arm identification of Garivier and Kaufmann (2016) computes it on the closed set
`{λ | ∃ b ≠ a, λ a ≤ λ b}` of the vectors whose largest mean is attained at an arm `b ≠ a`, one
arm `b` at a time.

The admissible models of an identification problem are the vectors whose means lie in the mean
sets of the arm families (the means of an exponential family form an open interval), that is
`(baiTask ν id).restrict S` for an open set `S` of vectors of means. Within `S`, the closure of the
alternatives to `a` is the closed set above, and when the transportation cost is continuous there,
the cost of the alternatives is the infimum of the cost over it. The latter holds for every model
with a mean functional that is an open map to the vectors of means, such as Gaussian arms with
unknown means and variances. Dually, the closure within `S` of the answer set of `a`, the vectors
with unique best arm `a`, is the set of the vectors of `S` whose largest mean is attained at `a`, so
that the closures of the answer sets cover `S`. The openness of the answer sets and this covering
are two of the conditions of [D23, Assumption 1] on the answer sets under which the static
proportions algorithms of fixed-budget identification have an explicit error exponent.
These answer-set lemmas are adapted from the formalization Degenne2023Existence
(`github.com/RemyDegenne/Degenne2023Existence`, file
`Degenne2023Existence/ForLMLExplore/Identification/Task/BestArm.lean`, commit
`b34f7d32c926876cb38dfd51eba1474d44940bb1`, by Rémy Degenne, Apache 2.0) of [D23].

Let now every arm `c` have its own divergence `d_c` on a common interval `S` of means
(`IsDivergenceOn`), for example that of an exponential family with interval of means `S`: the
families of the arms may be distinct, as for Gaussian arms with arm-dependent known variances. When
`a` is a best arm of `μ`, the infimum for the arm `b` is the cost `min_z (w a d_a(μ a, z) +
w b d_b(μ b, z))` of moving the means of `a` and `b` to a common mean between them
(`LMLExplore/Identification/Task/PairCost.lean`) [GK16, Section 2]. This cost is continuous in the
model and the allocation, so that, at every vector of means with a unique best arm, the value of the
answer and the characteristic time are continuous, and the optimal allocations upper hemicontinuous
[DK19, Lemmas 28–29] (`LMLExplore/Identification/Task/Continuity.lean`). Every optimal allocation
gives a positive proportion to every arm.

When moreover the divergences are differentiable in their second argument
(`IsDifferentiableDivergenceOn`), as are those of exponential families, the costs of all the pairs
`(a, b)`, `b ≠ a`, are equal at an optimal allocation, and the optimal allocation is unique at a
vector of means with a unique best arm. Together with the upper hemicontinuity, this makes every
selection of the optimal allocations continuous there, as the analysis of Track-and-Stop requires.
For arms in one common exponential family these are [GK16, Lemma 4, Theorem 5 and Proposition 6],
and [R16, Proposition 7] for the `β`-optimal allocations; the closed forms available in that case
are in `LMLExplore/Identification/Task/BestArm/ExpFamily.lean`. The scalar equation that determines
the optimal allocation among those with equal costs is in
`LMLExplore/Identification/Task/BestArm/ScalarEquation.lean`.

## Main statements

* `LMLExplore.Identification.mem_alt_baiTask_iff`: the alternatives to `a` are the vectors with a
  unique best arm `b ≠ a`; `LMLExplore.Identification.alt_baiTask_restrict_subset`: in them, some
  `b ≠ a` has a mean at least that of `a`.
* `LMLExplore.Identification.mem_answerSet_baiTask_iff`,
  `LMLExplore.Identification.isOpen_answerSet_baiTask`: the vectors of means for which `a` is
  correct, those with unique best arm `a`, form an open set;
  `LMLExplore.Identification.isOpen_answerSet_baiTask_of_continuous` is the same for finitely many
  arms and any mean functional continuous in the model;
  `LMLExplore.Identification.isOpen_answerSet_baiTask_restrict` is the same within an open set `S`
  of vectors of means.
* `LMLExplore.Identification.closure_alt_baiTask_restrict_inter`: for `S` open, the closure of the
  alternatives to `a` within `S` is `{λ | ∃ b ≠ a, λ a ≤ λ b} ∩ S`;
  `LMLExplore.Identification.closure_alt_baiTask` is the case `S = univ`.
* `LMLExplore.Identification.closure_answerSet_baiTask_restrict_inter`: for `S` open, the closure
  of the answer set of `a` within `S` is `{λ | ∀ b, λ b ≤ λ a} ∩ S`;
  `LMLExplore.Identification.closure_answerSet_baiTask` is the case `S = univ`, and
  `LMLExplore.Identification.subset_iUnion_closure_answerSet_baiTask_restrict` states that the
  closures of the answer sets cover `S`.
* `LMLExplore.Identification.charTime_baiTask_eq_inv_answerValue`,
  `LMLExplore.Identification.charTime_baiTask_restrict_eq_inv_answerValue`: if `a` is the unique
  best arm of `θ`, then `T*(θ) = D(θ, ¬a)⁻¹`.
* `LMLExplore.Identification.altCost_baiTask_restrict_eq_iInf`: for a mean functional that is an
  open map, `S` open and a transportation cost continuous on
  `{λ | ∃ b ≠ a, mean λ a ≤ mean λ b} ∩ S`,
  `D(θ, w, ¬a) = min_{b ≠ a} inf {cost_θ(w, λ) | λ ∈ S, mean λ a ≤ mean λ b}`.

In the following statements, the arm `c` has the divergence `d_c` on the interval `S` of means, the
models are the vectors of means in `S`, and the allocations are nonnegative.

* `LMLExplore.Identification.altCost_baiTask_restrict_eq_iInf_pairCost`: for a best arm `a` of `μ`,
  `D(μ, w, ¬a) = min_{b ≠ a} min_z (w a d_a(μ a, z) + w b d_b(μ b, z))` [GK16, Section 2];
  `LMLExplore.Identification.altCost_baiTask_restrict_eq_inf_pairCost` is the same formula as a
  `Finset.inf`.
* `LMLExplore.Identification.continuousOn_altCost_baiTask_restrict`: `(μ, w) ↦ D(μ, w, ¬a)` is
  continuous on the vectors of means in `S` with best arm `a` and the nonnegative allocations;
  `LMLExplore.Identification.continuousOn_altCost_baiTask_restrict_left` is the continuity in the
  allocation alone at a fixed vector of means, and
  `LMLExplore.Identification.continuousWithinAt_altCost_baiTask_restrict` the continuity within
  `univ ×ˢ simplex α` at a vector of means with unique best arm `a`.
* `LMLExplore.Identification.continuousAt_answerValue_baiTask_restrict`,
  `LMLExplore.Identification.upperHemicontinuousAt_optAlloc_baiTask_restrict`,
  `LMLExplore.Identification.continuousAt_charTime_baiTask_restrict`: at a vector of means with
  unique best arm `a`, `D(·, ¬a)` and `T*` are continuous and the optimal allocations `w*(·, ¬a)`
  are upper hemicontinuous [DK19, Lemmas 28–29].
* `LMLExplore.Identification.answerValue_baiTask_restrict_pos`: the value `D(μ, ¬a)` of the unique
  best arm `a` of `μ` is positive; `LMLExplore.Identification.charTime_baiTask_restrict_ne_top`: the
  characteristic time `T*(μ)` is finite.
* `LMLExplore.Identification.pos_of_mem_optAlloc_baiTask_restrict`: at a vector of means with a
  unique best arm, the optimal allocations have positive entries.

In the following statements, the divergences `d_c` are moreover differentiable in their second
argument, and `a` is the unique best arm of `μ`.

* `LMLExplore.Identification.betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc`: for
  `β > 0`, a `β`-optimal allocation `w` (`LMLExplore/Identification/Task/TopTwo/Basic.lean`)
  equalizes the costs of the pairs, `D_β(μ, ¬a) = min_z (β d_a(μ a, z) + w b d_b(μ b, z))` for
  every `b ≠ a`.
* `LMLExplore.Identification.answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc`: the costs of
  all the pairs `(a, b)` equal `D(μ, ¬a)` at an optimal allocation, the case `β = w a` of the
  previous statement.
* `LMLExplore.Identification.exists_optAlloc_baiTask_restrict_eq_singleton`,
  `LMLExplore.Identification.subsingleton_optAlloc_baiTask_restrict`: the optimal allocation
  `w*(μ, ¬a)` exists and is unique.
* `LMLExplore.Identification.continuousAt_of_mem_optAlloc_baiTask_restrict`: every selection of the
  optimal allocations is continuous at `μ`.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Section 2, Lemma 4, Theorem 5 and Proposition 6.
* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, supplementary material, Appendix F, Lemmas 28 and 29.
* [D23] R. Degenne, *On the existence of a complexity in fixed budget bandit identification*,
  COLT 2023, arXiv:2303.09468v2, Assumption 1.
* [R16] D. Russo, *Simple Bayesian algorithms for best arm identification*, COLT 2016;
  Operations Research 68 (2020). Proposition 7 in the numbering of arXiv:1602.08448v4.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Measure

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α Θ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}

section MeanFunctional

variable {ι : Type*} (ν : Θ → Kernel α 𝓨) [∀ θ, IsMarkovKernel (ν θ)] (mean : Θ → ι → ℝ)
  {θ : Θ} {a : ι}

/-- The alternatives to the arm `a` in best arm identification are the models with a unique best
arm `b ≠ a`. -/
lemma mem_alt_baiTask_iff :
    θ ∈ (baiTask ν mean).alt a ↔ ∃ b ≠ a, ∀ c ≠ b, mean θ c < mean θ b := by
  simp only [IdentTask.mem_alt_iff, M_baiTask, correct_baiTask, Set.mem_ofPred_eq, not_forall,
    not_lt, exists_prop]
  constructor
  · rintro ⟨⟨b, hb⟩, c, hca, hc⟩
    refine ⟨b, ?_, hb⟩
    rintro rfl
    exact (hb c hca).not_ge hc
  · rintro ⟨b, hba, hb⟩
    exact ⟨⟨b, hb⟩, b, hba, (hb a hba.symm).le⟩

/-- In the alternatives to the arm `a` in best arm identification restricted to a set `S` of models,
some arm `b ≠ a` has a mean at least that of `a`. -/
lemma alt_baiTask_restrict_subset (S : Set Θ) (a : ι) :
    ((baiTask ν mean).restrict S).alt a ⊆ {θ | ∃ b ≠ a, mean θ a ≤ mean θ b} ∩ S := by
  rw [IdentTask.alt_restrict]
  refine Set.inter_subset_inter_left _ fun θ hθ ↦ ?_
  obtain ⟨b, hba, hb⟩ := (mem_alt_baiTask_iff ν mean).1 hθ
  exact ⟨b, hba, (hb a hba.symm).le⟩

/-- The models for which the arm `a` is correct in best arm identification are those with unique
best arm `a`. -/
lemma mem_answerSet_baiTask_iff :
    θ ∈ (baiTask ν mean).answerSet a ↔ ∀ b ≠ a, mean θ b < mean θ a := by
  rw [IdentTask.mem_answerSet_iff, M_baiTask, correct_baiTask]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨a, h⟩, h⟩⟩

/-- For finitely many arms and means continuous in the model, the models with unique best arm `a`
form an open set. -/
lemma isOpen_answerSet_baiTask_of_continuous [TopologicalSpace Θ] [Finite ι]
    (hmean : ∀ b, Continuous fun θ ↦ mean θ b) (a : ι) :
    IsOpen ((baiTask ν mean).answerSet a) := by
  simp only [isOpen_iff_eventually, mem_answerSet_baiTask_iff]
  exact fun θ ↦ eventually_forall_ne_lt_of_tendsto fun b ↦ (hmean b).tendsto θ

section OpenMap

variable [TopologicalSpace Θ] {S : Set Θ}

/-- Let the vector of means be an open map of the model. For a neighbourhood `S` of a model `θ`
whose largest mean is attained at the arm `a`, the model `θ` lies in the closure of the answer set
of `a` of `(baiTask ν mean).restrict S`, the models of `S` with unique best arm `a`. -/
lemma mem_closure_answerSet_baiTask_restrict (hmean : IsOpenMap mean) (hS : S ∈ 𝓝 θ)
    (hθ : ∀ b, mean θ b ≤ mean θ a) :
    θ ∈ closure (((baiTask ν mean).restrict S).answerSet a) := by
  classical
  -- The path `t ↦ mean θ + t • Pi.single a 1` tends to `mean θ`, and `a` is the unique best arm of
  -- its vectors for `t > 0`. It enters the image by `mean` of every neighbourhood of `θ`.
  set f : ℝ → ι → ℝ := fun t ↦ mean θ + t • Pi.single a 1 with hf
  have hf_tendsto : Tendsto f (𝓝[>] 0) (𝓝 (mean θ)) := by
    have hf_cont : Continuous f := by fun_prop
    simpa [hf] using hf_cont.continuousWithinAt.tendsto (x := 0) (s := Set.Ioi 0)
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨t, ⟨θ', ⟨hθ'U, hθ'S⟩, hθ'⟩, ht⟩ := ((hf_tendsto.eventually
    (hmean.image_mem_nhds (inter_mem hU hS))).and self_mem_nhdsWithin).exists
  rw [IdentTask.answerSet_restrict]
  refine ⟨θ', hθ'U, (mem_answerSet_baiTask_iff ν mean).2 fun b hb ↦ ?_, hθ'S⟩
  simpa [hθ', hf, Pi.single_apply, hb] using (hθ b).trans_lt (lt_add_of_pos_right _ ht)

/-- Let the vector of means of finitely many arms be an open map of the model. For a neighbourhood
`S` of a model `θ` in which some arm `b ≠ a` has mean at least that of `a`, the model `θ` lies in
the closure of the alternatives to `a` of `(baiTask ν mean).restrict S`. -/
lemma mem_closure_alt_baiTask_restrict [Finite ι] (hmean : IsOpenMap mean) (hS : S ∈ 𝓝 θ)
    (hθ : ∃ b ≠ a, mean θ a ≤ mean θ b) : θ ∈ closure (((baiTask ν mean).restrict S).alt a) := by
  -- An arm `b ≠ a` with the largest mean.
  obtain ⟨b, hba, hb⟩ := Finite.exists_ne_forall_le hθ
  -- The closure of the answer set of `b` is contained in that of the alternatives to `a`.
  refine closure_mono (fun θ' hθ' ↦ ?_) (mem_closure_answerSet_baiTask_restrict ν mean hmean hS hb)
  rw [IdentTask.answerSet_restrict] at hθ'
  rw [IdentTask.alt_restrict]
  exact ⟨(mem_alt_baiTask_iff ν mean).2 ⟨b, hba, (mem_answerSet_baiTask_iff ν mean).1 hθ'.1⟩, hθ'.2⟩

end OpenMap

variable [Fintype α]

/-- If `a` is the unique best arm of `θ`, then `T*(θ) = D(θ, ¬a)⁻¹` in best arm identification
restricted to any set `S` of models. -/
theorem charTime_baiTask_restrict_eq_inv_answerValue (S : Set Θ)
    (ha : ∀ b ≠ a, mean θ b < mean θ a) :
    ((baiTask ν mean).restrict S).charTime θ =
      (((baiTask ν mean).restrict S).answerValue θ a)⁻¹ :=
  IdentTask.charTime_eq_inv_answerValue _ (by
    rw [IdentTask.correct_restrict]
    exact (correct_baiTask_eq_singleton_iff ν mean).2 ha)

/-- If `a` is the unique best arm of `θ`, then `T*(θ) = D(θ, ¬a)⁻¹` in best arm
identification. -/
theorem charTime_baiTask_eq_inv_answerValue (ha : ∀ b ≠ a, mean θ b < mean θ a) :
    (baiTask ν mean).charTime θ = ((baiTask ν mean).answerValue θ a)⁻¹ :=
  IdentTask.charTime_eq_inv_answerValue _ ((correct_baiTask_eq_singleton_iff ν mean).2 ha)

/-- Let the vector of means be an open map of the model, `S` an open set of models, and the
transportation cost from `θ` continuous on the models of `S` in which some arm `b ≠ a` has mean at
least that of `a`. Then the cost of the alternatives to `a` in best arm identification restricted to
`S` is `D(θ, w, ¬a) = min_{b ≠ a} inf {cost_θ(w, λ) | λ ∈ S, mean λ a ≤ mean λ b}`
[GK16, Section 2]. -/
theorem altCost_baiTask_restrict_eq_iInf [TopologicalSpace Θ] {mean : Θ → α → ℝ}
    (hmean : IsOpenMap mean) {S : Set Θ} (hS : IsOpen S) {a : α} {w : α → ℝ}
    (hc : ContinuousOn ((baiTask ν mean).cost w θ) ({θ' | ∃ b ≠ a, mean θ' a ≤ mean θ' b} ∩ S)) :
    ((baiTask ν mean).restrict S).altCost θ w a =
      ⨅ (b) (_ : b ≠ a) (θ' ∈ S) (_ : mean θ' a ≤ mean θ' b), (baiTask ν mean).cost w θ θ' := by
  rw [IdentTask.altCost_eq_biInf_of_subset_closure _ (alt_baiTask_restrict_subset ν mean S a)
    (fun θ' hθ' ↦ mem_closure_alt_baiTask_restrict ν mean hmean (hS.mem_nhds hθ'.2) hθ'.1)
    (by rwa [IdentTask.cost_restrict]), IdentTask.cost_restrict]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, iInf_and, iInf_exists]
  -- Bring the arm `b` and the condition `b ≠ a` in front, then swap the two conditions on `θ'`.
  rw [iInf_comm]
  refine iInf_congr fun b ↦ ?_
  rw [iInf_comm]
  exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_comm

end MeanFunctional

variable {a : α} (ν : (α → ℝ) → Kernel α 𝓨) [∀ μ, IsMarkovKernel (ν μ)] {S : Set (α → ℝ)}
  {μ' : α → ℝ}

/-- The vectors of means with unique best arm `a` form an open set. -/
lemma isOpen_answerSet_baiTask [Finite α] (a : α) : IsOpen ((baiTask ν id).answerSet a) :=
  isOpen_answerSet_baiTask_of_continuous ν id continuous_apply a

/-- For an open set `S` of vectors of means, the models of best arm identification restricted to
`S` with unique best arm `a` form an open set. -/
lemma isOpen_answerSet_baiTask_restrict [Finite α] (hS : IsOpen S) (a : α) :
    IsOpen (((baiTask ν id).restrict S).answerSet a) := by
  rw [IdentTask.answerSet_restrict]
  exact (isOpen_answerSet_baiTask ν a).inter hS

/-- With two arms `a` and `b` and `μ b < μ a`, the arm `a` is the only correct answer of best arm
identification. -/
lemma correct_baiTask_eq_singleton_of_forall_eq_or_eq {μ : α → ℝ} {b : α}
    (hα : ∀ c, c = a ∨ c = b) (hμ : μ b < μ a) : (baiTask ν id).correct μ = {a} := by
  refine (correct_baiTask_eq_singleton_iff ν id).2 ?_
  intro d hd
  obtain rfl := (hα d).resolve_left hd
  exact hμ

section Closure

variable [Finite α]

/-- For an open set `S` of vectors of means, the closure within `S` of the alternatives to the arm
`a` in best arm identification restricted to `S` is the set of the vectors of `S` in which some
arm `b ≠ a` has mean at least that of `a`, that is, whose largest mean is attained at an arm
`b ≠ a`. -/
theorem closure_alt_baiTask_restrict_inter (hS : IsOpen S) (a : α) :
    closure (((baiTask ν id).restrict S).alt a) ∩ S = {μ' | ∃ b ≠ a, μ' a ≤ μ' b} ∩ S := by
  refine Set.Subset.antisymm (fun μ' ⟨hμ', hμ'S⟩ ↦ ⟨?_, hμ'S⟩)
    (fun μ' ⟨hμ', hμ'S⟩ ↦ ⟨mem_closure_alt_baiTask_restrict ν id .id (hS.mem_nhds hμ'S) hμ', hμ'S⟩)
  -- The set is closed, as a finite union of the closed sets `{μ' | μ' a ≤ μ' b}`, `b ≠ a`, and it
  -- contains the alternatives.
  have h_closed : IsClosed {μ' : α → ℝ | ∃ b ≠ a, μ' a ≤ μ' b} := by
    simp only [Set.ofPred_exists]
    refine isClosed_iUnion_of_finite fun b ↦ ?_
    by_cases hba : b = a
    · simp [hba]
    · simpa [hba] using isClosed_le (continuous_apply a) (continuous_apply b)
  exact closure_minimal ((alt_baiTask_restrict_subset ν id S a).trans Set.inter_subset_left)
    h_closed hμ'

/-- The closure of the alternatives to the arm `a` in best arm identification is the set of the
vectors of means in which some arm `b ≠ a` has mean at least that of `a`, that is, whose largest
mean is attained at an arm `b ≠ a`. -/
theorem closure_alt_baiTask (a : α) :
    closure ((baiTask ν id).alt a) = {μ' | ∃ b ≠ a, μ' a ≤ μ' b} := by
  simpa using closure_alt_baiTask_restrict_inter ν isOpen_univ a

omit [Finite α] in
/-- For an open set `S` of vectors of means, the closure within `S` of the answer set of the arm
`a` in best arm identification restricted to `S` is the set of the vectors of `S` whose largest
mean is attained at `a`. -/
theorem closure_answerSet_baiTask_restrict_inter (hS : IsOpen S) (a : α) :
    closure (((baiTask ν id).restrict S).answerSet a) ∩ S = {μ' | ∀ b, μ' b ≤ μ' a} ∩ S := by
  refine Set.Subset.antisymm (fun μ' ⟨hμ', hμ'S⟩ ↦ ⟨?_, hμ'S⟩)
    (fun μ' ⟨hμ', hμ'S⟩ ↦
      ⟨mem_closure_answerSet_baiTask_restrict ν id .id (hS.mem_nhds hμ'S) hμ', hμ'S⟩)
  -- The set is closed, as an intersection of the closed sets `{μ' | μ' b ≤ μ' a}`, and it
  -- contains the answer set.
  have h_closed : IsClosed {μ' : α → ℝ | ∀ b, μ' b ≤ μ' a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_le (continuous_apply b) (continuous_apply a)
  refine closure_minimal (fun μ'' hμ'' ↦ ?_) h_closed hμ'
  rw [IdentTask.answerSet_restrict] at hμ''
  intro b
  rcases eq_or_ne b a with rfl | hba
  · exact le_rfl
  · exact ((mem_answerSet_baiTask_iff ν id).1 hμ''.1 b hba).le

omit [Finite α] in
/-- The closure of the answer set of the arm `a` in best arm identification is the set of the
vectors of means whose largest mean is attained at `a`. -/
theorem closure_answerSet_baiTask (a : α) :
    closure ((baiTask ν id).answerSet a) = {μ' | ∀ b, μ' b ≤ μ' a} := by
  simpa using closure_answerSet_baiTask_restrict_inter ν isOpen_univ a

/-- For an open set `S` of vectors of means, the closures of the answer sets of best arm
identification restricted to `S` cover `S`: every vector of `S` is a limit of vectors of `S` whose
unique best arm is one of its arms of largest mean. -/
theorem subset_iUnion_closure_answerSet_baiTask_restrict [Nonempty α] (hS : IsOpen S) :
    S ⊆ ⋃ a, closure (((baiTask ν id).restrict S).answerSet a) := fun μ' hμ' ↦ by
  obtain ⟨a, ha⟩ := Finite.exists_max μ'
  exact Set.mem_iUnion.2 ⟨a, mem_closure_answerSet_baiTask_restrict ν id .id (hS.mem_nhds hμ') ha⟩

end Closure

variable [Fintype α]

section Divergence

/-! ### Arms with per-arm divergences

Every arm `c` has its own divergence `d c` on a common interval `S` of means, such as the
divergence of its own exponential family. -/

variable {d : α → ℝ → ℝ → ℝ} {S : Set ℝ} {μ w : α → ℝ} {b : α}

/-- Moving the means of two arms `a ≠ b` of `μ` to a common mean `z ∈ S` gives a vector of means in
`S` in which `b` is at least as good as `a`, at transportation cost
`w a d_a(μ a, z) + w b d_b(μ b, z)` from `μ`. -/
private lemma iInf_cost_baiTask_le (hd : ∀ c, IsDivergenceOn (d c) S) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (hw : 0 ≤ w) (hba : b ≠ a) {z : ℝ} (hz : z ∈ S) :
    ⨅ μ' ∈ {μ' : α → ℝ | ∀ c, μ' c ∈ S}, ⨅ (_ : μ' a ≤ μ' b), (baiTask ν id).cost w μ μ' ≤
      ENNReal.ofReal (w a * d a (μ a) z + w b * d b (μ b) z) := by
  classical
  set μ' := Function.update (Function.update μ a z) b z
  have hμ' (c : α) : μ' c ∈ S := by
    simp only [μ', Function.update_apply]
    split_ifs
    exacts [hz, hz, hμ c]
  refine (iInf₂_le μ' hμ').trans (iInf_le_of_le (by simp [μ', hba.symm]) ?_)
  rw [IdentTask.cost_eq_sum_ofReal_mul (S := fun _ ↦ S) (ν_baiTask ν id) hν hw hμ',
    ← Finset.sum_subset (Finset.subset_univ {a, b}) fun c _ hc ↦ ?_, Finset.sum_pair hba.symm,
    ← ENNReal.ofReal_add (mul_nonneg (hw a) ((hd a).nonneg (hμ a) (hμ' a)))
      (mul_nonneg (hw b) ((hd b).nonneg (hμ b) (hμ' b)))]
  · simp [μ', hba.symm]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [μ', hc.1, hc.2, (hd c).apply_self (hμ c)]

/-- **The cost of the alternatives in best arm identification with per-arm divergences**
[GK16, Section 2]. Let the arm `c` have the divergence `d c` on the interval `S` of means, in the
sense that `KL(ν_c(μ), ν_c(μ')) = d_c(μ c, μ' c)` for all vectors of means `μ'` in `S` (for example
when `ν μ' c` is the member of mean `μ' c` of an exponential family `(ρ c, T c)` with interval of
means `S`, by `klDiv_eq_ofReal_expFamilyDiv`), and let `a` be a best arm of `μ`. Then on the vectors
of means in `S`, for every nonnegative allocation `w`,
`D(μ, w, ¬a) = min_{b ≠ a} min_z (w a d_a(μ a, z) + w b d_b(μ b, z))`, where `z` ranges over the
means between `μ b` and `μ a`: the cost of the alternatives in which `b` beats `a` is approached by
moving both means to the same `z`. -/
theorem altCost_baiTask_restrict_eq_iInf_pairCost (hd : ∀ c, IsDivergenceOn (d c) S)
    (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b, μ b ≤ μ a) (hw : 0 ≤ w) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost μ w a =
      ⨅ (b) (_ : b ≠ a), ENNReal.ofReal (pairCost (d a) (d b) (μ a) (μ b) (w a) (w b)) := by
  classical
  set M := {μ' : α → ℝ | ∀ c, μ' c ∈ S} with hM_def
  have hM : IsOpen M := by
    rw [hM_def, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun c ↦ (hd c).isOpen.preimage (continuous_apply c)
  have h_cost {μ' : α → ℝ} (hμ' : μ' ∈ M) :
      (baiTask ν id).cost w μ μ' = ENNReal.ofReal (∑ c, w c * d c (μ c) (μ' c)) := by
    rw [IdentTask.cost_eq_sum_ofReal_mul (S := fun _ ↦ S) (ν_baiTask ν id) hν hw hμ',
      ENNReal.ofReal_sum_of_nonneg fun c _ ↦ mul_nonneg (hw c) ((hd c).nonneg (hμ c) (hμ' c))]
  -- The cost is continuous on the vectors of means in `S`, so that the alternatives can be
  -- replaced by their closure, in which `b` is at least as good as `a` for some `b ≠ a`.
  have hc : ContinuousOn ((baiTask ν id).cost w μ) M := by
    refine ContinuousOn.congr (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_finsetSum _ fun c _ ↦ ContinuousOn.mul continuousOn_const fun μ' hμ' ↦ ?_))
      fun μ' hμ' ↦ h_cost hμ'
    exact (((hd c).continuousAt_right (hμ c) (hμ' c)).comp (f := fun μ' : α → ℝ ↦ μ' c)
      (continuous_apply c).continuousAt).continuousWithinAt
  rw [altCost_baiTask_restrict_eq_iInf ν .id hM (hc.mono Set.inter_subset_right)]
  refine iInf_congr fun b ↦ iInf_congr fun hba ↦ le_antisymm ?_ ?_
  · -- Upper bound: move the means of `a` and `b` to the point where the cost of the pair is
    -- attained.
    obtain ⟨z, hz, h⟩ := (hd a).exists_pairCost_eq (hd b) hS (hμ a) (hμ b) (w a) (w b)
    rw [h]
    exact iInf_cost_baiTask_le ν hd hμ hν hw hba (hS.uIcc_subset (hμ a) (hμ b) hz)
  · -- Lower bound: drop the arms other than `a` and `b`, then move both means to the same point.
    refine le_iInf₂ fun μ' hμ' ↦ le_iInf fun hab ↦ ?_
    rw [h_cost hμ']
    refine ENNReal.ofReal_le_ofReal (((hd a).pairCost_le_of_le (hd b) hS (hμ a) (hμ b) (hw a)
      (hw b) (ha b) (hμ' a) (hμ' b) hab).trans ?_)
    rw [← Finset.sum_pair (f := fun c ↦ w c * d c (μ c) (μ' c)) hba.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦
      mul_nonneg (hw c) ((hd c).nonneg (hμ c) (hμ' c))

/-- The cost of the alternatives as a finite infimum:
`D(μ, w, ¬a) = min_{b ≠ a} min_z (w a d_a(μ a, z) + w b d_b(μ b, z))`, as in
`altCost_baiTask_restrict_eq_iInf_pairCost`, written with `Finset.inf` so that strict inequalities
with it reduce to the pairs `(a, b)` (`Finset.lt_inf_iff`). -/
theorem altCost_baiTask_restrict_eq_inf_pairCost [DecidableEq α]
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b, μ b ≤ μ a) (hw : 0 ≤ w) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost μ w a =
      (Finset.univ.filter (· ≠ a)).inf fun b ↦
        ENNReal.ofReal (pairCost (d a) (d b) (μ a) (μ b) (w a) (w b)) := by
  rw [altCost_baiTask_restrict_eq_iInf_pairCost ν hd hS hμ hν ha hw, Finset.inf_eq_iInf]
  simp

/-! #### Continuity in the model and the allocation -/

/-- The minimum of the costs of the pairs `(a, b)`, `b ≠ a`, is continuous in the model and the
allocation, on the vectors of means in `S` and all allocations. -/
private lemma continuousOn_inf_pairCost [DecidableEq α] (hd : ∀ c, IsDivergenceOn (d c) S)
    (hS : S.OrdConnected) (a : α) :
    ContinuousOn (fun p : (α → ℝ) × (α → ℝ) ↦ (Finset.univ.filter (· ≠ a)).inf fun b ↦
        ENNReal.ofReal (pairCost (d a) (d b) (p.1 a) (p.1 b) (p.2 a) (p.2 b)))
      ({μ | ∀ c, μ c ∈ S} ×ˢ Set.univ) := by
  refine ContinuousOn.finset_inf_apply fun b _ ↦ ENNReal.continuous_ofReal.comp_continuousOn ?_
  exact ((hd a).continuousOn_pairCost (hd b) hS).comp
    (f := fun p : (α → ℝ) × (α → ℝ) ↦ ((p.1 a, p.1 b), (p.2 a, p.2 b))) (by fun_prop)
    fun p hp ↦ ⟨⟨hp.1 a, hp.1 b⟩, Set.mem_univ _⟩

/-- **Continuity of the cost of the alternatives in best arm identification**, for arms with
divergences `d c` on the interval `S` of means (in the sense that
`KL(ν_c(μ), ν_c(μ')) = d_c(μ c, μ' c)` for all vectors of means `μ`, `μ'` in `S`): on the vectors of
means in `S` with best arm `a`, `(μ, w) ↦ D(μ, w, ¬a)` is continuous in the model and the
nonnegative allocation. -/
theorem continuousOn_altCost_baiTask_restrict
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c))) (a : α) :
    ContinuousOn (fun p : (α → ℝ) × (α → ℝ) ↦
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost p.1 p.2 a)
      ({μ | (∀ c, μ c ∈ S) ∧ ∀ b, μ b ≤ μ a} ×ˢ Set.Ici 0) := by
  classical
  -- The minimum of the costs of the pairs `(a, b)` is a finite infimum of continuous functions.
  refine ((continuousOn_inf_pairCost hd hS a).mono
    (Set.prod_mono (fun _ ↦ And.left) (Set.subset_univ _))).congr fun p ⟨⟨hμ, ha⟩, hw⟩ ↦ ?_
  exact altCost_baiTask_restrict_eq_inf_pairCost ν hd hS hμ (hν p.1 · hμ) ha hw

/-- **Continuity of the cost of the alternatives in the allocation**, for arms with divergences
`d c` on the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`): at a vector
of means `μ` in `S` with best arm `a`, `w ↦ D(μ, w, ¬a)` is continuous on the nonnegative
allocations. -/
theorem continuousOn_altCost_baiTask_restrict_left
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b, μ b ≤ μ a) :
    ContinuousOn (fun w ↦
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost μ w a)
      (Set.Ici 0) := by
  classical
  exact ((continuousOn_inf_pairCost hd hS a).comp (f := fun w ↦ (μ, w)) (by fun_prop)
    fun _ _ ↦ ⟨hμ, Set.mem_univ _⟩).congr fun w hw ↦
      altCost_baiTask_restrict_eq_inf_pairCost ν hd hS hμ hν ha hw

/-- **Continuity of the cost of the alternatives near a model**, for arms with divergences `d c` on
the interval `S` of means (as in `continuousOn_altCost_baiTask_restrict`): at a vector of means `μ`
in `S` with unique best arm `a`, `(μ', w) ↦ D(μ', w, ¬a)` is continuous within
`univ ×ˢ simplex α` at `(μ, w)` for every allocation `w` of the simplex. This is the continuity
hypothesis of the continuity of the value and of the upper hemicontinuity of the optimal
allocations (`IdentTask.continuousWithinAt_answerValue`,
`IdentTask.upperHemicontinuousWithinAt_optAlloc`) and the hypothesis `h_cont` of the sample
complexity bound of C-Track-and-Stop
(`IdentTask.eventually_expectedStoppingTime_cTrackAndStop_le_of_charTime_lt`). At `w = w μ`, its
`.lowerSemicontinuousWithinAt` gives the hypothesis `h_lsc` of the bound of Track-and-Stop
(`IdentTask.eventually_expectedStoppingTime_trackAndStop_le_of_charTime_lt`). -/
theorem continuousWithinAt_altCost_baiTask_restrict
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a) (hw : w ∈ simplex α) :
    ContinuousWithinAt (fun p : (α → ℝ) × (α → ℝ) ↦
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost p.1 p.2 a)
      (Set.univ ×ˢ simplex α) (μ, w) := by
  have h_best : (baiTask ν id).answerSet a ∈ 𝓝 μ :=
    (isOpen_answerSet_baiTask ν a).mem_nhds ((mem_answerSet_baiTask_iff ν id).2 ha)
  have h_nhds : {μ' : α → ℝ | (∀ c, μ' c ∈ S) ∧ ∀ b, μ' b ≤ μ' a} ∈ 𝓝 μ :=
    Eventually.and (eventually_all.2 fun c ↦
        (continuous_apply c).continuousAt.eventually_mem ((hd c).isOpen.mem_nhds (hμ c)))
      (mem_of_superset h_best fun _ hμ' ↦
        apply_le_of_forall_ne_lt ((mem_answerSet_baiTask_iff ν id).1 hμ'))
  have h_mem : {μ' : α → ℝ | (∀ c, μ' c ∈ S) ∧ ∀ b, μ' b ≤ μ' a} ×ˢ Set.Ici 0 ∈
      𝓝[Set.univ ×ˢ simplex α] (μ, w) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod h_nhds (mem_of_superset self_mem_nhdsWithin simplex_subset_nonneg)
  exact ((continuousOn_altCost_baiTask_restrict ν hd hS hν a) _
    ⟨mem_of_mem_nhds h_nhds, simplex_subset_nonneg hw⟩).mono_of_mem_nhdsWithin h_mem

/-- **Continuity of the value of the answer `a` in best arm identification** [DK19, Lemma 28], for
arms with divergences `d c` on the interval `S` of means (as in
`continuousOn_altCost_baiTask_restrict`): at a vector of means `μ` in `S` with unique best arm `a`,
the value `μ' ↦ D(μ', ¬a)` of the game of the answer `a` is continuous. -/
theorem continuousAt_answerValue_baiTask_restrict
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a) :
    ContinuousAt (fun μ' ↦
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).answerValue μ' a) μ := by
  rw [← continuousWithinAt_univ]
  exact IdentTask.continuousWithinAt_answerValue _ fun _ hw ↦
    continuousWithinAt_altCost_baiTask_restrict ν hd hS hν hμ ha hw

/-- **Upper hemicontinuity of the optimal allocations of best arm identification**
[DK19, Lemma 28], for arms with divergences `d c` on the interval `S` of means (as in
`continuousOn_altCost_baiTask_restrict`): at a vector of means `μ` in `S` with unique best arm `a`,
the optimal allocations `μ' ↦ w*(μ', ¬a)` are upper hemicontinuous: for every open set
`U ⊇ w*(μ, ¬a)`, `w*(μ', ¬a) ⊆ U` for `μ'` close enough to `μ`. For divergences differentiable in
their second argument, `w*(μ, ¬a)` is a single allocation
(`subsingleton_optAlloc_baiTask_restrict`), and this gives the continuity of the optimal allocation
at `μ`, `continuousAt_of_mem_optAlloc_baiTask_restrict`. -/
theorem upperHemicontinuousAt_optAlloc_baiTask_restrict
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a) :
    UpperHemicontinuousAt (fun μ' ↦
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ' a) μ := by
  rw [← upperHemicontinuousWithinAt_univ_iff]
  exact IdentTask.upperHemicontinuousWithinAt_optAlloc _ fun _ hw ↦
    continuousWithinAt_altCost_baiTask_restrict ν hd hS hν hμ ha hw

/-- **Continuity of the characteristic time of best arm identification** [DK19, Lemma 29], for
arms with divergences `d c` on the interval `S` of means (as in
`continuousOn_altCost_baiTask_restrict`): the characteristic time `T*` is continuous at every
vector of means in `S` with a unique best arm. -/
theorem continuousAt_charTime_baiTask_restrict
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a) :
    ContinuousAt ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime μ := by
  -- Near `μ`, the arm `a` is the unique best arm, so `T*(μ') = D(μ', ¬a)⁻¹`.
  have h_eq : (fun μ' ↦ (((baiTask ν id).restrict
        {μ' | ∀ c, μ' c ∈ S}).answerValue μ' a)⁻¹) =ᶠ[𝓝 μ]
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime := by
    filter_upwards [(isOpen_answerSet_baiTask ν a).mem_nhds ((mem_answerSet_baiTask_iff ν id).2 ha)]
      with μ' hμ'
    exact (charTime_baiTask_restrict_eq_inv_answerValue ν id _
      ((mem_answerSet_baiTask_iff ν id).1 hμ')).symm
  exact ((continuousAt_answerValue_baiTask_restrict ν hd hS hν hμ ha).inv).congr h_eq

/-! #### The optimal allocation -/

/-- In best arm identification with arms with divergences `d c` on the interval `S` of means (as in
`altCost_baiTask_restrict_eq_iInf_pairCost`), the value `D(μ, ¬a)` of the game of the
unique best arm `a` of `μ` is positive, so that the characteristic time `T*(μ) = D(μ, ¬a)⁻¹` is
finite. -/
theorem answerValue_baiTask_restrict_pos
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) :
    0 < ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).answerValue μ a := by
  classical
  have ha' := apply_le_of_forall_ne_lt ha
  -- The uniform allocation collects positive information against every alternative.
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  set u : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹
  have : Nonempty α := ⟨a⟩
  have hu : u ∈ simplex α := uniform_mem_simplex α
  refine lt_of_lt_of_le ?_ (IdentTask.altCost_le_answerValue _ hu)
  rw [altCost_baiTask_restrict_eq_inf_pairCost ν hd hS hμ hν ha' (mem_simplex_iff.1 hu).1,
    Finset.lt_inf_iff ENNReal.zero_lt_top]
  intro b hb
  exact ENNReal.ofReal_pos.2 ((hd a).pairCost_pos (hd b) hS (hμ a) (hμ b)
    (ha b (Finset.mem_filter.1 hb).2).ne' (inv_pos.2 hK) (inv_pos.2 hK))

/-- In best arm identification with arms with divergences `d c` on the interval `S` of means (as in
`altCost_baiTask_restrict_eq_iInf_pairCost`), the characteristic time `T*(μ)` is finite at every
vector of means `μ` in `S` with a unique best arm `a`. -/
theorem charTime_baiTask_restrict_ne_top
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).charTime μ ≠ ∞ := by
  rw [charTime_baiTask_restrict_eq_inv_answerValue ν id _ ha]
  exact ENNReal.inv_ne_top.2 (answerValue_baiTask_restrict_pos ν hd hS hμ hν ha).ne'

/-- **The optimal allocations of best arm identification have positive entries.** For arms with
divergences `d c` on the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`)
and a vector of means `μ` in `S` with unique best arm `a`, every optimal allocation `w*(μ, ¬a)`
gives a positive proportion to every arm. For arms in one exponential family, this is part of
[GK16, Proposition 6]. -/
theorem pos_of_mem_optAlloc_baiTask_restrict
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ a)
    (c : α) : 0 < w c := by
  classical
  have ha' := apply_le_of_forall_ne_lt ha
  obtain ⟨hws, hD⟩ := (IdentTask.mem_optAlloc_iff _).1 hw
  rw [mem_simplex_iff] at hws
  refine (hws.1 c).lt_of_ne' fun hc ↦ ?_
  -- Some arm `b ≠ a` has `w a = 0` or `w b = 0`, so that the pair `(a, b)` costs nothing.
  obtain ⟨b, hba, hb⟩ : ∃ b ≠ a, w a = 0 ∨ w b = 0 := by
    by_cases hca : c = a
    · subst hca
      obtain ⟨b, hb⟩ : ∃ b, b ≠ c := by
        by_contra! h
        have h_sum := hws.2
        rw [Fintype.sum_eq_single c fun b hb ↦ (hb (h b)).elim, hc] at h_sum
        exact zero_ne_one h_sum
      exact ⟨b, hb, Or.inl hc⟩
    · exact ⟨c, hca, Or.inr hc⟩
  have h0 : ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost μ w a = 0 := by
    rw [altCost_baiTask_restrict_eq_inf_pairCost ν hd hS hμ hν ha' hws.1]
    refine le_antisymm ((Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ b, hba⟩)).trans ?_)
      zero_le
    rw [(hd a).pairCost_eq_zero (hd b) hS (hμ a) (hμ b) (hws.1 a) (hws.1 b) hb,
      ENNReal.ofReal_zero]
  exact (answerValue_baiTask_restrict_pos ν hd hS hμ hν ha).ne' (hD ▸ h0)

/-- **The `β`-optimal allocations of best arm identification equalize the costs of the pairs of
arms.** For arms with divergences `d c` on the interval `S` of means (as in
`altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in their second argument, a vector of
means `μ` in `S` with unique best arm `a`, `β > 0` and a `β`-optimal allocation `w` of the answer
`a` with the arm `a`, the minimum over `b ≠ a` of the costs
`C_b = min_z (β d_a(μ a, z) + w b d_b(μ b, z))`, equal to `D(μ, w, ¬a)`, is attained at every arm
`b ≠ a`: `D_β(μ, ¬a) = C_b` for every `b ≠ a`. For arms in one exponential family, this is part of
[R16, Proposition 7]. -/
theorem betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc {β : ℝ}
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β)
    (hba : b ≠ a) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaAnswerValue μ a a β =
      ENNReal.ofReal (pairCost (d a) (d b) (μ a) (μ b) β (w b)) := by
  classical
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}
  have ha' := apply_le_of_forall_ne_lt ha
  obtain ⟨hws, hwa, hV⟩ := task.mem_betaOptAlloc_iff.1 hw
  have hw0 := (mem_simplex_iff.1 hws).1
  have hd' (c : α) : IsDivergenceOn (d c) S := (hd c).toIsDivergenceOn
  -- The `β`-value is the cost of the alternatives at `w`, the minimum of the costs of the pairs.
  have h_inf : task.betaAnswerValue μ a a β = (Finset.univ.filter (· ≠ a)).inf fun c ↦
      ENNReal.ofReal (pairCost (d a) (d c) (μ a) (μ c) β (w c)) := by
    rw [← hV, altCost_baiTask_restrict_eq_inf_pairCost ν hd' hS hμ hν ha' hw0, hwa]
  have hmem {c : α} (hc : c ≠ a) : c ∈ Finset.univ.filter (· ≠ a) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩
  refine le_antisymm (h_inf ▸ Finset.inf_le (hmem hba)) (not_lt.1 fun h ↦ ?_)
  -- Otherwise the `β`-value `D = ofReal D'` is finite, and `D' < cost of (a, b)`.
  have hD_top : task.betaAnswerValue μ a a β ≠ ∞ := (h.trans ENNReal.ofReal_lt_top).ne
  set D' := (task.betaAnswerValue μ a a β).toReal with hD'_def
  have hD_eq : task.betaAnswerValue μ a a β = ENNReal.ofReal D' :=
    (ENNReal.ofReal_toReal hD_top).symm
  have hD'_le {c : α} (hc : c ≠ a) : D' ≤ pairCost (d a) (d c) (μ a) (μ c) β (w c) :=
    ENNReal.toReal_le_of_le_ofReal
      ((hd' a).pairCost_nonneg (hd' c) hS (hμ a) (hμ c) hβ.le (hw0 c))
      (h_inf ▸ Finset.inf_le (hmem hc))
  have hD'_lt : D' < pairCost (d a) (d b) (μ a) (μ b) β (w b) :=
    (ENNReal.ofReal_lt_ofReal_iff'.1 (hD_eq ▸ h)).1
  -- The pair `(a, b)` costs more than nothing, so that `w b > 0`.
  have hwb : 0 < w b := by
    refine (hw0 b).lt_of_ne' fun h0 ↦ ?_
    rw [h0, (hd' a).pairCost_eq_zero (hd' b) hS (hμ a) (hμ b) hβ.le le_rfl (Or.inr rfl)] at hD'_lt
    exact hD'_lt.not_ge ENNReal.toReal_nonneg
  -- The arms other than `a` and `b`.
  set R := Finset.univ.filter fun c ↦ c ≠ a ∧ c ≠ b with hR_def
  have hmemR {c : α} : c ∈ R ↔ c ≠ a ∧ c ≠ b := by simp [hR_def]
  rcases R.eq_empty_or_nonempty with hR | hR
  · -- If `b` is the only arm other than `a`, the `β`-value is the cost of `(a, b)`.
    have h_eq : Finset.univ.filter (· ≠ a) = {b} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hc ↦ by_contra fun hcb ↦ ?_, fun hcb ↦ hcb ▸ hba⟩
      simpa [hR] using hmemR.2 ⟨hc, hcb⟩
    rw [h_inf, h_eq, Finset.inf_singleton] at h
    exact h.false
  -- Removing a little weight `s` from the arm `b` keeps the cost of `(a, b)` above `D'`, by
  -- continuity.
  have h_cont : ContinuousAt (fun s ↦ pairCost (d a) (d b) (μ a) (μ b) β (w b - s)) 0 := by
    have hf : ContinuousAt (fun s : ℝ ↦ ((μ a, μ b), (β, w b - s))) 0 := by fun_prop
    exact ((hd' a).continuousAt_pairCost (hd' b) hS (hμ a) (hμ b) β (w b)).comp_of_eq hf (by simp)
  obtain ⟨s, hs_lt, hs⟩ := ((h_cont.eventually (lt_mem_nhds (by simpa using hD'_lt))).filter_mono
    nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT hwb)).exists
  -- The allocation `v` moves the weight `s` from the arm `b` to the arms other than `a` and `b`,
  -- in equal parts `r`.
  set r : ℝ := s / R.card with hr_def
  have hr : 0 < r := div_pos hs.1 (Nat.cast_pos.2 hR.card_pos)
  set v : α → ℝ := w - Pi.single b s + (R : Set α).indicator (fun _ ↦ r) with hv_def
  have hv : v ∈ simplex α := sub_single_add_indicator_mem_simplex hws hs.1.le hs.2.le hR
  have hv0 := (mem_simplex_iff.1 hv).1
  have hvR {c : α} (hc : c ∈ R) : v c = w c + r := by
    simp [hv_def, Set.indicator_of_mem (Finset.mem_coe.2 hc), (hmemR.1 hc).2]
  have hvb : v b = w b - s := by simp [hv_def, hmemR]
  have hva : v a = β := by simp [hv_def, hmemR, hba.symm, hwa]
  -- Every pair costs more than `D'` at `v`, contradicting the `β`-optimality of `w`.
  have h_lt : task.betaAnswerValue μ a a β < task.altCost μ v a := by
    rw [altCost_baiTask_restrict_eq_inf_pairCost ν hd' hS hμ hν ha' hv0, hva,
      Finset.lt_inf_iff hD_top.lt_top]
    intro c hc
    have hca := (Finset.mem_filter.1 hc).2
    rw [hD_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ENNReal.toReal_nonneg)]
    by_cases hcb : c = b
    · subst hcb
      rw [hvb]
      exact hs_lt
    · have hcR : c ∈ R := hmemR.2 ⟨hca, hcb⟩
      rw [hvR hcR]
      exact (hD'_le hca).trans_lt ((hd a).strictMonoOn_pairCost (hd c) hS (hμ a) (hμ c)
        (ha c hca).ne' hβ (Set.mem_Ici.2 (hw0 c)) (Set.mem_Ici.2 (add_nonneg (hw0 c) hr.le))
        (by linarith))
  exact (task.altCost_le_betaAnswerValue hv hva).not_gt h_lt

/-- **The optimal allocations of best arm identification equalize the costs of the pairs of
arms.** For arms with divergences `d c` on the interval `S` of means (as in
`altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in their second argument, a vector of
means `μ` in `S` with unique best arm `a` and an optimal allocation `w`, the minimum over `b ≠ a` of
the costs `C_b = min_z (w a d_a(μ a, z) + w b d_b(μ b, z))`, equal to `D(μ, w, ¬a)`, is attained at
every arm `b ≠ a`: `D(μ, ¬a) = C_b` for every `b ≠ a`. For arms in one exponential family, this is
[GK16, Lemma 4]. -/
theorem answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ a)
    (hba : b ≠ a) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).answerValue μ a =
      ENNReal.ofReal (pairCost (d a) (d b) (μ a) (μ b) (w a) (w b)) := by
  rw [← IdentTask.betaAnswerValue_eq_answerValue_of_mem_optAlloc _ hw a]
  exact betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc ν hd hS hμ hν ha
    (pos_of_mem_optAlloc_baiTask_restrict ν (fun c ↦ (hd c).toIsDivergenceOn) hS hμ hν ha hw a)
    (IdentTask.mem_betaOptAlloc_of_mem_optAlloc _ hw a) hba

/-- **The optimal allocation of best arm identification is unique.** For arms with divergences
`d c` on the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`),
differentiable in their second argument, and a vector of means `μ` in `S` with unique best arm `a`,
there is at most one optimal allocation `w*(μ, ¬a)`. For arms in one exponential family, this is
part of [GK16, Theorem 5]. -/
theorem subsingleton_optAlloc_baiTask_restrict
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) :
    (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ a).Subsingleton := by
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}
  have hd' (c : α) : IsDivergenceOn (d c) S := (hd c).toIsDivergenceOn
  intro w hw w' hw'
  have hw'' : (fun c ↦ (w c + w' c) / 2) ∈ task.optAlloc μ a := by
    convert task.convex_optAlloc μ a hw hw' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) using 1
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv0 {v : α → ℝ} (hv : v ∈ task.optAlloc μ a) : ∀ c, 0 ≤ v c :=
    (mem_simplex_iff.1 ((IdentTask.mem_optAlloc_iff _).1 hv).1).1
  have hv1 {v : α → ℝ} (hv : v ∈ task.optAlloc μ a) : ∑ c, v c = 1 :=
    (mem_simplex_iff.1 ((IdentTask.mem_optAlloc_iff _).1 hv).1).2
  have hpos := pos_of_mem_optAlloc_baiTask_restrict ν hd' hS hμ hν ha hw
  have hpos' := pos_of_mem_optAlloc_baiTask_restrict ν hd' hS hμ hν ha hw'
  -- The three allocations equalize the costs of all the pairs `(a, b)`, at the same value.
  have h_eq {v : α → ℝ} (hv : v ∈ task.optAlloc μ a) {b : α} (hba : b ≠ a) :
      task.answerValue μ a = ENNReal.ofReal (pairCost (d a) (d b) (μ a) (μ b) (v a) (v b)) :=
    answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc ν hd hS hμ hν ha hv hba
  have h_nonneg {v : α → ℝ} (hv : v ∈ task.optAlloc μ a) (b : α) :
      0 ≤ pairCost (d a) (d b) (μ a) (μ b) (v a) (v b) :=
    (hd' a).pairCost_nonneg (hd' b) hS (hμ a) (hμ b) (hv0 hv a) (hv0 hv b)
  -- For each arm `b`, the weights of `a` and `b` are proportional in `w` and `w'`.
  have h_prop (b : α) : w a * w' b = w' a * w b := by
    rcases eq_or_ne b a with rfl | hba
    · ring
    refine (hd a).mul_eq_mul_of_pairCost_midpoint_eq (hd b) hS (hμ a) (hμ b) (ha b hba).ne'
      (hv0 hw a) (hv0 hw b) (hv0 hw' a) (hv0 hw' b) ?_ ?_
    · exact (ENNReal.ofReal_eq_ofReal_iff (h_nonneg hw'' b) (h_nonneg hw b)).1
        ((h_eq hw'' hba).symm.trans (h_eq hw hba))
    · exact (ENNReal.ofReal_eq_ofReal_iff (h_nonneg hw'' b) (h_nonneg hw' b)).1
        ((h_eq hw'' hba).symm.trans (h_eq hw' hba))
  -- Summing over `b`, the weights of `a` agree, hence all the weights do.
  have h_a : w a = w' a := by
    have h := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) ↦ h_prop b
    rwa [← Finset.mul_sum, ← Finset.mul_sum, hv1 hw, hv1 hw', mul_one, mul_one] at h
  funext b
  have h := h_prop b
  rw [h_a] at h
  exact (mul_left_cancel₀ (h_a ▸ hpos a).ne' h).symm

/-- **The optimal allocation of best arm identification.** For arms with divergences `d c` on the
interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in their
second argument, and a vector of means `μ` in `S` with unique best arm `a`, there is exactly one
optimal allocation `w*(μ, ¬a)`. It has positive entries (`pos_of_mem_optAlloc_baiTask_restrict`) and
equalizes the costs of the pairs of arms
(`answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc`). For arms in one exponential family,
this is part of [GK16, Theorem 5]. -/
theorem exists_optAlloc_baiTask_restrict_eq_singleton
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) :
    ∃ w, ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ a = {w} := by
  have ha' := apply_le_of_forall_ne_lt ha
  have : Nonempty α := ⟨a⟩
  -- The cost of the alternatives is continuous in the allocation, so that an optimal allocation
  -- exists.
  obtain ⟨w, hw⟩ := IdentTask.optAlloc_nonempty _
    ((continuousOn_altCost_baiTask_restrict_left ν (fun c ↦ (hd c).toIsDivergenceOn) hS hμ hν
      ha').mono simplex_subset_nonneg).upperSemicontinuousOn
  exact ⟨w, (subsingleton_optAlloc_baiTask_restrict ν hd hS hμ hν ha).eq_singleton_of_mem hw⟩

/-- **Continuity of the optimal allocation of best arm identification.** For arms with divergences
`d c` on the interval `S` of means (as in `continuousOn_altCost_baiTask_restrict`), differentiable
in their second argument, and a vector of means `μ` in `S` with unique best arm `a`, every selection
`f` of the optimal allocations near `μ`, `f μ' ∈ w*(μ', ¬a)`, is continuous at `μ`. For arms in one
exponential family, this is part of [GK16, Proposition 6]. -/
theorem continuousAt_of_mem_optAlloc_baiTask_restrict
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S) → (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a) {f : (α → ℝ) → α → ℝ}
    (hf : ∀ᶠ μ' in 𝓝 μ,
      f μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ' a) :
    ContinuousAt f μ :=
  (upperHemicontinuousAt_optAlloc_baiTask_restrict ν (fun c ↦ (hd c).toIsDivergenceOn) hS hν hμ
    ha).continuousAt_of_eventually_mem
      (subsingleton_optAlloc_baiTask_restrict ν hd hS hμ (hν μ · hμ) ha) hf

end Divergence

end LMLExplore.Identification
