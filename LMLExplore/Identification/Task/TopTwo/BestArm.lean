/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.ExpFamily
public import LMLExplore.Identification.Task.TopTwo.Basic

/-!
# The `β`-optimal allocation of best arm identification

Top Two sampling rules for best arm identification sample the leader, an estimate of the best
arm, with a fixed probability `β`, and the proportions of their samples target the `β`-optimal
allocations: the maximizers of the cost of the alternatives `D(μ, w, ¬a)` among the allocations
that give the proportion `β` to the best arm `a`. This file shows that, for arms in an exponential
family with divergence `d`, at a vector of means `μ` of the family with unique best arm `a` and
for `β > 0`, there is at most one `β`-optimal allocation, and exactly one for `β ∈ (0, 1]` as soon
as there are two arms, and that it is characterized by the equality of the costs of the pairs
`(a, b)`, `b ≠ a` [R16, Proposition 7]. That a `β`-optimal allocation equalizes these costs,
`betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc`,
is proved in `LMLExplore/Identification/Task/BestArm/ExpFamily.lean`, next to the equalization
property of the optimal allocation [GK16, Lemma 4], the case `β = w a`.

By the closed form [GK16, Lemma 3] of the cost of the alternatives, on the allocations with
`w a = β`, `D(μ, w, ¬a) = min_{b ≠ a} C_b(w b)`, where `C_b(x) = β d(μ a, m_b) + x d(μ b, m_b)`
with `m_b = (β μ a + x μ b) / (β + x)` is the cost of the alternatives in which `b` beats `a`. Each
`C_b` is strictly increasing (`LMLExplore.Identification.strictMonoOn_expFamilyPairCost`), so that
the weights of an allocation that equalizes these costs are determined by their common value, and
the constraint `∑ b ≠ a, w b = 1 - β` determines that value.

For `β ∈ (0, 1)`, the `β`-value `D_β(μ, ¬a)`, the inverse of the `β`-characteristic time, is
positive, and the `β`-optimal allocation gives a positive proportion to every arm. The `β`-optimal
allocation is the asymptotic target of the proportions of samples of the Top Two algorithms with
parameter `β` [R16; JDBdHK22]. What drives them to it is that, near `μ` and near the proportion `β`
of the best arm, the cost of the pair `(a, i)` of an arm `i` sampled more than its target is larger
than the smallest cost by a positive gap, so that `i` is not the challenger of `a`.

## Main statements

* `LMLExplore.Identification.betaAnswerValue_baiTask_restrict_pos`: for `β ∈ (0, 1)` and two arms,
  `D_β(μ, ¬a) > 0`.
* `LMLExplore.Identification.expFamilyPairCost_eq_of_mem_betaOptAlloc_baiTask_restrict`: for
  `β > 0`, the costs of the pairs `(a, b)` and `(a, c)` at two `β`-optimal allocations are equal.
* `LMLExplore.Identification.mem_betaOptAlloc_baiTask_restrict_iff`: for `β > 0`, the
  `β`-optimal allocations are the allocations with `w a = β` that equalize the costs of the pairs
  [R16, Proposition 7].
* `LMLExplore.Identification.subsingleton_betaOptAlloc_baiTask_restrict`,
  `LMLExplore.Identification.exists_betaOptAlloc_baiTask_restrict_eq_singleton`: for `β > 0`,
  there is at most one `β`-optimal allocation, and exactly one for `β ∈ (0, 1]` and two arms
  [R16, Proposition 7].
* `LMLExplore.Identification.pos_of_mem_betaOptAlloc_baiTask_restrict`: for `β ∈ (0, 1)`, the
  `β`-optimal allocation has positive entries.
* `LMLExplore.Identification.exists_forall_exists_expFamilyPairCost_add_lt_of_mem_betaOptAlloc`:
  for `β > 0`, near `μ` and the proportion `β` of `a`, the cost of the pair `(a, i)` of an arm `i`
  sampled by `ε` more than its `β`-optimal proportion exceeds that of another pair by a gap that is
  uniform in the allocation [JDBdHK22, proof of Lemma 20].

## References

* [R16] D. Russo, *Simple Bayesian algorithms for best arm identification*, COLT 2016;
  Operations Research 68 (2020). Proposition 7 in the numbering of arXiv:1602.08448v4.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Lemmas 3 and 4.
* [JDBdHK22] M. Jourdan, R. Degenne, D. Baudry, R. de Heide and E. Kaufmann, *Top two algorithms
  revisited*, NeurIPS 2022. Lemma 20 in the numbering of arXiv:2206.05979v2.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Measure

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (ν : (α → ℝ) → Kernel α 𝓨) [∀ μ, IsMarkovKernel (ν μ)] {ρ : Measure 𝓨} {T : 𝓨 → ℝ}
  {μ w : α → ℝ} {a b : α} {β : ℝ}

/-- For arms in an exponential family (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`)
and a vector of means `μ` of the family with unique best arm `a`, the `β`-value `D_β(μ, ¬a)` of the
answer `a` is positive for `β ∈ (0, 1)`, as soon as there is an arm `b ≠ a`: it is at least
`min(β, 1 - β) D(μ, ¬a)` [R16, Lemma 3]. The `β`-characteristic time `T*_β(μ) = D_β(μ, ¬a)⁻¹` is
then finite. -/
theorem betaAnswerValue_baiTask_restrict_pos (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hba : b ≠ a) (hβ : β ∈ Set.Ioo 0 1) :
    0 < ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaAnswerValue μ a a β :=
  (ENNReal.mul_pos (by simpa using lt_min hβ.1 (sub_pos.2 hβ.2))
    (answerValue_baiTask_restrict_pos ν (fun _ ↦ isDivergenceOn_expFamilyDiv hT)
      Measure.convex_expFamilyMeans.ordConnected hμ hν ha).ne').trans_le
    (IdentTask.ofReal_min_mul_answerValue_le_betaAnswerValue _ hba μ a β)

/-- For arms in an exponential family (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`),
a vector of means `μ` of the family with unique best arm `a` and `β > 0`, the costs
`β d(μ a, m_b) + w b d(μ b, m_b)` and `β d(μ a, m'_c) + w' c d(μ c, m'_c)` of the pairs `(a, b)`
and `(a, c)`, `b, c ≠ a`, at two `β`-optimal allocations `w` and `w'` are equal: both are the
`β`-value `D_β(μ, ¬a)`
(`betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc`). -/
theorem expFamilyPairCost_eq_of_mem_betaOptAlloc_baiTask_restrict
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) {w' : α → ℝ} {c : α}
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β)
    (hw' : w' ∈
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β)
    (hba : b ≠ a) (hca : c ≠ a) :
    ρ.expFamilyPairCost T (μ a) (μ b) β (w b) = ρ.expFamilyPairCost T (μ a) (μ c) β (w' c) := by
  have hw0 := (mem_simplex_iff.1 ((IdentTask.mem_betaOptAlloc_iff _).1 hw).1).1
  have hw0' := (mem_simplex_iff.1 ((IdentTask.mem_betaOptAlloc_iff _).1 hw').1).1
  exact (ENNReal.ofReal_eq_ofReal_iff (expFamilyPairCost_nonneg (hμ a) (hμ b) hβ.le (hw0 b))
    (expFamilyPairCost_nonneg (hμ a) (hμ c) hβ.le (hw0' c))).1
    ((betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc ν hT hμ hν ha hβ
      hw hba).symm.trans
        (betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc ν hT hμ hν ha
          hβ hw' hca))

/-- **The `β`-optimal allocations of best arm identification** [R16, Proposition 7]. For arms in
an exponential family (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of
means `μ` of the family with unique best arm `a` and `β > 0`, an allocation `w` is `β`-optimal for
the answer `a` with the arm `a` iff it gives the proportion `β` to `a` and equalizes the costs
`β d(μ a, m_b) + w b d(μ b, m_b)` of the pairs `(a, b)`, `b ≠ a`, where
`m_b = (β μ a + w b μ b) / (β + w b)`. -/
theorem mem_betaOptAlloc_baiTask_restrict_iff (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) :
    w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β ↔
      w ∈ simplex α ∧ w a = β ∧ ∀ b ≠ a, ∀ c ≠ a,
        ρ.expFamilyPairCost T (μ a) (μ b) β (w b) = ρ.expFamilyPairCost T (μ a) (μ c) β (w c) := by
  classical
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}
  have ha' := apply_le_of_forall_ne_lt ha
  refine ⟨fun hw ↦ ⟨(task.mem_betaOptAlloc_iff.1 hw).1, (task.mem_betaOptAlloc_iff.1 hw).2.1,
    fun b hb c hc ↦ expFamilyPairCost_eq_of_mem_betaOptAlloc_baiTask_restrict ν hT hμ hν ha hβ hw hw
      hb hc⟩, fun ⟨hws, hwa, hw_eq⟩ ↦ ?_⟩
  have hw0 := (mem_simplex_iff.1 hws).1
  -- A `β`-optimal allocation `u` exists, since the cost of the alternatives is continuous in the
  -- allocation and `w` has `w a = β`.
  obtain ⟨u, hu_mem, hu_max⟩ := ((continuousOn_altCost_baiTask_restrict_left ν
    (fun _ ↦ isDivergenceOn_expFamilyDiv hT) Measure.convex_expFamilyMeans.ordConnected
    hμ hν ha').mono
    ((Set.sep_subset _ _).trans simplex_subset_nonneg)).upperSemicontinuousOn.exists_isMaxOn
    ⟨w, Set.mem_sep_iff.2 ⟨hws, hwa⟩⟩ (isCompact_setOf_mem_simplex_apply_eq a β)
  have hu := task.mem_betaOptAlloc_iff_isMaxOn.2 ⟨hu_mem, hu_max⟩
  obtain ⟨hus, hua, -⟩ := task.mem_betaOptAlloc_iff.1 hu
  have hu0 := (mem_simplex_iff.1 hus).1
  refine task.mem_betaOptAlloc_iff_isMaxOn.2 ⟨Set.mem_sep_iff.2 ⟨hws, hwa⟩, fun v hv ↦ ?_⟩
  refine (isMaxOn_iff.1 hu_max v hv).trans ?_
  dsimp only
  rw [altCost_baiTask_restrict_eq_inf_expFamilyPairCost ν hT hμ hν ha' hu0, hua,
    altCost_baiTask_restrict_eq_inf_expFamilyPairCost ν hT hμ hν ha' hw0, hwa]
  refine Finset.le_inf fun b hb ↦ ?_
  have hba := (Finset.mem_filter.1 hb).2
  refine (Finset.inf_le hb).trans (ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt ↦ ?_))
  -- Otherwise the common cost of the pairs is smaller at `w` than at `u`, so that every arm
  -- `c ≠ a` has a smaller weight in `w` than in `u`, while both sum to `1 - β`.
  have h_lt {c : α} (hca : c ≠ a) : w c < u c := by
    refine (strictMonoOn_expFamilyPairCost (hμ a) (hμ c) (ha c hca).ne' hβ).lt_iff_lt
      (Set.mem_Ici.2 (hw0 c)) (Set.mem_Ici.2 (hu0 c)) |>.1 ?_
    rw [hw_eq c hca b hba,
      expFamilyPairCost_eq_of_mem_betaOptAlloc_baiTask_restrict ν hT hμ hν ha hβ hu hu hca hba]
    exact hlt
  have h_sum {v : α → ℝ} (hv : v ∈ simplex α) (hva : v a = β) :
      ∑ c ∈ Finset.univ.erase a, v c = 1 - β := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), (mem_simplex_iff.1 hv).2, hva]
  have h := Finset.sum_lt_sum_of_nonempty ⟨b, Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩⟩
    fun c hc ↦ h_lt (Finset.ne_of_mem_erase hc)
  rw [h_sum hws hwa, h_sum hus hua] at h
  exact h.false

/-- **The `β`-optimal allocation of best arm identification is unique** [R16, Proposition 7]. For
arms in an exponential family (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a
vector of means `μ` of the family with unique best arm `a` and `β > 0`, there is at most one
`β`-optimal allocation of the answer `a` with the arm `a`. -/
theorem subsingleton_betaOptAlloc_baiTask_restrict (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) :
    Set.Subsingleton
      (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β) := by
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}
  intro w hw w' hw'
  obtain ⟨hws, hwa, -⟩ := task.mem_betaOptAlloc_iff.1 hw
  obtain ⟨hws', hwa', -⟩ := task.mem_betaOptAlloc_iff.1 hw'
  have hw0 := (mem_simplex_iff.1 hws).1
  have hw0' := (mem_simplex_iff.1 hws').1
  funext c
  rcases eq_or_ne c a with rfl | hca
  · rw [hwa, hwa']
  -- The cost of the pair `(a, c)` is the `β`-value at both allocations, and it is injective in
  -- the weight of `c`.
  refine (strictMonoOn_expFamilyPairCost (hμ a) (hμ c) (ha c hca).ne' hβ).injOn
    (Set.mem_Ici.2 (hw0 c)) (Set.mem_Ici.2 (hw0' c)) ?_
  exact expFamilyPairCost_eq_of_mem_betaOptAlloc_baiTask_restrict ν hT hμ hν ha hβ hw hw' hca hca

/-- **The `β`-optimal allocation of best arm identification** [R16, Proposition 7]. For arms in an
exponential family (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of means
`μ` of the family with unique best arm `a` and `β ∈ (0, 1]`, there is exactly one `β`-optimal
allocation of the answer `a` with the arm `a`, as soon as there is an arm `b ≠ a`. It equalizes the
costs of the pairs of arms
(`betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc`) and, for `β < 1`, has
positive entries (`pos_of_mem_betaOptAlloc_baiTask_restrict`). -/
theorem exists_betaOptAlloc_baiTask_restrict_eq_singleton (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hba : b ≠ a) (hβ : β ∈ Set.Ioc 0 1) :
    ∃ w, ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β =
      {w} := by
  have ha' := apply_le_of_forall_ne_lt ha
  obtain ⟨w, hw⟩ := IdentTask.betaOptAlloc_nonempty _
    ((continuousOn_altCost_baiTask_restrict_left ν (fun _ ↦ isDivergenceOn_expFamilyDiv hT)
      Measure.convex_expFamilyMeans.ordConnected hμ hν ha').mono
      simplex_subset_nonneg).upperSemicontinuousOn hba (Set.Ioc_subset_Icc_self hβ)
  exact ⟨w, (subsingleton_betaOptAlloc_baiTask_restrict ν hT hμ hν ha hβ.1).eq_singleton_of_mem hw⟩

/-- **The `β`-optimal allocation of best arm identification has positive entries.** For arms in
an exponential family (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of
means `μ` of the family with unique best arm `a` and `β ∈ (0, 1)`, every `β`-optimal allocation of
the answer `a` with the arm `a` gives a positive proportion to every arm. -/
theorem pos_of_mem_betaOptAlloc_baiTask_restrict (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : β ∈ Set.Ioo 0 1)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β)
    (c : α) : 0 < w c := by
  obtain ⟨hws, hwa, -⟩ := (IdentTask.mem_betaOptAlloc_iff _).1 hw
  rcases eq_or_ne c a with rfl | hca
  · exact hwa ▸ hβ.1
  -- If `w c = 0`, the pair `(a, c)` costs nothing, so that the `β`-value vanishes.
  refine ((mem_simplex_iff.1 hws).1 c).lt_of_ne' fun hc ↦ ?_
  have h := betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc ν hT hμ hν ha
    hβ.1 hw hca
  rw [hc, expFamilyPairCost_eq_zero (Or.inr rfl), ENNReal.ofReal_zero] at h
  exact (betaAnswerValue_baiTask_restrict_pos ν hT hμ hν ha hca hβ).ne' h

omit [∀ μ, IsMarkovKernel (ν μ)] in
/-- At the vector of means `μ` and an allocation `p` with `p a = w a`, if some arm `i ≠ a` has a
weight larger than in an allocation `w` that equalizes the costs of the pairs `(a, b)`, then the
cost of some pair `(a, j)` is smaller at `p` than the cost of the pair `(a, i)`. -/
private lemma exists_expFamilyPairCost_lt_of_lt (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (ha : ∀ b ≠ a, μ b < μ a) (hwa : 0 < w a) (hws : w ∈ simplex α)
    (hw_eq : ∀ b ≠ a, ∀ c ≠ a, ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b) =
      ρ.expFamilyPairCost T (μ a) (μ c) (w a) (w c))
    {p : α → ℝ} (hp : p ∈ simplex α) (hpa : p a = w a) {i : α} (hi : i ≠ a) (hpi : w i < p i) :
    ∃ j ≠ a, ρ.expFamilyPairCost T (μ a) (μ j) (p a) (p j) <
      ρ.expFamilyPairCost T (μ a) (μ i) (p a) (p i) := by
  have hw0 := (mem_simplex_iff.1 hws).1
  have hp0 := (mem_simplex_iff.1 hp).1
  -- both allocations sum to `1`, so that some arm has a smaller weight in `p` than in `w`
  obtain ⟨j, hj⟩ : ∃ j, p j < w j := by
    by_contra! h
    exact (Finset.sum_lt_sum (fun j _ ↦ h j) ⟨i, Finset.mem_univ i, hpi⟩).ne
      ((mem_simplex_iff.1 hws).2.trans (mem_simplex_iff.1 hp).2.symm)
  have hja : j ≠ a := by rintro rfl; exact hj.ne hpa
  have h_mono {b : α} (hb : b ≠ a) :=
    strictMonoOn_expFamilyPairCost (hμ a) (hμ b) (ha b hb).ne' hwa
  refine ⟨j, hja, ?_⟩
  rw [hpa]
  exact (h_mono hja (hp0 j) (hw0 j) hj).trans_eq (hw_eq j hja i hi) |>.trans
    (h_mono hi (hw0 i) (hp0 i) hpi)

/-- The cost of the pair `(a, b)` is continuous in the vector of means and the allocation, at a
vector of means of the family. -/
private lemma tendsto_expFamilyPairCost_nhdsWithin_simplex (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) {p : α → ℝ} (hp : p ∈ simplex α) (a b : α) :
    Tendsto (fun q : (α → ℝ) × (α → ℝ) ↦
        ρ.expFamilyPairCost T (q.1 a) (q.1 b) (q.2 a) (q.2 b)) (𝓝 μ ×ˢ 𝓝[simplex α] p)
      (𝓝 (ρ.expFamilyPairCost T (μ a) (μ b) (p a) (p b))) := by
  have h := continuousOn_expFamilyPairCost hT ((μ a, μ b), (p a, p b))
    ⟨⟨hμ a, hμ b⟩, (mem_simplex_iff.1 hp).1 a, (mem_simplex_iff.1 hp).1 b⟩
  have h_mem : {μ' : α → ℝ | ∀ c, μ' c ∈ ρ.expFamilyMeans T} ∈ 𝓝 μ :=
    setOf_forall_mem_expFamilyMeans_mem_nhds (fun _ ↦ hT) hμ
  have hf : Tendsto (fun q : (α → ℝ) × (α → ℝ) ↦ ((q.1 a, q.1 b), (q.2 a, q.2 b)))
      (𝓝 μ ×ˢ 𝓝[simplex α] p) (𝓝 ((μ a, μ b), (p a, p b))) :=
    (Continuous.tendsto (by fun_prop) (μ, p)).mono_left
      ((prod_mono_right _ nhdsWithin_le_nhds).trans_eq nhds_prod_eq.symm)
  refine Tendsto.comp h (tendsto_nhdsWithin_iff.2 ⟨hf, ?_⟩)
  filter_upwards [prod_mem_prod h_mem self_mem_nhdsWithin] with q hq
  exact ⟨⟨hq.1 a, hq.1 b⟩, (mem_simplex_iff.1 hq.2).1 a, (mem_simplex_iff.1 hq.2).1 b⟩

/-- **The over-sampled arms have larger transportation costs** [JDBdHK22, proof of Lemma 20]. For
arms in an exponential family (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a
vector of means `μ` of the family with unique best arm `a` and `β > 0`, let `w` be a `β`-optimal
allocation of the answer `a` with the arm `a`. For every `ε > 0` there is `κ > 0` such that, for
every vector of means `μ'` near `μ` and every allocation `p` with `|p a - β| ≤ κ`, if an arm `i ≠ a`
has `p i ≥ w i + ε`, then some arm `j ≠ a` has a cost of the pair `(a, j)` at `(μ', p)` smaller than
the cost of the pair `(a, i)` by more than `κ`. -/
theorem exists_forall_exists_expFamilyPairCost_add_lt_of_mem_betaOptAlloc
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ᶠ μ' : α → ℝ in 𝓝 μ, ∀ p ∈ simplex α, |p a - β| ≤ κ → ∀ i ≠ a, w i + ε ≤ p i →
      ∃ j ≠ a, ρ.expFamilyPairCost T (μ' a) (μ' j) (p a) (p j) + κ <
        ρ.expFamilyPairCost T (μ' a) (μ' i) (p a) (p i) := by
  obtain ⟨hws, rfl, -⟩ := (IdentTask.mem_betaOptAlloc_iff _).1 hw
  -- Step 1: near the error `0`, the vector of means `μ` and an allocation `p`, the property holds
  -- for each arm `i`. If `p a ≠ w a` or `p i ≤ w i` there is nothing to prove; otherwise the costs
  -- are continuous.
  have h_loc (p : α → ℝ) (hp : p ∈ simplex α) (i : α) :
      ∀ᶠ z : (ℝ × (α → ℝ)) × (α → ℝ) in 𝓝 (0, μ) ×ˢ 𝓝[simplex α] p,
        |z.2 a - w a| ≤ z.1.1 → i ≠ a → w i + ε ≤ z.2 i →
          ∃ j ≠ a, ρ.expFamilyPairCost T (z.1.2 a) (z.1.2 j) (z.2 a) (z.2 j) + z.1.1 <
            ρ.expFamilyPairCost T (z.1.2 a) (z.1.2 i) (z.2 a) (z.2 i) := by
    have hκ := (continuous_fst.tendsto ((0 : ℝ), μ)).comp (tendsto_fst (g := 𝓝[simplex α] p))
    have hz (c : α) := (((continuous_apply c).tendsto p).mono_left nhdsWithin_le_nhds).comp
      (tendsto_snd (f := 𝓝 ((0 : ℝ), μ)) (g := 𝓝[simplex α] p))
    rcases ne_or_eq (p a) (w a) with hpa | hpa
    · filter_upwards [hκ.eventually_lt ((hz a).sub_const (w a)).abs
        (abs_pos.2 (sub_ne_zero.2 hpa))] with z hz h using absurd h hz.not_ge
    rcases eq_or_ne i a with rfl | hi
    · exact Eventually.of_forall fun _ _ h ↦ absurd rfl h
    rcases le_or_gt (p i) (w i) with hpi | hpi
    · filter_upwards [(hz i).eventually_lt_const (hpi.trans_lt (lt_add_of_pos_right _ hε))]
        with z hz _ _ h using absurd h hz.not_ge
    obtain ⟨j, hja, hj⟩ := exists_expFamilyPairCost_lt_of_lt hμ ha hβ hws (fun b hb c hc ↦
      expFamilyPairCost_eq_of_mem_betaOptAlloc_baiTask_restrict ν hT hμ hν ha hβ hw hw hb hc)
      hp hpa hi hpi
    have h_cont (b : α) := (tendsto_expFamilyPairCost_nhdsWithin_simplex hT hμ hp a b).comp
      (((continuous_snd.tendsto ((0 : ℝ), μ)).comp tendsto_fst).prodMk tendsto_snd)
    filter_upwards [((h_cont j).add hκ).eventually_lt (h_cont i) (by simpa using hj)]
      with z hz _ _ _ using ⟨j, hja, hz⟩
  -- Step 2: by compactness of the simplex, it holds near `(0, μ)`, uniformly over the allocations.
  have h : ∀ᶠ y : ℝ × (α → ℝ) in 𝓝 (0, μ), ∀ p ∈ simplex α,
      ∀ i, |p a - w a| ≤ y.1 → i ≠ a → w i + ε ≤ p i →
        ∃ j ≠ a, ρ.expFamilyPairCost T (y.2 a) (y.2 j) (p a) (p j) + y.1 <
          ρ.expFamilyPairCost T (y.2 a) (y.2 i) (p a) (p i) := by
    -- The compactness lemma asks for neighbourhoods of `p` in the whole space, so it is applied to
    -- the property "if `p` is in the simplex, then ...".
    refine ((isCompact_simplex α).eventually_forall_of_forall_eventually
      (P := fun y p ↦ p ∈ simplex α → ∀ i, _) fun p hp ↦ ?_).mono fun y hy p hp ↦ hy p hp hp
    have h := eventually_all.2 (h_loc p hp)
    rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h
    exact h.mono fun z hz hzp ↦ hz ⟨Set.mem_univ _, hzp⟩
  rw [nhds_prod_eq] at h
  obtain ⟨κ, hκ, hκ0⟩ := ((h.curry.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨κ, hκ0, hκ.mono fun μ' h p hp hpa i ↦ h p hp i hpa⟩

end LMLExplore.Identification
