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
that give the proportion `β` to the best arm `a`. Let every arm `c` have its own divergence `d_c` on
a common interval `S` of means, differentiable in its second argument
(`IsDifferentiableDivergenceOn`), for example that of an exponential family with interval of means
`S`: the families of the arms may be distinct, as for Gaussian arms with arm-dependent known
variances. This file shows that, at a vector of means `μ` in `S` with unique best arm `a` and for
`β > 0`, there is at most one `β`-optimal allocation, and exactly one for `β ∈ (0, 1]` as soon as
there are two arms, and that it is characterized by the equality of the costs of the pairs `(a, b)`,
`b ≠ a`. For arms in one common exponential family, this is [R16, Proposition 7]. That a `β`-optimal
allocation equalizes these costs,
`betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc`, is proved in
`LMLExplore/Identification/Task/BestArm/Basic.lean`, next to the equalization property of the
optimal allocation [GK16, Lemma 4], the case `β = w a`.

On the allocations with `w a = β`, `D(μ, w, ¬a) = min_{b ≠ a} C_b(w b)`, where
`C_b(x) = min_z (β d_a(μ a, z) + x d_b(μ b, z))` is the cost of the alternatives in which `b` beats
`a` (`LMLExplore/Identification/Task/PairCost.lean`). Each `C_b` is strictly increasing
(`IsDifferentiableDivergenceOn.strictMonoOn_pairCost`), so that the weights of an allocation that
equalizes these costs are determined by their common value, and the constraint
`∑ b ≠ a, w b = 1 - β` determines that value. For one exponential family with divergence `d`, the
minimum is attained at the weighted mean `m_b = (β μ a + x μ b) / (β + x)` [GK16, Lemma 3], and
`C_b(x) = β d(μ a, m_b) + x d(μ b, m_b)`.

For `β ∈ (0, 1)`, the `β`-value `D_β(μ, ¬a)`, the inverse of the `β`-characteristic time, is
positive, and the `β`-optimal allocation gives a positive proportion to every arm. The `β`-optimal
allocation is the asymptotic target of the proportions of samples of the Top Two algorithms with
parameter `β` [R16; JDBdHK22]. What drives them to it is that, near `μ` and near the proportion `β`
of the best arm, the cost of the pair `(a, i)` of an arm `i` sampled more than its target is larger
than the smallest cost by a positive gap, so that `i` is not the challenger of `a`.

## Main statements

In the following statements, the arm `c` has the divergence `d_c` on the interval `S` of means, the
models are the vectors of means in `S`, and `a` is the unique best arm of `μ`. Except for the first
one, the divergences are differentiable in their second argument.

* `LMLExplore.Identification.betaAnswerValue_baiTask_restrict_pos`: for `β ∈ (0, 1)` and two arms,
  `D_β(μ, ¬a) > 0`.
* `LMLExplore.Identification.pairCost_eq_of_mem_betaOptAlloc_baiTask_restrict`: for `β > 0`, the
  costs of the pairs `(a, b)` and `(a, c)` at two `β`-optimal allocations are equal.
* `LMLExplore.Identification.mem_betaOptAlloc_baiTask_restrict_iff_pairCost`: for `β > 0`, the
  `β`-optimal allocations are the allocations with `w a = β` that equalize the costs of the pairs.
* `LMLExplore.Identification.subsingleton_betaOptAlloc_baiTask_restrict`,
  `LMLExplore.Identification.exists_betaOptAlloc_baiTask_restrict_eq_singleton`: for `β > 0`,
  there is at most one `β`-optimal allocation, and exactly one for `β ∈ (0, 1]` and two arms.
* `LMLExplore.Identification.pos_of_mem_betaOptAlloc_baiTask_restrict`: for `β ∈ (0, 1)`, the
  `β`-optimal allocation has positive entries.
* `LMLExplore.Identification.exists_forall_exists_pairCost_add_lt_of_mem_betaOptAlloc`:
  for `β > 0`, near `μ` and the proportion `β` of `a`, the cost of the pair `(a, i)` of an arm `i`
  sampled by `ε` more than its `β`-optimal proportion exceeds that of another pair by a gap that is
  uniform in the allocation. For one exponential family, this is part of [JDBdHK22, proof of
  Lemma 20].

For arms in one exponential family:

* `LMLExplore.Identification.mem_betaOptAlloc_baiTask_restrict_iff`: for `β > 0`, the
  characterization of the `β`-optimal allocations with the closed form of the costs of the pairs
  [R16, Proposition 7].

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
  (ν : (α → ℝ) → Kernel α 𝓨) [∀ μ, IsMarkovKernel (ν μ)] {μ w : α → ℝ} {a b : α} {β : ℝ}

section Divergence

/-! ### Arms with per-arm divergences -/

variable {d : α → ℝ → ℝ → ℝ} {S : Set ℝ}

/-- For arms with divergences `d c` on the interval `S` of means (as in
`altCost_baiTask_restrict_eq_iInf_pairCost`) and a vector of means `μ` in `S` with unique best arm
`a`, the `β`-value `D_β(μ, ¬a)` of the answer `a` is positive for `β ∈ (0, 1)`, as soon as there is
an arm `b ≠ a`: it is at least `min(β, 1 - β) D(μ, ¬a)` [R16, Lemma 3]. The `β`-characteristic time
`T*_β(μ) = D_β(μ, ¬a)⁻¹` is then finite. -/
theorem betaAnswerValue_baiTask_restrict_pos
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hba : b ≠ a) (hβ : β ∈ Set.Ioo 0 1) :
    0 < ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaAnswerValue μ a a β :=
  (ENNReal.mul_pos (by simpa using lt_min hβ.1 (sub_pos.2 hβ.2))
    (answerValue_baiTask_restrict_pos ν hd hS hμ hν ha).ne').trans_le
    (IdentTask.ofReal_min_mul_answerValue_le_betaAnswerValue _ hba μ a β)

/-- For arms with divergences `d c` on the interval `S` of means (as in
`altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in their second argument, a vector of
means `μ` in `S` with unique best arm `a` and `β > 0`, the costs
`min_z (β d_a(μ a, z) + w b d_b(μ b, z))` and `min_z (β d_a(μ a, z) + w' c d_c(μ c, z))` of the
pairs `(a, b)` and `(a, c)`, `b, c ≠ a`, at two `β`-optimal allocations `w` and `w'` are equal: both
are the `β`-value `D_β(μ, ¬a)`
(`betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc`). -/
theorem pairCost_eq_of_mem_betaOptAlloc_baiTask_restrict
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) {w' : α → ℝ} {c : α}
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β)
    (hw' : w' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β)
    (hba : b ≠ a) (hca : c ≠ a) :
    pairCost (d a) (d b) (μ a) (μ b) β (w b) = pairCost (d a) (d c) (μ a) (μ c) β (w' c) := by
  have hw0 := (mem_simplex_iff.1 ((IdentTask.mem_betaOptAlloc_iff _).1 hw).1).1
  have hw0' := (mem_simplex_iff.1 ((IdentTask.mem_betaOptAlloc_iff _).1 hw').1).1
  have h_nonneg (b : α) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pairCost (d a) (d b) (μ a) (μ b) β x :=
    (hd a).pairCost_nonneg (hd b).toIsDivergenceOn hS (hμ a) (hμ b) hβ.le hx
  exact (ENNReal.ofReal_eq_ofReal_iff (h_nonneg b (hw0 b)) (h_nonneg c (hw0' c))).1
    ((betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc ν hd hS hμ hν ha hβ
      hw hba).symm.trans
        (betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc ν hd hS hμ hν ha hβ
          hw' hca))

/-- **The `β`-optimal allocations of best arm identification.** For arms with divergences `d c` on
the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in
their second argument, a vector of means `μ` in `S` with unique best arm `a` and `β > 0`, an
allocation `w` is `β`-optimal for the answer `a` with the arm `a` iff it gives the proportion `β` to
`a` and equalizes the costs `min_z (β d_a(μ a, z) + w b d_b(μ b, z))` of the pairs `(a, b)`,
`b ≠ a`. For arms in one exponential family, this is part of [R16, Proposition 7]. -/
theorem mem_betaOptAlloc_baiTask_restrict_iff_pairCost
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) :
    w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β ↔
      w ∈ simplex α ∧ w a = β ∧ ∀ b ≠ a, ∀ c ≠ a,
        pairCost (d a) (d b) (μ a) (μ b) β (w b) = pairCost (d a) (d c) (μ a) (μ c) β (w c) := by
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}
  have hd' (c : α) : IsDivergenceOn (d c) S := (hd c).toIsDivergenceOn
  have ha' := apply_le_of_forall_ne_lt ha
  refine ⟨fun hw ↦ ⟨(task.mem_betaOptAlloc_iff.1 hw).1, (task.mem_betaOptAlloc_iff.1 hw).2.1,
    fun b hb c hc ↦ pairCost_eq_of_mem_betaOptAlloc_baiTask_restrict ν hd hS hμ hν ha hβ hw hw
      hb hc⟩, fun ⟨hws, hwa, hw_eq⟩ ↦ ?_⟩
  refine task.mem_betaOptAlloc_iff_isMaxOn.2 ⟨Set.mem_sep_iff.2 ⟨hws, hwa⟩,
    isMaxOn_iff.2 fun v hv ↦ ?_⟩
  obtain ⟨hvs, hva⟩ := Set.mem_sep_iff.1 hv
  rcases eq_or_ne v w with rfl | hvw
  · exact le_rfl
  -- Some arm `j ≠ a` has a smaller weight in `v` than in `w`, so that the pair `(a, j)` costs at
  -- most the common cost of the pairs at `w`, which is the cost of the alternatives at `w`.
  obtain ⟨j, hj⟩ := exists_lt_of_mem_simplex_of_ne hvs hws hvw
  have hja : j ≠ a := by rintro rfl; exact hj.ne (hva.trans hwa.symm)
  have hw0 := (mem_simplex_iff.1 hws).1
  have hv0 := (mem_simplex_iff.1 hvs).1
  rw [altCost_baiTask_restrict_eq_iInf_pairCost ν hd' hS hμ hν ha' hv0, hva,
    altCost_baiTask_restrict_eq_iInf_pairCost ν hd' hS hμ hν ha' hw0, hwa]
  refine (iInf₂_le j hja).trans (le_iInf₂ fun b hba ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [hw_eq b hba j hja]
  exact (hd' a).pairCost_mono (hd' j) hS (hμ a) (hμ j) hβ.le (hv0 j) le_rfl hj.le

/-- **The `β`-optimal allocation of best arm identification is unique.** For arms with divergences
`d c` on the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`),
differentiable in their second argument, a vector of means `μ` in `S` with unique best arm `a` and
`β > 0`, there is at most one `β`-optimal allocation of the answer `a` with the arm `a`. For arms in
one exponential family, this is part of [R16, Proposition 7]. -/
theorem subsingleton_betaOptAlloc_baiTask_restrict
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β) :
    (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β).Subsingleton := by
  set task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}
  intro w hw w' hw'
  obtain ⟨hws, hwa, -⟩ := task.mem_betaOptAlloc_iff.1 hw
  obtain ⟨hws', hwa', -⟩ := task.mem_betaOptAlloc_iff.1 hw'
  funext c
  rcases eq_or_ne c a with rfl | hca
  · rw [hwa, hwa']
  -- The cost of the pair `(a, c)` is the `β`-value at both allocations, and it is injective in
  -- the weight of `c`.
  exact ((hd a).strictMonoOn_pairCost (hd c) hS (hμ a) (hμ c) (ha c hca).ne' hβ).injOn
    (Set.mem_Ici.2 ((mem_simplex_iff.1 hws).1 c)) (Set.mem_Ici.2 ((mem_simplex_iff.1 hws').1 c))
    (pairCost_eq_of_mem_betaOptAlloc_baiTask_restrict ν hd hS hμ hν ha hβ hw hw' hca hca)

/-- **The `β`-optimal allocation of best arm identification.** For arms with divergences `d c` on
the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in
their second argument, a vector of means `μ` in `S` with unique best arm `a` and `β ∈ (0, 1]`, there
is exactly one `β`-optimal allocation of the answer `a` with the arm `a`, as soon as there is an arm
`b ≠ a`. It equalizes the costs of the pairs of arms
(`betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc`) and, for `β < 1`, has positive
entries (`pos_of_mem_betaOptAlloc_baiTask_restrict`). For arms in one exponential family, this is
part of [R16, Proposition 7]. -/
theorem exists_betaOptAlloc_baiTask_restrict_eq_singleton
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hba : b ≠ a) (hβ : β ∈ Set.Ioc 0 1) :
    ∃ w, ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β = {w} := by
  obtain ⟨w, hw⟩ := IdentTask.betaOptAlloc_nonempty _
    ((continuousOn_altCost_baiTask_restrict_left ν (fun c ↦ (hd c).toIsDivergenceOn) hS hμ hν
      (apply_le_of_forall_ne_lt ha)).mono simplex_subset_nonneg).upperSemicontinuousOn hba
    (Set.Ioc_subset_Icc_self hβ)
  exact ⟨w, (subsingleton_betaOptAlloc_baiTask_restrict ν hd hS hμ hν ha hβ.1).eq_singleton_of_mem
    hw⟩

/-- **The `β`-optimal allocation of best arm identification has positive entries.** For arms with
divergences `d c` on the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`),
differentiable in their second argument, a vector of means `μ` in `S` with unique best arm `a` and
`β ∈ (0, 1)`, every `β`-optimal allocation of the answer `a` with the arm `a` gives a positive
proportion to every arm. -/
theorem pos_of_mem_betaOptAlloc_baiTask_restrict
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : β ∈ Set.Ioo 0 1)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β)
    (c : α) : 0 < w c := by
  have hd' (c : α) : IsDivergenceOn (d c) S := (hd c).toIsDivergenceOn
  obtain ⟨hws, hwa, -⟩ := (IdentTask.mem_betaOptAlloc_iff _).1 hw
  rcases eq_or_ne c a with rfl | hca
  · exact hwa ▸ hβ.1
  -- If `w c = 0`, the pair `(a, c)` costs nothing, so that the `β`-value vanishes.
  refine ((mem_simplex_iff.1 hws).1 c).lt_of_ne' fun hc ↦ ?_
  have h := betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc ν hd hS hμ hν ha
    hβ.1 hw hca
  rw [hc, (hd' a).pairCost_eq_zero (hd' c) hS (hμ a) (hμ c) hβ.1.le le_rfl (Or.inr rfl),
    ENNReal.ofReal_zero] at h
  exact (betaAnswerValue_baiTask_restrict_pos ν hd' hS hμ hν ha hca hβ).ne' h

/-- At the vector of means `μ` and an allocation `p` with `p a = w a`, if some arm `i ≠ a` has a
weight larger than in an allocation `w` that equalizes the costs of the pairs `(a, b)`, then the
cost of some pair `(a, j)` is smaller at `p` than the cost of the pair `(a, i)`. -/
private lemma exists_pairCost_lt_of_lt (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S)
    (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S) (ha : ∀ b ≠ a, μ b < μ a) (hwa : 0 < w a)
    (hws : w ∈ simplex α)
    (hw_eq : ∀ b ≠ a, ∀ c ≠ a, pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) =
      pairCost (d a) (d c) (μ a) (μ c) (w a) (w c))
    {p : α → ℝ} (hp : p ∈ simplex α) (hpa : p a = w a) {i : α} (hi : i ≠ a) (hpi : w i < p i) :
    ∃ j ≠ a, pairCost (d a) (d j) (μ a) (μ j) (p a) (p j) <
      pairCost (d a) (d i) (μ a) (μ i) (p a) (p i) := by
  have hw0 := (mem_simplex_iff.1 hws).1
  have hp0 := (mem_simplex_iff.1 hp).1
  -- some arm has a smaller weight in `p` than in `w`
  obtain ⟨j, hj⟩ := exists_lt_of_mem_simplex_of_ne hp hws fun h ↦ hpi.ne (congrFun h i).symm
  have hja : j ≠ a := by rintro rfl; exact hj.ne hpa
  have h_mono {b : α} (hb : b ≠ a) :=
    (hd a).strictMonoOn_pairCost (hd b) hS (hμ a) (hμ b) (ha b hb).ne' hwa
  refine ⟨j, hja, ?_⟩
  rw [hpa]
  exact (h_mono hja (hp0 j) (hw0 j) hj).trans_eq (hw_eq j hja i hi) |>.trans
    (h_mono hi (hw0 i) (hp0 i) hpi)

/-- **The over-sampled arms have larger transportation costs.** For arms with divergences `d c` on
the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in
their second argument, a vector of means `μ` in `S` with unique best arm `a` and `β > 0`, let `w` be
a `β`-optimal allocation of the answer `a` with the arm `a`. For every `ε > 0` there is `κ > 0` such
that, for every vector of means `μ'` near `μ` and every allocation `p` with `|p a - β| ≤ κ`, if an
arm `i ≠ a` has `p i ≥ w i + ε`, then some arm `j ≠ a` has a cost of the pair `(a, j)` at `(μ', p)`
smaller than the cost of the pair `(a, i)` by more than `κ`. For arms in one exponential family,
this is part of [JDBdHK22, proof of Lemma 20]. -/
theorem exists_forall_exists_pairCost_add_lt_of_mem_betaOptAlloc
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).betaOptAlloc μ a a β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ᶠ μ' : α → ℝ in 𝓝 μ, ∀ p ∈ simplex α, |p a - β| ≤ κ → ∀ i ≠ a, w i + ε ≤ p i →
      ∃ j ≠ a, pairCost (d a) (d j) (μ' a) (μ' j) (p a) (p j) + κ <
        pairCost (d a) (d i) (μ' a) (μ' i) (p a) (p i) := by
  obtain ⟨hws, rfl, -⟩ := (IdentTask.mem_betaOptAlloc_iff _).1 hw
  -- Step 1: near the error `0`, the vector of means `μ` and an allocation `p`, the property holds
  -- for each arm `i`. If `p a ≠ w a` or `p i ≤ w i` there is nothing to prove; otherwise the costs
  -- are continuous.
  have h_loc (p : α → ℝ) (hp : p ∈ simplex α) (i : α) :
      ∀ᶠ z : (ℝ × (α → ℝ)) × (α → ℝ) in 𝓝 ((0, μ), p),
        |z.2 a - w a| ≤ z.1.1 → i ≠ a → w i + ε ≤ z.2 i →
          ∃ j ≠ a, pairCost (d a) (d j) (z.1.2 a) (z.1.2 j) (z.2 a) (z.2 j) + z.1.1 <
            pairCost (d a) (d i) (z.1.2 a) (z.1.2 i) (z.2 a) (z.2 i) := by
    have hκ : ContinuousAt (fun z : (ℝ × (α → ℝ)) × (α → ℝ) ↦ z.1.1) ((0, μ), p) := by fun_prop
    have hz (c : α) : ContinuousAt (fun z : (ℝ × (α → ℝ)) × (α → ℝ) ↦ z.2 c) ((0, μ), p) := by
      fun_prop
    rcases ne_or_eq (p a) (w a) with hpa | hpa
    · filter_upwards [hκ.eventually_lt ((hz a).sub continuousAt_const).abs
        (abs_pos.2 (sub_ne_zero.2 hpa))] with z hz h using absurd h hz.not_ge
    rcases eq_or_ne i a with rfl | hi
    · exact Eventually.of_forall fun _ _ h ↦ absurd rfl h
    rcases le_or_gt (p i) (w i) with hpi | hpi
    · filter_upwards [(hz i).eventually_lt continuousAt_const
        (hpi.trans_lt (lt_add_of_pos_right _ hε))] with z hz _ _ h using absurd h hz.not_ge
    obtain ⟨j, hja, hj⟩ := exists_pairCost_lt_of_lt hd hS hμ ha hβ hws (fun b hb c hc ↦
      pairCost_eq_of_mem_betaOptAlloc_baiTask_restrict ν hd hS hμ hν ha hβ hw hw hb hc)
      hp hpa hi hpi
    have h_cont (b : α) : ContinuousAt (fun z : (ℝ × (α → ℝ)) × (α → ℝ) ↦
        pairCost (d a) (d b) (z.1.2 a) (z.1.2 b) (z.2 a) (z.2 b)) ((0, μ), p) :=
      ((hd a).continuousAt_pairCost (hd b).toIsDivergenceOn hS (hμ a) (hμ b) (p a) (p b)).comp
        (f := fun z : (ℝ × (α → ℝ)) × (α → ℝ) ↦ ((z.1.2 a, z.1.2 b), (z.2 a, z.2 b)))
        (x := ((0, μ), p)) (by fun_prop)
    filter_upwards [((h_cont j).add hκ).eventually_lt (h_cont i) (by simpa using hj)]
      with z hz _ _ _ using ⟨j, hja, hz⟩
  -- Step 2: by compactness of the simplex, it holds near `(0, μ)`, uniformly over the allocations.
  have h : ∀ᶠ y : ℝ × (α → ℝ) in 𝓝 (0, μ), ∀ p ∈ simplex α,
      ∀ i, |p a - w a| ≤ y.1 → i ≠ a → w i + ε ≤ p i →
        ∃ j ≠ a, pairCost (d a) (d j) (y.2 a) (y.2 j) (p a) (p j) + y.1 <
          pairCost (d a) (d i) (y.2 a) (y.2 i) (p a) (p i) :=
    (isCompact_simplex α).eventually_forall_of_forall_eventually
      fun p hp ↦ eventually_all.2 (h_loc p hp)
  rw [nhds_prod_eq] at h
  obtain ⟨κ, hκ, hκ0⟩ := ((h.curry.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨κ, hκ0, hκ.mono fun μ' h p hp hpa i ↦ h p hp i hpa⟩

end Divergence

section ExpFamily

/-! ### Arms in one exponential family -/

variable {ρ : Measure 𝓨} {T : 𝓨 → ℝ}

/-- **The `β`-optimal allocations of best arm identification in an exponential family**
[R16, Proposition 7]. For arms in one exponential family (as in
`altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of means `μ` of the family with
unique best arm `a` and `β > 0`, an allocation `w` is `β`-optimal for the answer `a` with the arm
`a` iff it gives the proportion `β` to `a` and equalizes the costs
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
  rw [mem_betaOptAlloc_baiTask_restrict_iff_pairCost ν
    (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT) convex_expFamilyMeans.ordConnected hμ hν
    ha hβ]
  refine and_congr_right fun hw ↦ ?_
  simp only [pairCost_expFamilyDiv hT (hμ a) (hμ _) hβ.le ((mem_simplex_iff.1 hw).1 _)]

end ExpFamily

end LMLExplore.Identification
