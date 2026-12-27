/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Basic

/-!
# The scalar equation of the optimal allocation in best arm identification

For best arm identification on vectors of means (`baiTask ν id`), let every arm `c` have its own
divergence `d_c` on a common interval `S` of means, differentiable in its second argument
(`IsDifferentiableDivergenceOn`), and let `μ` be a vector of means in `S` with unique best arm `a`.
The cost of the alternatives is the minimum over `b ≠ a` of the costs
`C_b(w) = min_z (w a d_a(μ a, z) + w b d_b(μ b, z))` of the pairs `(a, b)`
(`altCost_baiTask_restrict_eq_iInf_pairCost`), and all these costs are equal at the optimal
allocation (`answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc`). This file proves the
equation that determines the optimal allocation among those that equalize the costs: if each
minimum `C_b(w)` is attained at a single point `m_b`, then
`∑_{b ≠ a} d_a(μ a, m_b) / d_b(μ b, m_b) = 1`. For arms in one exponential family, `m_b` is the
weighted mean `(w a μ a + w b μ b) / (w a + w b)` and this is [GK16, Theorem 5]
(`LMLExplore/Identification/Task/BestArm/ExpFamily.lean`). For distinct families, the point `m_b`
depends on both divergences: for Gaussian arms with arm-dependent known variances `v c` it is the
mean weighted by the `w c / v c`, and the equation reads `∑_{b ≠ a} w b² / v b = w a² / v a`
(`LMLExplore/Identification/Task/BestArm/Gaussian/Basic.lean`).

The cost `C_b` is a minimum of functions linear in the allocation. When the equation holds, a
combination of these linear bounds, with the weights `1 / d_b(μ b, m_b)`, certifies optimality; this
direction holds for any points `m_b` where the minima are attained, unique or not. Conversely, when
the equation fails, some perturbation of the allocation increases the cost of every pair to first
order.

## Main statements

In all statements, the arm `c` has the divergence `d c` on the interval `S` of means, the models are
the vectors of means in `S`, and `a` is the unique best arm of `μ`.

* `LMLExplore.Identification.sum_div_eq_one_of_mem_optAlloc_baiTask_restrict`: with at least two
  arms, an optimal allocation `w` at which each cost `C_b(w)` is attained only at `m b` satisfies
  `∑_{b ≠ a} d_a(μ a, m b) / d_b(μ b, m b) = 1`.
* `LMLExplore.Identification.mem_optAlloc_baiTask_restrict_of_sum_div_eq_one`: an allocation `w`
  with `w a > 0` that equalizes the costs of the pairs and satisfies this equation, for points `m b`
  where the costs `C_b(w)` are attained, is optimal.
* `LMLExplore.Identification.mem_optAlloc_baiTask_restrict_iff_pairCost`: with at least two arms and
  costs of the pairs attained at a single point `m b (w a) (w b)` for all weights `w a > 0` and
  `w b ≥ 0`, the optimal allocation is characterized by `w a > 0`, equal costs and the equation.

## Implementation notes

The proofs are adapted from the case of one exponential family in the formalization
Garivier2016Optimal (`github.com/RemyDegenne/Garivier2016Optimal`, file
`Garivier2016Optimal/ForLMLExplore/Identification/Task/BestArmScalar.lean`, commit
`25fa4a8c0924ffe015f41f22aff90acc9a270076`, by Rémy Degenne, Apache 2.0) of [GK16].

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Lemma 4 and Theorem 5.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (ν : (α → ℝ) → Kernel α 𝓨) [∀ μ, IsMarkovKernel (ν μ)] {d : α → ℝ → ℝ → ℝ} {S : Set ℝ}
  {μ w : α → ℝ} {a : α}

/-- Let `w` be an allocation with positive entries and `u` a direction of total weight `0` that
increases the cost of every pair `(a, b)`, `b ≠ a`, to first order:
`u a d_a(μ a, z) + u b d_b(μ b, z) > 0` at the points `z` where the cost of the pair at `w` is
attained. Then the cost of the alternatives is larger at some allocation of the simplex. -/
private lemma exists_mem_simplex_altCost_baiTask_restrict_lt
    (hd : ∀ c, IsDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b, μ b ≤ μ a) {b₀ : α} (hb₀ : b₀ ≠ a) (hw : ∀ c, 0 < w c) (hw1 : ∑ c, w c = 1)
    {u : α → ℝ} (hu_sum : ∑ c, u c = 0)
    (hu : ∀ b ≠ a, ∀ z ∈ Set.uIcc (μ a) (μ b),
      pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) = w a * d a (μ a) z + w b * d b (μ b) z →
        0 < u a * d a (μ a) z + u b * d b (μ b) z) :
    ∃ v ∈ simplex α,
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost μ w a <
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).altCost μ v a := by
  classical
  have hmem {b : α} : b ∈ univ.filter (· ≠ a) ↔ b ≠ a := by simp
  -- For small `t > 0`, `w + t u` has positive entries and costs more than `w` for every pair.
  have h_cont (c : α) : ContinuousAt (fun t ↦ w c + t * u c) 0 := by fun_prop
  have h_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c, 0 < w c + t * u c :=
    (eventually_all.2 fun c ↦ (h_cont c).eventually
      (lt_mem_nhds (by simpa using hw c))).filter_mono nhdsWithin_le_nhds
  have h_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b ∈ univ.filter (· ≠ a),
      pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) <
        pairCost (d a) (d b) (μ a) (μ b) (w a + t * u a) (w b + t * u b) :=
    (eventually_all_finset _).2 fun b hb ↦
      (hd a).eventually_pairCost_lt_pairCost_add_mul (hd b) hS (hμ a) (hμ b) (hu b (hmem.1 hb))
  obtain ⟨t, hv, ht⟩ := (h_pos.and h_lt).exists
  refine ⟨fun c ↦ w c + t * u c, mem_simplex_iff.2 ⟨fun c ↦ (hv c).le, ?_⟩, ?_⟩
  · simp only [sum_add_distrib, ← mul_sum, hu_sum, mul_zero, add_zero, hw1]
  -- So every pair costs more at `w + t u` than the cost of the alternatives at `w`, which is
  -- finite since there is a pair `(a, b₀)`.
  rw [altCost_baiTask_restrict_eq_inf_pairCost ν hd hS hμ hν ha fun c ↦ (hw c).le,
    altCost_baiTask_restrict_eq_inf_pairCost ν hd hS hμ hν ha fun c ↦ (hv c).le,
    Finset.lt_inf_iff ((Finset.inf_le (hmem.2 hb₀)).trans_lt ENNReal.ofReal_lt_top)]
  exact fun b hb ↦ (Finset.inf_le hb).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    ((hd a).pairCost_nonneg (hd b) hS (hμ a) (hμ b) (hw a).le (hw b).le)).2 (ht b hb))

variable [DecidableEq α] {m : α → ℝ}

/-- **The optimal allocation solves the scalar equation.** For arms with divergences `d c` on the
interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in their
second argument, a vector of means `μ` in `S` with unique best arm `a` and at least one other arm
`b₀`, let `w` be an optimal allocation at which, for every `b ≠ a`, the cost
`min_z (w a d_a(μ a, z) + w b d_b(μ b, z))` of the pair `(a, b)` is attained only at `z = m b`. Then
`∑_{b ≠ a} d_a(μ a, m b) / d_b(μ b, m b) = 1`. For arms in one exponential family, this is part of
[GK16, Theorem 5]. -/
theorem sum_div_eq_one_of_mem_optAlloc_baiTask_restrict
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) {b₀ : α} (hb₀ : b₀ ≠ a)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ a)
    (hm : ∀ b ≠ a, ∀ z ∈ Set.uIcc (μ a) (μ b),
      pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) = w a * d a (μ a) z + w b * d b (μ b) z →
        z = m b) :
    ∑ b ∈ univ.erase a, d a (μ a) (m b) / d b (μ b) (m b) = 1 := by
  obtain ⟨hws, hwD⟩ := (IdentTask.mem_optAlloc_iff _).1 hw
  have hd' (c : α) : IsDivergenceOn (d c) S := (hd c).toIsDivergenceOn
  have hpos := pos_of_mem_optAlloc_baiTask_restrict ν hd' hS hμ hν ha hw
  -- The divergences `A b = d_a(μ a, m b)` and `B b = d_b(μ b, m b) > 0` at `w`.
  set A : α → ℝ := fun b ↦ d a (μ a) (m b)
  set B : α → ℝ := fun b ↦ d b (μ b) (m b)
  have hB {b : α} (hba : b ≠ a) : 0 < d b (μ b) (m b) := by
    obtain ⟨z, hz, h⟩ := (hd' a).exists_pairCost_eq (hd' b) hS (hμ a) (hμ b) (w a) (w b)
    have hzS := hS.uIcc_subset (hμ a) (hμ b) hz
    rw [← hm b hba z hz h]
    exact (hd' b).pos (hμ b) hzS ((hd a).ne_of_pairCost_eq (hd b) hS (hμ a) (hμ b)
      (ha b hba).ne' (hpos a) (hpos b).le hzS h)
  set F := ∑ b ∈ univ.erase a, A b / B b with hF_def
  by_contra hF
  have hF1 : F - 1 ≠ 0 := sub_ne_zero.2 hF
  -- If `F ≠ 1`, the direction `u` with `u a = r` and `u a A b + u b B b = 1` for every `b ≠ a`
  -- keeps the sum of the weights, and increases the cost of every pair to first order.
  set r := (∑ b ∈ univ.erase a, 1 / B b) / (F - 1) with hr_def
  set u : α → ℝ := fun c ↦ if c = a then r else (1 - A c * r) / B c with hu_def
  have hua : u a = r := by simp [hu_def]
  have hub {b : α} (hba : b ≠ a) : u b = (1 - A b * r) / B b := by simp [hu_def, hba]
  have hu_sum : ∑ c, u c = 0 := by
    have h_erase : ∑ c ∈ univ.erase a, u c = ∑ c ∈ univ.erase a, (1 / B c - r * (A c / B c)) :=
      sum_congr rfl fun c hc ↦ by rw [hub (ne_of_mem_erase hc)]; ring
    rw [← add_sum_erase _ _ (mem_univ a), hua, h_erase, sum_sub_distrib, ← mul_sum, ← hF_def,
      hr_def]
    field_simp
    ring
  -- So `w` is not optimal.
  obtain ⟨v, hv, h_lt⟩ := exists_mem_simplex_altCost_baiTask_restrict_lt ν hd' hS hμ hν
    (apply_le_of_forall_ne_lt ha) hb₀ hpos (mem_simplex_iff.1 hws).2 hu_sum fun b hba z hz h ↦ by
      have h1 : u a * A b + u b * B b = 1 := by
        rw [hua, hub hba, div_mul_cancel₀ _ (hB hba).ne']
        ring
      rw [hm b hba z hz h]
      exact one_pos.trans_eq h1.symm
  exact (IdentTask.altCost_le_answerValue _ hv).not_gt (hwD ▸ h_lt)

/-- **An allocation solving the scalar equation is optimal.** For arms with divergences `d c` on the
interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`), differentiable in their
second argument, and a vector of means `μ` in `S` with unique best arm `a`, let `w` be an allocation
of the simplex with `w a > 0` that equalizes the costs `min_z (w a d_a(μ a, z) + w b d_b(μ b, z))`
of the pairs `(a, b)`, `b ≠ a`, and let these costs be attained at points `m b ∈ S`. If
`∑_{b ≠ a} d_a(μ a, m b) / d_b(μ b, m b) = 1`, then `w` is an optimal allocation. For arms in one
exponential family, this is part of [GK16, Theorem 5]. -/
theorem mem_optAlloc_baiTask_restrict_of_sum_div_eq_one
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hw : w ∈ simplex α) (hwa : 0 < w a)
    (h_eq : ∀ b ≠ a, ∀ c ≠ a, pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) =
      pairCost (d a) (d c) (μ a) (μ c) (w a) (w c))
    (hmS : ∀ b ≠ a, m b ∈ S)
    (hm : ∀ b ≠ a, pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) =
      w a * d a (μ a) (m b) + w b * d b (μ b) (m b))
    (h_sum : ∑ b ∈ univ.erase a, d a (μ a) (m b) / d b (μ b) (m b) = 1) :
    w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ a := by
  have ha' := apply_le_of_forall_ne_lt ha
  obtain ⟨hw0, hw1⟩ := mem_simplex_iff.1 hw
  have hd' (c : α) : IsDivergenceOn (d c) S := (hd c).toIsDivergenceOn
  have hmem {b : α} : b ∈ univ.erase a ↔ b ≠ a := by simp
  have h_filter : univ.filter (· ≠ a) = univ.erase a := filter_ne' univ a
  -- The sum is not empty, since it equals `1`.
  obtain ⟨b₀, hb₀⟩ := nonempty_of_sum_ne_zero (h_sum ▸ one_ne_zero)
  set A : α → ℝ := fun b ↦ d a (μ a) (m b)
  set B : α → ℝ := fun b ↦ d b (μ b) (m b)
  have hB {b : α} (hba : b ≠ a) : 0 < B b :=
    (hd' b).pos (hμ b) (hmS b hba) ((hd a).ne_of_pairCost_eq (hd b) hS (hμ a) (hμ b)
      (ha b hba).ne' hwa (hw0 b) (hmS b hba) (hm b hba))
  -- For every allocation `x`, the combination of the linear bounds `x a A b + x b B b` on the
  -- costs of the pairs with the weights `1 / B b` is `x a ∑_{b ≠ a} A b / B b + ∑_{b ≠ a} x b = 1`.
  have h_comb (x : α → ℝ) (hx : ∑ c, x c = 1) :
      ∑ b ∈ univ.erase a, (x a * A b + x b * B b) / B b = 1 := by
    have h : ∀ b ∈ univ.erase a, (x a * A b + x b * B b) / B b = x a * (A b / B b) + x b :=
      fun b hb ↦ by field_simp [(hB (hmem.1 hb)).ne']
    rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, h_sum, mul_one,
      sum_erase_eq_sub (mem_univ a), hx]
    ring
  -- The common value `D` of the costs of the pairs at `w`, at which the linear bounds are tight.
  set D := pairCost (d a) (d b₀) (μ a) (μ b₀) (w a) (w b₀)
  have hD {b : α} (hba : b ≠ a) : pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) = D :=
    h_eq b hba b₀ (hmem.1 hb₀)
  have hD_sum : ∑ b ∈ univ.erase a, D / B b = 1 := by
    rw [← h_comb w hw1]
    exact sum_congr rfl fun b hb ↦ by rw [← hD (hmem.1 hb), hm b (hmem.1 hb)]
  rw [IdentTask.mem_optAlloc_iff_isMaxOn]
  refine ⟨hw, isMaxOn_iff.2 fun v hv ↦ ?_⟩
  obtain ⟨hv0, hv1⟩ := mem_simplex_iff.1 hv
  -- Some pair costs at most `D` at `v`, otherwise the combination of the linear bounds at `v`
  -- would exceed its value `1` at `w`.
  obtain ⟨b, hba, hb⟩ : ∃ b ≠ a, pairCost (d a) (d b) (μ a) (μ b) (v a) (v b) ≤ D := by
    by_contra! h
    have h_lt : ∑ b ∈ univ.erase a, D / B b <
        ∑ b ∈ univ.erase a, (v a * A b + v b * B b) / B b := by
      refine sum_lt_sum_of_nonempty ⟨b₀, hb₀⟩ fun b hb ↦ ?_
      have hba := hmem.1 hb
      exact div_lt_div_of_pos_right ((h b hba).trans_le ((hd' a).pairCost_le (hd' b) hS (hμ a)
        (hμ b) (hv0 a) (hv0 b) (hmS b hba))) (hB hba)
    rw [hD_sum, h_comb v hv1] at h_lt
    exact h_lt.false
  rw [altCost_baiTask_restrict_eq_inf_pairCost ν hd' hS hμ hν ha' hv0,
    altCost_baiTask_restrict_eq_inf_pairCost ν hd' hS hμ hν ha' hw0]
  refine (Finset.inf_le (h_filter ▸ hmem.2 hba)).trans (Finset.le_inf fun c hc ↦ ?_)
  rw [hD (mem_filter.1 hc).2]
  exact ENNReal.ofReal_le_ofReal hb

/-- **The optimal allocation of best arm identification from a scalar equation.** For arms with
divergences `d c` on the interval `S` of means (as in `altCost_baiTask_restrict_eq_iInf_pairCost`),
differentiable in their second argument, a vector of means `μ` in `S` with unique best arm `a` and
at least one other arm `b₀`, suppose that for every `b ≠ a` and all weights `w₁ > 0` and `w₂ ≥ 0`,
the cost `min_z (w₁ d_a(μ a, z) + w₂ d_b(μ b, z))` of the pair `(a, b)` is attained only at
`z = m b w₁ w₂`. Then an allocation `w` is optimal if and only if it is in the simplex, `w a > 0`,
the costs of the pairs `(a, b)`, `b ≠ a`, are equal, and
`∑_{b ≠ a} d_a(μ a, m_b) / d_b(μ b, m_b) = 1`, where `m_b = m b (w a) (w b)`. For arms in one
exponential family, this is `mem_optAlloc_baiTask_restrict_iff` [GK16, Theorem 5]. -/
theorem mem_optAlloc_baiTask_restrict_iff_pairCost {m : α → ℝ → ℝ → ℝ}
    (hd : ∀ c, IsDifferentiableDivergenceOn (d c) S) (hS : S.OrdConnected) (hμ : ∀ c, μ c ∈ S)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ S) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) {b₀ : α} (hb₀ : b₀ ≠ a)
    (hm : ∀ b ≠ a, ∀ w₁ w₂, 0 < w₁ → 0 ≤ w₂ → ∀ z ∈ Set.uIcc (μ a) (μ b),
      pairCost (d a) (d b) (μ a) (μ b) w₁ w₂ = w₁ * d a (μ a) z + w₂ * d b (μ b) z →
        z = m b w₁ w₂) :
    w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ S}).optAlloc μ a ↔
      w ∈ simplex α ∧ 0 < w a ∧
        (∀ b ≠ a, ∀ c ≠ a, pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) =
          pairCost (d a) (d c) (μ a) (μ c) (w a) (w c)) ∧
        ∑ b ∈ univ.erase a,
          d a (μ a) (m b (w a) (w b)) / d b (μ b) (m b (w a) (w b)) = 1 := by
  have hd' (c : α) : IsDivergenceOn (d c) S := (hd c).toIsDivergenceOn
  constructor
  · intro hw
    have hws := ((IdentTask.mem_optAlloc_iff _).1 hw).1
    have hw0 := (mem_simplex_iff.1 hws).1
    have hwa := pos_of_mem_optAlloc_baiTask_restrict ν hd' hS hμ hν ha hw a
    refine ⟨hws, hwa, fun b hba c hca ↦ ?_, sum_div_eq_one_of_mem_optAlloc_baiTask_restrict ν hd hS
      hμ hν ha hb₀ hw fun b hba ↦ hm b hba _ _ hwa (hw0 b)⟩
    have h_nonneg (c : α) : 0 ≤ pairCost (d a) (d c) (μ a) (μ c) (w a) (w c) :=
      (hd' a).pairCost_nonneg (hd' c) hS (hμ a) (hμ c) (hw0 a) (hw0 c)
    rw [← ENNReal.ofReal_eq_ofReal_iff (h_nonneg b) (h_nonneg c),
      ← answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc ν hd hS hμ hν ha hw hba,
      ← answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc ν hd hS hμ hν ha hw hca]
  · rintro ⟨hws, hwa, h_eq, h_sum⟩
    -- The cost of the pair `(a, b)` is attained at some point, which is `m b (w a) (w b)`.
    have h_attained {b : α} (hba : b ≠ a) : m b (w a) (w b) ∈ S ∧
        pairCost (d a) (d b) (μ a) (μ b) (w a) (w b) =
          w a * d a (μ a) (m b (w a) (w b)) + w b * d b (μ b) (m b (w a) (w b)) := by
      obtain ⟨z, hz, h⟩ := (hd' a).exists_pairCost_eq (hd' b) hS (hμ a) (hμ b) (w a) (w b)
      rw [← hm b hba _ _ hwa ((mem_simplex_iff.1 hws).1 b) z hz h]
      exact ⟨hS.uIcc_subset (hμ a) (hμ b) hz, h⟩
    exact mem_optAlloc_baiTask_restrict_of_sum_div_eq_one ν hd hS hμ hν ha hws hwa h_eq
      (fun b hba ↦ (h_attained hba).1) (fun b hba ↦ (h_attained hba).2) h_sum

end LMLExplore.Identification
