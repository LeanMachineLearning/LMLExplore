/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Basic

/-!
# Best arm identification in one exponential family

For best arm identification on vectors of means (`baiTask ν id`), let all the arms belong to one
exponential family with divergence `d`. The cost of moving the means of two arms `a` and `b` to a
common mean is then attained at their mean weighted by the allocation,
`m_b = (w a μ a + w b μ b) / (w a + w b)`, which turns the results of
`LMLExplore/Identification/Task/BestArm/Basic.lean`, stated there for arms with their own
divergences, into closed forms. For a best arm `a` of `μ`, the cost of the alternatives is
`D(μ, w, ¬a) = min_{b ≠ a} (w a d(μ a, m_b) + w b d(μ b, m_b))` [GK16, Lemma 3]. With two arms `a`
and `b`, the game is solved by the mean `z` between `μ b` and `μ a` at the same divergence from
both: `D(μ, ¬a) = d(μ a, z) = d(μ b, z)` [KCG16, Section 3].

At a vector of means `μ` of the family with unique best arm `a`, the costs
`w a d(μ a, m_b) + w b d(μ b, m_b)` of all the pairs `(a, b)`, `b ≠ a`, are equal at the optimal
allocation [GK16, Lemma 4]. With at least two arms, the optimal allocation is characterized by these
equal costs and the scalar equation `∑_{b ≠ a} d(μ a, m_b) / d(μ b, m_b) = 1` [GK16, Theorem 5].
This characterization is adapted from the formalization Garivier2016Optimal
(`github.com/RemyDegenne/Garivier2016Optimal`, file
`Garivier2016Optimal/ForLMLExplore/Identification/Task/BestArmScalar.lean`, commit
`25fa4a8c0924ffe015f41f22aff90acc9a270076`, by Rémy Degenne, Apache 2.0) of [GK16].

## Main statements

* `LMLExplore.Identification.altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`: for arms in an
  exponential family with divergence `d`, a best arm `a` of `μ` and a nonnegative allocation `w`,
  `D(μ, w, ¬a) = min_{b ≠ a} (w a d(μ a, m_b) + w b d(μ b, m_b))` on the vectors of means of the
  family, with `m_b = (w a μ a + w b μ b) / (w a + w b)` [GK16, Lemma 3];
  `LMLExplore.Identification.altCost_baiTask_restrict_eq_inf_expFamilyPairCost` is the same
  closed form as a `Finset.inf`.
* `LMLExplore.Identification.answerValue_baiTask_restrict_eq_expFamilyDiv_of_forall_eq_or_eq`,
  `LMLExplore.Identification.charTime_baiTask_restrict_eq_inv_expFamilyDiv_of_forall_eq_or_eq`:
  for two arms `a` and `b` in an exponential family with `μ b ≤ μ a` and a mean `z` between them
  with `d(μ a, z) = d(μ b, z)`, `D(μ, ¬a) = d(μ a, z)` and (for `μ b < μ a`)
  `T*(μ) = d(μ a, z)⁻¹`.
* `betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc`:
  for `β > 0`, a `β`-optimal allocation `w`
  (`LMLExplore/Identification/Task/TopTwo/Basic.lean`) equalizes the costs of the pairs,
  `D_β(μ, ¬a) = β d(μ a, m_b) + w b d(μ b, m_b)` for every `b ≠ a` [R16, Proposition 7].
* `LMLExplore.Identification.answerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_optAlloc`:
  the costs of all the pairs `(a, b)` equal `D(μ, ¬a)` at the optimal allocation [GK16, Lemma 4],
  the case `β = w a` of the previous statement.
* `LMLExplore.Identification.mem_optAlloc_baiTask_restrict_iff`: with at least two arms, an
  allocation `w` is the optimal allocation iff it lies in the simplex, `w a > 0`, the costs of the
  pairs `(a, b)` are equal and `∑_{b ≠ a} d(μ a, m_b) / d(μ b, m_b) = 1` [GK16, Theorem 5];
  `LMLExplore.Identification.sum_div_eq_one_of_mem_optAlloc_baiTask_restrict` and
  `LMLExplore.Identification.mem_optAlloc_baiTask_restrict_of_sum_div_eq_one` are its two
  directions, the second without the assumption of a second arm.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Lemmas 3–4 and Theorem 5.
* [KCG16] E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016), Section 3.
* [R16] D. Russo, *Simple Bayesian algorithms for best arm identification*, COLT 2016;
  Operations Research 68 (2020). Proposition 7 in the numbering of arXiv:1602.08448v4.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Measure

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (ν : (α → ℝ) → Kernel α 𝓨) [∀ μ, IsMarkovKernel (ν μ)] {ρ : Measure 𝓨} {T : 𝓨 → ℝ}
  {μ w : α → ℝ} {a b : α}

/-! ### The cost of the alternatives -/

/-- **The cost of the alternatives in best arm identification with arms in an exponential
family** [GK16, Lemma 3]. Let the arm laws of best arm identification belong to an exponential
family with divergence `d`, in the sense that `KL(ν_c(μ), ν_c(μ')) = d(μ c, μ' c)` for all vectors
of means `μ'` of the family (for example when `ν μ' c` is the member of mean `μ' c`, by
`klDiv_expFamily_natParam`), and let `a` be a best arm of `μ`. Then on the vectors of means of the
family, for every nonnegative allocation `w`,
`D(μ, w, ¬a) = min_{b ≠ a} (w a d(μ a, m_b) + w b d(μ b, m_b))`, where
`m_b = (w a μ a + w b μ b) / (w a + w b)` is the mean of `μ a` and `μ b` weighted by `w`, so that
the cost of the pair `(a, b)` is `expFamilyPairCost ρ T (μ a) (μ b) (w a) (w b)`: the cost of the
alternatives in which `b` beats `a` is approached by moving both means to `m_b`. -/
theorem altCost_baiTask_restrict_eq_iInf_expFamilyPairCost
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b, μ b ≤ μ a) (hw : 0 ≤ w) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).altCost μ w a =
      ⨅ (b) (_ : b ≠ a), ENNReal.ofReal (ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b)) := by
  rw [altCost_baiTask_restrict_eq_iInf_pairCost ν (fun _ ↦ isDivergenceOn_expFamilyDiv hT)
    convex_expFamilyMeans.ordConnected hμ hν ha hw]
  exact iInf_congr fun b ↦ iInf_congr fun _ ↦ by
    rw [pairCost_expFamilyDiv hT (hμ a) (hμ b) (hw a) (hw b)]

/-- The closed form [GK16, Lemma 3] of the cost of the alternatives as a finite infimum:
`D(μ, w, ¬a) = min_{b ≠ a} (w a d(μ a, m_b) + w b d(μ b, m_b))`, as in
`altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`, written with `Finset.inf` so that strict
inequalities with it reduce to the pairs `(a, b)` (`Finset.lt_inf_iff`). -/
theorem altCost_baiTask_restrict_eq_inf_expFamilyPairCost [DecidableEq α]
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b, μ b ≤ μ a) (hw : 0 ≤ w) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).altCost μ w a =
      (Finset.univ.filter (· ≠ a)).inf fun b ↦
        ENNReal.ofReal (ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b)) := by
  rw [altCost_baiTask_restrict_eq_iInf_expFamilyPairCost ν hT hμ hν ha hw, Finset.inf_eq_iInf]
  simp

/-! ### Two arms -/

/-- **The game value of two arms in an exponential family** [KCG16, Section 3]. For two arms `a`
and `b` whose laws belong to an exponential family with divergence `d` (as in
`altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), with `μ b ≤ μ a`, and a mean `z` between
`μ b` and `μ a` at the same divergence from both, `d(μ a, z) = d(μ b, z)`, the value of the game of
the answer `a` is `D(μ, ¬a) = d(μ a, z)`. Such a `z` exists by `exists_mem_Icc_expFamilyDiv_eq`. -/
theorem answerValue_baiTask_restrict_eq_expFamilyDiv_of_forall_eq_or_eq
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (hba : b ≠ a) (hα : ∀ c, c = a ∨ c = b) (hμab : μ b ≤ μ a) {z : ℝ}
    (hz : z ∈ Set.Icc (μ b) (μ a))
    (hd : ρ.expFamilyDiv T (μ a) z = ρ.expFamilyDiv T (μ b) z) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).answerValue μ a =
      ENNReal.ofReal (ρ.expFamilyDiv T (μ a) z) := by
  classical
  have ha := apply_le_of_forall_eq_or_eq hα hμab
  have hz_mem : z ∈ ρ.expFamilyMeans T := Icc_subset_expFamilyMeans (hμ b) (hμ a) hz
  -- With two arms, the cost of the alternatives is the cost of moving both means to `m_b`.
  have h_alt {w : α → ℝ} (hw : w ∈ simplex α) :
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).altCost μ w a =
        ENNReal.ofReal (w a * ρ.expFamilyDiv T (μ a) (w a * μ a + w b * μ b) +
          w b * ρ.expFamilyDiv T (μ b) (w a * μ a + w b * μ b)) := by
    rw [altCost_baiTask_restrict_eq_iInf_expFamilyPairCost ν hT hμ hν ha fun c ↦
      (mem_simplex_iff.1 hw).1 c, iInf_ne_eq_of_forall_eq_or_eq hba hα, expFamilyPairCost_def,
      add_eq_one_of_mem_simplex hba.symm hα hw, div_one]
  rw [IdentTask.answerValue_def]
  refine le_antisymm (iSup₂_le fun w hw ↦ ?_) ?_
  · -- Upper bound: the weighted mean minimizes the weighted divergence, in particular against `z`.
    have hsum := add_eq_one_of_mem_simplex hba.symm hα hw
    have hwa : 0 ≤ w a := (mem_simplex_iff.1 hw).1 a
    have hwb : 0 ≤ w b := (mem_simplex_iff.1 hw).1 b
    have hm_mem : w a * μ a + w b * μ b ∈ ρ.expFamilyMeans T := by
      simpa [hsum] using div_mem_expFamilyMeans (hμ a) (hμ b) hwa hwb (by rw [hsum]; exact one_pos)
    rw [h_alt hw]
    refine ENNReal.ofReal_le_ofReal ((mul_expFamilyDiv_add_mul_expFamilyDiv_le_of_mul_eq hwa hwb
      (by rw [hsum, one_mul]) hm_mem hz_mem).trans_eq ?_)
    rw [← hd, ← add_mul, hsum, one_mul]
  · -- Lower bound: the allocation whose weighted mean is `z`.
    rcases hμab.eq_or_lt with heq | hlt
    · have hza : z = μ a := le_antisymm hz.2 (heq ▸ hz.1)
      rw [hza, expFamilyDiv_self, ENNReal.ofReal_zero]
      exact zero_le
    set t := (z - μ b) / (μ a - μ b) with ht_def
    have hΔ : 0 < μ a - μ b := sub_pos.2 hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hz.1) hΔ.le
    have ht1 : t ≤ 1 := (div_le_one hΔ).2 (by linarith [hz.2])
    set w : α → ℝ := fun c ↦ if c = a then t else 1 - t with hw_def
    have hwa : w a = t := by simp [hw_def]
    have hwb : w b = 1 - t := by simp [hw_def, hba]
    have hw : w ∈ simplex α := mem_simplex_iff.2 ⟨fun c ↦ by
      simp only [hw_def]; split_ifs <;> linarith, by
      rw [Fintype.sum_eq_add a b hba.symm fun c hc ↦ absurd (hα c) (not_or.2 hc), hwa, hwb]
      ring⟩
    have hm : w a * μ a + w b * μ b = z := by
      rw [hwa, hwb, ht_def]
      field_simp
      ring
    refine le_iSup₂_of_le w hw (le_of_eq ?_)
    rw [h_alt hw, hm, ← hd, ← add_mul, add_eq_one_of_mem_simplex hba.symm hα hw, one_mul]

/-- **The characteristic time of two arms in an exponential family** [KCG16, Section 3]. For two
arms `a` and `b` whose laws belong to an exponential family with divergence `d`, with
`μ b < μ a`, and a mean `z` between `μ b` and `μ a` with `d(μ a, z) = d(μ b, z)`,
`T*(μ) = d(μ a, z)⁻¹`. -/
theorem charTime_baiTask_restrict_eq_inv_expFamilyDiv_of_forall_eq_or_eq
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (hba : b ≠ a) (hα : ∀ c, c = a ∨ c = b) (hμab : μ b < μ a) {z : ℝ}
    (hz : z ∈ Set.Icc (μ b) (μ a))
    (hd : ρ.expFamilyDiv T (μ a) z = ρ.expFamilyDiv T (μ b) z) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).charTime μ =
      (ENNReal.ofReal (ρ.expFamilyDiv T (μ a) z))⁻¹ := by
  rw [IdentTask.charTime_eq_inv_answerValue _
      (by
        rw [IdentTask.correct_restrict]
        exact correct_baiTask_eq_singleton_of_forall_eq_or_eq ν hα hμab),
    answerValue_baiTask_restrict_eq_expFamilyDiv_of_forall_eq_or_eq ν hT hμ hν hba hα hμab.le hz hd]

/-! ### The costs of the pairs at the optimal allocation -/

/-- **The `β`-optimal allocations of best arm identification equalize the costs of the pairs of
arms** [R16, Proposition 7]. For arms in an exponential family with divergence `d` (as in
`altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of means `μ` of the family with
unique best arm `a`, `β > 0` and a `β`-optimal allocation `w` of the answer `a` with the arm `a`,
the minimum `D(μ, w, ¬a) = min_{b ≠ a} (β d(μ a, m_b) + w b d(μ b, m_b))` is attained at every arm
`b ≠ a`: `D_β(μ, ¬a) = β d(μ a, m_b) + w b d(μ b, m_b)` for every `b ≠ a`, with
`m_b = (β μ a + w b μ b) / (β + w b)`. -/
theorem betaAnswerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_betaOptAlloc {β : ℝ}
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hβ : 0 < β)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaOptAlloc μ a a β)
    (hba : b ≠ a) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).betaAnswerValue μ a a β =
      ENNReal.ofReal (ρ.expFamilyPairCost T (μ a) (μ b) β (w b)) := by
  have hwb := (mem_simplex_iff.1 ((IdentTask.mem_betaOptAlloc_iff _).1 hw).1).1 b
  rw [betaAnswerValue_baiTask_restrict_eq_pairCost_of_mem_betaOptAlloc ν
    (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT) convex_expFamilyMeans.ordConnected hμ hν
    ha hβ hw hba, pairCost_expFamilyDiv hT (hμ a) (hμ b) hβ.le hwb]

/-- **The optimal allocations of best arm identification equalize the costs of the pairs of
arms** [GK16, Lemma 4]. For arms in an exponential family with divergence `d` (as in
`altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of means `μ` of the family with
unique best arm `a` and an optimal allocation `w`, the minimum
`D(μ, w, ¬a) = min_{b ≠ a} (w a d(μ a, m_b) + w b d(μ b, m_b))` is attained at every arm `b ≠ a`:
`D(μ, ¬a) = w a d(μ a, m_b) + w b d(μ b, m_b)` for every `b ≠ a`, with
`m_b = (w a μ a + w b μ b) / (w a + w b)`. -/
theorem answerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_optAlloc
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ a)
    (hba : b ≠ a) :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).answerValue μ a =
      ENNReal.ofReal (ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b)) := by
  have hw0 := (mem_simplex_iff.1 ((IdentTask.mem_optAlloc_iff _).1 hw).1).1
  rw [answerValue_baiTask_restrict_eq_pairCost_of_mem_optAlloc ν
    (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT) convex_expFamilyMeans.ordConnected hμ hν
    ha hw hba, pairCost_expFamilyDiv hT (hμ a) (hμ b) (hw0 a) (hw0 b)]

/-! ### The scalar equation of the optimal allocation -/

section ScalarEquation

/-! The cost of a pair `(a, b)` is the minimum over the means `z` of
`w a d(μ a, z) + w b d(μ b, z)`, a minimum of functions linear in the allocation. When the scalar
equation holds, a combination of these linear bounds certifies optimality; at the optimum, a
perturbation of the allocation increasing every pair cost to first order exists unless the equation
holds. -/

open Finset

/-- A perturbation of an allocation `w` with positive entries along a direction `u` of total
weight `0` that increases the cost of every pair `(a, b)`, `b ≠ a`, to first order, in the sense
that `u a d(μ a, m_b) + u b d(μ b, m_b) > 0` for the weighted means `m_b` at `w`, gives an
allocation `w + t u` of the simplex at which the cost of the alternatives is larger. -/
private lemma exists_mem_simplex_altCost_baiTask_restrict_lt (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b, μ b ≤ μ a) {b₀ : α} (hb₀ : b₀ ≠ a) (hw : ∀ c, 0 < w c) (hw1 : ∑ c, w c = 1)
    {u : α → ℝ} (hu_sum : ∑ c, u c = 0)
    (hu : ∀ b ≠ a,
      0 < u a * ρ.expFamilyDiv T (μ a) ((w a * μ a + w b * μ b) / (w a + w b)) +
        u b * ρ.expFamilyDiv T (μ b) ((w a * μ a + w b * μ b) / (w a + w b))) :
    ∃ v ∈ simplex α,
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).altCost μ w a <
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).altCost μ v a := by
  classical
  have hmem {b : α} : b ∈ univ.filter (· ≠ a) ↔ b ≠ a := by simp
  -- The allocations `w + t u`, and the first-order increase `G b t` of the cost of the pair
  -- `(a, b)`, evaluated at the weighted mean of `w + t u`.
  set v : ℝ → α → ℝ := fun t c ↦ w c + t * u c with hv_def
  have hv_cont (c : α) : ContinuousAt (fun t ↦ v t c) 0 := by fun_prop
  set G : α → ℝ → ℝ := fun b t ↦
    u a * ρ.expFamilyDiv T (μ a) ((v t a * μ a + v t b * μ b) / (v t a + v t b)) +
      u b * ρ.expFamilyDiv T (μ b) ((v t a * μ a + v t b * μ b) / (v t a + v t b)) with hG_def
  have hG_cont (b : α) : ContinuousAt (G b) 0 := by
    have hW : 0 < w a + w b := add_pos (hw a) (hw b)
    have hp : ContinuousAt (fun t ↦ (v t a, v t b)) 0 := (hv_cont a).prodMk (hv_cont b)
    have hp0 : (v 0 a, v 0 b) = (w a, w b) := by simp [hv_def]
    exact (continuousAt_const.mul ((continuousAt_expFamilyDiv_div hT (hμ a) (hμ a) (hμ b)
        (hw a).le (hw b).le hW).comp_of_eq hp hp0)).add
      (continuousAt_const.mul ((continuousAt_expFamilyDiv_div hT (hμ b) (hμ a) (hμ b)
        (hw a).le (hw b).le hW).comp_of_eq hp hp0))
  -- For small `t > 0`, `w + t u` has positive entries and every `G b t` is positive.
  have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ c, 0 < v t c) ∧ ∀ b ∈ univ.filter (· ≠ a), 0 < G b t := by
    refine (eventually_all.2 fun c ↦ (hv_cont c).eventually (lt_mem_nhds ?_)).and
      ((eventually_all_finset _).2 fun b hb ↦ (hG_cont b).eventually (lt_mem_nhds ?_))
    · simpa [hv_def] using hw c
    · simpa [hG_def, hv_def] using hu b (hmem.1 hb)
  obtain ⟨t, ⟨hv_pos, hG_pos⟩, ht⟩ :=
    ((h_ev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  rw [Set.mem_Ioi] at ht
  refine ⟨v t, mem_simplex_iff.2 ⟨fun c ↦ (hv_pos c).le, ?_⟩, ?_⟩
  · simp only [hv_def, sum_add_distrib, ← mul_sum, hu_sum, mul_zero, add_zero, hw1]
  -- The cost of the pair `(a, b)` at `w + t u` is `w a d(μ a, m'_b) + w b d(μ b, m'_b) + t G b t`
  -- for the weighted mean `m'_b` at `w + t u`, and the first two terms are at least the cost of
  -- the pair at `w`.
  have h_lt {b : α} (hba : b ≠ a) :
      ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b) <
        ρ.expFamilyPairCost T (μ a) (μ b) (v t a) (v t b) := by
    have h_le := expFamilyPairCost_le_of_mem_expFamilyMeans (hμ a) (hμ b) (hw a).le (hw b).le
      (div_mem_expFamilyMeans (hμ a) (hμ b) (hv_pos a).le (hv_pos b).le
        (add_pos (hv_pos a) (hv_pos b)))
    have h_eq : w a * ρ.expFamilyDiv T (μ a) ((v t a * μ a + v t b * μ b) / (v t a + v t b)) +
        w b * ρ.expFamilyDiv T (μ b) ((v t a * μ a + v t b * μ b) / (v t a + v t b)) +
          t * G b t = ρ.expFamilyPairCost T (μ a) (μ b) (v t a) (v t b) := by
      rw [expFamilyPairCost_def]
      simp only [hG_def, hv_def]
      ring
    linarith [mul_pos ht (hG_pos b (hmem.2 hba))]
  -- So every pair costs more at `w + t u` than the cost of the alternatives at `w`, which is
  -- finite since there is a pair `(a, b₀)`.
  rw [altCost_baiTask_restrict_eq_inf_expFamilyPairCost ν hT hμ hν ha fun c ↦ (hw c).le,
    altCost_baiTask_restrict_eq_inf_expFamilyPairCost ν hT hμ hν ha fun c ↦ (hv_pos c).le,
    Finset.lt_inf_iff ((Finset.inf_le (hmem.2 hb₀)).trans_lt ENNReal.ofReal_lt_top)]
  intro b hb
  refine (Finset.inf_le hb).trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 (h_lt (hmem.1 hb)))
  exact (expFamilyPairCost_nonneg (hμ a) (hμ b) (hw a).le (hw b).le).trans_lt (h_lt (hmem.1 hb))

variable [DecidableEq α]

/-- **The optimal allocation solves the scalar equation** [GK16, Theorem 5]. For arms in an
exponential family with divergence `d` (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`),
a vector of means `μ` of the family with unique best arm `a` and at least one other arm `b₀`, the
optimal allocation `w` satisfies `∑_{b ≠ a} d(μ a, m_b) / d(μ b, m_b) = 1`, where
`m_b = (w a μ a + w b μ b) / (w a + w b)`. -/
theorem sum_div_eq_one_of_mem_optAlloc_baiTask_restrict (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) {b₀ : α} (hb₀ : b₀ ≠ a)
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ a) :
    ∑ b ∈ univ.erase a, ρ.expFamilyDiv T (μ a) ((w a * μ a + w b * μ b) / (w a + w b)) /
      ρ.expFamilyDiv T (μ b) ((w a * μ a + w b * μ b) / (w a + w b)) = 1 := by
  obtain ⟨hws, hwD⟩ := (IdentTask.mem_optAlloc_iff _).1 hw
  have hw1 := (mem_simplex_iff.1 hws).2
  have hpos := pos_of_mem_optAlloc_baiTask_restrict ν (fun _ ↦ isDivergenceOn_expFamilyDiv hT)
    convex_expFamilyMeans.ordConnected hμ hν ha hw
  have hmem {b : α} : b ∈ univ.erase a ↔ b ≠ a := by simp
  -- The divergences `A b = d(μ a, m_b)` and `B b = d(μ b, m_b) > 0` at `w`.
  set A : α → ℝ := fun b ↦ ρ.expFamilyDiv T (μ a) ((w a * μ a + w b * μ b) / (w a + w b))
  set B : α → ℝ := fun b ↦ ρ.expFamilyDiv T (μ b) ((w a * μ a + w b * μ b) / (w a + w b))
  have hB {b : α} (hba : b ≠ a) : 0 < B b :=
    expFamilyDiv_div_pos (hμ a) (hμ b) (ha b hba).ne' (hpos a) (hpos b).le
  set F := ∑ b ∈ univ.erase a, A b / B b with hF_def
  set S := ∑ b ∈ univ.erase a, 1 / B b with hS_def
  by_contra hF
  have hF1 : F - 1 ≠ 0 := sub_ne_zero.2 hF
  -- If `F ≠ 1`, the direction `u` with `u a = S / (F - 1)` and `u a A b + u b B b = 1` for every
  -- `b ≠ a` keeps the sum of the weights, and increases the cost of every pair to first order.
  set u : α → ℝ := fun c ↦ if c = a then S / (F - 1) else (1 - A c * (S / (F - 1))) / B c
    with hu_def
  have hua : u a = S / (F - 1) := by simp [hu_def]
  have hu_b {b : α} (hba : b ≠ a) : u a * A b + u b * B b = 1 := by
    rw [hua]
    simp only [hu_def, hba, ↓reduceIte]
    field_simp [(hB hba).ne']
    ring
  have hu_sum : ∑ c, u c = 0 := by
    rw [← add_sum_erase _ _ (mem_univ a), hua]
    have h_erase : ∑ c ∈ univ.erase a, u c =
        ∑ c ∈ univ.erase a, (1 / B c - S / (F - 1) * (A c / B c)) := by
      refine sum_congr rfl fun c hc ↦ ?_
      have hca := hmem.1 hc
      simp only [hu_def, hca, ↓reduceIte]
      field_simp [(hB hca).ne']
    rw [h_erase, sum_sub_distrib, ← mul_sum, ← hS_def, ← hF_def]
    field_simp
    ring
  -- So `w` is not optimal.
  obtain ⟨v, hv, h_lt⟩ := exists_mem_simplex_altCost_baiTask_restrict_lt ν hT hμ hν
    (apply_le_of_forall_ne_lt ha) hb₀ hpos hw1 hu_sum fun b hba ↦ (hu_b hba).symm ▸ one_pos
  exact (IdentTask.altCost_le_answerValue _ hv).not_gt (hwD ▸ h_lt)

/-- **An allocation solving the scalar equation is optimal** [GK16, Theorem 5]. For arms in an
exponential family with divergence `d` (as in `altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`)
and a vector of means `μ` of the family with unique best arm `a`, an allocation `w` of the simplex
with `w a > 0` that equalizes the costs `w a d(μ a, m_b) + w b d(μ b, m_b)` of the pairs `(a, b)`,
`b ≠ a`, and satisfies `∑_{b ≠ a} d(μ a, m_b) / d(μ b, m_b) = 1`, where
`m_b = (w a μ a + w b μ b) / (w a + w b)`, is an optimal allocation. -/
theorem mem_optAlloc_baiTask_restrict_of_sum_div_eq_one (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) (hw : w ∈ simplex α) (hwa : 0 < w a)
    (h_eq : ∀ b ≠ a, ∀ c ≠ a, ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b) =
      ρ.expFamilyPairCost T (μ a) (μ c) (w a) (w c))
    (h_sum : ∑ b ∈ univ.erase a,
      ρ.expFamilyDiv T (μ a) ((w a * μ a + w b * μ b) / (w a + w b)) /
        ρ.expFamilyDiv T (μ b) ((w a * μ a + w b * μ b) / (w a + w b)) = 1) :
    w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ a := by
  have ha' := apply_le_of_forall_ne_lt ha
  obtain ⟨hw0, hw1⟩ := mem_simplex_iff.1 hw
  have hmem {b : α} : b ∈ univ.erase a ↔ b ≠ a := by simp
  have h_filter : univ.filter (· ≠ a) = univ.erase a := filter_ne' univ a
  -- The sum is not empty, since it equals `1`.
  obtain ⟨b₀, hb₀⟩ := nonempty_of_sum_ne_zero (h_sum ▸ one_ne_zero)
  set A : α → ℝ := fun b ↦ ρ.expFamilyDiv T (μ a) ((w a * μ a + w b * μ b) / (w a + w b))
  set B : α → ℝ := fun b ↦ ρ.expFamilyDiv T (μ b) ((w a * μ a + w b * μ b) / (w a + w b))
  have hB {b : α} (hba : b ≠ a) : 0 < B b :=
    expFamilyDiv_div_pos (hμ a) (hμ b) (ha b hba).ne' hwa (hw0 b)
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
  set D := ρ.expFamilyPairCost T (μ a) (μ b₀) (w a) (w b₀)
  have hD {b : α} (hba : b ≠ a) : ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b) = D :=
    h_eq b hba b₀ (hmem.1 hb₀)
  have hD_sum : ∑ b ∈ univ.erase a, D / B b = 1 := by
    rw [← h_comb w hw1]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [← hD (hmem.1 hb), expFamilyPairCost_def]
  rw [IdentTask.mem_optAlloc_iff_isMaxOn]
  refine ⟨hw, isMaxOn_iff.2 fun v hv ↦ ?_⟩
  obtain ⟨hv0, hv1⟩ := mem_simplex_iff.1 hv
  -- Some pair costs at most `D` at `v`, otherwise the combination of the linear bounds at `v`
  -- would exceed its value `1` at `w`.
  obtain ⟨b, hba, hb⟩ : ∃ b ≠ a, ρ.expFamilyPairCost T (μ a) (μ b) (v a) (v b) ≤ D := by
    by_contra! h
    have h_lt : ∑ b ∈ univ.erase a, D / B b <
        ∑ b ∈ univ.erase a, (v a * A b + v b * B b) / B b := by
      refine sum_lt_sum_of_nonempty ⟨b₀, hb₀⟩ fun b hb ↦ ?_
      have hba := hmem.1 hb
      refine div_lt_div_of_pos_right ((h b hba).trans_le ?_) (hB hba)
      exact expFamilyPairCost_le_of_mem_expFamilyMeans (hμ a) (hμ b) (hv0 a) (hv0 b)
        (div_mem_expFamilyMeans (hμ a) (hμ b) (hw0 a) (hw0 b)
          (add_pos_of_pos_of_nonneg hwa (hw0 b)))
    rw [hD_sum, h_comb v hv1] at h_lt
    exact h_lt.false
  rw [altCost_baiTask_restrict_eq_inf_expFamilyPairCost ν hT hμ hν ha' hv0,
    altCost_baiTask_restrict_eq_inf_expFamilyPairCost ν hT hμ hν ha' hw0]
  refine (Finset.inf_le (h_filter ▸ hmem.2 hba)).trans (Finset.le_inf fun c hc ↦ ?_)
  rw [hD (mem_filter.1 hc).2]
  exact ENNReal.ofReal_le_ofReal hb

/-- **The optimal allocation of best arm identification from a scalar equation**
[GK16, Theorem 5]. For arms in an exponential family with divergence `d` (as in
`altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of means `μ` of the family with
unique best arm `a` and at least one other arm `b₀`, an allocation `w` is optimal if and only if it
is in the simplex, `w a > 0`, the costs `w a d(μ a, m_b) + w b d(μ b, m_b)` of the pairs `(a, b)`,
`b ≠ a`, are equal, and `∑_{b ≠ a} d(μ a, m_b) / d(μ b, m_b) = 1`, where
`m_b = (w a μ a + w b μ b) / (w a + w b)`. Written with `x = w / w a`, this is the equation
`F(y) = 1` of [GK16, Theorem 5] for the common value `y` of `d(μ a, m_b) + x b d(μ b, m_b)`. -/
theorem mem_optAlloc_baiTask_restrict_iff (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) {b₀ : α} (hb₀ : b₀ ≠ a) :
    w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ a ↔
      w ∈ simplex α ∧ 0 < w a ∧
        (∀ b ≠ a, ∀ c ≠ a, ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b) =
          ρ.expFamilyPairCost T (μ a) (μ c) (w a) (w c)) ∧
        ∑ b ∈ univ.erase a,
          ρ.expFamilyDiv T (μ a) ((w a * μ a + w b * μ b) / (w a + w b)) /
            ρ.expFamilyDiv T (μ b) ((w a * μ a + w b * μ b) / (w a + w b)) = 1 := by
  refine ⟨fun hw ↦ ⟨((IdentTask.mem_optAlloc_iff _).1 hw).1,
    pos_of_mem_optAlloc_baiTask_restrict ν (fun _ ↦ isDivergenceOn_expFamilyDiv hT)
      convex_expFamilyMeans.ordConnected hμ hν ha hw a, fun b hba c hca ↦ ?_,
    sum_div_eq_one_of_mem_optAlloc_baiTask_restrict ν hT hμ hν ha hb₀ hw⟩,
    fun ⟨hws, hwa, h_eq, h_sum⟩ ↦
      mem_optAlloc_baiTask_restrict_of_sum_div_eq_one ν hT hμ hν ha hws hwa h_eq h_sum⟩
  have hw0 := (mem_simplex_iff.1 ((IdentTask.mem_optAlloc_iff _).1 hw).1).1
  refine (ENNReal.ofReal_eq_ofReal_iff (expFamilyPairCost_nonneg (hμ a) (hμ b) (hw0 a) (hw0 b))
    (expFamilyPairCost_nonneg (hμ a) (hμ c) (hw0 a) (hw0 c))).1 ?_
  rw [← answerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_optAlloc ν hT hμ hν ha hw hba,
    answerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_optAlloc ν hT hμ hν ha hw hca]

end ScalarEquation

end LMLExplore.Identification
