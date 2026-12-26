/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.ScalarEquation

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
It is the case of one family of the characterization for arms with their own divergences of
`LMLExplore/Identification/Task/BestArm/ScalarEquation.lean`. Its statement is adapted from the
formalization Garivier2016Optimal (`github.com/RemyDegenne/Garivier2016Optimal`, file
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
  pairs `(a, b)` are equal and `∑_{b ≠ a} d(μ a, m_b) / d(μ b, m_b) = 1` [GK16, Theorem 5].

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

/-- **The optimal allocation of best arm identification from a scalar equation**
[GK16, Theorem 5]. For arms in an exponential family with divergence `d` (as in
`altCost_baiTask_restrict_eq_iInf_expFamilyPairCost`), a vector of means `μ` of the family with
unique best arm `a` and at least one other arm `b₀`, an allocation `w` is optimal if and only if it
is in the simplex, `w a > 0`, the costs `w a d(μ a, m_b) + w b d(μ b, m_b)` of the pairs `(a, b)`,
`b ≠ a`, are equal, and `∑_{b ≠ a} d(μ a, m_b) / d(μ b, m_b) = 1`, where
`m_b = (w a μ a + w b μ b) / (w a + w b)`. Written with `x = w / w a`, this is the equation
`F(y) = 1` of [GK16, Theorem 5] for the common value `y` of `d(μ a, m_b) + x b d(μ b, m_b)`. -/
theorem mem_optAlloc_baiTask_restrict_iff [DecidableEq α] (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T)
    (hν : ∀ μ' : α → ℝ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
    (ha : ∀ b ≠ a, μ b < μ a) {b₀ : α} (hb₀ : b₀ ≠ a) :
    w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ a ↔
      w ∈ simplex α ∧ 0 < w a ∧
        (∀ b ≠ a, ∀ c ≠ a, ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b) =
          ρ.expFamilyPairCost T (μ a) (μ c) (w a) (w c)) ∧
        ∑ b ∈ Finset.univ.erase a,
          ρ.expFamilyDiv T (μ a) ((w a * μ a + w b * μ b) / (w a + w b)) /
            ρ.expFamilyDiv T (μ b) ((w a * μ a + w b * μ b) / (w a + w b)) = 1 := by
  have hS := (convex_expFamilyMeans (ρ := ρ) (T := T)).ordConnected
  -- The cost of a pair is attained only at the weighted mean.
  rw [mem_optAlloc_baiTask_restrict_iff_pairCost
    (m := fun b w₁ w₂ ↦ (w₁ * μ a + w₂ * μ b) / (w₁ + w₂)) ν
    (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT) hS hμ hν ha hb₀
    fun b _ w₁ w₂ hw₁ hw₂ z hz ↦ (pairCost_expFamilyDiv_eq_iff hT (hμ a) (hμ b) hw₁.le hw₂
      (add_pos_of_pos_of_nonneg hw₁ hw₂) (hS.uIcc_subset (hμ a) (hμ b) hz)).1]
  refine and_congr_right fun hws ↦ ?_
  have h_cost (b : α) := pairCost_expFamilyDiv hT (hμ a) (hμ b) ((mem_simplex_iff.1 hws).1 a)
    ((mem_simplex_iff.1 hws).1 b)
  simp only [h_cost]

end LMLExplore.Identification
