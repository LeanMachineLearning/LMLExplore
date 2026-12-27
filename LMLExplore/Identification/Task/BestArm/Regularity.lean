/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.ExpFamily
public import LMLExplore.Identification.Task.Regularity
public import Mathlib.Analysis.Analytic.Basic
import LMLExplore.Analysis.Analytic.ImplicitLevel
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Mean

/-!
# Best arm identification in one exponential family is regular

For best arm identification on vectors of means (`baiTask ν id`), let all the arms belong to one
exponential family with divergence `d`: `KL(ν μ c, ν μ' c) = d(μ c, μ' c)` for all the vectors `μ`
and `μ'` of means of the family, which are the admissible models. Near such a `μ` with unique best
arm `a`, the optimal allocation `w*(μ', ¬a)` is unique, and it is an analytic function of `μ'`, as
is the value `D(μ', ¬a)` of the pure exploration game. With at least two arms, the task satisfies at
`μ` the condition (R) of [EVR26, Note 67, Section 8] (`IdentTask.IsRegularAt`): the optimal
allocation is Lipschitz near `μ`, and the value of the game is differentiable there with a Lipschitz
derivative.

## Main statements

* `LMLExplore.Identification.analyticAt_of_mem_optAlloc_baiTask_restrict`: a selection of the
  optimal allocations near `μ` is analytic at `μ`.
* `LMLExplore.Identification.analyticAt_toReal_answerValue_baiTask_restrict`: the value of the game
  is analytic at `μ`.
* `LMLExplore.Identification.isRegularAt_baiTask_restrict`: with at least two arms, the condition
  (R) holds at `μ` [EVR26, Note 67, Section 8].

## Implementation notes

By [GK16, Theorem 5] (`mem_optAlloc_baiTask_restrict_iff`), the ratios `y b = w* b / w* a` of the
optimal allocation solve the system `d(μ a, m b) + y b d(μ b, m b) = S` for all `b ≠ a` and
`∑_{b ≠ a} d(μ a, m b) / d(μ b, m b) = 1`, with `m b = (μ a + y b μ b) / (1 + y b)` and
`S = D(μ, ¬a) / w* a`. The left-hand side of the first equation has the positive derivative
`d(μ b, m b)` in `y b`, and each term of the sum has a positive derivative in `y b`. The solution is
then analytic in `μ` by `LMLExplore.analyticAt_of_forall_eq_of_sum_eq`.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyRegularity.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the allocation is a `C¹` function given by
the implicit function theorem for the vector of the unknowns.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 8.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Theorem 5.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Measure

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {ρ : Measure 𝓨} {T : 𝓨 → ℝ} {μ : α → ℝ} {a : α} (ν : (α → ℝ) → Kernel α 𝓨)
  [∀ μ, IsMarkovKernel (ν μ)]
  (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) → (∀ c, μ' c ∈ ρ.expFamilyMeans T) →
    ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)))
  (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (ha : ∀ b ≠ a, μ b < μ a)

omit [Fintype α] in
include hμ ha in
/-- If one of at least two arms has the largest mean of a vector of means of an exponential family,
and no other arm has this mean, then the statistic is not almost everywhere constant. -/
private lemma not_ae_eq_const_of_forall_ne_lt [Nontrivial α] (c : ℝ) : ¬ T =ᵐ[ρ] fun _ ↦ c := by
  obtain ⟨b, hb⟩ := exists_ne a
  exact not_ae_eq_const_of_mem_expFamilyMeans (hμ b) (hμ a) (ha b hb).ne c

include hν hμ ha

/-- Let the arms belong to one exponential family and let `μ` be a vector of means of the family
with unique best arm `a`. Near `μ`, the vectors of means `μ'` are in the family, with unique best
arm `a`, and the entries of their optimal allocations are positive. -/
private lemma eventually_baiTask_restrict (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    ∀ᶠ μ' in 𝓝 μ, (∀ c, μ' c ∈ ρ.expFamilyMeans T) ∧ (∀ b ≠ a, μ' b < μ' a) ∧
      ∀ w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ' a,
        ∀ c, 0 < w c := by
  filter_upwards [eventually_all.2 fun c ↦ (continuous_apply c).continuousAt.eventually_mem
    (expFamilyMeans_mem_nhds hT (hμ c)), (isOpen_answerSet_baiTask ν a).mem_nhds
    ((mem_answerSet_baiTask_iff ν id).2 ha)] with μ' hμ' ha'
  replace ha' := (mem_answerSet_baiTask_iff ν id).1 ha'
  exact ⟨hμ', ha', fun w hw ↦ pos_of_mem_optAlloc_baiTask_restrict ν
    (fun _ ↦ isDivergenceOn_expFamilyDiv hT) convex_expFamilyMeans.ordConnected hμ' (hν μ' · hμ')
    ha' hw⟩

/-- For arms in one exponential family, a vector of means `μ` of the family with unique best arm `a`
and an optimal allocation `w`, the real value `D(μ, ¬a)` is the cost of every pair `(a, b)` with
`b ≠ a` at the weights `w a` and `w b`. -/
private lemma toReal_answerValue_baiTask_restrict_eq_expFamilyPairCost {w : α → ℝ}
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ a)
    {b : α} (hb : b ≠ a) :
    (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).answerValue μ a).toReal =
      ρ.expFamilyPairCost T (μ a) (μ b) (w a) (w b) := by
  have hT := not_ae_eq_const_of_mem_expFamilyMeans (hμ b) (hμ a) (ha b hb).ne
  have hw0 := (mem_simplex_iff.1 ((IdentTask.mem_optAlloc_iff _).1 hw).1).1
  rw [answerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_optAlloc ν hT hμ (hν μ · hμ) ha hw
    hb, ENNReal.toReal_ofReal (expFamilyPairCost_nonneg (hμ a) (hμ b) (hw0 a) (hw0 b))]

/-- For at least two arms in one exponential family, a vector of means `μ` of the family with unique
best arm `a` and an optimal allocation `w` with positive entries, the ratios `y b = w b / w a` solve
the system `d(μ a, m b) + y b d(μ b, m b) = D(μ, ¬a) / w a` for all `b ≠ a` and
`∑_{b ≠ a} d(μ a, m b) / d(μ b, m b) = 1`, with `m b = (μ a + y b μ b) / (1 + y b)`. -/
private lemma expFamilyPairCost_eq_and_sum_eq_one_of_mem_optAlloc [DecidableEq α]
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {w : α → ℝ}
    (hw : w ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ a)
    (hw0 : ∀ c, 0 < w c) {b₀ : α} (hb₀ : b₀ ≠ a) :
    (∀ b ∈ Finset.univ.erase a, ρ.expFamilyPairCost T (μ a) (μ b) 1 (w b / w a) =
      (((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).answerValue μ a).toReal /
        w a) ∧
    ∑ b ∈ Finset.univ.erase a,
      ρ.expFamilyDiv T (μ a) ((1 * μ a + w b / w a * μ b) / (1 + w b / w a)) /
        ρ.expFamilyDiv T (μ b) ((1 * μ a + w b / w a * μ b) / (1 + w b / w a)) = 1 := by
  have hwa := hw0 a
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · rw [toReal_answerValue_baiTask_restrict_eq_expFamilyPairCost ν hν hμ ha hw
      (Finset.ne_of_mem_erase hb), eq_div_iff hwa.ne', mul_comm]
    rw [← expFamilyPairCost_mul, mul_one, mul_div_cancel₀ _ hwa.ne']
  · refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
      ((mem_optAlloc_baiTask_restrict_iff ν hT hμ (hν μ · hμ) ha hb₀).1 hw).2.2.2
    have h_mean : (1 * μ a + w b / w a * μ b) / (1 + w b / w a) =
        (w a * μ a + w b * μ b) / (w a + w b) := by field_simp
    rw [h_mean]

/-- Let the arms belong to one exponential family, let `μ` be a vector of means of the family with
unique best arm `a`, and let `f` be a selection of the optimal allocations near `μ`. The ratios
`f μ' b / f μ' a` are analytic functions of the vector of means at `μ`. -/
private lemma analyticAt_div_of_mem_optAlloc_baiTask_restrict {f : (α → ℝ) → α → ℝ}
    (hf : ∀ᶠ μ' in 𝓝 μ, f μ' ∈ ((baiTask ν id).restrict
      {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ' a) {b₀ : α} (hb₀ : b₀ ≠ a) :
    AnalyticAt ℝ (fun μ' ↦ f μ' b₀ / f μ' a) μ := by
  classical
  have := nontrivial_of_ne b₀ a hb₀
  have hT := not_ae_eq_const_of_forall_ne_lt hμ ha
  have h_near := eventually_baiTask_restrict ν hν hμ ha hT
  have hf_cont : ContinuousAt f μ := continuousAt_of_mem_optAlloc_baiTask_restrict ν
    (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT) convex_expFamilyMeans.ordConnected hν
    hμ ha hf
  have hfμ := h_near.self_of_nhds.2.2 _ hf.self_of_nhds
  have hy (b : α) : 0 < f μ b / f μ a := div_pos (hfμ b) (hfμ a)
  have hW (b : α) : 0 < 1 + f μ b / f μ a := add_pos one_pos (hy b)
  have hm (b : α) := div_mem_expFamilyMeans (hμ a) (hμ b) zero_le_one (hy b).le (hW b)
  have hd_pos {b : α} (hb : b ∈ Finset.univ.erase a) := expFamilyDiv_div_pos (hμ a) (hμ b)
    (ha b (Finset.ne_of_mem_erase hb)).ne' one_pos (hy b).le
  have h_deriv (b : α) := (hasDerivAt_expFamilyPairCost_right hT (hW b).ne' (hm b)).deriv
  have h_apply (b c : α) : AnalyticAt ℝ (fun p : (α → ℝ) × ℝ ↦ p.1 c) (μ, f μ b / f μ a) :=
    ((ContinuousLinearMap.proj c : (α → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  have h_div (b c : α) : AnalyticAt ℝ (fun p : (α → ℝ) × ℝ ↦
      ρ.expFamilyDiv T (p.1 c) ((1 * p.1 a + p.2 * p.1 b) / (1 + p.2))) (μ, f μ b / f μ a) :=
    (h_apply b c).expFamilyDiv (((analyticAt_const.mul (h_apply b a)).add
      (analyticAt_snd.mul (h_apply b b))).div (analyticAt_const.add analyticAt_snd) (hW b).ne') hT
      (hμ c) (hm b)
  have h_sys := (hf.and h_near).mono fun μ' ⟨hw, hμ', ha', hpos⟩ ↦
    expFamilyPairCost_eq_and_sum_eq_one_of_mem_optAlloc ν hν hμ' ha' hT hw (hpos _ hw) hb₀
  refine analyticAt_of_forall_eq_of_sum_eq (E := α → ℝ) (y := fun b μ' ↦ f μ' b / f μ' a) (c := 1)
    (s := Finset.univ.erase a) (S := fun μ' ↦ (((baiTask ν id).restrict
      {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).answerValue μ' a).toReal / f μ' a)
    (G := fun b p ↦ ρ.expFamilyPairCost T (p.1 a) (p.1 b) 1 p.2)
    (R := fun b p ↦ ρ.expFamilyDiv T (p.1 a) ((1 * p.1 a + p.2 * p.1 b) / (1 + p.2)) /
      ρ.expFamilyDiv T (p.1 b) ((1 * p.1 a + p.2 * p.1 b) / (1 + p.2)))
    (fun b hb ↦ (h_apply b a).expFamilyPairCost (h_apply b b) analyticAt_const analyticAt_snd hT
      (hμ a) (hμ b) zero_le_one (hy b).le (hW b))
    (fun b hb ↦ (h_div b a).div (h_div b b) (hd_pos hb).ne')
    (fun b hb ↦ (h_deriv b).trans_ne (hd_pos hb).ne') ?_
    (fun b hb ↦ ((continuousAt_apply b _).comp hf_cont).div
      ((continuousAt_apply a _).comp hf_cont) (hfμ a).ne')
    (h_sys.mono fun _ h ↦ h.1) (h_sys.mono fun _ h ↦ h.2) b₀ (by simpa using hb₀)
  refine (Finset.sum_pos (fun b hb ↦ ?_) ⟨b₀, by simpa using hb₀⟩).ne'
  rw [h_deriv b]
  exact div_pos (deriv_expFamilyDiv_div_expFamilyDiv_pos (hμ a) (hμ b)
    (ha b (Finset.ne_of_mem_erase hb)) one_pos (hy b)) (hd_pos hb)

/-- **The optimal allocation of best arm identification in one exponential family is analytic.** Let
the arms belong to one exponential family, let `μ` be a vector of means of the family with unique
best arm `a`, and let `f μ'` be an optimal allocation `w*(μ', ¬a)` for every vector of means `μ'` in
a neighbourhood of `μ`. Then `f` is analytic at `μ`. -/
theorem analyticAt_of_mem_optAlloc_baiTask_restrict {f : (α → ℝ) → α → ℝ}
    (hf : ∀ᶠ μ' in 𝓝 μ, f μ' ∈ ((baiTask ν id).restrict
      {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ' a) :
    AnalyticAt ℝ f μ := by
  have h_sum : ∀ᶠ μ' in 𝓝 μ, ∑ c, f μ' c = 1 :=
    hf.mono fun _ h ↦ (mem_simplex_iff.1 ((IdentTask.mem_optAlloc_iff _).1 h).1).2
  have hfa : ∀ᶠ μ' in 𝓝 μ, f μ' a ≠ 0 := by
    rcases subsingleton_or_nontrivial α with hα | hα
    · filter_upwards [h_sum] with μ' hμ'
      rw [← Fintype.sum_subsingleton (f μ') a, hμ']
      exact one_ne_zero
    · filter_upwards [hf, eventually_baiTask_restrict ν hν hμ ha
        (not_ae_eq_const_of_forall_ne_lt hμ ha)] with μ' h1 h2 using (h2.2.2 _ h1 a).ne'
  -- The allocation is determined by the ratios `f μ' b / f μ' a`, whose sum is `1 / f μ' a`.
  have h_div (b : α) : AnalyticAt ℝ (fun μ' ↦ f μ' b / f μ' a) μ := by
    rcases eq_or_ne b a with rfl | hb
    · exact (analyticAt_const (v := (1 : ℝ))).congr (hfa.mono fun _ h ↦ (div_self h).symm)
    · exact analyticAt_div_of_mem_optAlloc_baiTask_restrict ν hν hμ ha hf hb
  have h_inv : ∀ᶠ μ' in 𝓝 μ, ∑ b, f μ' b / f μ' a = (f μ' a)⁻¹ := by
    filter_upwards [h_sum] with μ' hμ' using by rw [← Finset.sum_div, hμ', one_div]
  refine analyticAt_pi_iff.2 fun b ↦ ((h_div b).fun_div (Finset.analyticAt_fun_sum _ fun b _ ↦
    h_div b) (h_inv.self_of_nhds.trans_ne (inv_ne_zero hfa.self_of_nhds))).congr ?_
  filter_upwards [h_inv, hfa] with μ' h1 h2
  rw [h1, div_inv_eq_mul, div_mul_cancel₀ _ h2]

/-- Let the arms, at least two, belong to one exponential family and let `μ` be a vector of means of
the family with unique best arm `a`. Near `μ`, the optimal allocation is a unique `f μ'`, where `f`
is analytic at `μ`. -/
private lemma exists_analyticAt_optAlloc_baiTask_restrict_eq_singleton [Nontrivial α] :
    ∃ f : (α → ℝ) → α → ℝ, AnalyticAt ℝ f μ ∧ ∀ᶠ μ' in 𝓝 μ,
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).optAlloc μ' a = {f μ'} := by
  have hT := not_ae_eq_const_of_forall_ne_lt hμ ha
  obtain ⟨f, hf⟩ := ((eventually_baiTask_restrict ν hν hμ ha hT).mono fun μ' h ↦
    exists_optAlloc_baiTask_restrict_eq_singleton ν
      (fun _ ↦ isDifferentiableDivergenceOn_expFamilyDiv hT) convex_expFamilyMeans.ordConnected
      h.1 (hν μ' · h.1) h.2.1).choice
  exact ⟨f, analyticAt_of_mem_optAlloc_baiTask_restrict ν hν hμ ha
    (hf.mono fun _ h ↦ h.superset (Set.mem_singleton _)), hf⟩

/-- **The value of best arm identification in one exponential family is analytic.** Let the arms
belong to one exponential family and let `μ` be a vector of means of the family with unique best arm
`a`. The value `D(μ', ¬a)` of the game is an analytic function of the vector of means `μ'` at `μ`.
With a single arm, this value is infinite and the function, a real number, is zero. -/
theorem analyticAt_toReal_answerValue_baiTask_restrict :
    AnalyticAt ℝ (fun μ' ↦ (((baiTask ν id).restrict
      {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).answerValue μ' a).toReal) μ := by
  classical
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- With a single arm, there is no alternative.
    have : Nonempty α := ⟨a⟩
    have h_alt : ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).alt a = ∅ :=
      Set.eq_empty_of_forall_notMem fun μ' h ↦ by
        obtain ⟨b, hb, -⟩ := (alt_baiTask_restrict_subset ν id _ a h).1
        exact hb (Subsingleton.elim b a)
    simp only [IdentTask.answerValue_eq_top_of_alt_eq_empty _ h_alt]
    exact analyticAt_const
  obtain ⟨b, hb⟩ := exists_ne a
  have hT := not_ae_eq_const_of_forall_ne_lt hμ ha
  have h_near := eventually_baiTask_restrict ν hν hμ ha hT
  obtain ⟨f, hf_an, hf⟩ := exists_analyticAt_optAlloc_baiTask_restrict_eq_singleton ν hν hμ ha
  replace hf := hf.mono fun μ' h ↦ h.superset (Set.mem_singleton (f μ'))
  have hfμ := h_near.self_of_nhds.2.2 _ hf.self_of_nhds
  have h_apply (c : α) : AnalyticAt ℝ (fun μ' : α → ℝ ↦ μ' c) μ :=
    (ContinuousLinearMap.proj c : (α → ℝ) →L[ℝ] ℝ).analyticAt _
  refine ((h_apply a).expFamilyPairCost (h_apply b) (analyticAt_pi_iff.1 hf_an a)
    (analyticAt_pi_iff.1 hf_an b) hT (hμ a) (hμ b) (hfμ a).le (hfμ b).le
    (add_pos (hfμ a) (hfμ b))).congr ?_
  filter_upwards [hf, h_near] with μ' hw ⟨hμ', ha', _⟩
    using (toReal_answerValue_baiTask_restrict_eq_expFamilyPairCost ν hν hμ' ha' hw hb).symm

/-- **The condition (R) for best arm identification in one exponential family** [EVR26, Note 67,
Section 8]. Let the arms, at least two, belong to one exponential family. At a vector of means `μ`
of the family with unique best arm `a`, the value `D(μ, ¬a)` is positive and finite, and near `μ`
the optimal allocation is unique, positive and Lipschitz in the vector of means, and the value of
the game is differentiable with a Lipschitz derivative. -/
theorem isRegularAt_baiTask_restrict [Nontrivial α] :
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).IsRegularAt μ a := by
  classical
  obtain ⟨b, hb⟩ := exists_ne a
  have hT := not_ae_eq_const_of_forall_ne_lt hμ ha
  obtain ⟨f, hf_an, hf⟩ := exists_analyticAt_optAlloc_baiTask_restrict_eq_singleton ν hν hμ ha
  have hfμ := hf.self_of_nhds.superset (Set.mem_singleton (f μ))
  refine IdentTask.isRegularAt_of_contDiffAt hf_an.contDiffAt
    ((eventually_baiTask_restrict ν hν hμ ha hT).self_of_nhds.2.2 _ hfμ) hf
    (analyticAt_toReal_answerValue_baiTask_restrict ν hν hμ ha).contDiffAt
    (answerValue_baiTask_restrict_pos ν (fun _ ↦ isDivergenceOn_expFamilyDiv hT)
      convex_expFamilyMeans.ordConnected hμ (hν μ · hμ) ha).ne'
    ((answerValue_baiTask_restrict_eq_expFamilyPairCost_of_mem_optAlloc ν hT hμ (hν μ · hμ) ha hfμ
      hb).trans_ne ENNReal.ofReal_ne_top)

end LMLExplore.Identification
