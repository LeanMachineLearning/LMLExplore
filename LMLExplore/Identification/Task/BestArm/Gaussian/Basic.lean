/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.Instances
public import LMLExplore.Identification.Task.BestArm.ExpFamily
public import LMLExplore.Identification.Task.GaussianLinear
import LMLExplore.Probability.Distributions.ExponentialFamily.Gaussian
import LMLExplore.Algebra.Order.Field.Basic

/-!
# Gaussian best arm identification

For best arm identification with Gaussian arms `𝒩(μ c, v c)` of known, arm-dependent variances, the
unstructured model is the linear model on `EuclideanSpace ℝ α` with the basis vectors as features.
The closure of the alternatives to the best arm `a` is the union of the half-spaces
`{λ | λ a ≤ λ b}`, `b ≠ a`, so the cost of the alternatives is the smallest cost of these
half-spaces [FJJR19, Theorem 1]:
`D(μ, w, ¬a) = min_{b ≠ a} (μ a - μ b)² / (2 (v a / w a + v b / w b))`.
At a vector of means `μ` with unique best arm `a`, and with at least two arms, the optimal
allocation is the allocation with `w a > 0` that equalizes these costs and satisfies
`∑_{b ≠ a} w b² / v b = w a² / v a`, the form taken for Gaussian arms by the scalar equation of
`LMLExplore/Identification/Task/BestArm/ScalarEquation.lean`.

For Gaussian arms with a common variance `σ2` (`Bandits.gaussianBandit μ σ2`), the cost is
`D(μ, w, ¬a) = min_{b ≠ a} (w a w b / (w a + w b)) (μ a - μ b)² / (2 σ2)` [GK16, Section 2.2],
and two arms with `μ b < μ a` have characteristic time `T*(μ) = 8 σ2 / (μ a - μ b)²` with the
unique optimal allocation `(1/2, 1/2)` [KCG16, Section 3]. With more arms and a unique best arm
`a`, the characteristic time is within a factor `2` of the complexity `H(μ) = ∑ c, 2 σ2 / Δ_c²`,
where `Δ_b = μ a - μ b` for `b ≠ a` and `Δ_a = min_{b ≠ a} Δ_b`: `H(μ) ≤ T*(μ) ≤ 2 H(μ)`
[GK16, Section 2.2].

## Main statements

* `LMLExplore.Identification.altCost_baiTask_gaussianReal`: for best arm identification with
  Gaussian arms of variances `v c ≠ 0`, a best arm `a` and a nonnegative allocation `w`,
  `D(μ, w, ¬a) = min_{b ≠ a} w a w b (μ a - μ b)² / (2 (v a w b + v b w a))`.
* `LMLExplore.Identification.mem_optAlloc_baiTask_gaussianReal_iff`: for Gaussian arms of variances
  `v c ≠ 0`, a unique best arm `a` and at least two arms, an allocation `w` is optimal iff it lies
  in the simplex, `w a > 0`, the costs `w a w b (μ a - μ b)² / (2 (v a w b + v b w a))` are equal
  for all `b ≠ a`, and `∑_{b ≠ a} w b² / v b = w a² / v a`.
* `LMLExplore.Identification.altCost_baiTask_gaussianBandit`: the case of a common variance
  `σ2 ≠ 0` of `altCost_baiTask_gaussianReal`,
  `D(μ, w, ¬a) = min_{b ≠ a} (w a w b / (w a + w b)) (μ a - μ b)² / (2 σ2)`.
* `LMLExplore.Identification.answerValue_baiTask_gaussianBandit_of_forall_eq_or_eq`,
  `LMLExplore.Identification.charTime_baiTask_gaussianBandit_of_forall_eq_or_eq`,
  `LMLExplore.Identification.optAlloc_baiTask_gaussianBandit_of_forall_eq_or_eq`: for two Gaussian
  arms with variance `σ2 ≠ 0` and `μ b ≤ μ a`, `D(μ, ¬a) = (μ a - μ b)² / (8 σ2)`, and with
  `μ b < μ a`, `T*(μ) = 8 σ2 / (μ a - μ b)²` and `w*(μ, ¬a) = {(1/2, 1/2)}`.
* `LMLExplore.Identification.le_charTime_baiTask_gaussianBandit`,
  `LMLExplore.Identification.charTime_baiTask_gaussianBandit_le`: for Gaussian arms with variance
  `σ2 ≠ 0` and a unique best arm, `H(μ) ≤ T*(μ) ≤ 2 H(μ)` [GK16, Section 2.2].
* `LMLExplore.Identification.charTime_baiTask_gaussianBandit_ne_top`,
  `LMLExplore.Identification.charTime_baiTask_gaussianBandit_ne_zero`: for Gaussian arms with
  variance `σ2 ≠ 0` and a unique best arm, `T*(μ) < ∞`, and `0 < T*(μ)` with at least two arms.
* `LMLExplore.Identification.le_answerValue_baiTask_gaussianBandit`,
  `LMLExplore.Identification.answerValue_baiTask_gaussianBandit_le`: the same bounds on the value,
  `1 / (2 H(μ)) ≤ D(μ, ¬a) ≤ 1 / H(μ)`.

## References

* [FJJR19] T. Fiez, L. Jain, K. Jamieson and L. Ratliff, *Sequential experimental design for
  transductive linear bandits*, NeurIPS 2019, Theorem 1 and its proof.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Section 2.2.
* [KCG16] E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016), Section 3.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set

open scoped ENNReal NNReal InnerProductSpace

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] {mα : MeasurableSpace α} {v : α → ℝ≥0} {w : α → ℝ}

/-- In the unstructured model `EuclideanSpace ℝ α`, with the basis vectors `e c` as features, the
cost `(x² / 2) / ‖e a - e b‖²_{V_w⁻¹}` of the half-space `{λ | λ a ≤ λ b}`, at a model with
`μ a - μ b = x`, is `w a w b x² / (2 (v a w b + v b w a))`: for positive weights
`‖e a - e b‖²_{V_w⁻¹} = v a / w a + v b / w b`, and for `w a = 0` (or `w b = 0`) it is `∞`. -/
private lemma ofReal_div_invNormSq_sub_basisFun (hv : ∀ c, v c ≠ 0) (hw : 0 ≤ w) {a b : α}
    (hab : b ≠ a) (x : ℝ) :
    ENNReal.ofReal (x ^ 2 / 2) / invNormSq (∑ c, (w c / v c) •
        rankOne ℝ (EuclideanSpace.basisFun α ℝ c) (EuclideanSpace.basisFun α ℝ c) :
          EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
        (EuclideanSpace.basisFun α ℝ a - EuclideanSpace.basisFun α ℝ b) =
      ENNReal.ofReal (w a * w b * x ^ 2 / (2 * (v a * w b + v b * w a))) := by
  set e := EuclideanSpace.basisFun α ℝ
  have hw' : ∀ c, 0 ≤ w c := hw
  rcases (hw' a).eq_or_lt with hwa | hwa
  · rw [invNormSq_sum_smul_rankOne_sub_eq_top_of_orthonormal e.orthonormal hab.symm
      (.inl (by simp [← hwa]))]
    simp [← hwa]
  rcases (hw' b).eq_or_lt with hwb | hwb
  · rw [invNormSq_sum_smul_rankOne_sub_eq_top_of_orthonormal e.orthonormal hab.symm
      (.inr (by simp [← hwb]))]
    simp [← hwb]
  have hva : (0 : ℝ) < v a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv a))
  have hvb : (0 : ℝ) < v b := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv b))
  rw [invNormSq_sum_smul_rankOne_sub_of_orthonormal (w := fun c ↦ w c / v c) e.orthonormal
      (fun c ↦ div_nonneg (hw' c) (v c).val_nonneg) hab.symm (div_pos hwa hva) (div_pos hwb hvb),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- **The cost of the alternatives in Gaussian best arm identification with arm-dependent
variances.** For Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`, a best arm `a` of `μ` and
a nonnegative allocation `w`,
`D(μ, w, ¬a) = min_{b ≠ a} (μ a - μ b)² / (2 (v a / w a + v b / w b))`, written
`w a w b (μ a - μ b)² / (2 (v a w b + v b w a))` so that the value is `0` when `w a = 0` or
`w b = 0`. This is the cost of the union of the half-spaces `{λ | λ a ≤ λ b}`, `b ≠ a`, in the
unstructured model `EuclideanSpace ℝ α` with the basis vectors as features. For a common variance
`σ2` it is `altCost_baiTask_gaussianBandit`. -/
theorem altCost_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0) {ν : (α → ℝ) → Kernel α ℝ}
    [∀ μ, IsMarkovKernel (ν μ)] (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) {μ : α → ℝ}
    {a : α} (ha : ∀ b, μ b ≤ μ a) (hw : 0 ≤ w) :
    (baiTask ν id).altCost μ w a =
      ⨅ (b) (_ : b ≠ a),
        ENNReal.ofReal (w a * w b * (μ a - μ b) ^ 2 / (2 * (v a * w b + v b * w a))) := by
  -- Transfer to the unstructured model `EuclideanSpace ℝ α`, with the basis vectors as features.
  set h := PiLp.homeomorph 2 (fun _ : α ↦ ℝ)
  set e := EuclideanSpace.basisFun α ℝ
  have hh (x : EuclideanSpace ℝ α) : h x = x.ofLp := by
    rw [← Homeomorph.coe_toEquiv, PiLp.toEquiv_homeomorph, WithLp.equiv_apply]
  obtain ⟨θ, rfl⟩ := h.surjective μ
  rw [← (baiTask ν id).altCost_comap_of_alt_subset_range (f := h)
    (by rw [h.surjective.range_eq]; exact Set.subset_univ _)]
  have hν' : ∀ θ c, ((baiTask ν id).comap h).ν θ c = gaussianReal ⟪e c, θ⟫_ℝ (v c) := by
    intro θ c
    simp [hν, e, EuclideanSpace.basisFun_inner, hh]
  -- The closure of the alternatives is the union of the half-spaces `{λ | λ a ≤ λ b}`, `b ≠ a`.
  have hU : ⋃ b : {b // b ≠ a}, {θ' | ⟪e a - e b, θ'⟫_ℝ ≤ 0} =
      closure (((baiTask ν id).comap h).alt a) := by
    rw [IdentTask.alt_comap, ← h.preimage_closure, closure_alt_baiTask]
    ext θ'
    simp [e, hh, inner_sub_left, EuclideanSpace.basisFun_inner]
  rw [IdentTask.altCost_gaussianReal_inner hv hν' hw
    (hU ▸ subset_closure) hU.le (fun b ↦ ?_), iInf_subtype]
  · refine iInf_congr fun b ↦ iInf_congr fun hab ↦ ?_
    simp only [inner_sub_left, e, EuclideanSpace.basisFun_inner, sub_zero, hh]
    exact ofReal_div_invNormSq_sub_basisFun hv hw hab (θ a - θ b)
  · simp only [inner_sub_left, e, EuclideanSpace.basisFun_inner, sub_nonneg]
    simpa [hh] using ha b

/-- For two Gaussian means `x₁ ≠ x₂` with variances `v₁, v₂ ≠ 0` and weights `w₁ > 0` and `w₂ ≥ 0`,
the ratio of the divergences of `x₁` and `x₂` to their mean weighted by `w₁ / v₁` and `w₂ / v₂` is
`(w₂² / v₂) / (w₁² / v₁)`. -/
private lemma expFamilyDiv_gaussianReal_div_eq {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    {w₁ w₂ x₁ x₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) (hx : x₁ ≠ x₂) :
    (gaussianReal 0 v₁).expFamilyDiv id x₁
          ((w₁ / v₁ * x₁ + w₂ / v₂ * x₂) / (w₁ / v₁ + w₂ / v₂)) /
        (gaussianReal 0 v₂).expFamilyDiv id x₂
          ((w₁ / v₁ * x₁ + w₂ / v₂ * x₂) / (w₁ / v₁ + w₂ / v₂)) =
      w₂ ^ 2 / v₂ / (w₁ ^ 2 / v₁) := by
  have hΔ : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hW : w₁ / v₁ + w₂ / v₂ ≠ 0 := by positivity
  -- The distances of `x₁` and `x₂` to the weighted mean are proportional to `w₂ / v₂` and
  -- `w₁ / v₁`.
  have h₁ : x₁ - (w₁ / v₁ * x₁ + w₂ / v₂ * x₂) / (w₁ / v₁ + w₂ / v₂) =
      w₂ / v₂ * (x₁ - x₂) / (w₁ / v₁ + w₂ / v₂) := by
    rw [eq_div_iff hW, sub_mul, div_mul_cancel₀ _ hW]
    ring
  have h₂ : x₂ - (w₁ / v₁ * x₁ + w₂ / v₂ * x₂) / (w₁ / v₁ + w₂ / v₂) =
      -(w₁ / v₁ * (x₁ - x₂)) / (w₁ / v₁ + w₂ / v₂) := by
    rw [eq_div_iff hW, sub_mul, div_mul_cancel₀ _ hW]
    ring
  rw [expFamilyDiv_gaussianReal 0 hv₁, expFamilyDiv_gaussianReal 0 hv₂, h₁, h₂]
  generalize w₁ / v₁ + w₂ / v₂ = W at hW
  field_simp

/-- **The optimal allocation of Gaussian best arm identification with arm-dependent variances.** For
Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`, a vector of means `μ` with unique best arm `a`
and at least one other arm `b₀`, an allocation `w` is optimal if and only if it is in the simplex,
`w a > 0`, the costs `(μ a - μ b)² / (2 (v a / w a + v b / w b))` of the pairs `(a, b)`, `b ≠ a`,
written as in `altCost_baiTask_gaussianReal`, are equal, and `∑_{b ≠ a} w b² / v b = w a² / v a`.
The last equation is the scalar equation `∑_{b ≠ a} d_a(μ a, m_b) / d_b(μ b, m_b) = 1` of
`mem_optAlloc_baiTask_restrict_iff_pairCost`, at the mean `m_b` of `μ a` and `μ b` weighted by
`w a / v a` and `w b / v b`. -/
theorem mem_optAlloc_baiTask_gaussianReal_iff [DecidableEq α] (hv : ∀ c, v c ≠ 0)
    {ν : (α → ℝ) → Kernel α ℝ} [∀ μ, IsMarkovKernel (ν μ)]
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) {μ : α → ℝ} {a : α} (ha : ∀ b ≠ a, μ b < μ a)
    {b₀ : α} (hb₀ : b₀ ≠ a) :
    w ∈ (baiTask ν id).optAlloc μ a ↔
      w ∈ simplex α ∧ 0 < w a ∧
        (∀ b ≠ a, ∀ c ≠ a, w a * w b * (μ a - μ b) ^ 2 / (2 * (v a * w b + v b * w a)) =
          w a * w c * (μ a - μ c) ^ 2 / (2 * (v a * w c + v c * w a))) ∧
        ∑ b ∈ Finset.univ.erase a, w b ^ 2 / v b = w a ^ 2 / v a := by
  have h_univ : (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ (univ : Set ℝ)} = baiTask ν id := by
    simp only [mem_univ, implies_true, ofPred_true, IdentTask.restrict_univ]
  rw [← h_univ, mem_optAlloc_baiTask_restrict_iff_pairCost
    (d := fun c ↦ (gaussianReal 0 (v c)).expFamilyDiv id)
    (m := fun b w₁ w₂ ↦ (w₁ / v a * μ a + w₂ / v b * μ b) / (w₁ / v a + w₂ / v b)) ν
    (fun c ↦ isDifferentiableDivergenceOn_expFamilyDiv_gaussianReal 0 (hv c)) ordConnected_univ
    (fun c ↦ mem_univ (μ c))
    (fun μ' _ ↦ Bandits.klDiv_eq_ofReal_expFamilyDiv_gaussianReal hv hν μ μ') ha hb₀
    fun b _ w₁ w₂ hw₁ hw₂ z _ ↦ (pairCost_expFamilyDiv_gaussianReal_eq_iff 0 0 (hv a) (hv b) hw₁.le
      hw₂ (add_pos_of_pos_of_nonneg hw₁ hw₂)).1]
  refine and_congr_right fun hws ↦ and_congr_right fun hwa ↦ ?_
  have hw0 := (mem_simplex_iff.1 hws).1
  have hva : (0 : ℝ) < v a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv a))
  rw [Finset.sum_congr rfl fun b hb ↦ expFamilyDiv_gaussianReal_div_eq (hv a) (hv b) hwa (hw0 b)
      (ha b (Finset.ne_of_mem_erase hb)).ne', ← Finset.sum_div,
    div_eq_one_iff_eq (by positivity)]
  simp only [pairCost_expFamilyDiv_gaussianReal 0 0 (hv _) (hv _) (hw0 _) (hw0 _)]

section CommonVariance

/-! ### Gaussian arms with a common variance -/

variable [MeasurableSingletonClass α] {μ : α → ℝ} {σ2 : ℝ≥0} {a : α}

omit [Fintype α] in
/-- Gaussian best arm identification is unchanged by restriction to the means of `𝒩(0, σ2)`. -/
theorem restrict_baiTask_gaussianBandit [Finite α] (hσ2 : σ2 ≠ 0) :
    (baiTask (Bandits.gaussianBandit · σ2) id).restrict
        {μ' : α → ℝ | ∀ c, μ' c ∈ (gaussianReal 0 σ2).expFamilyMeans id} =
      baiTask (Bandits.gaussianBandit · σ2) id := by
  rw [setOf_forall_mem_expFamilyMeans_gaussianReal 0 (fun _ ↦ hσ2), IdentTask.restrict_univ]

/-- For Gaussian arms with a common variance `σ2 ≠ 0` and a unique best arm `a` of `μ`, the
characteristic time `T*(μ) = D(μ, ¬a)⁻¹` is finite, since the value of the game is positive. -/
theorem charTime_baiTask_gaussianBandit_ne_top (hσ2 : σ2 ≠ 0) (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).charTime μ ≠ ∞ := by
  rw [charTime_baiTask_eq_inv_answerValue _ id ha, ne_eq, ENNReal.inv_eq_top,
    ← restrict_baiTask_gaussianBandit hσ2]
  exact (answerValue_baiTask_restrict_pos _
    (fun _ ↦ isDivergenceOn_expFamilyDiv (not_ae_eq_const_gaussianReal 0 hσ2))
    Measure.convex_expFamilyMeans.ordConnected
    (fun c ↦ mem_expFamilyMeans_gaussianReal 0 hσ2 (μ c))
    (fun μ' _ ↦ Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2 μ μ') ha).ne'

/-- **The cost of the alternatives in Gaussian best arm identification** [GK16, Section 2.2]. For
Gaussian arms with a common variance `σ2 ≠ 0`, a best arm `a` of `μ` and a nonnegative allocation
`w`, `D(μ, w, ¬a) = min_{b ≠ a} (w a w b / (w a + w b)) (μ a - μ b)² / (2 σ2)`. -/
theorem altCost_baiTask_gaussianBandit (hσ2 : σ2 ≠ 0) (ha : ∀ b, μ b ≤ μ a) (hw : 0 ≤ w) :
    (baiTask (Bandits.gaussianBandit · σ2) id).altCost μ w a =
      ⨅ (b) (_ : b ≠ a),
        ENNReal.ofReal (w a * w b / (w a + w b) * (μ a - μ b) ^ 2 / (2 * σ2)) := by
  rw [altCost_baiTask_gaussianReal (v := fun _ ↦ σ2) (fun _ ↦ hσ2)
    (fun μ c ↦ Bandits.gaussianBandit_apply μ σ2 c) ha hw]
  refine iInf_congr fun b ↦ iInf_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  rw [div_mul_eq_mul_div, div_div]
  congr 1
  ring

/-! #### Two Gaussian arms -/

variable {b : α}

/-- **The game value of two Gaussian arms** [KCG16, Section 3]. For two Gaussian arms `a` and `b`
with a common variance `σ2 ≠ 0` and `μ b ≤ μ a`, `D(μ, ¬a) = (μ a - μ b)² / (8 σ2)`: the mean at
the same divergence from `μ a` and `μ b` is `(μ a + μ b) / 2`. -/
theorem answerValue_baiTask_gaussianBandit_of_forall_eq_or_eq (hσ2 : σ2 ≠ 0) (hba : b ≠ a)
    (hα : ∀ c, c = a ∨ c = b) (hμ : μ b ≤ μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).answerValue μ a =
      ENNReal.ofReal ((μ a - μ b) ^ 2 / (8 * σ2)) := by
  have hσ2' : (σ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ2
  rw [← restrict_baiTask_gaussianBandit hσ2,
    answerValue_baiTask_restrict_eq_expFamilyDiv_of_forall_eq_or_eq _
      (not_ae_eq_const_gaussianReal 0 hσ2) (fun c ↦ mem_expFamilyMeans_gaussianReal 0 hσ2 (μ c))
      (fun μ' _ ↦ Bandits.klDiv_gaussianBandit_eq_ofReal_expFamilyDiv hσ2 μ μ') hba hα hμ
      (z := (μ a + μ b) / 2) ⟨by linarith, by linarith⟩
      (by rw [expFamilyDiv_gaussianReal 0 hσ2, expFamilyDiv_gaussianReal 0 hσ2]; ring),
    expFamilyDiv_gaussianReal 0 hσ2]
  congr 1
  field_simp
  ring

/-- **The characteristic time of two Gaussian arms** [KCG16, Section 3]. For two Gaussian arms `a`
and `b` with a common variance `σ2 ≠ 0` and `μ b < μ a`, `T*(μ) = 8 σ2 / (μ a - μ b)²`. -/
theorem charTime_baiTask_gaussianBandit_of_forall_eq_or_eq (hσ2 : σ2 ≠ 0) (hba : b ≠ a)
    (hα : ∀ c, c = a ∨ c = b) (hμ : μ b < μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).charTime μ =
      ENNReal.ofReal (8 * σ2 / (μ a - μ b) ^ 2) := by
  have hσ2' : 0 < (σ2 : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ2)
  have hΔ : 0 < (μ a - μ b) ^ 2 := pow_pos (sub_pos.2 hμ) 2
  rw [IdentTask.charTime_eq_inv_answerValue _
      (correct_baiTask_eq_singleton_of_forall_eq_or_eq _ hα hμ),
    answerValue_baiTask_gaussianBandit_of_forall_eq_or_eq hσ2 hba hα hμ.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

/-- **The optimal allocation of two Gaussian arms** [KCG16, Section 3]. For two Gaussian arms `a`
and `b` with a common variance `σ2 ≠ 0` and `μ b < μ a`, the only optimal allocation is
`w*(μ, ¬a) = (1/2, 1/2)`. -/
theorem optAlloc_baiTask_gaussianBandit_of_forall_eq_or_eq (hσ2 : σ2 ≠ 0) (hba : b ≠ a)
    (hα : ∀ c, c = a ∨ c = b) (hμ : μ b < μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).optAlloc μ a = {fun _ ↦ 1 / 2} := by
  have hσ2' : 0 < (σ2 : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ2)
  have ha := apply_le_of_forall_eq_or_eq hα hμ.le
  -- With two arms, the cost of the alternatives is `w a w b (μ a - μ b)² / (2 σ2)`.
  have h_alt {w : α → ℝ} (hw : w ∈ simplex α) :
      (baiTask (Bandits.gaussianBandit · σ2) id).altCost μ w a =
        ENNReal.ofReal (w a * w b * (μ a - μ b) ^ 2 / (2 * σ2)) := by
    rw [altCost_baiTask_gaussianBandit hσ2 ha fun c ↦ (mem_simplex_iff.1 hw).1 c,
      iInf_ne_eq_of_forall_eq_or_eq hba hα, add_eq_one_of_mem_simplex hba.symm hα hw, div_one]
  have h_half : (fun _ ↦ 1 / 2 : α → ℝ) ∈ simplex α :=
    mem_simplex_iff.2 ⟨fun _ ↦ by norm_num, by
      rw [Fintype.sum_eq_add a b hba.symm fun c hc ↦ absurd (hα c) (not_or.2 hc)]; norm_num⟩
  ext w
  rw [IdentTask.mem_optAlloc_iff, Set.mem_singleton_iff,
    answerValue_baiTask_gaussianBandit_of_forall_eq_or_eq hσ2 hba hα hμ.le]
  constructor
  · rintro ⟨hw, h⟩
    have hwa : 0 ≤ w a := (mem_simplex_iff.1 hw).1 a
    have hwb : 0 ≤ w b := (mem_simplex_iff.1 hw).1 b
    have hsum := add_eq_one_of_mem_simplex hba.symm hα hw
    rw [h_alt hw, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
    -- The equality `w a w b = 1 / 4` with `w a + w b = 1` forces `w a = w b = 1 / 2`.
    have hD : 0 < (μ a - μ b) ^ 2 / (2 * σ2) :=
      sub_sq_div_two_mul_pos hμ.ne' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ2))
    have hprod : w a * w b = 1 / 4 := mul_right_cancel₀ hD.ne' (by convert h using 1 <;> ring)
    have hab : w a = w b := by nlinarith [sq_nonneg (w a - w b)]
    funext c
    rcases hα c with rfl | rfl <;> linarith
  · rintro rfl
    refine ⟨h_half, ?_⟩
    rw [h_alt h_half]
    congr 1
    ring

/-! #### The complexity `H(μ)` -/

variable [DecidableEq α] {b₀ : α}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- Replacing the arm `a` by an arm `b₀ ≠ a` gives an arm other than `a`. -/
private lemma ite_ne (hb₀a : b₀ ≠ a) (c : α) : (if c = a then b₀ else c) ≠ a := by
  split_ifs with hc
  exacts [hb₀a, hc]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- If `a` is the unique best arm of `μ`, then the squared gaps `Δ_c²`, with `Δ_a = Δ_{b₀}`, are
positive. -/
private lemma sq_sub_ite_pos (hb₀a : b₀ ≠ a) (ha : ∀ b ≠ a, μ b < μ a) (c : α) :
    0 < (μ a - μ (if c = a then b₀ else c)) ^ 2 :=
  pow_pos (sub_pos.2 (ha _ (ite_ne hb₀a c))) 2

omit [MeasurableSingletonClass α] in
/-- The complexity `H(μ) = ∑ c, 2 σ2 / Δ_c²`, where the gap `Δ_a` of `a` is that of `b₀`, as a
single sum over the arms. -/
private lemma sum_div_sq_ite (σ2 : ℝ) :
    2 * σ2 / (μ a - μ b₀) ^ 2 + ∑ b ∈ Finset.univ.erase a, 2 * σ2 / (μ a - μ b) ^ 2 =
      ∑ c, 2 * σ2 / (μ a - μ (if c = a then b₀ else c)) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]

omit [MeasurableSingletonClass α] in
/-- The complexity `H(μ)` of a vector of means with unique best arm `a` is positive. -/
private lemma sum_div_sq_pos (hσ2 : σ2 ≠ 0) (hb₀a : b₀ ≠ a) (ha : ∀ b ≠ a, μ b < μ a) :
    0 < 2 * σ2 / (μ a - μ b₀) ^ 2 + ∑ b ∈ Finset.univ.erase a, 2 * σ2 / (μ a - μ b) ^ 2 :=
  add_pos_of_pos_of_nonneg (div_pos (by positivity) (pow_pos (sub_pos.2 (ha b₀ hb₀a)) 2))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

omit [MeasurableSingletonClass α] in
/-- The complexity `H(μ)` of a vector of means with unique best arm `a`, as a single sum over the
arms, is positive. -/
private lemma sum_div_sq_ite_pos (hσ2 : σ2 ≠ 0) (hb₀a : b₀ ≠ a) (ha : ∀ b ≠ a, μ b < μ a) :
    0 < ∑ c, 2 * σ2 / (μ a - μ (if c = a then b₀ else c)) ^ 2 := by
  rw [← sum_div_sq_ite]
  exact sum_div_sq_pos hσ2 hb₀a ha

/-- **Upper bound on the game value of Gaussian best arm identification** [GK16, Section 2.2]. For
Gaussian arms with a common variance `σ2 ≠ 0`, a unique best arm `a` of `μ` and an arm `b₀ ≠ a`,
`D(μ, ¬a) ≤ 1 / H(μ)`, where `H(μ) = ∑ c, 2 σ2 / Δ_c²` with the gaps `Δ_b = μ a - μ b` for `b ≠ a`
and `Δ_a = Δ_{b₀}`. The bound is the smallest when `b₀` is a second best arm, for which
`Δ_a = min_{b ≠ a} Δ_b`. -/
theorem answerValue_baiTask_gaussianBandit_le (hσ2 : σ2 ≠ 0) (hb₀a : b₀ ≠ a)
    (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).answerValue μ a ≤
      ENNReal.ofReal (2 * σ2 / (μ a - μ b₀) ^ 2 +
        ∑ b ∈ Finset.univ.erase a, 2 * σ2 / (μ a - μ b) ^ 2)⁻¹ := by
  have hH := sum_div_sq_ite_pos hσ2 hb₀a ha
  rw [sum_div_sq_ite]
  set s : α → α := fun c ↦ if c = a then b₀ else c
  set H := ∑ c, 2 * σ2 / (μ a - μ (s c)) ^ 2
  have hs (c : α) : s c ≠ a := ite_ne hb₀a c
  rw [IdentTask.answerValue_def]
  refine iSup₂_le fun w hw ↦ ?_
  obtain ⟨hw_nonneg, hw_sum⟩ := mem_simplex_iff.1 hw
  rw [altCost_baiTask_gaussianBandit hσ2 (apply_le_of_forall_ne_lt ha) hw_nonneg]
  -- Since `∑ c, w c = 1 = ∑ c, (2 σ2 / Δ_c²) / H`, some arm `c` has `w c ≤ (2 σ2 / Δ_c²) / H`.
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le ⟨a, Finset.mem_univ a⟩
    (f := w) (g := fun c ↦ 2 * σ2 / (μ a - μ (s c)) ^ 2 / H) (by
      rw [hw_sum, ← Finset.sum_div, div_self hH.ne'])
  -- The cost of the alternatives with best arm `s c` is at most `w c Δ_c² / (2 σ2) ≤ 1 / H`, since
  -- `w a w b / (w a + w b)` is at most `w a` and `w b`, and `c` is `a` or `s c`.
  refine (iInf₂_le (s c) (hs c)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h_le : w a * w (s c) / (w a + w (s c)) ≤ w c := by
    by_cases hca : c = a
    · subst hca
      exact mul_div_add_le_left (hw_nonneg _) (hw_nonneg _)
    · rw [show s c = c by simp [s, hca]]
      exact mul_div_add_le_right (hw_nonneg _) (hw_nonneg _)
  have hΔ : μ a - μ (s c) ≠ 0 := (sub_pos.2 (ha _ (hs c))).ne'
  calc w a * w (s c) / (w a + w (s c)) * (μ a - μ (s c)) ^ 2 / (2 * σ2)
  _ ≤ 2 * σ2 / (μ a - μ (s c)) ^ 2 / H * (μ a - μ (s c)) ^ 2 / (2 * σ2) := by
    gcongr ?_ * _ / _
    exact h_le.trans hc
  _ = H⁻¹ := by
    field_simp

/-- **Lower bound on the game value of Gaussian best arm identification** [GK16, Section 2.2]. For
Gaussian arms with a common variance `σ2 ≠ 0`, a unique best arm `a` of `μ` and a second best arm
`b₀`, `1 / (2 H(μ)) ≤ D(μ, ¬a)`, where `H(μ) = ∑ c, 2 σ2 / Δ_c²` with the gaps `Δ_b = μ a - μ b`
for `b ≠ a` and `Δ_a = Δ_{b₀} = min_{b ≠ a} Δ_b`. -/
theorem le_answerValue_baiTask_gaussianBandit (hσ2 : σ2 ≠ 0) (hb₀a : b₀ ≠ a)
    (ha : ∀ b ≠ a, μ b < μ a) (hb₀ : ∀ b ≠ a, μ b ≤ μ b₀) :
    ENNReal.ofReal (2 * (2 * σ2 / (μ a - μ b₀) ^ 2 +
        ∑ b ∈ Finset.univ.erase a, 2 * σ2 / (μ a - μ b) ^ 2))⁻¹ ≤
      (baiTask (Bandits.gaussianBandit · σ2) id).answerValue μ a := by
  have hH := sum_div_sq_ite_pos hσ2 hb₀a ha
  rw [sum_div_sq_ite]
  set s : α → α := fun c ↦ if c = a then b₀ else c
  set H := ∑ c, 2 * σ2 / (μ a - μ (s c)) ^ 2
  have hΔ (c : α) : 0 < (μ a - μ (s c)) ^ 2 := sq_sub_ite_pos hb₀a ha c
  have hsa : s a = b₀ := by simp [s]
  -- The allocation proportional to `Δ_c⁻²`.
  set w : α → ℝ := fun c ↦ 2 * σ2 / (μ a - μ (s c)) ^ 2 / H with hw_def
  have hw : w ∈ simplex α := mem_simplex_iff.2
    ⟨fun c ↦ by have := hΔ c; positivity, by rw [← Finset.sum_div, div_self hH.ne']⟩
  refine le_trans ?_ (IdentTask.altCost_le_answerValue _ hw)
  rw [altCost_baiTask_gaussianBandit hσ2 (apply_le_of_forall_ne_lt ha) (mem_simplex_iff.1 hw).1]
  refine le_iInf₂ fun b hb ↦ ENNReal.ofReal_le_ofReal ?_
  -- With `x = Δ_a² ≤ y = Δ_b²`, the cost of `b` is `y / (H (x + y)) ≥ 1 / (2 H)`.
  have hsb : s b = b := by simp [s, hb]
  have hx := hΔ a
  have hy := hΔ b
  rw [hsa] at hx
  rw [hsb] at hy
  have hxy : (μ a - μ b₀) ^ 2 ≤ (μ a - μ b) ^ 2 :=
    pow_le_pow_left₀ (sub_pos.2 (ha b₀ hb₀a)).le (by linarith [hb₀ b hb]) 2
  have key : w a * w b / (w a + w b) * (μ a - μ b) ^ 2 / (2 * σ2) =
      (μ a - μ b) ^ 2 / (H * ((μ a - μ b₀) ^ 2 + (μ a - μ b) ^ 2)) := by
    simp only [hw_def, hsa, hsb]
    generalize (μ a - μ b₀) ^ 2 = x at hx
    generalize (μ a - μ b) ^ 2 = y at hy
    field_simp
    ring
  rw [key, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Lower bound on the characteristic time of Gaussian best arm identification**
[GK16, Section 2.2]. For Gaussian arms with a common variance `σ2 ≠ 0`, a unique best arm `a` of
`μ` and an arm `b₀ ≠ a`, `H(μ) ≤ T*(μ)`, where `H(μ) = ∑ c, 2 σ2 / Δ_c²` with the gaps
`Δ_b = μ a - μ b` for `b ≠ a` and `Δ_a = Δ_{b₀}`. The bound is the largest when `b₀` is a second
best arm, for which `Δ_a = min_{b ≠ a} Δ_b`. -/
theorem le_charTime_baiTask_gaussianBandit (hσ2 : σ2 ≠ 0) (hb₀a : b₀ ≠ a)
    (ha : ∀ b ≠ a, μ b < μ a) :
    ENNReal.ofReal (2 * σ2 / (μ a - μ b₀) ^ 2 +
        ∑ b ∈ Finset.univ.erase a, 2 * σ2 / (μ a - μ b) ^ 2) ≤
      (baiTask (Bandits.gaussianBandit · σ2) id).charTime μ := by
  rw [charTime_baiTask_eq_inv_answerValue _ id ha,
    ← inv_inv (ENNReal.ofReal _), ← ENNReal.ofReal_inv_of_pos (sum_div_sq_pos hσ2 hb₀a ha),
    ENNReal.inv_le_inv]
  exact answerValue_baiTask_gaussianBandit_le hσ2 hb₀a ha

/-- **Upper bound on the characteristic time of Gaussian best arm identification**
[GK16, Section 2.2]. For Gaussian arms with a common variance `σ2 ≠ 0`, a unique best arm `a` of
`μ` and a second best arm `b₀`, `T*(μ) ≤ 2 H(μ)`, where `H(μ) = ∑ c, 2 σ2 / Δ_c²` with the gaps
`Δ_b = μ a - μ b` for `b ≠ a` and `Δ_a = Δ_{b₀} = min_{b ≠ a} Δ_b`. -/
theorem charTime_baiTask_gaussianBandit_le (hσ2 : σ2 ≠ 0) (hb₀a : b₀ ≠ a)
    (ha : ∀ b ≠ a, μ b < μ a) (hb₀ : ∀ b ≠ a, μ b ≤ μ b₀) :
    (baiTask (Bandits.gaussianBandit · σ2) id).charTime μ ≤
      ENNReal.ofReal (2 * (2 * σ2 / (μ a - μ b₀) ^ 2 +
        ∑ b ∈ Finset.univ.erase a, 2 * σ2 / (μ a - μ b) ^ 2)) := by
  rw [charTime_baiTask_eq_inv_answerValue _ id ha,
    ← inv_inv (ENNReal.ofReal (2 * _)),
    ← ENNReal.ofReal_inv_of_pos (mul_pos two_pos (sum_div_sq_pos hσ2 hb₀a ha)), ENNReal.inv_le_inv]
  exact le_answerValue_baiTask_gaussianBandit hσ2 hb₀a ha hb₀

omit [DecidableEq α] in
/-- For Gaussian arms with a common variance `σ2 ≠ 0`, a unique best arm `a` of `μ` and another arm
`b₀ ≠ a`, the characteristic time `T*(μ)` is positive: it is at least `H(μ) > 0`. -/
theorem charTime_baiTask_gaussianBandit_ne_zero (hσ2 : σ2 ≠ 0) (hb₀a : b₀ ≠ a)
    (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).charTime μ ≠ 0 := by
  classical
  exact ((ENNReal.ofReal_pos.2 (sum_div_sq_pos hσ2 hb₀a ha)).trans_le
      (le_charTime_baiTask_gaussianBandit hσ2 hb₀a ha)).ne'

end CommonVariance

end LMLExplore.Identification
