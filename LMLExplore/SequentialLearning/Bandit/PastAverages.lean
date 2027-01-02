/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LeanMachineLearning.SequentialLearning.SumRewards
public import LMLExplore.Analysis.Asymptotics.HarmonicWeight
public import LMLExplore.SequentialLearning.Algorithm
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import LMLExplore.Data.ENat.Basic
import LMLExplore.MeasureTheory.Function.ConvergenceInMeasure
import LMLExplore.MeasureTheory.Function.LpSpace.TendstoInMeasure
import LMLExplore.SequentialLearning.Bandit.CentralLimit
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The joint limit of the noise of a bandit run and of the averages of its past

Along a run of any algorithm against the stochastic bandit `ν` with finitely many arms, let `f a` be
a square integrable real function of the feedback of the arm `a`, centered under `ν a`. The noise of
the arm `a` before the round `t` is `M_a(t) = ∑ s < t, 𝟙{A s = a} f a (Y s)`. A sampling rule whose
numbers of plays are the sums over the past rounds `s < t` of proportions computed at the empirical
means of round `s` depends on the feedbacks through the sums `∑ s < t, M_a(s) / s`, and not only
through `M_a(t)`.

If the proportions `N_a(t) / t` converge in probability to constants `w a`, then the noise `M(t)`
and the lag `∑ s < t, M(s) / s - M(t)`, divided by `√t`, converge jointly in distribution. In the
limit the two vectors are independent and have the same law, and their coordinates are independent
centered Gaussian variables of variances `w a Var(f a)` [EVR26, Note 67, proof of Theorem 3].

## Main statements

* `Learning.tendstoInDistribution_inv_sqrt_mul_sumRewards_prodMk_sum_div_sub_bandit`: the joint
  limit.
* `Learning.sum_sumRewards_div_sub_sumRewards`: the lag as a weighted sum of the noises of the
  rounds, for any sequence of rewards.

## Implementation notes

The feedback of the round `r` has the weight `h t r = ∑ s ∈ (r, t), 1 / s` in the sum
`∑ s < t, M(s) / s`: this is `LMLExplore.harmonicWeight`. So the pair of the noise and the lag is a
sum of the noises of the rounds with vector weights, to which the central limit theorem
`Learning.tendstoInDistribution_sum_range_smul_bandit` applies. A linear form with coefficients
`p` on the noise and `q` on the lag of the arm `a` has the weights `p - q + q * h t r`, and the
average over `r < t` of `(p - q + q * h t r) ^ 2 * 𝟙{A r = a}` tends in probability to
`((p - q) ^ 2 + 2 (p - q) q + 2 q ^ 2) w a = (p ^ 2 + q ^ 2) w a`. There is no cross term, which
gives the independence of the two limits, and the coefficients of `p ^ 2` and `q ^ 2` are equal,
which gives the equality of their laws.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PlugInAverage.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms are Gaussian, the proportions
converge almost surely to positive limits, and the coordinate `a` is divided by `√(w a * t)`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset LMLExplore WithLp

open scoped Topology RealInnerProductSpace

namespace Learning

variable {𝓐 𝓨 : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'}

section Weight

variable [DecidableEq 𝓐]

/-- The vector, indexed by two copies of the arms, with the coordinates `p` at the arm `a` of the
first copy and `q` at the arm `a` of the second copy, and zero elsewhere. -/
private noncomputable def armPair (p q : ℝ) (a : 𝓐) : EuclideanSpace ℝ (𝓐 ⊕ 𝓐) :=
  toLp 2 (Sum.elim (Pi.single a p) (Pi.single a q))

private lemma armPair_def (p q : ℝ) (a : 𝓐) :
    armPair p q a = toLp 2 (Sum.elim (Pi.single a p) (Pi.single a q)) := by
  rw [armPair]

private lemma inner_armPair [Fintype 𝓐] (u : EuclideanSpace ℝ (𝓐 ⊕ 𝓐)) (p q : ℝ) (a : 𝓐) :
    ⟪u, armPair p q a⟫ = p * u (.inl a) + q * u (.inr a) := by
  simp [armPair_def, PiLp.inner_apply, Fintype.sum_sum_type, Pi.single_apply]

private lemma norm_armPair_le [Fintype 𝓐] (p q : ℝ) (a : 𝓐) : ‖armPair p q a‖ ≤ |p| + |q| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← real_inner_self_eq_norm_sq, inner_armPair]
  simp only [armPair_def, Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same]
  nlinarith [sq_abs p, sq_abs q, mul_nonneg (abs_nonneg p) (abs_nonneg q)]

/-- The coordinates of a sum of the vectors `armPair (p r) (q r) (b r)` with coefficients that
depend on the arm `b r`. -/
private lemma sum_smul_armPair_apply (s : Finset ℕ) (b : ℕ → 𝓐) (R : 𝓐 → ℕ → ℝ) (c : ℝ)
    (p q : ℕ → ℝ) (a : 𝓐) :
    (∑ r ∈ s, R (b r) r • c • armPair (p r) (q r) (b r)) (.inl a) =
        c * ∑ r ∈ s, p r * (if b r = a then R a r else 0) ∧
      (∑ r ∈ s, R (b r) r • c • armPair (p r) (q r) (b r)) (.inr a) =
        c * ∑ r ∈ s, q r * if b r = a then R a r else 0 := by
  have h (x : ℕ → ℝ) : ∑ r ∈ s, R (b r) r * (c * (Pi.single (b r) (x r) : 𝓐 → ℝ) a) =
      c * ∑ r ∈ s, x r * if b r = a then R a r else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    obtain rfl | ha := eq_or_ne (b r) a
    · rw [Pi.single_eq_same, ite_eq_left rfl]
      ring
    · simp [ha, ha.symm]
  simp only [← h, armPair_def, ofLp_sum, ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Sum.elim_inl, Sum.elim_inr, and_self]

/-- The bound `(3 + log t) / √t` on the weights of the noise and of the lag tends to `0`. -/
private lemma tendsto_inv_sqrt_mul_add_log :
    Tendsto (fun t : ℕ ↦ (√(t : ℝ))⁻¹ * (3 + Real.log t)) atTop (𝓝 0) := by
  simpa only [div_eq_inv_mul] using
    ((Real.isLittleO_const_sqrt_natCast 3).add
      Real.isLittleO_log_natCast_sqrt_natCast).tendsto_div_nhds_zero

/-- The weight of the round `r` in the noise and in the lag before the round `t`, divided by `√t`,
is at most `(3 + log t) / √t` in norm. -/
private lemma norm_smul_armPair_le [Fintype 𝓐] (t r : ℕ) (a : 𝓐) :
    ‖(√(t : ℝ))⁻¹ • armPair 1 (harmonicWeight t r - 1) a‖ ≤ (√(t : ℝ))⁻¹ * (3 + Real.log t) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_armPair_le _ _ _).trans ?_
  have h1 := harmonicWeight_nonneg t r
  have h2 := harmonicWeight_le_one_add_log t r
  have h3 : |harmonicWeight t r - 1| ≤ harmonicWeight t r + 1 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_one]
  linarith

/-- Let `S s` be the sum of the rewards of the arm `a` before the round `s`. The difference
`∑ s < t, S s / s - S t` is the sum of the rewards of the arm `a` before the round `t`, with the
weights `h t r - 1`, where `h t r = ∑ s ∈ (r, t), 1 / s` is the harmonic weight. -/
lemma sum_sumRewards_div_sub_sumRewards {A : ℕ → Ω → 𝓐} {R : ℕ → Ω → ℝ} (a : 𝓐) (t : ℕ)
    (ω : Ω) : ∑ s ∈ range t, sumRewards A R a s ω / s - sumRewards A R a t ω =
      ∑ r ∈ range t, (harmonicWeight t r - 1) * if A r ω = a then R r ω else 0 := by
  have h := sum_harmonicWeight_smul (fun r ↦ if A r ω = a then R r ω else 0) t
  simp only [smul_eq_mul] at h
  simp_rw [sub_mul, one_mul, sum_sub_distrib, h, sumRewards, div_eq_inv_mul]

end Weight

section Joint

variable [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐] [IsProbabilityMeasure P]
  [IsProbabilityMeasure P'] {ν : Kernel 𝓐 𝓨} [IsMarkovKernel ν] {alg : Algorithm Unit 𝓐 𝓨}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- If the proportion of the rounds at which the arm `a` is played converges in probability to `w`,
the average over `r < t` of `(p + q * h t r) ^ 2 * 𝟙{A r = a}`, where `h` is the harmonic weight,
converges in probability to `(p ^ 2 + 2 p q + 2 q ^ 2) w`. -/
private lemma tendstoInMeasure_average_harmonicWeight_pullCount (hA : ∀ t, Measurable (A t))
    {a : 𝓐} {w : ℝ}
    (hw : TendstoInMeasure P (fun (t : ℕ) ω ↦ (pullCount A a t ω : ℝ) / t) atTop fun _ ↦ w)
    (p q : ℝ) :
    TendstoInMeasure P (fun (t : ℕ) ω ↦ (t : ℝ)⁻¹ * ∑ r ∈ range t,
      (p + q * harmonicWeight t r) ^ 2 * if A r ω = a then 1 else 0) atTop
      fun _ ↦ (p ^ 2 + 2 * p * q + 2 * q ^ 2) * w := by
  refine TendstoInMeasure.average_sq_add_mul_harmonicWeight_smul (C := 1)
    (x := fun r ω ↦ if A r ω = a then 1 else 0) ?_ (fun r ↦ ?_)
    (fun r ↦ .of_forall fun ω ↦ ?_) p q
  · refine hw.congr_left fun t ↦ .of_forall fun ω ↦ ?_
    simp [pullCount_eq_sum, div_eq_inv_mul]
  · exact (Measurable.ite (hA r (measurableSet_singleton a)) measurable_const
      measurable_const).aestronglyMeasurable
  · split_ifs <;> simp

/-- Let the proportions of the rounds at which the arms are played converge in probability to `w`.
For a vector `u` with coordinates `u₁` and `u₂` on the two copies of the arms, and numbers `g a`,
the sum over the rounds `r < t` of the squares of the inner products of `u` with the weights of the
noise and of the lag, divided by `√t`, times `g (A r)`, converges in probability to
`∑ a, (u₁ a ^ 2 + u₂ a ^ 2) * (w a * g a)`. -/
private lemma tendsto_measure_le_abs_sum_inner_sq_mul_sub [Fintype 𝓐]
    (hA : ∀ t, Measurable (A t)) {w : 𝓐 → ℝ}
    (hw : ∀ a, TendstoInMeasure P (fun (t : ℕ) ω ↦ (pullCount A a t ω : ℝ) / t) atTop fun _ ↦ w a)
    (g : 𝓐 → ℝ) (u : EuclideanSpace ℝ (𝓐 ⊕ 𝓐)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ ↦ P {ω | δ ≤ |∑ r ∈ range t,
      ⟪u, (√(t : ℝ))⁻¹ • armPair 1 (harmonicWeight t r - 1) (A r ω)⟫ ^ 2 * g (A r ω) -
        ∑ a, (u (.inl a) ^ 2 + u (.inr a) ^ 2) * (w a * g a)|}) atTop (𝓝 0) := by
  have h1 (t : ℕ) (ω : Ω) : ∑ a, ((t : ℝ)⁻¹ * ∑ r ∈ range t, (u (.inl a) - u (.inr a) +
      u (.inr a) * harmonicWeight t r) ^ 2 * if A r ω = a then 1 else 0) * g a = ∑ r ∈ range t,
        ⟪u, (√(t : ℝ))⁻¹ • armPair 1 (harmonicWeight t r - 1) (A r ω)⟫ ^ 2 * g (A r ω) := by
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_eq_single (A r ω) (fun a _ ha ↦ by simp [ha.symm]) (by simp), inner_smul_right,
      inner_armPair, mul_pow, inv_pow]
    rw [Real.sq_sqrt (by positivity), ite_eq_left rfl]
    ring
  have h2 : ∑ a, ((u (.inl a) - u (.inr a)) ^ 2 + 2 * (u (.inl a) - u (.inr a)) * u (.inr a) +
      2 * u (.inr a) ^ 2) * w a * g a = ∑ a, (u (.inl a) ^ 2 + u (.inr a) ^ 2) * (w a * g a) :=
    sum_congr rfl fun a _ ↦ by ring
  simpa only [Real.dist_eq, h1, h2] using tendsto_measure_le_dist_comp_pi (P := fun _ ↦ P)
    (fun a ↦ tendstoInMeasure_iff_dist.1 (tendstoInMeasure_average_harmonicWeight_pullCount hA
      (hw a) (u (.inl a) - u (.inr a)) (u (.inr a))))
    (by fun_prop : Continuous fun x : 𝓐 → ℝ ↦ ∑ a, x a * g a).continuousAt hδ

/-- **The joint limit of the noise and of the averages of its past.** Along a run of an algorithm
against the stochastic bandit `ν` with finitely many arms, let `f a` be a measurable real function,
square integrable and centered under `ν a` for every arm `a`, and let
`M_a(t) = ∑ s < t, 𝟙{A s = a} f a (Y s)` be the noise of the arm `a` before the round `t`. If the
proportions `N_a(t) / t` converge in probability to constants `w a`, then the pair of the vectors
`M(t) / √t` and `(∑ s < t, M(s) / s - M(t)) / √t` converges in distribution to a pair of independent
vectors with the same law, the product of the centered Gaussian laws of variances `w a Var(f a)`.
Here `Z` is any random pair with this law. -/
theorem tendstoInDistribution_inv_sqrt_mul_sumRewards_prodMk_sum_div_sub_bandit [Fintype 𝓐]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {f : 𝓐 → 𝓨 → ℝ}
    (hf : ∀ a, Measurable (f a)) (hf2 : ∀ a, MemLp (f a) 2 (ν a)) (h0 : ∀ a, ∫ y, f a y ∂(ν a) = 0)
    {w : 𝓐 → ℝ} (hw : ∀ a, TendstoInMeasure P
      (fun (t : ℕ) ω ↦ (pullCount A a t ω : ℝ) / t) atTop fun _ ↦ w a)
    {Z : Ω' → (𝓐 → ℝ) × (𝓐 → ℝ)}
    (hZ : HasLaw Z ((Measure.pi fun a ↦ gaussianReal 0 (w a * Var[f a; ν a]).toNNReal).prod
      (Measure.pi fun a ↦ gaussianReal 0 (w a * Var[f a; ν a]).toNNReal)) P') :
    TendstoInDistribution (fun (t : ℕ) ω ↦
      (fun a ↦ (√t)⁻¹ * sumRewards A (fun s ω ↦ f a (Y s ω)) a t ω,
        fun a ↦ (√t)⁻¹ * (∑ s ∈ range t, sumRewards A (fun s ω ↦ f a (Y s ω)) a s ω / s -
          sumRewards A (fun s ω ↦ f a (Y s ω)) a t ω))) atTop Z (fun _ ↦ P) P' := by
  -- the limit, as a Gaussian vector of a Euclidean space
  set v : 𝓐 ⊕ 𝓐 → NNReal := Sum.elim (fun a ↦ (w a * Var[f a; ν a]).toNNReal)
    fun a ↦ (w a * Var[f a; ν a]).toNNReal with hv
  have hZ' : HasLaw (fun ω ↦ toLp 2 ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).symm (Z ω)))
      (multivariateGaussian 0 (Matrix.diagonal fun i ↦ (v i : ℝ))) P' := by
    rw [TauCeti.Probability.multivariateGaussian_diagonal_eq_map_pi]
    exact HasLaw.fun_comp ⟨by fun_prop, rfl⟩
      ((measurePreserving_sumPiEquivProdPi_symm fun i ↦ gaussianReal 0 (v i)).fun_comp_hasLaw hZ)
  -- the weighted noise
  let θ (t r : ℕ) (ω : Ω) : EuclideanSpace ℝ (𝓐 ⊕ 𝓐) :=
    (√(t : ℝ))⁻¹ • armPair 1 (harmonicWeight t r - 1) (A r ω)
  have hlim := tendstoInDistribution_sum_range_smul_bandit (fun _ ↦ h)
    (τ := fun t _ ↦ (t : WithTop ℕ)) (fun t ↦ isStoppingTime_const _ _) (by simp) (θ := θ)
    (fun t r ↦ ?_) (fun ε hε ↦ ?_) (f := fun p ↦ f p.1 p.2) ?_ hf2 h0
    hZ'.hasGaussianLaw (hZ'.integral_eq.trans integral_id_multivariateGaussian) fun u δ hδ ↦ ?_
  · -- the coordinates of the weighted noise
    convert! hlim.continuous_comp (g := fun x : EuclideanSpace ℝ (𝓐 ⊕ 𝓐) ↦
      (fun a ↦ x (.inl a), fun a ↦ x (.inr a))) (by fun_prop) using 1
    ext t ω a
    all_goals
      have hθ := sum_smul_armPair_apply (range t) (A · ω) (fun a r ↦ f a (Y r ω)) (√t)⁻¹
        (fun _ ↦ 1) (fun r ↦ harmonicWeight t r - 1) a
      simp only [one_mul] at hθ
    · simp only [Function.comp_apply, ENat.toNat_withTop_natCast, θ, hθ.1, sumRewards]
    · simp only [Function.comp_apply, ENat.toNat_withTop_natCast, θ, hθ.2,
        sum_sumRewards_div_sub_sumRewards]
  · exact (measurable_of_finite fun a ↦ (√(t : ℝ))⁻¹ • armPair 1 (harmonicWeight t r - 1) a).comp
      (h.adapted_action_filtrationAction r)
  · -- the weights are small
    exact tendsto_measure_exists_lt_le_norm_of_norm_le tendsto_inv_sqrt_mul_add_log
      (.of_forall fun t ↦ .of_forall fun ω r _ ↦ norm_smul_armPair_le t r _) hε
  · exact measurable_from_prod_countable_right hf
  · -- the variances
    have hvar : Var[fun ω ↦ ⟪u, toLp 2 ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).symm (Z ω))⟫;
        P'] = ∑ a, (u (.inl a) ^ 2 + u (.inr a) ^ 2) * (w a * Var[f a; ν a]) := by
      have hS : (Matrix.diagonal fun i ↦ (v i : ℝ)).PosSemidef := .diagonal fun i ↦ (v i).coe_nonneg
      rw [(hZ'.inner_multivariateGaussian hS u).variance_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ (by simpa using hS.dotProduct_mulVec_nonneg u)]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      have hwa : 0 ≤ w a := isClosed_Ici.mem_of_tendsto_measure_le_dist (P := fun _ ↦ P)
        (X := fun (t : ℕ) ω ↦ (pullCount A a t ω : ℝ) / t)
        (.of_forall fun t ↦ .of_forall fun ω ↦ Set.mem_Ici.2 (by positivity))
        (tendstoInMeasure_iff_dist.1 (hw a))
      rw [hv, Sum.elim_inl, Sum.elim_inr,
        Real.coe_toNNReal _ (mul_nonneg hwa (variance_nonneg _ _))]
      ring
    rw [hvar]
    exact tendsto_measure_le_abs_sum_inner_sq_mul_sub h.measurable_action hw
      (fun a ↦ Var[f a; ν a]) u hδ

end Joint

end Learning
