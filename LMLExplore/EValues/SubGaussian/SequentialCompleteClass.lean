/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.FinitaryEnvelope
public import LMLExplore.EValues.SubGaussian.Null
public import LMLExplore.EValues.SubPsi
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import LMLExplore.EValues.ConstraintNull.SubPsi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Domination of e-processes for the one-sided conditionally sub-Gaussian null by predictable
products of mixtures of exponentials

The one-sided conditionally `1`-sub-Gaussian null on `ℕ → ℝ` is the set of probability measures
under which, for every `k` and every `l ≥ 0`,
`E[exp (l X_k - l ^ 2 / 2) | X_0, …, X_{k - 1}] ≤ 1`, stated through set integrals over the sets
measurable for the observations before `k` (time `k` of `MeasureTheory.Filtration.piLT`). It is
the null of conditional bets
`condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k) Filtration.piLT` of the
sub-ψ bets `exp (l x - l ^ 2 / 2)`, `l ≥ 0`, for the coordinates (`LMLExplore.EValues.SubPsi`),
and the sequential null of infinitely many conditional constraints `exp (l x - l ^ 2 / 2) - 1`,
`l ≥ 0`: the sequential null of the one-sided `1`-sub-Gaussian null
`ProbabilityTheory.oneSidedSubgaussianNull 1`
(`ProbabilityTheory.sequentialNull_oneSidedSubgaussianNull_eq_condEVarNull`).

Every e-process for this null and the filtration `Filtration.piLT`, at whose time `n` the `n`
observations `ω_0, …, ω_{n - 1}` have been made, is dominated, at every time `n` and on every path
`ω`, by a product `∏ k < n, ∫ exp (l ω_k - l ^ 2 / 2) ∂π_k(l)` of mixtures of the
exponentials, whose mixing measures `π k` on `[0, ∞)` have mass at most `1` and depend only on the
observations before `k` [EVR26, Note 12, Theorem 4]. This is the sequential form of the
domination of e-variables for the one-sided sub-Gaussian null by mixtures of exponentials
[LRR26, Theorem 4.3], for the question of [Cle26b] and [LRR26, §10] on sequential complete
classes for infinitely many constraints. No measurability of the mixing measures in the past
observations is asserted, so the dominating product need not be a measurable process.

The domination holds for every process that only depends at time `n` on the observations before
`n`, with no measurability, whose mean at every bounded stopping time is at most `1` under every
finitely supported member of the null.

## Main statements

* `ProbabilityTheory.exists_le_lintegral_exp_of_forall_lintegral_le_one`: one step, the
  domination of every function whose mean is at most `1` under the finitely supported members of
  `oneSidedSubgaussianNull 1` by a mixture of exponentials [LRR26, Theorem 4.3].
* `ProbabilityTheory.exists_le_prod_lintegral_exp_of_forall_lintegral_le_one`: the domination of
  every process that is valid at bounded stopping times under the finitely supported members of
  the null.
* `ProbabilityTheory.IsEProcess.exists_le_prod_lintegral_exp`: the domination of every e-process
  for the null.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/SubGaussianCompleteClass.lean` and
`EValuesResearch/Results/SubGaussianCompleteClassAux.lean` (commit `dd4072f`) in the paper
project `RemyDegenne/evalues_research`, which formalizes [EVR26, Note 12, Theorem 4].

*One step.* The one-sided `1`-sub-Gaussian null is the sub-ψ null of `ψ t = t ^ 2 / 2` on
`[0, ∞)` (`ProbabilityTheory.oneSidedSubgaussianNull_eq_polarNull_inter`), whose complete class
(`ProbabilityTheory.exists_le_lintegral_subPsiExp_of_forall_lintegral_le_one`, in
`LMLExplore.EValues.ConstraintNull.SubPsi`) dominates a function `f : ℝ → ℝ≥0∞` whose mean is at
most `1` under every finitely supported member of the null by a mixture of the exponentials
against a probability measure on `[0, ⊤]`. Every point is in the domain of the convex conjugate
of `ψ`, and the extended exponential at `⊤` is at most `1`, the exponential at `0`: pushing the
mixing measure to `ℝ≥0` by `l ↦ max l 0`, which sends `⊤` to `0`, gives a mixing measure on
`[0, ∞)` of mass at most `1`.

*Induction.* The passage from one step to a sequence of observations is the general theorem
`ProbabilityTheory.exists_le_prod_of_forall_lintegral_le_one`
(`LMLExplore.EValues.EProcess.FinitaryEnvelope`), for the family of the mixtures of exponentials
indexed by the mixing measures of mass at most `1`. It uses the validity of the process under the
laws of finite trees of finitely supported one-sided sub-Gaussian laws, continued here by zeros so
that they are carried by finitely many paths.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
* [LRR26] M. Larsson, A. Ramdas and J. Ruf, *Testing hypotheses generated by constraints*, Math.
  Oper. Res. (2026), arXiv:2504.02974v5.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### One-step domination by a mixture of exponentials -/

/-- For `ψ t = t ^ 2 / 2` on `[0, ∞)`, the exponents `t y - ψ t` are bounded above, by `y ^ 2 / 2`:
every point is in the domain of the convex conjugate of `ψ`. -/
private lemma bddAbove_mul_sub_sq_div_two (y : ℝ) :
    BddAbove ((fun t ↦ t * y - t ^ 2 / 2) '' Ici 0) :=
  ⟨y ^ 2 / 2, by
    rintro _ ⟨t, -, rfl⟩
    nlinarith [sq_nonneg (t - y)]⟩

/-- **One-step domination** for the one-sided `1`-sub-Gaussian null: a function `f : ℝ → ℝ≥0∞`,
measurable or not, whose mean is at most `1` under every finitely supported member of
`oneSidedSubgaussianNull 1` is dominated at every point `x` by a mixture
`∫ exp (l x - l ^ 2 / 2) ∂π(l)` of the exponentials, for a mixing measure `π` on `[0, ∞)` of mass
at most `1`. This is the one-sided `1`-sub-Gaussian case of [LRR26, Theorem 4.3], with validity
required only under the finitely supported laws. -/
theorem exists_le_lintegral_exp_of_forall_lintegral_le_one {f : ℝ → ℝ≥0∞}
    (hf : ∀ μ ∈ oneSidedSubgaussianNull 1, (∃ S : Finset ℝ, μ (↑S)ᶜ = 0) → ∫⁻ x, f x ∂μ ≤ 1) :
    ∃ π : Measure ℝ≥0, π univ ≤ 1 ∧ ∀ x, f x ≤
      ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * x - (l : ℝ) ^ 2 / 2)) ∂π := by
  -- the complete class of the sub-ψ null of `ψ t = t ^ 2 / 2` on `[0, ∞)`, which is the
  -- one-sided `1`-sub-Gaussian null
  have hψ : ConvexOn ℝ (Ici 0) fun t : ℝ ↦ t ^ 2 / 2 := by
    simpa [div_eq_inv_mul] using (convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hψc : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2) (Ici 0) := by fun_prop
  obtain ⟨π, hπ, hπΛ, hfπ⟩ := exists_le_lintegral_subPsiExp_of_forall_lintegral_le_one hψ hψc
    self_mem_Ici subset_rfl (by norm_num) (fun t _ ↦ by positivity) fun μ hμ ↦
      hf μ (by simpa [oneSidedSubgaussianNull_eq_polarNull_inter] using hμ)
  -- the mixing measure on `[0, ⊤]`, pushed to `ℝ≥0` by `l ↦ max l 0`, which sends `⊤` to `0`
  set g : EReal → ℝ≥0 := fun l ↦ l.toReal.toNNReal
  have hg : Measurable g := measurable_real_toNNReal.comp measurable_ereal_toReal
  refine ⟨π.map g, ?_, fun x ↦ ?_⟩
  · rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ]
    exact prob_le_one
  rw [lintegral_map (by fun_prop) hg]
  refine (hfπ x (bddAbove_mul_sub_sq_div_two x)).trans (lintegral_mono_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hπΛ] with l hl
  rw [notMem_compl_iff] at hl
  have hl0 : (0 : EReal) ≤ l := by
    rw [EReal.image_coe_Ici, closure_Ico (EReal.coe_ne_top 0)] at hl
    simpa using hl.1
  rcases eq_or_ne l ⊤ with rfl | hltop
  · -- at `⊤`, the exponentials at large parameters are at most `1`
    have hle : subPsiExp (fun t ↦ t ^ 2 / 2) (Ici 0) ⊤ x ≤ 1 :=
      subPsiExp_le_of_forall_gt hψ hψc self_mem_Ici subset_rfl hl (EReal.coe_lt_top (2 * |x|))
        fun t ht hxt ↦ ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by
          nlinarith [mul_nonneg (mem_Ici.1 ht) (by linarith [le_abs_self x] : 0 ≤ t / 2 - x)]))
    simpa [g] using hle
  · lift l to ℝ using ⟨hltop, ne_bot_of_le_ne_bot EReal.zero_ne_bot hl0⟩
    rw [EReal.coe_nonneg] at hl0
    rw [subPsiExp_coe hψc hl0]
    simp [g, Real.coe_toNNReal _ hl0]

/-! ### Domination of e-processes -/

/-- A mixture of the exponentials with a mixing measure of mass at most `1` is finite. -/
private lemma lintegral_exp_ne_top {π : Measure ℝ≥0} (hπ : π univ ≤ 1) (y : ℝ) :
    ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * y - (l : ℝ) ^ 2 / 2)) ∂π ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (Real.exp (y ^ 2 / 2)) ∂π) ?_
    (lintegral_mono fun l ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hπ)
  · nlinarith [sq_nonneg ((l : ℝ) - y)]

/-- **Domination by predictable products of mixtures** [EVR26, Note 12, Theorem 4]. Let `E` be a
process on `ℕ → ℝ` that only depends at time `n` on the `n` observations before `n`, with no
measurability, and whose mean at every bounded stopping time of `Filtration.piLT` is at most `1`
under every finitely supported member of the one-sided conditionally `1`-sub-Gaussian null. Then
`E` is dominated, at every time `n` and on every path `ω`, by
`∏ k < n, ∫ exp (l ω_k - l ^ 2 / 2) ∂π_k(l)`, for mixing measures `π k ω` on `[0, ∞)` of mass at
most `1` that depend only on the observations before `k`. No measurability of `π k` in the past
observations is asserted. -/
theorem exists_le_prod_lintegral_exp_of_forall_lintegral_le_one {E : ℕ → (ℕ → ℝ) → ℝ≥0∞}
    (hadapt : ∀ n, DependsOn (E n) (Iio n))
    (hE : ∀ Q ∈ condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k)
        Filtration.piLT, (∃ T : Finset (ℕ → ℝ), Q (↑T)ᶜ = 0) →
      ∀ τ : (ℕ → ℝ) → WithTop ℕ, IsStoppingTime Filtration.piLT τ →
        ∀ N : ℕ, (∀ ω, τ ω ≤ N) → ∫⁻ ω, stoppedValue E τ ω ∂Q ≤ 1) :
    ∃ π : ℕ → (ℕ → ℝ) → Measure ℝ≥0, (∀ n ω, π n ω univ ≤ 1) ∧
      (∀ n, DependsOn (π n) (Iio n)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n,
        ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * ω k - (l : ℝ) ^ 2 / 2)) ∂π k ω := by
  -- the one-step domination, with finitely supported laws written as sums of Dirac masses
  have hF (f : ℝ → ℝ≥0∞) (hf : ∀ (s : Finset ℝ) (p : ℝ → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ oneSidedSubgaussianNull 1 → ∑ y ∈ s, p y * f y ≤ 1) :
      ∃ π : {π : Measure ℝ≥0 // π univ ≤ 1},
        f ≤ fun x ↦ ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * x - (l : ℝ) ^ 2 / 2)) ∂π.val := by
    obtain ⟨π, hπ1, hπ⟩ := exists_le_lintegral_exp_of_forall_lintegral_le_one (f := f)
      fun μ hμ ⟨S, hS⟩ ↦ by
        rw [lintegral_eq_sum_of_measure_compl_eq_zero hS]
        simp_rw [mul_comm (f _)]
        refine hf S (fun y ↦ μ {y}) ?_
        rwa [← Measure.ae_mem_finset_iff.1 (mem_ae_iff.2 hS)]
    exact ⟨⟨π, hπ1⟩, hπ⟩
  obtain ⟨π, hπ, hle⟩ := exists_le_prod_of_forall_lintegral_le_one (ν := Measure.dirac 0)
    (fun π ↦ lintegral_exp_ne_top π.property) hF hadapt fun ω Q hQ τ hτ N hτN ↦ by
      -- the trees are continued by zeros, so that they are carried by finitely many paths
      refine hE Q ?_ hQ.exists_measure_compl_finset_eq_zero τ hτ N hτN
      have hmem := hQ.mem_sequentialNull
        (fun _ ↦ isProbabilityMeasure_of_mem_oneSidedSubgaussianNull)
        (subgaussianNull_subset_oneSidedSubgaussianNull 1 (dirac_zero_mem_subgaussianNull 1))
      simpa [sequentialNull_oneSidedSubgaussianNull_eq_condEVarNull 1 measurable_pi_apply]
        using hmem
  exact ⟨fun n ω ↦ (π n ω).val, fun n ω ↦ (π n ω).property,
    fun n ω ω' h ↦ congrArg Subtype.val (hπ n h), hle⟩

/-- **Domination of e-processes by predictable products of mixtures** [EVR26, Note 12,
Theorem 4]. Every e-process for the one-sided conditionally `1`-sub-Gaussian null and the
filtration `Filtration.piLT` is dominated, at every time `n` and on every path `ω`, by
`∏ k < n, ∫ exp (l ω_k - l ^ 2 / 2) ∂π_k(l)`, for mixing measures `π k ω` on `[0, ∞)` of mass at
most `1` that depend only on the observations before `k`. -/
theorem IsEProcess.exists_le_prod_lintegral_exp {E : ℕ → (ℕ → ℝ) → ℝ≥0∞}
    (hE : IsEProcess E Filtration.piLT
      (condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k) Filtration.piLT)) :
    ∃ π : ℕ → (ℕ → ℝ) → Measure ℝ≥0, (∀ n ω, π n ω univ ≤ 1) ∧
      (∀ n, DependsOn (π n) (Iio n)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n,
        ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * ω k - (l : ℝ) ^ 2 / 2)) ∂π k ω :=
  exists_le_prod_lintegral_exp_of_forall_lintegral_le_one (fun n ↦ (hE.adapted n).dependsOn_of_piLT)
    fun _ hQ _ _ hτ _ hτN ↦ (hE.isEVar_stoppedValue_of_le hτ hτN).lintegral_le_one hQ

end ProbabilityTheory
