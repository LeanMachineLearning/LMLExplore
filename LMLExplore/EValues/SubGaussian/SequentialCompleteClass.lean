/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Basic
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.SubGaussian.Null
public import LMLExplore.EValues.SubPsi
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import LMLExplore.EValues.ConstraintNull.SubPsi
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Function.FactorsThrough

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

The statements, and the proofs of the induction, are adapted from
`EValuesResearch/Results/SubGaussianCompleteClass.lean` and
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
`[0, ∞)` of mass at most `1`. Every point is charged by a finitely supported member of the null
(`ProbabilityTheory.exists_mem_polarNull_subPsiBets_measure_singleton_pos`).

*Induction.* The envelope after a history of length `k` is the largest mean of the process at a
bounded stopping time, under a finitely supported member of the null continuing that history.
At the root it is at most `1`. Grafting finitely many continuations shows that its mean after
one more observation, under every finitely supported law of the one-step null, is at most its
current value. The one-step domination applied to the ratio of two consecutive envelopes gives
the mixing measure of the next round, chosen by the axiom of choice for every history.

*Clock.* The induction is run for the filtration `Filtration.piLE`, where `n + 1` observations
have been made at a time `n`, and transported to `Filtration.piLT` by the shift
`fun n ↦ E (n + 1)`. At the time `0` nothing has been observed, so `E 0` is a constant, at most
`1` under the Dirac mass at the zero path, a member of the null.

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

/-! ### The tree envelope -/

/-- A law on paths after a history `ω` of length `k`: it agrees almost surely with `ω` on the
first `k` coordinates and satisfies the conditional one-sided sub-Gaussian constraint at every
time `n ≥ k`. -/
private structure IsTreeLaw (k : ℕ) (ω : ℕ → ℝ) (Q : Measure (ℕ → ℝ)) : Prop where
  /-- The law is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure Q
  /-- The law agrees almost surely with `ω` on the first `k` coordinates. -/
  ae_prefix : ∀ᵐ ω' ∂Q, ∀ i < k, ω' i = ω i
  /-- The conditional one-sided sub-Gaussian constraint at every time `n ≥ k`. -/
  constraint : ∀ n, k ≤ n → ∀ l : ℝ, 0 ≤ l → ∀ s : Set (ℕ → ℝ),
    MeasurableSet[Filtration.piLT n] s →
    ∫⁻ ω' in s, ENNReal.ofReal (Real.exp (l * ω' n - l ^ 2 / 2)) ∂Q ≤ Q s

/-- A strategy after a history `ω` of length `k`: a finitely supported law after `ω` and a bounded
stopping time that does not stop before time `k - 1`. -/
private structure IsStrategy (k : ℕ) (ω : ℕ → ℝ) (p : Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ)) :
    Prop where
  /-- The law is a law after `ω`. -/
  isTreeLaw : IsTreeLaw k ω p.1
  /-- The time is a stopping time. -/
  isStoppingTime :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) (fun ω' ↦ (p.2 ω' : WithTop ℕ))
  /-- The time does not stop before time `k - 1`. -/
  le_time : ∀ ω', k - 1 ≤ p.2 ω'
  /-- The law is carried by a finite set. -/
  exists_finset : ∃ T : Finset (ℕ → ℝ), p.1 (↑T)ᶜ = 0
  /-- The time is bounded. -/
  bddAbove : ∃ N, ∀ ω', p.2 ω' ≤ N

/-- A strategy after `ω` is a strategy after every history with the same first `k`
coordinates. -/
private lemma IsStrategy.of_prefix {k : ℕ} {ω ω' : ℕ → ℝ} (h : ∀ i < k, ω i = ω' i)
    {p : Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ)} (hp : IsStrategy k ω p) : IsStrategy k ω' p :=
  { hp with isTreeLaw := { hp.isTreeLaw with
      ae_prefix := hp.isTreeLaw.ae_prefix.mono fun _ h' i hi ↦ (h' i hi).trans (h i hi) } }

/-- The envelope of a process `E` after a history `ω` of length `k`: the best mean of `E` at a
bounded stopping time under a finitely supported member of the null continuing that history. -/
private noncomputable def envelope (E : ℕ → (ℕ → ℝ) → ℝ≥0∞) (k : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ (p) (_ : IsStrategy k ω p), ∫⁻ ω', E (p.2 ω') ω' ∂p.1

/-- The mean of `E` under a strategy is at most the envelope. -/
private lemma lintegral_le_envelope (E : ℕ → (ℕ → ℝ) → ℝ≥0∞) {k : ℕ} {ω : ℕ → ℝ}
    {p : Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ)} (hp : IsStrategy k ω p) :
    ∫⁻ ω', E (p.2 ω') ω' ∂p.1 ≤ envelope E k ω :=
  le_iSup₂ (f := fun p (_ : IsStrategy k ω p) ↦ ∫⁻ ω', E (p.2 ω') ω' ∂p.1) p hp

/-- The envelope after a history only depends on its first `k` coordinates. -/
private lemma envelope_congr (E : ℕ → (ℕ → ℝ) → ℝ≥0∞) {k : ℕ} {ω ω' : ℕ → ℝ}
    (h : ∀ i < k, ω i = ω' i) : envelope E k ω = envelope E k ω' := by
  have : ∀ p, IsStrategy k ω p ↔ IsStrategy k ω' p := fun _ ↦
    ⟨IsStrategy.of_prefix h, IsStrategy.of_prefix fun i hi ↦ (h i hi).symm⟩
  simp only [envelope, this]

/-- The path `ω` continued by zeros after time `k`. -/
private def extendZero (k : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ := fun i ↦ if i ≤ k then ω i else 0

/-- The Dirac mass at a path that vanishes at time `n` satisfies the constraint at time `n`. -/
private lemma setLIntegral_exp_dirac_le {ω : ℕ → ℝ} {n : ℕ} (hn : ω n = 0) (l : ℝ)
    (s : Set (ℕ → ℝ)) :
    ∫⁻ ω' in s, ENNReal.ofReal (Real.exp (l * ω' n - l ^ 2 / 2)) ∂Measure.dirac ω ≤
      Measure.dirac ω s := by
  have hle : ∀ᵐ ω' ∂(Measure.dirac ω).restrict s,
      ENNReal.ofReal (Real.exp (l * ω' n - l ^ 2 / 2)) ≤ 1 := by
    refine ae_restrict_of_ae ?_
    rw [ae_dirac_eq]
    simp only [Filter.eventually_pure, hn, mul_zero, zero_sub]
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l]))
  calc ∫⁻ ω' in s, ENNReal.ofReal (Real.exp (l * ω' n - l ^ 2 / 2)) ∂Measure.dirac ω
      ≤ ∫⁻ _ in s, 1 ∂Measure.dirac ω := lintegral_mono_ae hle
    _ = Measure.dirac ω s := by simp

/-- Stopping at once under the Dirac mass at the history continued by zeros is a strategy. -/
private lemma isStrategy_dirac_extendZero (k : ℕ) (ω : ℕ → ℝ) :
    IsStrategy (k + 1) ω (Measure.dirac (extendZero k ω), fun _ ↦ k) := by
  refine ⟨⟨inferInstance, ?_, fun n hn l _ s _ ↦ ?_⟩, isStoppingTime_const _ _, fun _ ↦ by simp,
    ⟨{extendZero k ω}, by simp⟩, ⟨k, fun _ ↦ le_rfl⟩⟩
  · rw [ae_dirac_eq, Filter.eventually_pure]
    intro i hi
    simp [extendZero, Nat.lt_succ_iff.1 hi]
  · exact setLIntegral_exp_dirac_le (by simp [extendZero, show ¬ n ≤ k by omega]) l s

/-- The envelope after `k + 1` observations dominates a process that only depends at time `k` on
the coordinates up to `k`. -/
private lemma le_envelope_succ {E : ℕ → (ℕ → ℝ) → ℝ≥0∞} (hE : ∀ n, DependsOn (E n) (Iic n))
    (k : ℕ) (ω : ℕ → ℝ) : E k ω ≤ envelope E (k + 1) ω := by
  refine le_trans (le_of_eq ?_) (lintegral_le_envelope E (isStrategy_dirac_extendZero k ω))
  simp only [lintegral_dirac]
  exact hE k fun i hi ↦ by simp [extendZero, Set.mem_Iic.1 hi]

/-- Under a strategy after `update ω k y`, the coordinate `k` is almost surely `y`. -/
private lemma ae_coord_eq_of_isStrategy {k : ℕ} {ω : ℕ → ℝ} {y : ℝ}
    {p : Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ)}
    (hp : IsStrategy (k + 1) (Function.update ω k y) p) : ∀ᵐ ω' ∂p.1, ω' k = y :=
  hp.isTreeLaw.ae_prefix.mono fun ω' h ↦ by rw [h k (Nat.lt_succ_self k), Function.update_self]

/-- The grafted stopping time: on the paths whose coordinate `k` is a point `y ∈ S`, the stopping
time `τ y`, and `k` elsewhere. -/
private noncomputable def graftTime (k : ℕ) (S : Finset ℝ) (τ : ℝ → (ℕ → ℝ) → ℕ)
    (ω' : ℕ → ℝ) : ℕ :=
  if ω' k ∈ S then τ (ω' k) ω' else k

/-- The grafted time is a stopping time. -/
private lemma isStoppingTime_graftTime {k : ℕ} {S : Finset ℝ} {τ : ℝ → (ℕ → ℝ) → ℕ}
    (hτ : ∀ y, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ))
      (fun ω' ↦ (τ y ω' : WithTop ℕ)))
    (hτk : ∀ y ω', k ≤ τ y ω') :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ))
      (fun ω' ↦ (graftTime k S τ ω' : WithTop ℕ)) := by
  intro m
  simp only [Nat.cast_withTop, WithTop.coe_le_coe]
  by_cases hm : k ≤ m
  · have heq : {ω' : ℕ → ℝ | graftTime k S τ ω' ≤ m} =
        (⋃ y ∈ S, {ω' : ℕ → ℝ | ω' k = y} ∩ {ω' | τ y ω' ≤ m}) ∪ {ω' | ω' k ∉ S} := by
      ext ω'
      simp only [graftTime, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        exists_prop]
      by_cases h : ω' k ∈ S
      · simp only [h, ↓reduceIte, not_true_eq_false, or_false]
        exact ⟨fun h' ↦ ⟨_, h, rfl, h'⟩, fun ⟨y, _, hy, h'⟩ ↦ hy ▸ h'⟩
      · simp only [h, ↓reduceIte, hm, not_false_eq_true, or_true]
    rw [heq]
    have hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) m]
        (⋃ y ∈ S, {ω' : ℕ → ℝ | ω' k = y} ∩ {ω' | τ y ω' ≤ m}) := by
      refine Finset.measurableSet_biUnion _ fun y _ ↦ ?_
      refine (Filtration.measurable_piLE_apply (X := fun _ : ℕ ↦ ℝ) hm
        (measurableSet_singleton y)).inter ?_
      simpa only [Nat.cast_withTop, WithTop.coe_le_coe] using hτ y m
    exact hA.union
      (Filtration.measurable_piLE_apply (X := fun _ : ℕ ↦ ℝ) hm (S.measurableSet.compl))
  · have heq : {ω' : ℕ → ℝ | graftTime k S τ ω' ≤ m} = ∅ := by
      ext ω'
      simp only [graftTime, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      split_ifs
      · exact lt_of_lt_of_le (by omega) (hτk _ ω')
      · omega
    rw [heq]
    exact @MeasurableSet.empty _ (Filtration.piLE (X := fun _ : ℕ ↦ ℝ) m)

/-- The grafted law: the mixture of the laws `(g y).1`, for `y ∈ S`, with the weights `P {y}`. -/
private noncomputable def graftLaw (S : Finset ℝ) (P : Measure ℝ)
    (g : ℝ → Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ)) : Measure (ℕ → ℝ) :=
  ∑ y ∈ S, P {y} • (g y).1

/-- The integral against the grafted law is the mixture of the integrals against the laws
`(g y).1`. -/
private lemma lintegral_graftLaw (S : Finset ℝ) (P : Measure ℝ)
    (g : ℝ → Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ)) (F : (ℕ → ℝ) → ℝ≥0∞) :
    ∫⁻ ω', F ω' ∂graftLaw S P g = ∑ y ∈ S, P {y} * ∫⁻ ω', F ω' ∂(g y).1 := by
  rw [graftLaw, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]

/-- Grafting: strategies after the histories `update ω k y`, for `y` in the support `S` of a
finitely supported one-sided sub-Gaussian law `P`, combine into a strategy after `ω`. -/
private lemma isStrategy_graft {k : ℕ} {ω : ℕ → ℝ} {P : Measure ℝ}
    (hP : P ∈ oneSidedSubgaussianNull 1) {S : Finset ℝ} (hS : P (↑S)ᶜ = 0)
    (g : ℝ → Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ))
    (hg : ∀ y, IsStrategy (k + 1) (Function.update ω k y) (g y)) :
    IsStrategy k ω (graftLaw S P g, graftTime k S fun y ↦ (g y).2) := by
  have := (mem_oneSidedSubgaussianNull_iff.1 hP).1
  have hprob : ∀ y, IsProbabilityMeasure (g y).1 := fun y ↦ (hg y).isTreeLaw.isProbabilityMeasure
  set Q := graftLaw S P g with hQ
  have hQint := lintegral_graftLaw S P g
  have hQprob : IsProbabilityMeasure Q := by
    constructor
    have h1 := hQint fun _ ↦ 1
    simp only [lintegral_const, measure_univ, mul_one, one_mul] at h1
    have h2 := lintegral_eq_sum_of_measure_compl_eq_zero hS fun _ ↦ 1
    simp only [lintegral_const, measure_univ, one_mul] at h2
    rw [h1, ← h2]
  have hQpre : ∀ᵐ ω' ∂Q, ∀ i < k, ω' i = ω i := by
    rw [hQ, graftLaw, ae_finsetSum_measure_iff]
    intro y _
    refine Measure.ae_smul_measure ((hg y).isTreeLaw.ae_prefix.mono fun ω' h i hi ↦ ?_) _
    rw [h i (by omega), Function.update_of_ne (by omega)]
  choose T hT using fun y ↦ (hg y).exists_finset
  choose N hN using fun y ↦ (hg y).bddAbove
  classical
  refine ⟨⟨hQprob, hQpre, fun n hn l hl s hs ↦ ?_⟩,
    isStoppingTime_graftTime (fun y ↦ (hg y).isStoppingTime)
      (fun y ω' ↦ by have := (hg y).le_time ω'; omega),
    fun ω' ↦ ?_, ⟨S.biUnion T, ?_⟩, ⟨k + ∑ y ∈ S, N y, fun ω' ↦ ?_⟩⟩
  · have hs' : MeasurableSet s := Filtration.piLT.le n s hs
    rcases hn.lt_or_eq with hn | rfl
    · -- after the grafted round, the constraint holds under each continuation
      rw [← lintegral_indicator hs', hQint]
      calc ∑ y ∈ S, P {y} * ∫⁻ ω', s.indicator (fun ω' ↦
            ENNReal.ofReal (Real.exp (l * ω' n - l ^ 2 / 2))) ω' ∂(g y).1
          ≤ ∑ y ∈ S, P {y} * (g y).1 s := by
            refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_right ?_ _
            rw [lintegral_indicator hs']
            exact (hg y).isTreeLaw.constraint n hn l hl s hs
        _ = Q s := by simp [hQ, graftLaw]
    · -- at the grafted round, the constraint is that of `P`
      have hs' := Filtration.naturalLT_eval_le_comap k s
        (Filtration.piLT_eq_naturalLT (X := fun _ : ℕ ↦ ℝ) ▸ hs)
      rw [setLIntegral_eq_ite_of_ae_prefix hQpre hs', measure_eq_ite_of_ae_prefix hQpre hs',
        measure_univ]
      split_ifs
      · rw [hQint]
        calc ∑ y ∈ S, P {y} * ∫⁻ ω', ENNReal.ofReal (Real.exp (l * ω' k - l ^ 2 / 2)) ∂(g y).1
            = ∑ y ∈ S, ENNReal.ofReal (Real.exp (l * y - l ^ 2 / 2)) * P {y} := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [lintegral_congr_ae ((ae_coord_eq_of_isStrategy (hg y)).mono fun ω' h ↦
                by rw [h]), lintegral_const, measure_univ, mul_one, mul_comm]
          _ = ∫⁻ x, ENNReal.ofReal (Real.exp (l * x - l ^ 2 / 2)) ∂P :=
              (lintegral_eq_sum_of_measure_compl_eq_zero hS _).symm
          _ ≤ 1 := (mem_oneSidedSubgaussianNull_one_iff.1 hP).2 l hl
      · exact le_rfl
  · dsimp only [graftTime]
    split_ifs
    · have := (hg (ω' k)).le_time ω'
      omega
    · omega
  · simp only [hQ, graftLaw, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun y hy ↦ mul_eq_zero_of_right _ (measure_mono_null
      (Set.compl_subset_compl.2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T hy))) (hT y))
  · dsimp only [graftTime]
    split_ifs with h
    · exact (hN _ ω').trans ((Finset.single_le_sum (fun y _ ↦ Nat.zero_le (N y)) h).trans
        (Nat.le_add_left _ _))
    · exact Nat.le_add_right _ _

/-- The mean of the process at the grafted stopping time under the grafted law. -/
private lemma lintegral_graft {E : ℕ → (ℕ → ℝ) → ℝ≥0∞} {k : ℕ} {ω : ℕ → ℝ} {P : Measure ℝ}
    {S : Finset ℝ} (g : ℝ → Measure (ℕ → ℝ) × ((ℕ → ℝ) → ℕ))
    (hg : ∀ y, IsStrategy (k + 1) (Function.update ω k y) (g y)) :
    ∫⁻ ω', E (graftTime k S (fun y ↦ (g y).2) ω') ω' ∂graftLaw S P g =
      ∑ y ∈ S, P {y} * ∫⁻ ω', E ((g y).2 ω') ω' ∂(g y).1 := by
  rw [lintegral_graftLaw]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  congr 1
  refine lintegral_congr_ae ((ae_coord_eq_of_isStrategy (hg y)).mono fun ω' h ↦ ?_)
  simp only [graftTime, h, hy, ↓reduceIte]

/-- Concatenation: the mean of the envelope after one more observation, under a finitely
supported one-sided sub-Gaussian law, is at most the current envelope. -/
private lemma lintegral_envelope_update_le (E : ℕ → (ℕ → ℝ) → ℝ≥0∞) {k : ℕ} (ω : ℕ → ℝ)
    {P : Measure ℝ} (hP : P ∈ oneSidedSubgaussianNull 1) {S : Finset ℝ} (hS : P (↑S)ᶜ = 0) :
    ∫⁻ y, envelope E (k + 1) (Function.update ω k y) ∂P ≤ envelope E k ω := by
  classical
  rw [lintegral_eq_sum_of_measure_compl_eq_zero hS]
  let St : ℝ → Type := fun y ↦ {p // IsStrategy (k + 1) (Function.update ω k y) p}
  have g₀ : ∀ y, St y := fun y ↦
    ⟨_, isStrategy_dirac_extendZero k (Function.update ω k y)⟩
  let val : (y : ℝ) → St y → ℝ≥0∞ := fun y p ↦ ∫⁻ ω', E (p.val.2 ω') ω' ∂p.val.1
  have hW : ∀ y, envelope E (k + 1) (Function.update ω k y) * P {y} =
      ⨆ g : (∀ y, St y), val y (g y) * P {y} := by
    intro y
    rw [envelope, iSup_subtype', ENNReal.iSup_mul]
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun g ↦ le_iSup (fun p : St y ↦
      val y p * P {y}) (g y))
    exact le_iSup_of_le (Function.update g₀ y p) (by rw [Function.update_self])
  simp_rw [hW]
  rw [ENNReal.finsetSum_iSup fun g₁ g₂ ↦ ⟨fun y ↦ if val y (g₁ y) ≤ val y (g₂ y) then g₂ y
    else g₁ y, fun y ↦ by
      dsimp only
      split_ifs with h
      · exact ⟨by gcongr, le_rfl⟩
      · exact ⟨le_rfl, by gcongr; exact le_of_not_ge h⟩⟩]
  refine iSup_le fun g ↦ ?_
  have hmem := isStrategy_graft hP hS (fun y ↦ (g y).val) (fun y ↦ (g y).property)
  calc ∑ y ∈ S, val y (g y) * P {y} = ∫⁻ ω', E (graftTime k S (fun y ↦ (g y).val.2) ω') ω'
        ∂graftLaw S P (fun y ↦ (g y).val) := by
        rw [lintegral_graft (fun y ↦ (g y).val) (fun y ↦ (g y).property)]
        exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    _ ≤ envelope E k ω := lintegral_le_envelope E hmem

/-- A mixture of the exponentials with a mixing measure of mass at most `1` is finite. -/
private lemma lintegral_exp_ne_top {π : Measure ℝ≥0} (hπ : π univ ≤ 1) (y : ℝ) :
    ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * y - (l : ℝ) ^ 2 / 2)) ∂π ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (Real.exp (y ^ 2 / 2)) ∂π) ?_
    (lintegral_mono fun l ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hπ)
  · nlinarith [sq_nonneg ((l : ℝ) - y)]

/-- One step: when the envelope after a history `ω` of length `k` is neither `0` nor `⊤`, the
envelope after one more observation `y` is at most the current envelope times a mixture of
exponentials at `y`, with a mixing measure of mass at most `1`. -/
private lemma exists_envelope_succ_le_mul (E : ℕ → (ℕ → ℝ) → ℝ≥0∞) {k : ℕ} {ω : ℕ → ℝ}
    (h0 : envelope E k ω ≠ 0) (htop : envelope E k ω ≠ ⊤) :
    ∃ π : Measure ℝ≥0, π univ ≤ 1 ∧ ∀ y, envelope E (k + 1) (Function.update ω k y) ≤
      envelope E k ω * ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * y - (l : ℝ) ^ 2 / 2)) ∂π := by
  obtain ⟨π, hπ1, hπ⟩ := exists_le_lintegral_exp_of_forall_lintegral_le_one
    (f := fun y ↦ envelope E (k + 1) (Function.update ω k y) / envelope E k ω)
    fun P hP ⟨S, hS⟩ ↦ by
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0), ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul
        (by rw [one_mul]; exact lintegral_envelope_update_le E (k := k) ω hP hS)
  refine ⟨π, hπ1, fun y ↦ ?_⟩
  have := hπ y
  rwa [ENNReal.div_le_iff h0 htop, mul_comm] at this

/-- After a history whose envelope is `0`, the envelope stays `0` after one more observation:
every point is charged by a finitely supported law of the one-step null. -/
private lemma envelope_succ_update_eq_zero (E : ℕ → (ℕ → ℝ) → ℝ≥0∞) {k : ℕ} {ω : ℕ → ℝ}
    (h0 : envelope E k ω = 0) (y : ℝ) :
    envelope E (k + 1) (Function.update ω k y) = 0 := by
  obtain ⟨μ, hμ, ⟨S, hS⟩, hpos⟩ := exists_mem_polarNull_subPsiBets_measure_singleton_pos
    (ψ := fun t ↦ t ^ 2 / 2) subset_rfl (fun t _ ↦ by positivity) (bddAbove_mul_sub_sq_div_two y)
  have hμ' : μ ∈ oneSidedSubgaussianNull 1 := by
    simpa [oneSidedSubgaussianNull_eq_polarNull_inter] using hμ
  have hle := (mul_measure_singleton_le_lintegral
    (fun x ↦ envelope E (k + 1) (Function.update ω k x)) y).trans
      ((lintegral_envelope_update_le E ω hμ' hS).trans_eq h0)
  exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hle)).resolve_right hpos.ne'

/-- Selection and induction: a process that only depends at time `n` on the coordinates up to
`n`, and whose envelope is at most `1` at the root, is dominated on every path by a product of
one-step mixtures of exponentials whose mixing measures, of mass at most `1`, depend only on the
past. The mixing measures are chosen by the axiom of choice. -/
private lemma exists_le_prod_of_envelope_le_one {E : ℕ → (ℕ → ℝ) → ℝ≥0∞}
    (hadapt : ∀ n, DependsOn (E n) (Iic n)) (h0 : ∀ ω, envelope E 0 ω ≤ 1) :
    ∃ π : ℕ → (ℕ → ℝ) → Measure ℝ≥0, (∀ n ω, π n ω univ ≤ 1) ∧
      (∀ n, DependsOn (π n) (Iio n)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range (n + 1),
        ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * ω k - (l : ℝ) ^ 2 / 2)) ∂π k ω := by
  classical
  set W := envelope E with hWdef
  set h : Measure ℝ≥0 → ℝ → ℝ≥0∞ := fun π y ↦
    ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * y - (l : ℝ) ^ 2 / 2)) ∂π with hhdef
  have hstep : ∀ k (ω : ℕ → ℝ), W k ω ≠ 0 → W k ω ≠ ⊤ → ∃ π : Measure ℝ≥0,
      π univ ≤ 1 ∧ ∀ y, W (k + 1) (Function.update ω k y) ≤ W k ω * h π y :=
    fun k ω h0 htop ↦ exists_envelope_succ_le_mul E h0 htop
  have hzero : ∀ k (ω : ℕ → ℝ), W k ω = 0 → ∀ y, W (k + 1) (Function.update ω k y) = 0 :=
    fun _ _ h0 ↦ envelope_succ_update_eq_zero E h0
  let ρ : ℕ → (ℕ → ℝ) → Measure ℝ≥0 := fun k ω ↦
    if hk : W k ω ≠ 0 ∧ W k ω ≠ ⊤ then Classical.choose (hstep k ω hk.1 hk.2) else 0
  have hρ1 : ∀ k ω, ρ k ω univ ≤ 1 := by
    intro k ω
    simp only [ρ]
    split_ifs with hk
    · exact (Classical.choose_spec (hstep k ω hk.1 hk.2)).1
    · simp
  have hρ : ∀ k ω, W k ω ≠ ⊤ → ∀ y,
      W (k + 1) (Function.update ω k y) ≤ W k ω * h (ρ k ω) y := by
    intro k ω htop y
    by_cases h0 : W k ω = 0
    · rw [hzero k ω h0 y]
      exact bot_le
    · have hk : W k ω ≠ 0 ∧ W k ω ≠ ⊤ := ⟨h0, htop⟩
      simp only [ρ, hk, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
      exact (Classical.choose_spec (hstep k ω hk.1 hk.2)).2 y
  -- the mixing measure of round `k` is the one chosen at the truncated history
  let trunc : ℕ → (ℕ → ℝ) → ℕ → ℝ := fun k ω i ↦ if i < k then ω i else 0
  refine ⟨fun k ω ↦ ρ k (trunc k ω), fun n ω ↦ hρ1 _ _, fun n ω ω' hωω' ↦ ?_, ?_⟩
  · have : trunc n ω = trunc n ω' := funext fun i ↦ by
      simp only [trunc]
      split_ifs with hi
      · exact hωω' i hi
      · rfl
    simp only [this]
  have hmain : ∀ k ω, W k ω ≤ ∏ s ∈ Finset.range k, h (ρ s (trunc s ω)) (ω s) := by
    intro k
    induction k with
    | zero => intro ω; simpa using h0 ω
    | succ k ih =>
      intro ω
      have hfin : W k ω ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.prod_ne_top fun s _ ↦
        lintegral_exp_ne_top (hρ1 _ _) _) (ih ω)
      have h1 : W k (trunc k ω) = W k ω := envelope_congr E fun i hi ↦ by simp [trunc, hi]
      have h2 : W (k + 1) (Function.update (trunc k ω) k (ω k)) = W (k + 1) ω := by
        refine envelope_congr E fun i hi ↦ ?_
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi' | rfl
        · rw [Function.update_of_ne hi'.ne]
          simp [trunc, hi']
        · rw [Function.update_self]
      calc W (k + 1) ω = W (k + 1) (Function.update (trunc k ω) k (ω k)) := h2.symm
        _ ≤ W k (trunc k ω) * h (ρ k (trunc k ω)) (ω k) :=
            hρ k (trunc k ω) (h1 ▸ hfin) (ω k)
        _ = W k ω * h (ρ k (trunc k ω)) (ω k) := by rw [h1]
        _ ≤ (∏ s ∈ Finset.range k, h (ρ s (trunc s ω)) (ω s)) * h (ρ k (trunc k ω)) (ω k) := by
            gcongr
            exact ih ω
        _ = ∏ s ∈ Finset.range (k + 1), h (ρ s (trunc s ω)) (ω s) :=
            (Finset.prod_range_succ _ _).symm
  intro n ω
  exact (le_envelope_succ hadapt n ω).trans (hmain (n + 1) ω)

/-! ### Domination of e-processes -/

/-- The Dirac mass at the zero path is a member of the one-sided conditionally `1`-sub-Gaussian
null. -/
private lemma dirac_zero_mem_condEVarNull :
    Measure.dirac (0 : ℕ → ℝ) ∈
      condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k) Filtration.piLT :=
  (mem_condEVarNull_subPsiBets_iff measurable_pi_apply).2
    ⟨inferInstance, fun k l _ s _ ↦ setLIntegral_exp_dirac_le (Pi.zero_apply k) l s⟩

/-- The domination for the filtration `Filtration.piLE`, where `n + 1` observations have been made
at a time `n`: a process that only depends at time `n` on the observations up to `n` is dominated
by `∏ k ≤ n, ∫ exp (l ω_k - l ^ 2 / 2) ∂π_k(l)`. -/
private theorem exists_le_prod_lintegral_exp_of_forall_lintegral_le_one_piLE
    {E : ℕ → (ℕ → ℝ) → ℝ≥0∞} (hadapt : ∀ n, DependsOn (E n) (Iic n))
    (hE : ∀ Q ∈ condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k)
        Filtration.piLT, (∃ T : Finset (ℕ → ℝ), Q (↑T)ᶜ = 0) →
      ∀ τ : (ℕ → ℝ) → WithTop ℕ, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) τ →
        ∀ N : ℕ, (∀ ω, τ ω ≤ N) → ∫⁻ ω, stoppedValue E τ ω ∂Q ≤ 1) :
    ∃ π : ℕ → (ℕ → ℝ) → Measure ℝ≥0, (∀ n ω, π n ω univ ≤ 1) ∧
      (∀ n, DependsOn (π n) (Iio n)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range (n + 1),
        ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * ω k - (l : ℝ) ^ 2 / 2)) ∂π k ω :=
  exists_le_prod_of_envelope_le_one hadapt fun _ ↦ iSup₂_le fun p hp ↦ by
    obtain ⟨N, hN⟩ := hp.bddAbove
    simpa using hE p.1 ((mem_condEVarNull_subPsiBets_iff measurable_pi_apply).2
      ⟨hp.isTreeLaw.isProbabilityMeasure, fun n l hl s hs ↦
        hp.isTreeLaw.constraint n (Nat.zero_le n) l (mem_Ici.1 hl) s hs⟩)
      hp.exists_finset _ hp.isStoppingTime N fun ω ↦ Nat.cast_le.2 (hN ω)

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
  -- the shift `fun n ↦ E (n + 1)`, for `Filtration.piLE`
  obtain ⟨π, hπ1, hπ, hle⟩ := exists_le_prod_lintegral_exp_of_forall_lintegral_le_one_piLE
    (E := fun n ↦ E (n + 1)) (fun n ↦ (hadapt (n + 1)).mono fun _ hi ↦ Nat.lt_succ_iff.1 hi)
    fun Q hQ hQfin τ hτ N hτN ↦ by
      have hτ_top (ω : ℕ → ℝ) : τ ω ≠ ⊤ := WithTop.ne_top_of_le_natCast (hτN ω)
      rw [stoppedValue_add_one E hτ_top]
      refine hE Q hQ hQfin _ ((isStoppingTime_add_one_iff Filtration.piLT_add_one).2 hτ) (N + 1)
        fun ω ↦ ?_
      rw [Nat.cast_add_one]
      exact add_le_add_left (hτN ω) 1
  refine ⟨π, hπ1, hπ, fun n ω ↦ ?_⟩
  cases n with
  | succ n => exact hle n ω
  | zero =>
    -- nothing has been observed at time `0`: `E 0` is a constant, at most `1` under a Dirac mass
    have h := hE _ dirac_zero_mem_condEVarNull ⟨{0}, by simp⟩ _
      (isStoppingTime_natCast 0) 0 fun _ ↦ le_rfl
    rw [lintegral_dirac,
      stoppedValue_of_eq_natCast (τ := fun _ ↦ ((0 : ℕ) : WithTop ℕ)) rfl] at h
    rw [Finset.range_zero, Finset.prod_empty]
    exact (hadapt 0 fun i hi ↦ absurd hi (Nat.not_lt_zero i)).le.trans h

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
