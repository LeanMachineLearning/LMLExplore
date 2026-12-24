/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SequentialLearning.Algorithm
public import LMLExplore.Probability.HasCondDistrib
public import LMLExplore.SequentialLearning.SumRewards
public import TauCeti.MeasureTheory.Measure.ProductKernel
import LeanMachineLearning.Online.Bandit.Concentration
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Follow-the-perturbed-leader policies

A follow-the-perturbed-leader policy on a finite set of arms `α` computes, at every round `n`, a
probability law `F n (h, o) a` on a linearly ordered type `β` for every arm `a`, from the history
`h` of the first `n` rounds and the current observation `o`. It then samples independent
perturbations `θ a ∼ F n (h, o) a` and plays `argmax θ`, ties being broken by LML's `argmax`
[LS, Algorithm 24]. Thompson sampling with a prior that is independent over the arms is such a
policy, with `F n (h, o) a` the posterior law of the mean of arm `a`.

## Main definitions

* `LMLExplore.Bandits.perturbedLeaderKernel F hF hP`: the kernel `x ↦ (⊗ a, F x a).map argmax`,
  the law of the arm of maximal perturbation for independent perturbations of laws `F x a`.
* `LMLExplore.Bandits.perturbedLeaderAlgorithm F hF hP`: the algorithm whose policy at round `n`
  is `perturbedLeaderKernel (F n)`.

## Main statements

* `perturbedLeaderKernel_apply_singleton`: the probability of playing `a` is the probability that
  `a` is the `argmax` of independent perturbations.
* `measure_pi_argmax_eq_le_add`: for independent perturbations `θ b ∼ μ b`, every arm `b` and
  level `c`, `P(argmax θ = a) ≤ P(θ a ≥ c) + P(θ b < c)`, since the `argmax` has the largest
  perturbation.
* `measure_pi_argmax_eq_le_lintegral`: for independent perturbations and arms `a ≠ b`,
  `P(argmax θ = b) ≤ E[P(θ b ≥ θ a | θ a)]`.
* `mul_measure_pi_argmax_eq_and_le_le_mul`: the key inequality of the analysis of
  [LS, Theorem 36.2], [LS, (36.5)]: for independent perturbations `θ b ∼ μ b`, arms `i ≠ j`, a
  level `c` and `G = P(θ j > c)`, `G * P(argmax θ = i, θ i ≤ c) ≤ (1 - G) * P(argmax θ = j)`.
* `measure_pi_argmax_eq_and_le_le_inv_sub_one_mul`: with `G_b = P(θ b > c)` and `G_j ≠ 0`,
  `P(argmax θ = i, θ i ≤ c) ≤ (G_j⁻¹ - 1) P(argmax θ = j)`.
* `measure_pi_argmax_eq_and_le_le_rpow_mul_rpow_mul`: for arms `j` and `k` other than `i`, with
  `G_j ≠ 0` or `G_k ≠ 0`, `P(argmax θ = i, θ i ≤ c)` is at most
  `(G_j⁻¹ - 1) ^ (1 / 2) (G_k⁻¹ - 1) ^ (1 / 2) (P(argmax θ = j) + P(argmax θ = k))`.
* `measure_pi_argmax_eq_le_add_ite_add`: for every threshold `δ`,
  `P(argmax θ = i) ≤ P(argmax θ = i, θ i ≤ c) + 𝟙{δ < G_i} P(argmax θ = i) + δ`.

In the namespace `LMLExplore.Bandits.PerturbedLeader`, for a run of `perturbedLeaderAlgorithm`:
* `measure_preimage_inter_action_eq`: the run lemma in integral form, for a measurable set `s` of
  pasts and an arm `a`, `P(past ∈ s, A n = a) = ∫_{past ∈ s} (⊗ b, F n (past) b) {argmax = a} dP`;
* `measure_action_eq`: `P(A n = a) = E[(⊗ b, F n (past) b) {argmax = a}]`;
* `measure_preimage_inter_action_eq_zero`: if at every past in a measurable set `s` there are an
  arm `b` and a level `c` with `θ a < c ≤ θ b` almost surely, then `a` is almost surely not played
  while the past is in `s`;
* `measure_action_eq_le_sum`: the per-round bound of the proof of [LS, Theorem 36.2] for the
  comparison of the arm `i` with a finite set of arms, with a weight for each of them;
* `measure_action_eq_le`: the per-round bound of the proof of [LS, Theorem 36.2], for a measurable
  set `s` of pasts at which `G_j ≠ 0`: `P(A t = i)` is at most
  `E[𝟙{A t = j, past ∈ s} (G_j⁻¹ - 1)] + P(past ∉ s) + P(A t = i, G_i > δ) + δ`;
* `measure_action_eq_le_of_ae_ne_zero`: the per-round bound of the proof of [LS, Theorem 36.2],
  `P(A t = i) ≤ E[𝟙{A t = j} (G_j⁻¹ - 1)] + P(A t = i, G_i > δ) + δ` if `G_j ≠ 0` almost surely;
* `measure_action_eq_le_rpow_mul_rpow_of_ae_ne_zero`: the per-round bound for the comparison of `i`
  with two arms `j` and `k`, with the weight `(G_j⁻¹ - 1) ^ (1 / 2) (G_k⁻¹ - 1) ^ (1 / 2)`;
* `lintegral_pullCount_le_of_ae_ne_zero`: [LS, Theorem 36.2] along the run, against any
  environment: with `G_b(t) = P(θ b > c)` for the perturbation laws of round `t`, if `G_j(t) ≠ 0`
  almost surely, then `E[T_i(n)] ≤ 1 + E[∑_{t < n, A t = j} (G_j(t)⁻¹ - 1)] +
  ∑_{t < n} P(A t = i, G_i(t) > 1 / n)`;
* `lintegral_pullCount_le`: [LS, Theorem 36.2] against a stochastic bandit, for perturbation laws
  `Φ a s x` that depend on the history only through the number of pulls `s` of the arm `a` and the
  sum `x` of its rewards: with `G_{a s} = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi c)` in the
  reward-stack model `streamMeasure ν`,
  `E[T_i(n)] ≤ 1 + ∑_{s < n} E[min (G_{j s}⁻¹ - 1) n] + ∑_{s < n} P(G_{i s} > 1 / n)`. Conjugate
  posterior updates, as in Thompson sampling with Gaussian or Beta priors, have this form. The
  truncation of the odds `G_{j s}⁻¹ - 1` at the horizon `n` is not in [LS];
* `lintegral_pullCount_le_mul`: in the same setting, for distinct arms `i`, `j` and `k`,
  `E[T_i(n)]` is at most
  `1 + 2 (∑_{s < n} E[(G_{j s}⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[(G_{k s}⁻¹ - 1) ^ (1 / 2)]) +
  ∑_{s < n} P(G_{i s} > 1 / n)`. This is not in [LS]; it is useful when the odds have an infinite
  expectation but their square roots do not.

The conditional law of the action of round `n` given the past is
`(perturbedLeaderAlgorithm F …).policy n = perturbedLeaderKernel (F n) _ _`, by LML's
`IsAlgEnvSeq.hasCondDistrib_action` and `perturbedLeaderAlgorithm_policy`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 36.2.
-/

public section

open MeasureTheory ProbabilityTheory Learning Bandits
open scoped ENNReal

namespace LMLExplore.Bandits

variable {α β X : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [LinearOrder β]
  [MeasurableSpace β] [MeasurableEq β] [MeasurableSup₂ β] [MeasurableSpace X]
  {F : X → α → Measure β} {hF : ∀ a, Measurable fun x ↦ F x a}
  {hP : ∀ x a, IsProbabilityMeasure (F x a)}

/-- The perturbed-leader kernel: for every `x`, the law of `argmax θ` for independent perturbations
`θ a ∼ F x a`, that is, `x ↦ (Measure.pi (F x)).map argmax`. -/
noncomputable def perturbedLeaderKernel (F : X → α → Measure β)
    (hF : ∀ a, Measurable fun x ↦ F x a) (hP : ∀ x a, IsProbabilityMeasure (F x a)) :
    Kernel X α where
  toFun x := (Measure.pi (F x)).map argmax
  measurable' := by
    have h := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun a x ↦ (⟨F x a, hP x a⟩ : ProbabilityMeasure β)) fun a ↦ (hF a).subtype_mk
    -- `h` is stated for `(ProbabilityMeasure.pi _).toMeasure`, which is `Measure.pi (F x)` by
    -- `ProbabilityMeasure.toMeasure_pi` (proved by `rfl`)
    exact (Measure.measurable_map _ measurable_argmax).comp h

lemma perturbedLeaderKernel_apply (x : X) :
    perturbedLeaderKernel F hF hP x = (Measure.pi (F x)).map argmax := (rfl)

instance : IsMarkovKernel (perturbedLeaderKernel F hF hP) := by
  refine ⟨fun x ↦ ?_⟩
  have := hP x
  rw [perturbedLeaderKernel_apply]
  infer_instance

/-- The perturbed-leader kernel plays the arm `a` with the probability that `a` is the `argmax` of
independent perturbations of laws `F x b`. -/
lemma perturbedLeaderKernel_apply_singleton [MeasurableSingletonClass α] (x : X) (a : α) :
    perturbedLeaderKernel F hF hP x {a} = Measure.pi (F x) {θ | argmax θ = a} := by
  rw [perturbedLeaderKernel_apply, Measure.map_apply measurable_argmax (measurableSet_singleton a)]
  rfl

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- The `argmax` of independent perturbations `θ b ∼ μ b` has the largest perturbation: for every
arm `b` and every level `c`, `P(argmax θ = a) ≤ P(c ≤ θ a) + P(θ b < c)`. -/
lemma measure_pi_argmax_eq_le_add [TopologicalSpace β] [OpensMeasurableSpace β]
    [OrderClosedTopology β] (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] (a b : α)
    (c : β) :
    Measure.pi μ {θ | argmax θ = a} ≤ μ a (Set.Ici c) + μ b (Set.Iio c) := by
  rw [← (measurePreserving_eval μ a).measure_preimage measurableSet_Ici.nullMeasurableSet,
    ← (measurePreserving_eval μ b).measure_preimage measurableSet_Iio.nullMeasurableSet]
  have hsub : {θ : α → β | argmax θ = a} ⊆
      Function.eval a ⁻¹' Set.Ici c ∪ Function.eval b ⁻¹' Set.Iio c := by
    intro θ (hθ : argmax θ = a)
    have hba : θ b ≤ θ a := hθ ▸ isMaxOn_argmax θ (Set.mem_univ b)
    by_cases hc : c ≤ θ a
    · exact Or.inl hc
    · exact Or.inr (hba.trans_lt (not_le.mp hc))
  exact (measure_mono hsub).trans (measure_union_le _ _)

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- For arms `a ≠ b` and independent perturbations `θ c ∼ μ c`, the `argmax` is `b` only if
`θ a ≤ θ b`: `P(argmax θ = b) ≤ E[μ_b [θ a, ∞)]`. Unlike the bound
`measure_pi_argmax_eq_le_add` at a fixed level, this bound averages over the level `θ a`. -/
lemma measure_pi_argmax_eq_le_lintegral [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [OpensMeasurableSpace β] (μ : α → Measure β)
    [∀ a, IsProbabilityMeasure (μ a)] {a b : α} (hab : a ≠ b) :
    Measure.pi μ {θ | argmax θ = b} ≤ ∫⁻ y, μ b (Set.Ici y) ∂μ a := by
  have hS : MeasurableSet {p : β × β | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have hsub : {θ : α → β | argmax θ = b} ⊆ (fun θ ↦ (θ a, θ b)) ⁻¹' {p : β × β | p.1 ≤ p.2} :=
    fun θ hθ ↦ by
      rw [Set.mem_ofPred_eq] at hθ
      simpa [hθ] using isMaxOn_argmax θ (Set.mem_univ a)
  refine (measure_mono hsub).trans_eq ?_
  rw [(TauCeti.measurePreserving_eval_pair μ hab).measure_preimage
    hS.nullMeasurableSet, Measure.prod_apply hS]
  simp only [Set.preimage_ofPred_eq, Set.Ici_def]

open Finset in
omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- The key inequality of the analysis of follow-the-perturbed-leader [LS, (36.5)]: for arms
`i ≠ j`, a level `c` and independent perturbations `θ b ∼ μ b`, with `G = P(θ j > c)` the
probability that the perturbation of `j` exceeds `c`,
`G * P(argmax θ = i, θ i ≤ c) ≤ (1 - G) * P(argmax θ = j)`. -/
lemma mul_measure_pi_argmax_eq_and_le_le_mul [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [OpensMeasurableSpace β] (μ : α → Measure β)
    [∀ a, IsProbabilityMeasure (μ a)] {i j : α} (hij : i ≠ j) (c : β) :
    μ j (Set.Ioi c) * Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} ≤
      μ j (Set.Iic c) * Measure.pi μ {θ | argmax θ = j} := by
  classical
  -- `i` is the `argmax` with `θ i ≤ c` only if `θ i ≤ c` is the largest perturbation among the
  -- arms other than `j` and `θ j ≤ c`, while `j` is the `argmax` as soon as that same event holds
  -- with `θ j > c` instead; the perturbation of `j` is independent of the others.
  -- the perturbations of the arms other than `j`, and the event that `θ i ≤ c` is the largest
  let R : (α → β) → (↥(univ.erase j) → β) := fun θ k ↦ θ k
  have hi : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ i⟩
  let B : Set (↥(univ.erase j) → β) := {g | g ⟨i, hi⟩ ≤ c ∧ ∀ k, g k ≤ g ⟨i, hi⟩}
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_le (measurable_pi_apply _) measurable_const).inter
      (MeasurableSet.iInter fun k ↦ measurableSet_le (measurable_pi_apply k)
        (measurable_pi_apply _))
  -- the perturbation of `j` is independent of the others
  have hind : IndepFun (fun θ : α → β ↦ θ j) R (Measure.pi μ) := by
    have h0 := (iIndepFun_pi (μ := μ) (X := fun _ y ↦ y) fun _ ↦ aemeasurable_id).indepFun_finset
      {j} (univ.erase j) (by simp) fun b ↦ measurable_pi_apply b
    have hφ : Measurable fun g : ↥({j} : Finset α) → β ↦ g ⟨j, mem_singleton_self j⟩ :=
      measurable_pi_apply _
    exact h0.comp hφ measurable_id
  have hmul {S : Set β} (hS : MeasurableSet S) :
      Measure.pi μ ((fun θ ↦ θ j) ⁻¹' S ∩ R ⁻¹' B) =
        μ j S * Measure.pi μ (R ⁻¹' B) := by
    rw [hind.measure_inter_preimage_eq_mul _ _ hS hB,
      ← (measurePreserving_eval μ j).measure_preimage hS.nullMeasurableSet]
  have h_sub_i : {θ : α → β | argmax θ = i ∧ θ i ≤ c} ⊆
      (fun θ ↦ θ j) ⁻¹' Set.Iic c ∩ R ⁻¹' B := by
    rintro θ ⟨hθ, hc⟩
    have hmax (b : α) : θ b ≤ θ i := hθ ▸ isMaxOn_argmax θ (Set.mem_univ b)
    exact ⟨(hmax j).trans hc, hc, fun k ↦ hmax k⟩
  have h_sub_j : (fun θ ↦ θ j) ⁻¹' Set.Ioi c ∩ R ⁻¹' B ⊆ {θ : α → β | argmax θ = j} := by
    rintro θ ⟨hj, hc, hmax⟩
    -- every arm `b ≠ j` has a perturbation at most `c < θ j`
    have hlt (b : α) (hb : b ≠ j) : θ b < θ j :=
      ((hmax ⟨b, mem_erase.2 ⟨hb, mem_univ b⟩⟩).trans hc).trans_lt hj
    by_contra hne
    exact (hlt _ hne).not_ge (isMaxOn_argmax θ (Set.mem_univ j))
  calc μ j (Set.Ioi c) * Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c}
      ≤ μ j (Set.Ioi c) * (μ j (Set.Iic c) * Measure.pi μ (R ⁻¹' B)) := by
        rw [← hmul measurableSet_Iic]
        gcongr
    _ = μ j (Set.Iic c) * Measure.pi μ ((fun θ ↦ θ j) ⁻¹' Set.Ioi c ∩ R ⁻¹' B) := by
        rw [hmul measurableSet_Ioi, mul_left_comm]
    _ ≤ μ j (Set.Iic c) * Measure.pi μ {θ | argmax θ = j} := by
        gcongr

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- The key inequality [LS, (36.5)] in terms of odds: for arms `i ≠ j`, a level `c` and independent
perturbations `θ b ∼ μ b`, with `G = P(θ j > c) ≠ 0`,
`P(argmax θ = i, θ i ≤ c) ≤ (G⁻¹ - 1) P(argmax θ = j)`. -/
lemma measure_pi_argmax_eq_and_le_le_inv_sub_one_mul [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [OpensMeasurableSpace β] (μ : α → Measure β)
    [∀ a, IsProbabilityMeasure (μ a)] {i j : α} (hij : i ≠ j) (c : β)
    (hj : μ j (Set.Ioi c) ≠ 0) :
    Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} ≤
      ((μ j (Set.Ioi c))⁻¹ - 1) * Measure.pi μ {θ | argmax θ = j} := by
  have hG := measure_ne_top (μ j) (Set.Ioi c)
  have hcoef : (μ j (Set.Ioi c))⁻¹ * μ j (Set.Iic c) = (μ j (Set.Ioi c))⁻¹ - 1 := by
    rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      ENNReal.mul_sub fun _ _ ↦ ENNReal.inv_ne_top.mpr hj, mul_one, ENNReal.inv_mul_cancel hj hG]
  calc Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c}
      = (μ j (Set.Ioi c))⁻¹ * (μ j (Set.Ioi c) * Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hj hG, one_mul]
    _ ≤ (μ j (Set.Ioi c))⁻¹ * (μ j (Set.Iic c) * Measure.pi μ {θ | argmax θ = j}) := by
        exact mul_le_mul_right (mul_measure_pi_argmax_eq_and_le_le_mul μ hij c) _
    _ = ((μ j (Set.Ioi c))⁻¹ - 1) * Measure.pi μ {θ | argmax θ = j} := by rw [← mul_assoc, hcoef]

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- **Comparison with two arms.** For an arm `i` different from `j` and `k`, a level `c` and
independent perturbations `θ b ∼ μ b`, with `G_b = P(θ b > c)` and `G_j`, `G_k` not both `0`,
`P(argmax θ = i, θ i ≤ c)` is at most the geometric mean of the odds `G_j⁻¹ - 1` and `G_k⁻¹ - 1`,
times `P(argmax θ = j) + P(argmax θ = k)`. -/
lemma measure_pi_argmax_eq_and_le_le_rpow_mul_rpow_mul [TopologicalSpace β]
    [OrderClosedTopology β] [SecondCountableTopology β] [OpensMeasurableSpace β]
    (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] {i j k : α} (hij : i ≠ j) (hik : i ≠ k)
    (c : β) (hjk : μ j (Set.Ioi c) ≠ 0 ∨ μ k (Set.Ioi c) ≠ 0) :
    Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} ≤
      ((μ j (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) * ((μ k (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) *
        (Measure.pi μ {θ | argmax θ = j} + Measure.pi μ {θ | argmax θ = k}) := by
  set x := Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c}
  set p := Measure.pi μ {θ | argmax θ = j} + Measure.pi μ {θ | argmax θ = k} with hp
  have hle (l : α) (hil : i ≠ l) (hl : Measure.pi μ {θ | argmax θ = l} ≤ p)
      (h0 : μ l (Set.Ioi c) ≠ 0) : x ≤ ((μ l (Set.Ioi c))⁻¹ - 1) * p :=
    (measure_pi_argmax_eq_and_le_le_inv_sub_one_mul μ hil c h0).trans (by gcongr)
  have hj : Measure.pi μ {θ | argmax θ = j} ≤ p := le_self_add
  have hk : Measure.pi μ {θ | argmax θ = k} ≤ p := le_add_self
  have hxp (hp0 : p = 0) : x = 0 := by
    rcases hjk with h | h
    · simpa [hp0] using hle j hij hj h
    · simpa [hp0] using hle k hik hk h
  -- the comparison with one arm `l`, also valid when `G_l = 0` since its odds are then infinite
  have hle' (l : α) (hil : i ≠ l) (hl : Measure.pi μ {θ | argmax θ = l} ≤ p) :
      x ≤ ((μ l (Set.Ioi c))⁻¹ - 1) * p := by
    by_cases h0 : μ l (Set.Ioi c) = 0
    · by_cases hp0 : p = 0
      · simp [hxp hp0]
      · simp [h0, ENNReal.top_mul hp0]
    · exact hle l hil hl h0
  have hr : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hsq (y : ℝ≥0∞) : y ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ) = y := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hr hr]
    norm_num
  calc x = x ^ (2⁻¹ : ℝ) * x ^ (2⁻¹ : ℝ) := (hsq x).symm
    _ ≤ (((μ j (Set.Ioi c))⁻¹ - 1) * p) ^ (2⁻¹ : ℝ) *
          (((μ k (Set.Ioi c))⁻¹ - 1) * p) ^ (2⁻¹ : ℝ) := by
        gcongr
        · exact hle' j hij hj
        · exact hle' k hik hk
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.mul_rpow_of_nonneg _ _ hr,
          mul_mul_mul_comm, hsq]

omit [MeasurableSpace α] [MeasurableEq β] [MeasurableSup₂ β] in
/-- For an arm `i`, a level `c`, a threshold `δ` and independent perturbations `θ b ∼ μ b`, with
`G_i = P(θ i > c)`,
`P(argmax θ = i) ≤ P(argmax θ = i, θ i ≤ c) + 𝟙{δ < G_i} P(argmax θ = i) + δ`. -/
lemma measure_pi_argmax_eq_le_add_ite_add [TopologicalSpace β] [OrderClosedTopology β]
    [OpensMeasurableSpace β] (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] (i : α) (c : β)
    (δ : ℝ≥0∞) :
    Measure.pi μ {θ | argmax θ = i} ≤ Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} +
      (if δ < μ i (Set.Ioi c) then Measure.pi μ {θ | argmax θ = i} else 0) + δ := by
  have hsplit : Measure.pi μ {θ | argmax θ = i} ≤ Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} +
      Measure.pi μ {θ | argmax θ = i ∧ c < θ i} := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro θ (hθ : argmax θ = i)
    rcases le_or_gt (θ i) c with hc | hc
    · exact Or.inl ⟨hθ, hc⟩
    · exact Or.inr ⟨hθ, hc⟩
  rw [add_assoc]
  refine hsplit.trans (add_le_add_right ?_ _)
  -- the event `θ i > c`, which has probability `G_i`
  split_ifs with hδ
  · exact le_add_right (measure_mono fun θ hθ ↦ hθ.1)
  · calc Measure.pi μ {θ | argmax θ = i ∧ c < θ i}
        ≤ Measure.pi μ (Function.eval i ⁻¹' Set.Ioi c) := measure_mono fun θ hθ ↦ hθ.2
      _ = μ i (Set.Ioi c) :=
        (measurePreserving_eval μ i).measure_preimage measurableSet_Ioi.nullMeasurableSet
      _ ≤ 0 + δ := by rw [zero_add]; exact not_lt.mp hδ

variable {𝓞 𝓨 : Type*} [MeasurableSpace 𝓞] [MeasurableSpace 𝓨]
  {F : (n : ℕ) → Hist 𝓞 α 𝓨 n × 𝓞 → α → Measure β} {hF : ∀ n a, Measurable fun x ↦ F n x a}
  {hP : ∀ n x a, IsProbabilityMeasure (F n x a)}

/-- The follow-the-perturbed-leader algorithm [LS, Algorithm 24]: at round `n`, with history `h`
and observation `o`, it samples independent perturbations `θ a ∼ F n (h, o) a` and plays
`argmax θ`, an arm of maximal perturbation with ties broken by LML's `argmax`. -/
noncomputable def perturbedLeaderAlgorithm (F : (n : ℕ) → Hist 𝓞 α 𝓨 n × 𝓞 → α → Measure β)
    (hF : ∀ n a, Measurable fun x ↦ F n x a) (hP : ∀ n x a, IsProbabilityMeasure (F n x a)) :
    Algorithm 𝓞 α 𝓨 where
  policy n := perturbedLeaderKernel (F n) (hF n) (hP n)

@[simp]
lemma perturbedLeaderAlgorithm_policy (n : ℕ) :
    (perturbedLeaderAlgorithm F hF hP).policy n = perturbedLeaderKernel (F n) (hF n) (hP n) :=
  (rfl)

namespace PerturbedLeader

variable [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
  {env : Environment 𝓞 α 𝓨}

/-- The run lemma of a follow-the-perturbed-leader algorithm: for a measurable set `s` of pasts
(history and observation) of round `n` and an arm `a`, the probability that the past is in `s` and
`a` is played at round `n` is the integral over `s` of the probability that `a` is the `argmax` of
independent perturbations of laws `F n (past) b`. -/
lemma measure_preimage_inter_action_eq
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (n : ℕ)
    {s : Set (Hist 𝓞 α 𝓨 n × 𝓞)} (hs : MeasurableSet s) (a : α) :
    P ((fun ω ↦ (history O A Y n ω, O n ω)) ⁻¹' s ∩ A n ⁻¹' {a}) =
      ∫⁻ ω in (fun ω ↦ (history O A Y n ω, O n ω)) ⁻¹' s,
        Measure.pi (F n (history O A Y n ω, O n ω)) {θ | argmax θ = a} ∂P := by
  rw [(h.hasCondDistrib_action n).measure_preimage_inter_eq_setLIntegral hs
    (measurableSet_singleton a)]
  simp_rw [perturbedLeaderAlgorithm_policy, perturbedLeaderKernel_apply_singleton]

/-- Along a run of a follow-the-perturbed-leader algorithm, the probability of playing `a` at
round `n` is the expected probability that `a` is the `argmax` of independent perturbations of laws
`F n (past) b`. -/
lemma measure_action_eq (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) (n : ℕ)
    (a : α) :
    P (A n ⁻¹' {a}) =
      ∫⁻ ω, Measure.pi (F n (history O A Y n ω, O n ω)) {θ | argmax θ = a} ∂P := by
  simpa using measure_preimage_inter_action_eq h n MeasurableSet.univ a

/-- Along a run of a follow-the-perturbed-leader algorithm, if for every past in a measurable set
`s` of pasts of round `n` there is an arm `b` and a level `c` such that the perturbation of `a` is
almost surely below `c` and that of `b` almost surely at least `c`, then `a` is almost surely not
played at round `n` while the past is in `s`. -/
lemma measure_preimage_inter_action_eq_zero [TopologicalSpace β] [OpensMeasurableSpace β]
    [OrderClosedTopology β] (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P)
    (n : ℕ) {s : Set (Hist 𝓞 α 𝓨 n × 𝓞)} (hs : MeasurableSet s) (a : α)
    (hab : ∀ x ∈ s, ∃ b c, F n x a (Set.Ici c) = 0 ∧ F n x b (Set.Iio c) = 0) :
    P ((fun ω ↦ (history O A Y n ω, O n ω)) ⁻¹' s ∩ A n ⁻¹' {a}) = 0 := by
  have hX : Measurable fun ω ↦ (history O A Y n ω, O n ω) :=
    (h.measurable_history n).prodMk (h.measurable_obs n)
  rw [measure_preimage_inter_action_eq h n hs a,
    setLIntegral_congr_fun (hX hs) (g := fun _ ↦ 0) fun ω hω ↦ ?_]
  · simp
  obtain ⟨b, c, hac, hbc⟩ := hab _ hω
  have := hP n (history O A Y n ω, O n ω)
  have hle := measure_pi_argmax_eq_le_add (F n (history O A Y n ω, O n ω)) a b c
  rwa [hac, hbc, add_zero, nonpos_iff_eq_zero] at hle

omit [IsFiniteMeasure P] in
/-- **The per-round bound of the proof of [LS, Theorem 36.2]**, along a run of a
follow-the-perturbed-leader algorithm against any environment, for a comparison of `i` with a finite
set `J` of arms. For a level `c`, a threshold `δ` and a round `t`, let `G_i = P(θ i > c)` for the
perturbation laws of round `t`. Let `s` be a measurable set of pasts of round `t` at which
`P(argmax θ = i, θ i ≤ c) ≤ ∑_{j ∈ J} W_j P(argmax θ = j)`, for measurable weights `W_j` of the
past. Then `P(A t = i)` is at most
`∑_{j ∈ J} E[𝟙{A t = j} W_j] + P(past ∉ s) + P(A t = i, G_i > δ) + δ`. -/
lemma measure_action_eq_le_sum [IsProbabilityMeasure P] [TopologicalSpace β]
    [OrderClosedTopology β] [OpensMeasurableSpace β]
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) {i : α} (J : Finset α)
    (c : β) (δ : ℝ≥0∞) (t : ℕ) {s : Set (Hist 𝓞 α 𝓨 t × 𝓞)} (hs : MeasurableSet s)
    {W : α → Hist 𝓞 α 𝓨 t × 𝓞 → ℝ≥0∞} (hW : ∀ j ∈ J, Measurable (W j))
    (hle : ∀ x ∈ s, Measure.pi (F t x) {θ | argmax θ = i ∧ θ i ≤ c} ≤
      ∑ j ∈ J, W j x * Measure.pi (F t x) {θ | argmax θ = j}) :
    P (A t ⁻¹' {i}) ≤
      ∑ j ∈ J, ∫⁻ ω in A t ⁻¹' {j}, W j (history O A Y t ω, O t ω) ∂P +
        P ((fun ω ↦ (history O A Y t ω, O t ω)) ⁻¹' sᶜ) +
        P {ω | A t ω = i ∧ δ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} + δ := by
  set X : Ω → Hist 𝓞 α 𝓨 t × 𝓞 := fun ω ↦ (history O A Y t ω, O t ω)
  have hX : Measurable X := (h.measurable_history t).prodMk (h.measurable_obs t)
  set κ := perturbedLeaderKernel (F t) (hF t) (hP t)
  have hκ (a : α) (x : Hist 𝓞 α 𝓨 t × 𝓞) : κ x {a} = Measure.pi (F t x) {θ | argmax θ = a} :=
    perturbedLeaderKernel_apply_singleton x a
  have hcd : HasCondDistrib (A t) X κ P := h.hasCondDistrib_action t
  set u : Set (Hist 𝓞 α 𝓨 t × 𝓞) := {x | δ < F t x i (Set.Ioi c)}
  have hu : MeasurableSet u :=
    measurableSet_lt measurable_const ((Measure.measurable_coe measurableSet_Ioi).comp (hF t i))
  have hf (j : α) (hj : j ∈ J) : Measurable fun ω ↦ W j (X ω) * κ (X ω) {j} :=
    ((hW j hj).comp hX).mul ((κ.measurable_coe (measurableSet_singleton j)).comp hX)
  have hf₁ : Measurable fun ω ↦ ∑ j ∈ J, W j (X ω) * κ (X ω) {j} := Finset.measurable_fun_sum J hf
  have hf₂ : Measurable fun ω ↦ ∑ j ∈ J, W j (X ω) * κ (X ω) {j} + (X ⁻¹' sᶜ).indicator 1 ω :=
    hf₁.add (measurable_one.indicator (hX hs.compl))
  -- Step 1: the first term, from `P(A t = j | past) = κ (past) {j}`
  have h₁ : ∫⁻ ω, ∑ j ∈ J, W j (X ω) * κ (X ω) {j} ∂P =
      ∑ j ∈ J, ∫⁻ ω in A t ⁻¹' {j}, W j (X ω) ∂P := by
    rw [lintegral_finsetSum J hf]
    exact Finset.sum_congr rfl fun j hj ↦
      hcd.lintegral_mul_apply_eq_setLIntegral_preimage (hW j hj) (measurableSet_singleton j)
  -- Step 2: the third term, by the run lemma on the set of pasts at which `δ < G_i`
  have h₂ : ∫⁻ ω, (X ⁻¹' u).indicator (fun ω ↦ κ (X ω) {i}) ω ∂P =
      P {ω | A t ω = i ∧ δ < F t (X ω) i (Set.Ioi c)} := by
    rw [lintegral_indicator (hX hu), ← hcd.measure_preimage_inter_eq_setLIntegral hu
      (measurableSet_singleton i)]
    congr 1 with ω
    simp [u, X, and_comm]
  -- Step 3: integrate the per-past inequality: on `s`, it follows from the assumption on the
  -- weights, and elsewhere it is the trivial bound `1`
  calc P (A t ⁻¹' {i}) = ∫⁻ ω, κ (X ω) {i} ∂P := by
        simpa [hκ] using measure_action_eq h t i
    _ ≤ ∫⁻ ω, (∑ j ∈ J, W j (X ω) * κ (X ω) {j} + (X ⁻¹' sᶜ).indicator 1 ω +
          (X ⁻¹' u).indicator (fun ω ↦ κ (X ω) {i}) ω + δ) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : X ω ∈ s
        · have := hP t (X ω)
          rw [Set.indicator_of_notMem (by simpa using hω), add_zero]
          refine (hκ i _).trans_le
            ((measure_pi_argmax_eq_le_add_ite_add (F t (X ω)) i c δ).trans ?_)
          refine add_le_add (add_le_add ?_ (le_of_eq ?_)) le_rfl
          · simpa only [hκ] using hle _ hω
          · simp [hκ, u, Set.indicator_apply]
        · rw [Set.indicator_of_mem (Set.mem_preimage.2 hω), Pi.one_apply, add_assoc, add_assoc]
          exact prob_le_one.trans (le_add_left (le_add_right le_rfl))
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hf₂,
          lintegral_add_left hf₁, lintegral_indicator_one (hX hs.compl), lintegral_const,
          measure_univ, mul_one, h₁, h₂]

omit [IsFiniteMeasure P] in
/-- The per-round bound of the proof of [LS, Theorem 36.2] along a run of a
follow-the-perturbed-leader algorithm, against any environment, on a set of pasts. For arms `i ≠ j`,
a level `c`, a threshold `δ` and a round `t`, write `G_b = P(θ b > c)` for the perturbation laws of
round `t`. Let `s` be a measurable set of pasts of round `t` at which `G_j ≠ 0`. Then `P(A t = i)`
is at most
`E[𝟙{A t = j, past ∈ s} (G_j⁻¹ - 1)] + P(past ∉ s) + P(A t = i, G_i > δ) + δ`. -/
lemma measure_action_eq_le [IsProbabilityMeasure P] [TopologicalSpace β]
    [OrderClosedTopology β] [SecondCountableTopology β] [OpensMeasurableSpace β]
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) {i j : α} (hij : i ≠ j)
    (c : β) (δ : ℝ≥0∞) (t : ℕ) {s : Set (Hist 𝓞 α 𝓨 t × 𝓞)} (hs : MeasurableSet s)
    (hj : ∀ x ∈ s, F t x j (Set.Ioi c) ≠ 0) :
    P (A t ⁻¹' {i}) ≤
      ∫⁻ ω in A t ⁻¹' {j}, s.indicator (fun x ↦ (F t x j (Set.Ioi c))⁻¹ - 1)
          (history O A Y t ω, O t ω) ∂P +
        P ((fun ω ↦ (history O A Y t ω, O t ω)) ⁻¹' sᶜ) +
        P {ω | A t ω = i ∧ δ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} + δ := by
  have hG : Measurable fun x ↦ F t x j (Set.Ioi c) :=
    (Measure.measurable_coe measurableSet_Ioi).comp (hF t j)
  simpa using measure_action_eq_le_sum h {j} c δ t hs
    (W := fun _ ↦ s.indicator fun x ↦ (F t x j (Set.Ioi c))⁻¹ - 1)
    (fun _ _ ↦ (hG.inv.sub_const 1).indicator hs) fun x hx ↦ by
      have := hP t x
      simpa [Set.indicator_of_mem hx] using
        measure_pi_argmax_eq_and_le_le_inv_sub_one_mul (F t x) hij c (hj x hx)

omit [IsFiniteMeasure P] in
/-- The per-round bound of the proof of [LS, Theorem 36.2] along a run of a
follow-the-perturbed-leader algorithm, against any environment. For arms `i ≠ j`, a level `c`, a
threshold `δ` and a round `t`, write `G_b = P(θ b > c)` for the perturbation laws of round `t`. If
`G_j ≠ 0` almost surely, then `P(A t = i) ≤ E[𝟙{A t = j} (G_j⁻¹ - 1)] + P(A t = i, G_i > δ) + δ`. -/
lemma measure_action_eq_le_of_ae_ne_zero [IsProbabilityMeasure P] [TopologicalSpace β]
    [OrderClosedTopology β] [SecondCountableTopology β] [OpensMeasurableSpace β]
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P) {i j : α} (hij : i ≠ j)
    (c : β) (δ : ℝ≥0∞) (t : ℕ)
    (hj : ∀ᵐ ω ∂P, F t (history O A Y t ω, O t ω) j (Set.Ioi c) ≠ 0) :
    P (A t ⁻¹' {i}) ≤
      ∫⁻ ω in A t ⁻¹' {j}, (F t (history O A Y t ω, O t ω) j (Set.Ioi c))⁻¹ - 1 ∂P +
        P {ω | A t ω = i ∧ δ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} + δ := by
  -- the pasts at which `G_j ≠ 0` have full probability
  have hs : MeasurableSet {x : Hist 𝓞 α 𝓨 t × 𝓞 | F t x j (Set.Ioi c) ≠ 0} :=
    ((Measure.measurable_coe measurableSet_Ioi).comp (hF t j)) (measurableSet_singleton 0).compl
  refine (measure_action_eq_le h hij c δ t hs fun _ hx ↦ hx).trans ?_
  rw [measure_eq_zero_iff_ae_notMem.2 ?_, add_zero]
  · gcongr
    exact Set.indicator_le_self _ _ _
  · filter_upwards [hj] with ω hω using by simpa using hω

omit [IsFiniteMeasure P] in
/-- The per-round bound for the comparison with two arms, along a run of a
follow-the-perturbed-leader algorithm against any environment. For distinct arms `i`, `j` and `k`, a
level `c`, a threshold `δ` and a round `t`, write `G_b = P(θ b > c)` for the perturbation laws of
round `t`, and `W = (G_j⁻¹ - 1) ^ (1 / 2) (G_k⁻¹ - 1) ^ (1 / 2)`. If almost surely `G_j` and `G_k`
are not both `0`, then
`P(A t = i) ≤ E[𝟙{A t = j} W] + E[𝟙{A t = k} W] + P(A t = i, G_i > δ) + δ`. -/
lemma measure_action_eq_le_rpow_mul_rpow_of_ae_ne_zero [IsProbabilityMeasure P]
    [TopologicalSpace β] [OrderClosedTopology β] [SecondCountableTopology β]
    [OpensMeasurableSpace β] (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P)
    {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : β) (δ : ℝ≥0∞) (t : ℕ)
    (h0 : ∀ᵐ ω ∂P, F t (history O A Y t ω, O t ω) j (Set.Ioi c) ≠ 0 ∨
      F t (history O A Y t ω, O t ω) k (Set.Ioi c) ≠ 0) :
    P (A t ⁻¹' {i}) ≤
      ∫⁻ ω in A t ⁻¹' {j}, ((F t (history O A Y t ω, O t ω) j (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) *
          ((F t (history O A Y t ω, O t ω) k (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) ∂P +
        ∫⁻ ω in A t ⁻¹' {k}, ((F t (history O A Y t ω, O t ω) j (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) *
          ((F t (history O A Y t ω, O t ω) k (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) ∂P +
        P {ω | A t ω = i ∧ δ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} + δ := by
  classical
  have hG (a : α) : Measurable fun x ↦ F t x a (Set.Ioi c) :=
    (Measure.measurable_coe measurableSet_Ioi).comp (hF t a)
  -- the pasts at which `G_j ≠ 0` or `G_k ≠ 0` have full probability
  set s : Set (Hist 𝓞 α 𝓨 t × 𝓞) := {x | F t x j (Set.Ioi c) ≠ 0 ∨ F t x k (Set.Ioi c) ≠ 0}
  have hs : MeasurableSet s :=
    (hG j (measurableSet_singleton 0)).compl.union (hG k (measurableSet_singleton 0)).compl
  have hle := measure_action_eq_le_sum h {j, k} c δ t hs (i := i)
    (W := fun _ x ↦ ((F t x j (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ) *
      ((F t x k (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ))
    (fun _ _ ↦ (((hG j).inv.sub_const 1).pow_const _).mul (((hG k).inv.sub_const 1).pow_const _))
    fun x hx ↦ by
      have := hP t x
      rw [Finset.sum_pair hjk, ← mul_add]
      exact measure_pi_argmax_eq_and_le_le_rpow_mul_rpow_mul (F t x) hij hik c hx
  have hnull : P ((fun ω ↦ (history O A Y t ω, O t ω)) ⁻¹' sᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with ω hω using by simpa [s, imp_iff_not_or] using hω
  rwa [Finset.sum_pair hjk, hnull, add_zero] at hle

omit [IsFiniteMeasure P] in
/-- **[LS, Theorem 36.2], in terms of the perturbation laws along the run.** For a run of a
follow-the-perturbed-leader algorithm against any environment, arms `i ≠ j`, a level `c` and a
horizon `n`, write `G_b(t) = P(θ b > c)` for the perturbation laws of round `t`. If `G_j(t) ≠ 0`
almost surely at every round `t < n`, then
`E[T_i(n)] ≤ 1 + E[∑_{t < n, A t = j} (G_j(t)⁻¹ - 1)] + ∑_{t < n} P(A t = i, G_i(t) > 1 / n)`. -/
theorem lintegral_pullCount_le_of_ae_ne_zero [DecidableEq α] [IsProbabilityMeasure P]
    [TopologicalSpace β] [OrderClosedTopology β] [SecondCountableTopology β]
    [OpensMeasurableSpace β] (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) env P)
    {i j : α} (hij : i ≠ j) (c : β) (n : ℕ)
    (hj : ∀ t < n, ∀ᵐ ω ∂P, F t (history O A Y t ω, O t ω) j (Set.Ioi c) ≠ 0) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + ∑ t ∈ Finset.range n,
          ∫⁻ ω in A t ⁻¹' {j}, (F t (history O A Y t ω, O t ω) j (Set.Ioi c))⁻¹ - 1 ∂P +
        ∑ t ∈ Finset.range n,
          P {ω | A t ω = i ∧ (n : ℝ≥0∞)⁻¹ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} := by
  -- sum the per-round bounds over the rounds: the terms `1 / n` add up to at most `1`
  calc ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P = ∑ t ∈ Finset.range n, P (A t ⁻¹' {i}) :=
        lintegral_pullCount_eq_sum h.measurable_action i n
    _ ≤ ∑ t ∈ Finset.range n,
          (∫⁻ ω in A t ⁻¹' {j}, (F t (history O A Y t ω, O t ω) j (Set.Ioi c))⁻¹ - 1 ∂P +
            P {ω | A t ω = i ∧ (n : ℝ≥0∞)⁻¹ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} +
              (n : ℝ≥0∞)⁻¹) :=
        Finset.sum_le_sum fun t ht ↦
          measure_action_eq_le_of_ae_ne_zero h hij c _ t (hj t (Finset.mem_range.mp ht))
    _ = n * (n : ℝ≥0∞)⁻¹ + ∑ t ∈ Finset.range n,
          ∫⁻ ω in A t ⁻¹' {j}, (F t (history O A Y t ω, O t ω) j (Set.Ioi c))⁻¹ - 1 ∂P +
        ∑ t ∈ Finset.range n,
          P {ω | A t ω = i ∧ (n : ℝ≥0∞)⁻¹ < F t (history O A Y t ω, O t ω) i (Set.Ioi c)} := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    _ ≤ _ := by
      gcongr
      exact ENNReal.mul_inv_le_one _

omit [MeasurableEq β] [MeasurableSup₂ β] in
/-- The probability that a perturbation of law `Φ s y` exceeds a level is a measurable function of
`(s, y)`. -/
private lemma measurable_apply_Ioi [TopologicalSpace β] [OrderClosedTopology β]
    [OpensMeasurableSpace β] {Φ : ℕ → ℝ → Measure β} (hΦ : ∀ s, Measurable (Φ s)) (c : β) :
    Measurable fun q : ℕ × ℝ ↦ Φ q.1 q.2 (Set.Ioi c) :=
  measurable_from_prod_countable_right fun s ↦
    (Measure.measurable_coe measurableSet_Ioi).comp (hΦ s)

omit [Fintype α] [Nonempty α] [LinearOrder β] [MeasurableEq β] [MeasurableSup₂ β]
  [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- If the perturbation law of `a` is a function `Φ a` of the number of pulls and of the sum of the
rewards of `a` in the history, then along a run it is `Φ a` at `pullCount` and `sumRewards`. -/
private lemma apply_history_eq [DecidableEq α] {O : ℕ → Ω → Unit} {Y : ℕ → Ω → ℝ}
    {F : (n : ℕ) → Hist Unit α ℝ n × Unit → α → Measure β}
    {Φ : α → ℕ → ℝ → Measure β}
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a)) (t : ℕ) (ω : Ω)
    (a : α) : F t (history O A Y t ω, O t ω) a =
      Φ a (pullCount A a t ω) (sumRewards A Y a t ω) := by
  rw [hFΦ, pullCount_eq_pullCount' (O := O) (R' := Y), sumRewards_eq_sumRewards' (O := O)]

omit [IsFiniteMeasure P] in
/-- **[LS, Theorem 36.2], with odds truncated at the horizon.** Consider a run of a
follow-the-perturbed-leader algorithm against the stochastic bandit `Environment.bandit ν`, whose
perturbation law of each arm `a` depends on the history only through the number of pulls `s` of `a`
and the sum `x` of its rewards, as `Φ a s x`. For arms `i ≠ j`, a level `c` and a horizon `n`, write
`G_{a s} = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi c)` in the reward-stack model `streamMeasure ν`, where
`X_k a` is the `(k + 1)`-th reward of arm `a`. Then
`E[T_i(n)] ≤ 1 + ∑_{s < n} E[min (G_{j s}⁻¹ - 1) n] + ∑_{s < n} P(G_{i s} > 1 / n)`.

[LS] takes `j` optimal and `c = μ_j - ε`, and does not truncate the odds `G_{j s}⁻¹ - 1`; the
inequality holds for all arms `i ≠ j` and all levels `c`. The truncation expresses that the arm `j`
has a given number of pulls during at most `n` rounds. It matters when `G_{j s}⁻¹` is not
integrable. -/
theorem lintegral_pullCount_le [DecidableEq α] [IsProbabilityMeasure P] [TopologicalSpace β]
    [OrderClosedTopology β] [SecondCountableTopology β] [OpensMeasurableSpace β]
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {Y : ℕ → Ω → ℝ}
    {F : (n : ℕ) → Hist Unit α ℝ n × Unit → α → Measure β} {hF : ∀ n a, Measurable fun x ↦ F n x a}
    {hP : ∀ n x a, IsProbabilityMeasure (F n x a)}
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    {i j : α} (hij : i ≠ j) (c : β) (n : ℕ) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + ∑ s ∈ Finset.range n,
          ∫⁻ x, min ((Φ j s (∑ k ∈ Finset.range s, x k j) (Set.Ioi c))⁻¹ - 1) n
            ∂(streamMeasure ν) +
        ∑ s ∈ Finset.range n,
          streamMeasure ν {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ k ∈ Finset.range s, x k i) (Set.Ioi c)} := by
  have hG (a : α) := measurable_apply_Ioi (hΦ a) c
  -- along the run, the perturbation law of `a` is `Φ a` at the pull count and sum of rewards of `a`
  have hF_run := apply_history_eq (O := O) (A := A) (Y := Y) hFΦ
  -- the odds of `j` after `s` pulls with sum of rewards `y`, and the same odds where at most `n`
  set w : ℕ → ℝ → ℝ≥0∞ := fun s y ↦ (Φ j s y (Set.Ioi c))⁻¹ - 1
  have hw : Measurable fun q : ℕ × ℝ ↦ w q.1 q.2 := (hG j).inv.sub_const 1
  set W : ℕ → ℝ → ℝ≥0∞ := fun s ↦ {y | w s y ≤ n}.indicator (w s)
  have hW : Measurable fun q : ℕ × ℝ ↦ W q.1 q.2 :=
    hw.indicator (measurableSet_le hw measurable_const)
  -- Step 1: the per-round bounds with `δ = 1 / n`, whose terms `1 / n` add up to at most `1`, on
  -- the pasts at which the odds of `j` are at most `n`
  have hround (t : ℕ) : P (A t ⁻¹' {i}) ≤
      ∫⁻ ω in A t ⁻¹' {j}, W (pullCount A j t ω) (sumRewards A Y j t ω) ∂P +
        P {ω | (n : ℝ≥0∞) < w (pullCount A j t ω) (sumRewards A Y j t ω)} +
        P {ω | A t ω = i ∧
          (n : ℝ≥0∞)⁻¹ < Φ i (pullCount A i t ω) (sumRewards A Y i t ω) (Set.Ioi c)} +
        (n : ℝ≥0∞)⁻¹ := by
    set u : Set (Hist Unit α ℝ t × Unit) := {x | (F t x j (Set.Ioi c))⁻¹ - 1 ≤ n}
    have hu : MeasurableSet u :=
      measurableSet_le (((Measure.measurable_coe measurableSet_Ioi).comp (hF t j)).inv.sub_const 1)
        measurable_const
    -- the odds of `j` and the set `u` along the run
    have hodds (ω : Ω) : u.indicator (fun x ↦ (F t x j (Set.Ioi c))⁻¹ - 1)
        (history O A Y t ω, O t ω) = W (pullCount A j t ω) (sumRewards A Y j t ω) := by
      simp [u, W, w, Set.indicator_apply, hF_run]
    have hcompl : (fun ω ↦ (history O A Y t ω, O t ω)) ⁻¹' uᶜ =
        {ω | (n : ℝ≥0∞) < w (pullCount A j t ω) (sumRewards A Y j t ω)} := by
      ext ω
      simp [u, w, hF_run, lt_tsub_iff_right]
    have hle := measure_action_eq_le h hij c (n : ℝ≥0∞)⁻¹ t hu fun x hx h0 ↦ by simp [u, h0] at hx
    simpa only [hodds, hcompl, hF_run] using hle
  -- Step 2: the odds exceed `n` at a round `t < n` with at most the sum over `s < n` of the
  -- probabilities that they do after `s` pulls
  have hlarge (t : ℕ) (ht : t < n) :
      P {ω | (n : ℝ≥0∞) < w (pullCount A j t ω) (sumRewards A Y j t ω)} ≤
        ∑ s ∈ Finset.range n,
          streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)} :=
    (Bandits.prob_pullCount_prod_sumRewards_mem_le h j t
      (measurableSet_lt measurable_const hw)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 ht))
  -- Step 3: the truncated odds are the odds at most `n`, plus `n` where they exceed it
  have hmin (s : ℕ) : ∫⁻ x, W s (∑ k ∈ Finset.range s, x k j) ∂(streamMeasure ν) +
      n * streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)} =
        ∫⁻ x, min (w s (∑ k ∈ Finset.range s, x k j)) n ∂(streamMeasure ν) := by
    have hm : Measurable fun x : ℕ → α → ℝ ↦ (s, ∑ k ∈ Finset.range s, x k j) := by fun_prop
    have hws : Measurable fun x : ℕ → α → ℝ ↦ w s (∑ k ∈ Finset.range s, x k j) := hw.comp hm
    rw [lintegral_min_const_eq_add hws,
      ← lintegral_indicator (measurableSet_le hws measurable_const)]
    simp only [W, Set.indicator_apply, Set.mem_ofPred_eq]
  calc ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P = ∑ t ∈ Finset.range n, P (A t ⁻¹' {i}) :=
        lintegral_pullCount_eq_sum h.measurable_action i n
    _ ≤ ∑ t ∈ Finset.range n,
          (∫⁻ ω in A t ⁻¹' {j}, W (pullCount A j t ω) (sumRewards A Y j t ω) ∂P +
            ∑ s ∈ Finset.range n,
              streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)} +
            P {ω | A t ω = i ∧
              (n : ℝ≥0∞)⁻¹ < Φ i (pullCount A i t ω) (sumRewards A Y i t ω) (Set.Ioi c)} +
              (n : ℝ≥0∞)⁻¹) := by
        refine Finset.sum_le_sum fun t ht ↦ (hround t).trans ?_
        gcongr
        exact hlarge t (Finset.mem_range.1 ht)
    _ = n * (n : ℝ≥0∞)⁻¹ + (∑ t ∈ Finset.range n,
          ∫⁻ ω in A t ⁻¹' {j}, W (pullCount A j t ω) (sumRewards A Y j t ω) ∂P +
          n * ∑ s ∈ Finset.range n,
            streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)}) +
        ∑ t ∈ Finset.range n, P {ω | A t ω = i ∧
          (n : ℝ≥0∞)⁻¹ < Φ i (pullCount A i t ω) (sumRewards A Y i t ω) (Set.Ioi c)} := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ 1 + ∑ s ∈ Finset.range n, (∫⁻ x, W s (∑ k ∈ Finset.range s, x k j) ∂(streamMeasure ν) +
          n * streamMeasure ν {x | (n : ℝ≥0∞) < w s (∑ k ∈ Finset.range s, x k j)}) +
        ∑ s ∈ Finset.range n, streamMeasure ν
          {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ k ∈ Finset.range s, x k i) (Set.Ioi c)} := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      gcongr ?_ + (?_ + _) + ?_
      · exact ENNReal.mul_inv_le_one _
      · exact sum_setLIntegral_action_eq_pullCount_sumRewards_le h j n hW
      · exact sum_measure_action_eq_and_pullCount_sumRewards_le h i n
          (p := fun s y ↦ (n : ℝ≥0∞)⁻¹ < Φ i s y (Set.Ioi c))
          (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hG i)))
    _ = _ := by simp_rw [hmin, w]

omit [IsFiniteMeasure P] in
/-- **[LS, Theorem 36.2] for the comparison with two arms.** Consider a run of a
follow-the-perturbed-leader algorithm against the stochastic bandit `Environment.bandit ν`, whose
perturbation law of each arm `a` depends on the history only through the number of pulls `s` of `a`
and the sum `x` of its rewards, as `Φ a s x`. For distinct arms `i`, `j` and `k`, a level `c` and a
horizon `n`, write `G_{a s} = Φ a s (X₀ a + ⋯ + X_{s-1} a) (Ioi c)` in the reward-stack model
`streamMeasure ν`, where `X_k a` is the `(k + 1)`-th reward of arm `a`. Then `E[T_i(n)]` is at most
`1 + 2 (∑_{s < n} E[(G_{j s}⁻¹ - 1) ^ (1 / 2)]) (∑_{s < n} E[(G_{k s}⁻¹ - 1) ^ (1 / 2)])
+ ∑_{s < n} P(G_{i s} > 1 / n)`.

This bound is useful when `G_{j s}⁻¹` and `G_{k s}⁻¹` are not integrable while their square roots
are. -/
theorem lintegral_pullCount_le_mul [DecidableEq α] [IsProbabilityMeasure P] [TopologicalSpace β]
    [OrderClosedTopology β] [SecondCountableTopology β] [OpensMeasurableSpace β]
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {Y : ℕ → Ω → ℝ}
    {F : (n : ℕ) → Hist Unit α ℝ n × Unit → α → Measure β} {hF : ∀ n a, Measurable fun x ↦ F n x a}
    {hP : ∀ n x a, IsProbabilityMeasure (F n x a)}
    (h : IsAlgEnvSeq O A Y (perturbedLeaderAlgorithm F hF hP) (Environment.bandit ν) P)
    (Φ : α → ℕ → ℝ → Measure β) (hΦ : ∀ a s, Measurable (Φ a s))
    (hFΦ : ∀ t x a, F t x a = Φ a (pullCount' t x.1 a) (sumRewards' t x.1 a))
    {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : β) (n : ℕ) :
    ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      1 + 2 * ((∑ s ∈ Finset.range n, ∫⁻ x,
            ((Φ j s (∑ m ∈ Finset.range s, x m j) (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
              ∂(streamMeasure ν)) *
          ∑ s ∈ Finset.range n, ∫⁻ x,
            ((Φ k s (∑ m ∈ Finset.range s, x m k) (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
              ∂(streamMeasure ν)) +
        ∑ s ∈ Finset.range n,
          streamMeasure ν {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ m ∈ Finset.range s, x m i) (Set.Ioi c)} := by
  have hG (a : α) := measurable_apply_Ioi (hΦ a) c
  -- along the run, the perturbation law of `a` is `Φ a` at the pull count and sum of rewards of `a`
  have hF_run := apply_history_eq (O := O) (A := A) (Y := Y) hFΦ
  -- the square root of the odds of `a` after `s` pulls with sum of rewards `y`
  set w : α → ℕ → ℝ → ℝ≥0∞ := fun a s y ↦ ((Φ a s y (Set.Ioi c))⁻¹ - 1) ^ (2⁻¹ : ℝ)
  have hw (a : α) : Measurable fun q : ℕ × ℝ ↦ w a q.1 q.2 :=
    ((hG a).inv.sub_const 1).pow_const _
  set S : α → ℝ≥0∞ := fun a ↦
    ∑ s ∈ Finset.range n, ∫⁻ x, w a s (∑ m ∈ Finset.range s, x m a) ∂(streamMeasure ν)
  -- Step 1: if `S a` is finite, then almost surely `G_a ≠ 0` at every round `t < n`
  have hzero (a : α) (ha : S a ≠ ∞) :
      ∀ᵐ ω ∂P, ∀ t < n, Φ a (pullCount A a t ω) (sumRewards A Y a t ω) (Set.Ioi c) ≠ 0 := by
    have hstream : ∀ᵐ x ∂streamMeasure ν, ∀ s < n,
        Φ a s (∑ m ∈ Finset.range s, x m a) (Set.Ioi c) ≠ 0 := by
      refine ae_all_iff.2 fun s ↦ ?_
      by_cases hs : s < n
      · have hm : Measurable fun x : ℕ → α → ℝ ↦ w a s (∑ m ∈ Finset.range s, x m a) :=
          (hw a).comp (g := fun q : ℕ × ℝ ↦ w a q.1 q.2)
            (f := fun x : ℕ → α → ℝ ↦ (s, ∑ m ∈ Finset.range s, x m a)) (by fun_prop)
        filter_upwards [ae_lt_top hm (ENNReal.sum_ne_top.1 ha s (Finset.mem_range.2 hs))]
          with x hx _ h0
        simp [w, h0] at hx
      · exact .of_forall fun _ hs' ↦ absurd hs' hs
    have h_le := measure_exists_lt_pullCount_sumRewards_le h a n fun s y ↦ Φ a s y (Set.Ioi c) = 0
    have h_null : P {ω | ∃ t < n,
        Φ a (pullCount A a t ω) (sumRewards A Y a t ω) (Set.Ioi c) = 0} = 0 :=
      nonpos_iff_eq_zero.1 (h_le.trans_eq (by simpa [ae_iff] using hstream))
    simpa [ae_iff] using h_null
  suffices hS : ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤ 1 + 2 * (S j * S k) +
      ∑ s ∈ Finset.range n, streamMeasure ν
        {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ m ∈ Finset.range s, x m i) (Set.Ioi c)} from hS
  rcases eq_or_ne (S j * S k) ∞ with htop | htop
  · simp [htop]
  have hfin : S j ≠ ∞ ∨ S k ≠ ∞ := by
    by_contra! hcon
    simp [hcon] at htop
  -- Step 2: the per-round bounds with `δ = 1 / n`, for the comparison with `j` and `k`: if `i` is
  -- played with a perturbation at most `c`, then those of `j` and `k` are both at most `c`
  have hround (t : ℕ) (ht : t < n) : P (A t ⁻¹' {i}) ≤
      ∫⁻ ω in A t ⁻¹' {j}, w j (pullCount A j t ω) (sumRewards A Y j t ω) *
          w k (pullCount A k t ω) (sumRewards A Y k t ω) ∂P +
        ∫⁻ ω in A t ⁻¹' {k}, w k (pullCount A k t ω) (sumRewards A Y k t ω) *
          w j (pullCount A j t ω) (sumRewards A Y j t ω) ∂P +
        P {ω | A t ω = i ∧
          (n : ℝ≥0∞)⁻¹ < Φ i (pullCount A i t ω) (sumRewards A Y i t ω) (Set.Ioi c)} +
        (n : ℝ≥0∞)⁻¹ := by
    have h0 : ∀ᵐ ω ∂P, F t (history O A Y t ω, O t ω) j (Set.Ioi c) ≠ 0 ∨
        F t (history O A Y t ω, O t ω) k (Set.Ioi c) ≠ 0 := by
      simp only [hF_run]
      rcases hfin with hS | hS
      · filter_upwards [hzero j hS] with ω hω using Or.inl (hω t ht)
      · filter_upwards [hzero k hS] with ω hω using Or.inr (hω t ht)
    simpa only [hF_run, w, mul_comm] using
      measure_action_eq_le_rpow_mul_rpow_of_ae_ne_zero h hij hik hjk c (n : ℝ≥0∞)⁻¹ t h0
  -- Step 3: sum over the rounds and transfer to the reward-stack model, in which the rewards of `j`
  -- and `k` are independent, hence the product `S j * S k`
  calc ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P = ∑ t ∈ Finset.range n, P (A t ⁻¹' {i}) :=
        lintegral_pullCount_eq_sum h.measurable_action i n
    _ ≤ _ := Finset.sum_le_sum fun t ht ↦ hround t (Finset.mem_range.1 ht)
    _ ≤ (S j * S k + S k * S j) + ∑ s ∈ Finset.range n, streamMeasure ν
          {x | (n : ℝ≥0∞)⁻¹ < Φ i s (∑ m ∈ Finset.range s, x m i) (Set.Ioi c)} + 1 := by
      simp only [Finset.sum_add_distrib]
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · exact sum_setLIntegral_action_eq_mul_pullCount_sumRewards_le h hjk n (hw j) (hw k)
      · exact sum_setLIntegral_action_eq_mul_pullCount_sumRewards_le h hjk.symm n (hw k) (hw j)
      · exact sum_measure_action_eq_and_pullCount_sumRewards_le h i n
          (p := fun s y ↦ (n : ℝ≥0∞)⁻¹ < Φ i s y (Set.Ioi c))
          (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hG i)))
      · simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          ENNReal.mul_inv_le_one (n : ℝ≥0∞)
    _ = _ := by ring

end PerturbedLeader

end LMLExplore.Bandits
