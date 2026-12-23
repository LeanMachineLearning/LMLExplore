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
* `measure_pi_argmax_eq_le_inv_sub_one_mul_add`: the per-round inequality of the proof of
  [LS, Theorem 36.2]: with `G_b = P(θ b > c)` and `G_j ≠ 0`, for every threshold `δ`,
  `P(argmax θ = i) ≤ (G_j⁻¹ - 1) P(argmax θ = j) + 𝟙{δ < G_i} P(argmax θ = i) + δ`.

In the namespace `LMLExplore.Bandits.PerturbedLeader`, for a run of `perturbedLeaderAlgorithm`:
* `measure_preimage_inter_action_eq`: the run lemma in integral form, for a measurable set `s` of
  pasts and an arm `a`, `P(past ∈ s, A n = a) = ∫_{past ∈ s} (⊗ b, F n (past) b) {argmax = a} dP`;
* `measure_action_eq`: `P(A n = a) = E[(⊗ b, F n (past) b) {argmax = a}]`;
* `measure_preimage_inter_action_eq_zero`: if at every past in a measurable set `s` there are an
  arm `b` and a level `c` with `θ a < c ≤ θ b` almost surely, then `a` is almost surely not played
  while the past is in `s`;
* `measure_action_eq_le`: the per-round bound of the proof of [LS, Theorem 36.2], for a measurable
  set `s` of pasts at which `G_j ≠ 0`: `P(A t = i)` is at most
  `E[𝟙{A t = j, past ∈ s} (G_j⁻¹ - 1)] + P(past ∉ s) + P(A t = i, G_i > δ) + δ`;
* `measure_action_eq_le_of_ae_ne_zero`: the per-round bound of the proof of [LS, Theorem 36.2],
  `P(A t = i) ≤ E[𝟙{A t = j} (G_j⁻¹ - 1)] + P(A t = i, G_i > δ) + δ` if `G_j ≠ 0` almost surely;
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
  truncation of the odds `G_{j s}⁻¹ - 1` at the horizon `n` is not in [LS].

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
/-- The per-round inequality of the proof of [LS, Theorem 36.2]: for arms `i ≠ j`, a level `c`, a
threshold `δ` and independent perturbations `θ b ∼ μ b`, with `G_b = P(θ b > c)` and `G_j ≠ 0`,
`P(argmax θ = i) ≤ (G_j⁻¹ - 1) P(argmax θ = j) + 𝟙{δ < G_i} P(argmax θ = i) + δ`. The first term
bounds the probability that `i` is played with `θ i ≤ c`, by [LS, (36.5)], and the other two the
probability that `i` is played with `θ i > c`. -/
lemma measure_pi_argmax_eq_le_inv_sub_one_mul_add [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [OpensMeasurableSpace β] (μ : α → Measure β)
    [∀ a, IsProbabilityMeasure (μ a)] {i j : α} (hij : i ≠ j) (c : β) (δ : ℝ≥0∞)
    (hj : μ j (Set.Ioi c) ≠ 0) :
    Measure.pi μ {θ | argmax θ = i} ≤
      ((μ j (Set.Ioi c))⁻¹ - 1) * Measure.pi μ {θ | argmax θ = j} +
        (if δ < μ i (Set.Ioi c) then Measure.pi μ {θ | argmax θ = i} else 0) + δ := by
  have hsplit : Measure.pi μ {θ | argmax θ = i} ≤ Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} +
      Measure.pi μ {θ | argmax θ = i ∧ c < θ i} := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro θ (hθ : argmax θ = i)
    rcases le_or_gt (θ i) c with hc | hc
    · exact Or.inl ⟨hθ, hc⟩
    · exact Or.inr ⟨hθ, hc⟩
  -- the event `θ i ≤ c`: [LS, (36.5)], divided by `G_j`, with `(1 - G_j) / G_j = G_j⁻¹ - 1`
  have h_le : Measure.pi μ {θ | argmax θ = i ∧ θ i ≤ c} ≤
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
  -- the event `θ i > c`, which has probability `G_i`
  have h_gt : Measure.pi μ {θ | argmax θ = i ∧ c < θ i} ≤
      (if δ < μ i (Set.Ioi c) then Measure.pi μ {θ | argmax θ = i} else 0) + δ := by
    split_ifs with hδ
    · exact le_add_right (measure_mono fun θ hθ ↦ hθ.1)
    · calc Measure.pi μ {θ | argmax θ = i ∧ c < θ i}
          ≤ Measure.pi μ (Function.eval i ⁻¹' Set.Ioi c) := measure_mono fun θ hθ ↦ hθ.2
        _ = μ i (Set.Ioi c) :=
          (measurePreserving_eval μ i).measure_preimage measurableSet_Ioi.nullMeasurableSet
        _ ≤ 0 + δ := by rw [zero_add]; exact not_lt.mp hδ
  calc Measure.pi μ {θ | argmax θ = i}
      ≤ ((μ j (Set.Ioi c))⁻¹ - 1) * Measure.pi μ {θ | argmax θ = j} +
        ((if δ < μ i (Set.Ioi c) then Measure.pi μ {θ | argmax θ = i} else 0) + δ) :=
        hsplit.trans (add_le_add h_le h_gt)
    _ = _ := (add_assoc _ _ _).symm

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
  -- `G a x` is the probability that the perturbation of `a` exceeds `c` at the past `x`, and
  -- `W x` the odds `(G j x)⁻¹ - 1`, replaced by `0` outside `s`
  set G : α → Hist 𝓞 α 𝓨 t × 𝓞 → ℝ≥0∞ := fun a x ↦ F t x a (Set.Ioi c)
  have hG a : Measurable (G a) := (Measure.measurable_coe measurableSet_Ioi).comp (hF t a)
  set W : Hist 𝓞 α 𝓨 t × 𝓞 → ℝ≥0∞ := s.indicator fun x ↦ (G j x)⁻¹ - 1
  have hW : Measurable W := ((hG j).inv.sub_const 1).indicator hs
  set X : Ω → Hist 𝓞 α 𝓨 t × 𝓞 := fun ω ↦ (history O A Y t ω, O t ω)
  have hX : Measurable X := (h.measurable_history t).prodMk (h.measurable_obs t)
  set κ := perturbedLeaderKernel (F t) (hF t) (hP t)
  have hκ (a : α) (x : Hist 𝓞 α 𝓨 t × 𝓞) : κ x {a} = Measure.pi (F t x) {θ | argmax θ = a} :=
    perturbedLeaderKernel_apply_singleton x a
  have hcd : HasCondDistrib (A t) X κ P := h.hasCondDistrib_action t
  set u : Set (Hist 𝓞 α 𝓨 t × 𝓞) := {x | δ < G i x}
  have hu : MeasurableSet u := measurableSet_lt measurable_const (hG i)
  have hf₁ : Measurable fun ω ↦ W (X ω) * κ (X ω) {j} :=
    (hW.comp hX).mul ((κ.measurable_coe (measurableSet_singleton j)).comp hX)
  have hf₂ : Measurable fun ω ↦ W (X ω) * κ (X ω) {j} + (X ⁻¹' sᶜ).indicator 1 ω :=
    hf₁.add (measurable_one.indicator (hX hs.compl))
  -- Step 1: the first term, from `P(A t = j | past) = κ (past) {j}`
  have h₁ : ∫⁻ ω, W (X ω) * κ (X ω) {j} ∂P = ∫⁻ ω in A t ⁻¹' {j}, W (X ω) ∂P :=
    hcd.lintegral_mul_apply_eq_setLIntegral_preimage hW (measurableSet_singleton j)
  -- Step 2: the third term, by the run lemma on the set of pasts at which `δ < G_i`
  have h₂ : ∫⁻ ω, (X ⁻¹' u).indicator (fun ω ↦ κ (X ω) {i}) ω ∂P =
      P {ω | A t ω = i ∧ δ < G i (X ω)} := by
    rw [lintegral_indicator (hX hu), ← hcd.measure_preimage_inter_eq_setLIntegral hu
      (measurableSet_singleton i)]
    congr 1 with ω
    simp [u, X, and_comm]
  -- Step 3: integrate the per-past inequality: on `s`, it is
  -- `measure_pi_argmax_eq_le_inv_sub_one_mul_add`, and elsewhere the trivial bound `1`
  calc P (A t ⁻¹' {i}) = ∫⁻ ω, κ (X ω) {i} ∂P := by
        simpa [hκ] using measure_action_eq h t i
    _ ≤ ∫⁻ ω, (W (X ω) * κ (X ω) {j} + (X ⁻¹' sᶜ).indicator 1 ω +
          (X ⁻¹' u).indicator (fun ω ↦ κ (X ω) {i}) ω + δ) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : X ω ∈ s
        · have hWω : W (X ω) = (G j (X ω))⁻¹ - 1 := Set.indicator_of_mem hω _
          have := hP t (X ω)
          rw [hWω, Set.indicator_of_notMem (by simpa using hω), add_zero]
          simpa [hκ, G, u, Set.indicator_apply] using
            measure_pi_argmax_eq_le_inv_sub_one_mul_add (F t (X ω)) hij c δ (hj _ hω)
        · rw [Set.indicator_of_mem (Set.mem_preimage.2 hω), Pi.one_apply, add_assoc, add_assoc]
          exact prob_le_one.trans (le_add_left (le_add_right le_rfl))
    _ = ∫⁻ ω in A t ⁻¹' {j}, W (X ω) ∂P + P (X ⁻¹' sᶜ) +
          P {ω | A t ω = i ∧ δ < G i (X ω)} + δ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hf₂,
          lintegral_add_left hf₁, lintegral_indicator_one (hX hs.compl), lintegral_const,
          measure_univ, mul_one, h₁, h₂]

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
  have hG (a : α) : Measurable fun q : ℕ × ℝ ↦ Φ a q.1 q.2 (Set.Ioi c) :=
    measurable_from_prod_countable_right fun s ↦
      (Measure.measurable_coe measurableSet_Ioi).comp (hΦ a s)
  -- along the run, the perturbation law of `a` is `Φ a` at the pull count and sum of rewards of `a`
  have hF_run (t : ℕ) (ω : Ω) (a : α) : F t (history O A Y t ω, O t ω) a =
      Φ a (pullCount A a t ω) (sumRewards A Y a t ω) := by
    rw [hFΦ, pullCount_eq_pullCount' (O := O) (R' := Y), sumRewards_eq_sumRewards' (O := O)]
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

end PerturbedLeader

end LMLExplore.Bandits
