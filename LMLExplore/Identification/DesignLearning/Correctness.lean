/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.Identification.DesignLearning.Basic
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import Mathlib.Probability.ProductMeasure
import LMLExplore.Identification.Correctness.Basic
import LMLExplore.Probability.Martingale.ExactVille
import LMLExplore.Probability.ProductMeasure
import LMLExplore.SequentialLearning.BanditFeedback

/-!
# The algorithm that learns the design is `δ`-correct when it stops

The algorithm that learns the design (`LMLExplore.Identification.designLearning`) runs a sequence
of experts `(j e, S e, g e)` on fresh blocks and stops at level `δ` when the wealth of an answer
`i`, the product of the bets `exp (g e)` of the experts of the answer `i` on their exploitation
blocks, reaches `1 / (δ w i)` [EVR26, Note 49, Section 3]. This file proves that it is
`δ`-correct when it stops on every identification task with countably many answers, at every
model, dominated or not, when the exponential of every expert of an answer `j` has mean at most
`1` under the law of the table of its design at every alternative to `j`, and `∑' i, w i ≤ 1`
[DS26, Theorem 6.10 (1)]:

* **The blocks are fresh.** Along a run of an algorithm against a stochastic bandit, weighted by
  a nonnegative function of the past on which the rounds from a time on pull the arms of
  consecutive blocks of a shape, the blocks read from that time are i.i.d. with the law of the
  table of that design (`Learning.IsAlgEnvSeq.lintegral_mul_comp_seq_readBlock`, and
  `Learning.IsAlgEnvSeq.lintegral_mul_comp_readBlock` for one block); the sampling rule commits to
  the arms of each of its blocks before reading it.
* **The wealth is a test supermartingale.** Under the laws of the arms at an alternative to `i`,
  each block of an expert of the answer `i` multiplies the wealth of `i` by an e-variable of the
  block, which is fresh; the wealth is constant inside a block, so that it is a test
  supermartingale for its own natural filtration
  (`Learning.IsAlgEnvSeq.isTestSupermartingale_wealth`). It is not one for the filtration of the
  run, which sees the first observations of a block before its end.
* **Ville's inequality with the weights.** The algorithm stops with a wrong answer `i` only if the
  wealth of `i` reaches `1 / (δ w i)` at a model at which `i` is not correct, which by Ville's
  inequality has probability at most `δ w i`; the union bound over the answers gives `δ`.

Nothing is asked when the algorithm does not stop, and it need not stop at a model where its
experts do not determine `D*`: it is not `δ`-correct in general.

## Main statements

* `Learning.IsAlgEnvSeq.lintegral_mul_comp_seq_readBlock`,
  `Learning.IsAlgEnvSeq.measure_mem_and_seq_readBlock_mem`: consecutive blocks whose arms are known
  in advance are i.i.d. and independent of the past.
* `Learning.IsAlgEnvSeq.lintegral_mul_comp_readBlock`: a block whose arms are known in advance is
  fresh.
* `Learning.IsAlgEnvSeq.isTestSupermartingale_wealth`: the wealth of an answer is a test
  supermartingale under the laws of the arms at its alternatives.
* `LMLExplore.Identification.IdentTask.isDeltaCorrectOnStop_designLearning`: the algorithm is
  `δ`-correct when it stops for every `δ ≥ 0`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearningAux2.lean`
(commit `ac37ef5`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore: the freshness of the blocks comes from
`Learning.IsAlgEnvSeq.lintegral_mul_comp_feedback_bandit`, and Ville's inequality from
`ProbabilityTheory.IsTestSupermartingale.measure_exists_inv_le_le`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 49, *Learning the design*, Section 3 and Theorem 2, and Note 55,
  *Classes that are not dominated: attaining the rate and `D*` with one procedure*, Theorem 5.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset LMLExplore.Identification
  LMLExplore.Identification.DesignLearning
open scoped ENNReal

namespace Learning.IsAlgEnvSeq

variable {α 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {hg : ∀ e, Measurable (g e)} {a₀ : α}
  {ν : Kernel α 𝓨} [IsMarkovKernel ν] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

omit [MeasurableSingletonClass α] [Nonempty 𝓨] in
/-- **Consecutive blocks are fresh** [EVR26, Note 49, Section 3]. Along a run of an algorithm
against the stochastic bandit `ν`, let `Z ≥ 0` be a measurable function of the feedbacks before
time `T` such that, almost surely wherever `Z ≠ 0`, the rounds from `T` on pull the arms of `m`
consecutive blocks of shape `s`, the round `T + l ∑ a, s a + q` the arm of the entry
`(designEntryEquiv s).symm q`. Then, weighted by `Z`, the `m` blocks read from time `T` are i.i.d.
with the law `ν^(s)` of the table of the design `s`: `∫ Z G(blocks) = ∫ Z * ∫ G d(ν^(s))^⊗ℕ` for
every measurable `G ≥ 0` of a sequence of blocks that depends on its first `m` terms only. -/
theorem lintegral_mul_comp_seq_readBlock [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨}
    (h : IsAlgEnvSeq O X Y alg (Environment.bandit ν) P) (T : ℕ) (s : α → ℕ) {m : ℕ}
    {Z : (ℕ → 𝓨) → ℝ≥0∞} (hZ : Measurable Z) (hZT : DependsOn Z (Set.Iio T))
    (ha : ∀ l < m, ∀ q : Fin (∑ a, s a), ∀ᵐ ω ∂P, Z (fun k ↦ Y k ω) ≠ 0 →
      X (T + l * ∑ a, s a + q) ω = ((designEntryEquiv s).symm q).1)
    {G : (ℕ → (Σ a, Fin (s a)) → 𝓨) → ℝ≥0∞} (hG : Measurable G) (hGm : DependsOn G (Set.Iio m)) :
    ∫⁻ ω, Z (fun k ↦ Y k ω) * G (fun l ↦ readBlock s (T + l * ∑ a, s a) fun k ↦ Y k ω) ∂P =
      (∫⁻ ω, Z (fun k ↦ Y k ω) ∂P) *
        ∫⁻ x, G x ∂Measure.infinitePi fun _ : ℕ ↦ designLaw (fun a ↦ ν a) s := by
  have : Nonempty ((Σ a, Fin (s a)) → 𝓨) :=
    nonempty_of_isProbabilityMeasure (designLaw (fun a ↦ ν a) s)
  obtain ⟨F, hF, rfl⟩ := exists_measurable_eq_comp_initSeg hG hGm
  -- the `m` blocks are the feedbacks of the rounds `T + q`, `q < m ∑ a, s a`, reindexed by `σ`
  set σ : Fin m × (Σ a, Fin (s a)) ≃ Fin (m * ∑ a, s a) :=
    (Equiv.prodCongr (Equiv.refl _) (designEntryEquiv s)).trans finProdFinEquiv
  have hσ (p : Fin m × (Σ a, Fin (s a))) :
      (σ p : ℕ) = p.1 * ∑ a, s a + designEntryEquiv s p.2 := by
    simp [σ, mul_comm, add_comm]
  set e : (Fin (m * ∑ a, s a) → 𝓨) → Fin m → (Σ a, Fin (s a)) → 𝓨 := fun x l p ↦ x (σ (l, p))
  have he (y : ℕ → 𝓨) : initSeg m (fun l ↦ readBlock s (T + l * ∑ a, s a) y) =
      e fun q ↦ y (T + q) := by
    ext l p
    simp only [initSeg_apply, readBlock_apply, e, hσ, add_assoc]
  have hlaw : MeasurePreserving e (Measure.pi fun q ↦ ν (σ.symm q).2.1)
      (Measure.pi fun _ : Fin m ↦ designLaw (fun a ↦ ν a) s) := by
    have he' : e = MeasurableEquiv.curry (Fin m) (Σ a, Fin (s a)) 𝓨 ∘ fun x p ↦ x (σ p) := by
      ext x l p
      simp only [e, Function.comp_apply, MeasurableEquiv.coe_curry, Function.curry_apply]
    refine ⟨by fun_prop, ?_⟩
    rw [he', ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
      ← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj σ.injective]
    simp_rw [Equiv.symm_apply_apply]
    rw [Measure.infinitePi_map_curry (fun (_ : Fin m) (p : Σ a, Fin (s a)) ↦ ν p.1)]
    simp_rw [designLaw_def, Measure.infinitePi_eq_pi]
  simp_rw [Function.comp_apply, he]
  rw [h.lintegral_mul_comp_feedback_bandit (G := fun x ↦ F (e x))
    (h.measurable_comp_feedback_filtrationAction hZ hZT) (a := fun q ↦ (σ.symm q).2.1)
    (fun q ↦ ?_) (hF.comp hlaw.measurable), hlaw.lintegral_comp hF,
    (measurePreserving_initSeg (fun _ ↦ _) m).lintegral_comp hF]
  filter_upwards [ha _ (σ.symm q).1.isLt (designEntryEquiv s (σ.symm q).2)] with ω hω hZω
  rw [← σ.apply_symm_apply q, hσ, σ.symm_apply_apply, ← add_assoc, hω hZω,
    Equiv.symm_apply_apply]

omit [MeasurableSingletonClass α] [Nonempty 𝓨] in
/-- **Consecutive blocks are fresh**, for events. Along a run of an algorithm against the stochastic
bandit `ν`, let `E` be an event of the feedbacks before time `T` on which, almost surely, the
rounds from `T` on pull the arms of `m` consecutive blocks of shape `s`. Then the probability that
`E` holds and that the `m` blocks read from time `T` lie in an event `B` of their sequence is the
probability of `E` times the probability of `B` under the i.i.d. law of the tables of the design
`s`. -/
theorem measure_mem_and_seq_readBlock_mem [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨}
    (h : IsAlgEnvSeq O X Y alg (Environment.bandit ν) P) (T : ℕ) (s : α → ℕ) {m : ℕ}
    {E : Set (ℕ → 𝓨)} (hE : MeasurableSet E) (hET : DependsOn (· ∈ E) (Set.Iio T))
    (ha : ∀ l < m, ∀ q : Fin (∑ a, s a), ∀ᵐ ω ∂P, (fun k ↦ Y k ω) ∈ E →
      X (T + l * ∑ a, s a + q) ω = ((designEntryEquiv s).symm q).1)
    {B : Set (ℕ → (Σ a, Fin (s a)) → 𝓨)} (hB : MeasurableSet B)
    (hBm : DependsOn (· ∈ B) (Set.Iio m)) :
    P {ω | (fun k ↦ Y k ω) ∈ E ∧
        (fun l ↦ readBlock s (T + l * ∑ a, s a) fun k ↦ Y k ω) ∈ B} =
      P {ω | (fun k ↦ Y k ω) ∈ E} *
        Measure.infinitePi (fun _ : ℕ ↦ designLaw (fun a ↦ ν a) s) B := by
  classical
  have hY : Measurable fun ω k ↦ Y k ω := Measurable.of_eval fun k ↦ h.measurable_feedback k
  have hind {F : Set (ℕ → 𝓨)} (hF : MeasurableSet F) :
      ∫⁻ ω, F.indicator 1 (fun k ↦ Y k ω) ∂P = P {ω | (fun k ↦ Y k ω) ∈ F} := by
    rw [← lintegral_map (measurable_one.indicator hF) hY, lintegral_indicator_one hF,
      Measure.map_apply hY hF, Set.preimage]
  have hblocks : Measurable fun (y : ℕ → 𝓨) l ↦ readBlock s (T + l * ∑ a, s a) y := by fun_prop
  have h1 := h.lintegral_mul_comp_seq_readBlock T s (m := m) (Z := E.indicator 1)
    (G := B.indicator 1) (measurable_one.indicator hE)
    (fun y y' hyy' ↦ by simp only [Set.indicator_apply, hET hyy', Pi.one_apply])
    (fun l hl q ↦ by
      filter_upwards [ha l hl q] with ω hω hZ using hω (Set.mem_of_indicator_ne_zero hZ))
    (measurable_one.indicator hB)
    fun x x' hxx' ↦ by simp only [Set.indicator_apply, hBm hxx', Pi.one_apply]
  rw [lintegral_indicator_one hB, hind hE] at h1
  have hset : {ω | (fun k ↦ Y k ω) ∈ E ∧
        (fun l ↦ readBlock s (T + l * ∑ a, s a) fun k ↦ Y k ω) ∈ B} =
      {ω | (fun k ↦ Y k ω) ∈ E ∩ (fun y l ↦ readBlock s (T + l * ∑ a, s a) y) ⁻¹' B} := by
    simp only [Set.mem_inter_iff, Set.mem_preimage]
  rw [← h1, hset, ← hind (hE.inter (hblocks hB))]
  refine lintegral_congr fun ω ↦ ?_
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Pi.one_apply, ite_and,
    ite_mul, one_mul, zero_mul]

omit [MeasurableSingletonClass α] [Nonempty 𝓨] in
/-- **The blocks are fresh** [EVR26, Note 49, Section 3]. Along a run of an algorithm against the
stochastic bandit `ν`, let `Z ≥ 0` be a measurable function of the feedbacks before time `T` such
that, almost surely wherever `Z ≠ 0`, the rounds from `T` on pull the arms of a block of shape
`s`, the round `T + q` the arm of the entry `(designEntryEquiv s).symm q`. Then, weighted by `Z`,
the block read from time `T` has the law `ν^(s)` of the table of the design `s`:
`∫ Z G(block) = ∫ Z * ∫ G dν^(s)` for every measurable `G ≥ 0`. -/
theorem lintegral_mul_comp_readBlock [IsFiniteMeasure P] {alg : Algorithm Unit α 𝓨}
    (h : IsAlgEnvSeq O X Y alg (Environment.bandit ν) P) (T : ℕ)
    (s : α → ℕ) {Z : (ℕ → 𝓨) → ℝ≥0∞} (hZ : Measurable Z) (hZT : DependsOn Z (Set.Iio T))
    (ha : ∀ q : Fin (∑ a, s a), ∀ᵐ ω ∂P, Z (fun k ↦ Y k ω) ≠ 0 →
      X (T + q) ω = ((designEntryEquiv s).symm q).1)
    {G : ((Σ a, Fin (s a)) → 𝓨) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, Z (fun k ↦ Y k ω) * G (readBlock s T fun k ↦ Y k ω) ∂P =
      (∫⁻ ω, Z (fun k ↦ Y k ω) ∂P) * ∫⁻ x, G x ∂designLaw (fun a ↦ ν a) s := by
  have h1 := h.lintegral_mul_comp_seq_readBlock T s (m := 1) hZ hZT
    (by simpa only [Nat.lt_one_iff, forall_eq, zero_mul, add_zero] using ha)
    (hG.comp (measurable_pi_apply 0)) fun x x' hx ↦ congrArg G (hx 0 (by simp))
  simp only [Function.comp_apply, zero_mul, add_zero] at h1
  rw [h1, (measurePreserving_eval_infinitePi _ 0).lintegral_comp hG]

variable [IsProbabilityMeasure P]

/-! ### The wealth is a test supermartingale -/

section Wealth

variable {j : ℕ → ℐ} {i : ℐ}

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty 𝓨] in
/-- The events of the feedbacks on which the expert selected in round `t` is `e`, within `s'`. -/
private lemma mem_inter_sel_iff {s' : Set (ℕ → 𝓨)} {t e : ℕ} {y : ℕ → 𝓨} :
    y ∈ s' ∩ {y | sel S c g t y = e} ↔ y ∈ s' ∧ sel S c g t y = e := by
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- The step of the supermartingale property of the wealth of `i` over the rounds whose selected
expert is `e`, on an event `s'` of the feedbacks determined by the wealth up to time `k`. -/
private lemma lintegral_indicator_wealth_succ_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit ν) P)
    (hexp : ∀ e, j e = i →
      ∫⁻ x, ENNReal.ofReal (Real.exp (g e x)) ∂designLaw (fun a ↦ ν a) (S e) ≤ 1)
    {k e : ℕ} (ht : (admittedSet S c (roundOf k)).Nonempty) {s' : Set (ℕ → 𝓨)}
    (hs'm : MeasurableSet s')
    (hs' : ∀ y y', (∀ l ≤ k, wealth S c g j i l y = wealth S c g j i l y') → (y ∈ s' ↔ y' ∈ s')) :
    ∫⁻ ω, (s' ∩ {y | sel S c g (roundOf k) y = e}).indicator (wealth S c g j i (k + 1))
        (fun l ↦ Y l ω) ∂P ≤
      ∫⁻ ω, (s' ∩ {y | sel S c g (roundOf k) y = e}).indicator (wealth S c g j i k)
        (fun l ↦ Y l ω) ∂P := by
  set t := roundOf k
  set E := s' ∩ {y | sel S c g t y = e}
  have hE : MeasurableSet E := hs'm.inter (measurable_sel hg t (measurableSet_singleton e))
  -- Step 1: if no block of an expert of the answer `i` ends at `k + 1`, the wealth does not
  -- change
  by_cases hend : j e = i ∧ IsExploitEnd S t e (k + 1)
  swap
  · refine (lintegral_congr fun ω ↦ ?_).le
    by_cases hω : (fun l ↦ Y l ω) ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, wealth_succ,
        logWealthInc_eq_zero (mem_inter_sel_iff.1 hω).2 hend, Real.exp_zero, ENNReal.ofReal_one,
        mul_one]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  -- Step 2: the block `m` of `e`, read from `T`, ends at `k + 1`, and on `{sel = e}` the wealth
  -- is constant on the block
  obtain ⟨hje, hend⟩ := hend
  obtain ⟨m, hm, hkm⟩ := isExploitEnd_iff.1 hend
  set T := decisionTime t + m * ∑ a, S e a with hT
  have hTk : T ≤ k ∧ k < T + ∑ a, S e a := by
    rw [hT]
    rw [add_one_mul] at hkm
    have := pos_of_lt_exploitCount hm
    omega
  have hconst (y : ℕ → 𝓨) (hy : sel S c g t y = e) (l : ℕ) (hl1 : T ≤ l) (hl2 : l ≤ k) :
      wealth S c g j i l y = wealth S c g j i T y := by
    rw [wealth_def, wealth_def, logWealth_eq_of_mem_block hy hm hl1 (by rw [add_one_mul]; omega)]
  have hsucc (y : ℕ → 𝓨) (hy : sel S c g t y = e) : wealth S c g j i (k + 1) y =
      wealth S c g j i T y * ENNReal.ofReal (Real.exp (g e (readBlock (S e) T y))) := by
    rw [wealth_succ, hconst y hy k hTk.1 le_rfl, logWealthInc_eq_of_isExploitEnd ht hy hje hm hkm]
  -- Step 3: the wealth at the start of the block, on `E`, depends on the feedbacks before `T`
  set Z : (ℕ → 𝓨) → ℝ≥0∞ := E.indicator (wealth S c g j i T) with hZ
  have hZT : DependsOn Z (Set.Iio T) := by
    intro y y' hyy'
    have hsel : sel S c g t y = sel S c g t y' :=
      dependsOn_sel t fun l hl ↦ hyy' l (by simp only [Set.mem_Iio] at hl ⊢; omega)
    have hw (l : ℕ) (hl : l ≤ T) : wealth S c g j i l y = wealth S c g j i l y' :=
      dependsOn_wealth j i l fun l' hl' ↦ hyy' l' (by simp only [Set.mem_Iio] at hl' ⊢; omega)
    have hmem : y ∈ E ↔ y' ∈ E := by
      rw [mem_inter_sel_iff, mem_inter_sel_iff, ← hsel]
      refine and_congr_left fun hy ↦ hs' y y' fun l hl ↦ ?_
      rcases le_or_gt l T with hlT | hlT
      · exact hw l hlT
      · rw [hconst y hy l hlT.le hl, hconst y' (hsel.symm.trans hy) l hlT.le hl, hw T le_rfl]
    rw [hZ]
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE, Set.indicator_of_mem (hmem.1 hyE), hw T le_rfl]
    · rw [Set.indicator_of_notMem hyE, Set.indicator_of_notMem (mt hmem.2 hyE)]
  have harm (q : Fin (∑ a, S e a)) : ∀ᵐ ω ∂P, Z (fun l ↦ Y l ω) ≠ 0 →
      X (T + q) ω = ((designEntryEquiv (S e)).symm q).1 := by
    filter_upwards [h.action_ae_all_eq_arm] with ω hω hZω
    rw [hZ] at hZω
    rw [hω, ← blockArm_of_lt a₀ _ q.isLt]
    exact arm_decisionTime_add a₀ ht (mem_inter_sel_iff.1 (Set.mem_of_indicator_ne_zero hZω)).2
      hm q.isLt
  have hG : Measurable fun x ↦ ENNReal.ofReal (Real.exp (g e x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hg e))
  -- Step 4: the block is fresh, and the bet on it has mean at most `1`
  calc ∫⁻ ω, E.indicator (wealth S c g j i (k + 1)) (fun l ↦ Y l ω) ∂P
      = ∫⁻ ω, Z (fun l ↦ Y l ω) *
          ENNReal.ofReal (Real.exp (g e (readBlock (S e) T fun l ↦ Y l ω))) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : (fun l ↦ Y l ω) ∈ E
        · rw [hZ, Set.indicator_of_mem hω, Set.indicator_of_mem hω,
            hsucc _ (mem_inter_sel_iff.1 hω).2]
        · rw [hZ, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
    _ = (∫⁻ ω, Z fun l ↦ Y l ω ∂P) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (g e x)) ∂designLaw (fun a ↦ ν a) (S e) :=
        h.lintegral_mul_comp_readBlock T (S e) ((measurable_wealth hg j i T).indicator hE) hZT
          harm hG
    _ ≤ ∫⁻ ω, Z fun l ↦ Y l ω ∂P := mul_le_of_le_one_right' (hexp e hje)
    _ = ∫⁻ ω, E.indicator (wealth S c g j i k) (fun l ↦ Y l ω) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : (fun l ↦ Y l ω) ∈ E
        · rw [hZ, Set.indicator_of_mem hω, Set.indicator_of_mem hω,
            hconst _ (mem_inter_sel_iff.1 hω).2 k hTk.1 le_rfl]
        · rw [hZ, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

/-- The step of the supermartingale property of the wealth of `i`, on an event of the feedbacks
determined by the wealth up to time `k`. -/
private lemma setLIntegral_wealth_succ_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit ν) P)
    (hexp : ∀ e, j e = i →
      ∫⁻ x, ENNReal.ofReal (Real.exp (g e x)) ∂designLaw (fun a ↦ ν a) (S e) ≤ 1)
    {k : ℕ} {s' : Set (ℕ → 𝓨)} (hs'm : MeasurableSet s')
    (hs' : ∀ y y', (∀ l ≤ k, wealth S c g j i l y = wealth S c g j i l y') → (y ∈ s' ↔ y' ∈ s')) :
    ∫⁻ ω in (fun ω l ↦ Y l ω) ⁻¹' s', wealth S c g j i (k + 1) (fun l ↦ Y l ω) ∂P ≤
      ∫⁻ ω in (fun ω l ↦ Y l ω) ⁻¹' s', wealth S c g j i k (fun l ↦ Y l ω) ∂P := by
  classical
  have hY : Measurable fun ω l ↦ Y l ω := Measurable.of_eval fun l ↦ h.measurable_feedback l
  set t := roundOf k
  by_cases hcase : (admittedSet S c t).Nonempty ∧ decisionTime t < k + 1
  swap
  · -- before the decision time, or with no admitted expert, the wealth does not change
    refine (setLIntegral_congr_fun (hY hs'm) fun ω _ ↦ ?_).le
    rw [wealth_succ, logWealthInc_eq_zero_of_not_nonempty_or_le _
      (by rwa [not_and_or, not_lt] at hcase), Real.exp_zero, ENNReal.ofReal_one,
      mul_one]
  -- decompose along the expert selected in round `t`
  have hsplit (F : (ℕ → 𝓨) → ℝ≥0∞) (ω : Ω) :
      ((fun ω l ↦ Y l ω) ⁻¹' s').indicator (fun ω ↦ F fun l ↦ Y l ω) ω =
        ∑ e ∈ admittedSet S c t, (s' ∩ {y | sel S c g t y = e}).indicator F fun l ↦ Y l ω := by
    rw [Finset.sum_eq_single_of_mem _ (sel_mem_admittedSet hcase.1 _)]
    · by_cases hy : (fun l ↦ Y l ω) ∈ s'
      · rw [Set.indicator_of_mem (Set.mem_preimage.2 hy),
          Set.indicator_of_mem (mem_inter_sel_iff.2 ⟨hy, rfl⟩)]
      · rw [Set.indicator_of_notMem (fun h' ↦ hy (Set.mem_preimage.1 h')),
          Set.indicator_of_notMem fun h' ↦ hy (mem_inter_sel_iff.1 h').1]
    · exact fun e _ he ↦ Set.indicator_of_notMem (fun h' ↦ he (mem_inter_sel_iff.1 h').2.symm) _
  have hm (F : (ℕ → 𝓨) → ℝ≥0∞) (hF : Measurable F) (e : ℕ) :
      Measurable fun ω ↦ (s' ∩ {y | sel S c g t y = e}).indicator F fun l ↦ Y l ω :=
    (hF.indicator (hs'm.inter (measurable_sel hg t (measurableSet_singleton e)))).comp hY
  rw [← lintegral_indicator (hY hs'm), ← lintegral_indicator (hY hs'm),
    lintegral_congr (hsplit _), lintegral_congr (hsplit _)]
  rw [lintegral_finsetSum _ fun e _ ↦ hm _ (measurable_wealth hg j i _) e,
    lintegral_finsetSum _ fun e _ ↦ hm _ (measurable_wealth hg j i _) e]
  exact Finset.sum_le_sum fun e _ ↦ lintegral_indicator_wealth_succ_le h hexp hcase.1 hs'm hs'

/-- **The wealth of an answer is a test supermartingale** [DS26, proof of Theorem 6.10].
Along a run of the sampling rule against the stochastic bandit `ν`, if the exponential of every
expert of the answer `i` has mean at most `1` under the law of the table of its design at `ν`, the
wealth of `i` is a test supermartingale for its natural filtration: each block of an expert of
`i` is fresh and multiplies the wealth by an e-variable of the block, and the wealth is constant
inside a block. -/
theorem isTestSupermartingale_wealth
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit ν) P)
    (hexp : ∀ e, j e = i →
      ∫⁻ x, ENNReal.ofReal (Real.exp (g e x)) ∂designLaw (fun a ↦ ν a) (S e) ≤ 1) :
    IsTestSupermartingale (fun n ω ↦ wealth S c g j i n fun l ↦ Y l ω)
      (Filtration.natural (fun n ω ↦ wealth S c g j i n fun l ↦ Y l ω) fun n ↦
        ((measurable_wealth hg j i n).comp
          (Measurable.of_eval fun l ↦ h.measurable_feedback l)).stronglyMeasurable) {P} where
  adapted n := (Filtration.stronglyAdapted_natural
    (u := fun n ω ↦ wealth S c g j i n fun l ↦ Y l ω) _ n).measurable
  lintegral_zero_le Q hQ := by
    rw [Set.mem_singleton_iff.1 hQ]
    simp
  setLIntegral_succ_le Q hQ k s hs := by
    rw [Set.mem_singleton_iff.1 hQ]
    rw [Filtration.natural_eq_comap, MeasurableSpace.measurableSet_comap] at hs
    obtain ⟨B, hB, rfl⟩ := hs
    refine setLIntegral_wealth_succ_le (s' := {y | (fun l : Set.Iic k ↦ wealth S c g j i l y) ∈ B})
      h hexp ((Measurable.of_eval fun l : Set.Iic k ↦ measurable_wealth hg j i l) hB)
      fun y y' hyy' ↦ ?_
    simp only [Set.mem_ofPred_eq]
    rw [funext fun l : Set.Iic k ↦ hyy' l l.property]

/-- **Ville's inequality for the wealth of an answer** [DS26, proof of Theorem 6.10]. Along a
run of the sampling rule against the stochastic bandit `ν`, if the exponential of every expert of
the answer `i` has mean at most `1` under the law of the table of its design at `ν`, the wealth of
`i` ever reaches `ε⁻¹` with probability at most `ε`. -/
theorem measure_exists_inv_le_wealth_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit ν) P)
    (hexp : ∀ e, j e = i →
      ∫⁻ x, ENNReal.ofReal (Real.exp (g e x)) ∂designLaw (fun a ↦ ν a) (S e) ≤ 1)
    (ε : ℝ≥0∞) :
    P {ω | ∃ n, ε⁻¹ ≤ wealth S c g j i n fun l ↦ Y l ω} ≤ ε :=
  (isTestSupermartingale_wealth h hexp).measure_exists_inv_le_le (Set.mem_singleton P) ε

end Wealth

end Learning.IsAlgEnvSeq

/-! ### Correctness when stopping -/

namespace LMLExplore.Identification.IdentTask

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] [MeasurableSpace ℐ] [MeasurableSingletonClass ℐ]
  [Countable ℐ] {S : ℕ → α → ℕ} {c : ℕ → ℕ} {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ}
  {hg : ∀ e, Measurable (g e)} {a₀ : α} {j : ℕ → ℐ} {w : ℐ → ℝ≥0∞}

/-- **The algorithm that learns the design is `δ`-correct when it stops**
[DS26, Theorem 6.10 (1)]. On an identification task with countably many
answers, if the exponential of every expert `(j e, S e, g e)` has mean at most `1` under the law
of the table of its design at every alternative to its answer `j e`, and the weights of the
answers have sum at most `1`, then for every `δ ≥ 0` the algorithm `designLearning` at level `δ`
stops with an answer that is not correct with probability at most `δ`, at every admissible model,
dominated or not. -/
theorem isDeltaCorrectOnStop_designLearning (task : IdentTask α Θ ℐ 𝓨)
    (hexp : ∀ e, ∀ θ ∈ task.alt (j e),
      ∫⁻ x, ENNReal.ofReal (Real.exp (g e x)) ∂designLaw (fun a ↦ task.ν θ a) (S e) ≤ 1)
    (hw : ∑' i, w i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    task.IsDeltaCorrectOnStop (designLearning S c g hg a₀ j w δ) δ := by
  refine isDeltaCorrectOnStop_iff.2 fun θ hθ ↦ ?_
  have hseq := IT.isAlgEnvSeq_trajMeasure (samplingRule S c g hg a₀)
    (Environment.bandit (task.ν θ))
  set P := trajMeasure (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ))
  rw [designLearning_def]
  refine (measureReal_histOutputMeasure_ofStop_deterministic_le hseq
    (Set.to_countable (task.correct θ)).measurableSet).trans ?_
  -- a wrong answer `i` has a wealth above `1 / (δ w i)`
  set E : ℐ → Set (ℕ → Round Unit α 𝓨) := fun i ↦ {ω | i ∉ task.correct θ ∧
    ∃ n, (ENNReal.ofReal δ * w i)⁻¹ ≤ wealth S c g j i n fun l ↦ IT.feedback l ω} with hEdef
  have hsub : {ω | ∃ n, StopRule S c g j w δ n (history IT.obs IT.action IT.feedback n ω) ∧
      recRule S c g j w δ n (history IT.obs IT.action IT.feedback n ω) ∉ task.correct θ} ⊆
      ⋃ i, E i := by
    rintro ω ⟨n, hstop, hrec⟩
    have hle := le_wealth_recRule hstop
    rw [dependsOn_wealth j _ n fun l hl ↦
      feedbackSeq_history_of_lt IT.obs IT.action IT.feedback hl ω] at hle
    rw [Set.mem_iUnion]
    exact ⟨_, by rw [hEdef, Set.mem_ofPred_eq]; exact ⟨hrec, n, hle⟩⟩
  -- by Ville's inequality, it has probability at most `δ w i`
  have hE (i : ℐ) : P (E i) ≤ ENNReal.ofReal δ * w i := by
    by_cases hi : i ∈ task.correct θ
    · simp [E, hi]
    refine (measure_mono fun ω hω ↦ ?_).trans (hseq.measure_exists_inv_le_wealth_le
      (fun e (he : j e = i) ↦ hexp e θ (task.mem_alt_iff.2 ⟨hθ, by rwa [he]⟩)) _)
    rw [hEdef, Set.mem_ofPred_eq] at hω
    rw [Set.mem_ofPred_eq]
    exact hω.2
  have hsum : P (⋃ i, E i) ≤ ENNReal.ofReal δ :=
    calc P (⋃ i, E i) ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal δ * w i := tsum_le_tsum hE
    _ = ENNReal.ofReal δ * ∑' i, w i := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal δ := mul_le_of_le_one_right' hw
  exact ENNReal.toReal_le_of_le_ofReal hδ ((measure_mono hsub).trans hsum)

end LMLExplore.Identification.IdentTask
