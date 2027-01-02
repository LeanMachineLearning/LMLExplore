/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.OutputWithin
public import LMLExplore.Identification.Task.DesignRate.RandomAnswer
public import LMLExplore.Identification.Task.SampleComplexity
import LMLExplore.Algebra.Order.Floor.Div
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Stopping
import LMLExplore.Data.Fintype.BigOperators
import LMLExplore.EValues.BipolarRate.Design.StrongConverse
import LMLExplore.EValues.BipolarRate.SparseScales
import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.MeasureTheory.Measure.Prod
import LMLExplore.Order.Filter.AtTopBot.Archimedean
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd

/-!
# The lower bound on the sample complexity for every set of answers

In an identification task, a `δ`-correct algorithm can choose its answer at random. With finitely
many correct answers, one of them has a probability bounded below, and the lower bound on the
sample complexity follows from the evidence against the alternatives to this answer. With
infinitely many correct answers, all the probabilities can be small. This file proves a lower bound
for every measurable space of answers, with the rate `D_rand(θ)` of random answers
(`LMLExplore.Identification.IdentTask.randRate`): at every model `θ`, if `c < 1 / D_rand(θ)`, the
probability that an algorithm `δ`-correct when it stops has stopped after at most
`⌈c log (1 / δ)⌉` rounds tends to `0` as `δ → 0`, uniformly over the algorithms. So the sample
complexity `C(θ, δ)` satisfies `1 / D_rand(θ) ≤ liminf_{δ → 0} C(θ, δ) / log (1 / δ)`.

The algorithms have seeds: they observe a fresh seed of law `π` before every action. They are only
asked to be `δ`-correct when they stop, and the model `θ` need not be admissible. Under the
hypotheses of `LMLExplore.Identification.IdentTask.randRate_eq_toENNReal_maxRate`, for instance at
an admissible model with finitely many correct answers in a space of answers whose singletons are
measurable, `D_rand(θ)` is the largest rate `D_max(θ)` of an answer. The lower bound with the
constant `T*(θ) ≤ 1 / D_max(θ)` of the pure exploration game follows in
`LMLExplore.Identification.MultipleAnswerLowerBound`.

## Main statements

* `IdentTask.eventually_forall_histOutputMeasure_stop_le_le`: for `c < 1 / D_rand(θ)` and `η ≠ 0`,
  if `δ > 0` is small enough, every algorithm with seeds that is `δ`-correct when it stops has
  stopped at `θ` after at most `⌈c log (1 / δ)⌉` rounds with probability at most `η`.
* `IdentTask.eventually_forall_mul_ofReal_log_le_sampleComplexity`: for `c < 1 / D_rand(θ)`, if
  `δ > 0` is small enough, `c log (1 / δ) ≤ C(θ, δ)` for all laws of the seeds.
* `IdentTask.inv_randRate_le_liminf_sampleComplexity_div_log`:
  `1 / D_rand(θ) ≤ liminf_{δ → 0} C(θ, δ) / log (1 / δ)`.
* `IdentTask.IsSeededDeltaCorrectOnStop.lintegral_outputWithin_history_le`: for an algorithm
  `δ`-correct when it stops, at a model `θ` which is an alternative to all the answers of a
  measurable set `C`, the mean of the probability, given the first `n` rounds, that the algorithm
  has stopped with an answer in `C` is at most `δ`.

## Implementation notes

The numbers of pulls of the arms in the first `n` rounds are rounded to one of finitely many
classes of designs `r`, such that the `n` rounds are a part of `n ⌈/⌉ q` independent blocks of shape
`r`. For a set `Λ` of alternatives to all the answers of a set `C`, the probability to stop within
`n` rounds with an answer in `C` and a design in the class `r` is then the mean of a test of level
`δ` of `Λ` on these blocks. If `δ`-correct algorithms stopped early for arbitrarily small `δ`, one
could take the average over many scales `n`, far from each other, of the laws of the answer and of
the class. By the strong converse along sparse scales
(`ProbabilityTheory.exists_forall_sum_lintegral_isTest_le`), whose constants do not depend on `Λ`,
no set `Λ` is dangerous for this average, in the sense of
`LMLExplore.Identification.IdentTask.dangerProb`, which contradicts the definition of `D_rand(θ)`.

The results are adapted from `EValuesResearch/Results/SeveralAnswers/RandomAnswers.lean` and
`EValuesResearch/Results/SeveralAnswers/Lemmas.lean` in `RemyDegenne/evalues_research` at commit
`d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 7.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Topology
open scoped ENNReal NNReal

namespace LMLExplore.Identification.IdentTask

universe w

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨} [MeasurableSpace ℐ]
  {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}

/-- Let `A` be `δ`-correct when it stops, and let the model `θ` be an alternative to all the answers
of a measurable set `C`. The mean at `θ` of the probability, given the first `n` rounds, that `A`
has stopped with an answer in `C` is at most `δ`. -/
lemma IsSeededDeltaCorrectOnStop.lintegral_outputWithin_history_le {𝓢 Ω : Type*}
    [MeasurableSpace 𝓢] [MeasurableSpace Ω] {π : Measure 𝓢} [IsProbabilityMeasure π]
    {A : IdentAlg 𝓢 α 𝓨 ℐ} {δ : ℝ} (hA : task.IsSeededDeltaCorrectOnStop π A δ) {O : ℕ → Ω → 𝓢}
    {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O X Y A.alg (Environment.seededBandit π (task.ν θ)) P) (n : ℕ) {C : Set ℐ}
    (hC : MeasurableSet C) (hCθ : ∀ i ∈ C, θ ∈ task.alt i) :
    ∫⁻ ω, A.outputWithin n (history O X Y n ω) C ∂P ≤ ENNReal.ofReal δ := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  rw [IdentAlg.lintegral_outputWithin_history_eq_histOutputMeasure h n hC, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun p hp ↦ ?_).trans
    (isSeededDeltaCorrectOnStop_iff.1 hA θ (task.mem_alt_iff.1 (hCθ i hi)).1))
  exact ⟨hp.1, (task.mem_alt_iff.1 (hCθ p.2 hp.2.2)).2⟩

variable [Fintype α]

variable (task θ) in
/-- A measure `ρ` on the pairs of an answer and of a design `r ≠ 0` comes from tests of level `p` on
`j` blocks if it is carried by the designs with at most `K` observations and if, for all `C` and `Λ`
such that all the models of `Λ` are alternatives to all the answers of `C`, the mass of `C ×ˢ {r}`
is the mean at `θ` of a test of level `p` of `Λ` on `j` independent blocks of shape `r`. -/
private structure IsBlockTestLaw (K j : ℕ) (p : ℝ≥0∞) (ρ : Measure (ℐ × {r : α → ℕ // r ≠ 0})) :
    Prop where
  eq_zero : ∀ C, MeasurableSet C → ∀ r, K < ∑ a, r.val a → ρ (C ×ˢ {r}) = 0
  exists_isTest : ∀ Λ C, MeasurableSet C → (∀ i ∈ C, Λ ⊆ task.alt i) → ∀ r,
    ∃ φ : (Fin j → (Σ a, Fin (r.val a)) → 𝓨) → ℝ≥0∞,
      IsTest φ (sampleNull ((designLaw · r.val) '' ((fun θ' a ↦ task.ν θ' a) '' Λ)) j) p ∧
      ρ (C ×ˢ {r}) =
        ∫⁻ y, φ y ∂Measure.pi fun _ : Fin j ↦ designLaw (fun a ↦ task.ν θ a) r.val

private lemma IsBlockTestLaw.mono {K j : ℕ} {p p' : ℝ≥0∞} {ρ : Measure (ℐ × {r : α → ℕ // r ≠ 0})}
    (h : task.IsBlockTestLaw θ K j p ρ) (hp : p ≤ p') : task.IsBlockTestLaw θ K j p' ρ where
  eq_zero := h.eq_zero
  exists_isTest Λ C hC hCΛ r :=
    (h.exists_isTest Λ C hC hCΛ r).imp fun _ hφ ↦ ⟨hφ.1.mono_level hp, hφ.2⟩

/-- **The class of the design of `n` rounds.** For `n, q > 0`, the design of the first `n` rounds of
a seed rule is at most `n ⌈/⌉ q` copies of its class, a random design `r ≠ 0` with at most `q + |α|`
observations. -/
private lemma exists_measurable_class [DecidableEq α] [MeasurableSingletonClass α] {𝓤 𝓢 : Type*}
    [MeasurableSpace 𝓤] [MeasurableSpace 𝓢] (R : Bandits.SeedRule 𝓤 𝓢 α 𝓨) {n q : ℕ} (hn : n ≠ 0)
    (hq : 0 < q) :
    ∃ c : (ℕ → 𝓤) × (ℕ → α → 𝓨) → {r : α → ℕ // r ≠ 0}, Measurable c ∧
      (∀ ω, (c ω).val = (R.stoppedShape (fun _ ↦ n) n ω).2 ⌈/⌉ (n ⌈/⌉ q)) ∧
      ∀ ω, ∑ a, (c ω).val a ≤ q + Fintype.card α := by
  have hne (ω) : (R.stoppedShape (fun _ ↦ n) n ω).2 ⌈/⌉ (n ⌈/⌉ q) ≠ 0 := by
    refine ceilDiv_ne_zero (ceilDiv_ne_zero hq hn).bot_lt fun h ↦ hn ?_
    simpa [h] using (R.sum_stoppedShape_const_snd n ω).symm
  have hm : Measurable fun s : ℕ × (α → ℕ) ↦ s.2 ⌈/⌉ (n ⌈/⌉ q) := measurable_of_countable _
  exact ⟨fun ω ↦ ⟨_, hne ω⟩,
    (hm.comp (R.measurable_stoppedShape measurable_const n)).subtype_mk, fun _ ↦ rfl,
    fun ω ↦ Nat.sum_ceilDiv_ceilDiv_le hq (R.sum_stoppedShape_const_snd n ω).le⟩

/-- **The law of the answer and of the class of the design** [EVR26, Note 59, proof of Theorem 18].
Let `A` be `δ`-correct when it stops and let `n, q > 0`. The design of the first `n` rounds is at
most `n ⌈/⌉ q` copies of its class, a design `r ≠ 0` with at most `q + |α|` observations. The joint
law at `θ` of the answer and of the class, on the event that `A` stops within `n` rounds, comes from
tests of level `δ` on `n ⌈/⌉ q` blocks. -/
private lemma IsSeededDeltaCorrectOnStop.exists_isBlockTestLaw [MeasurableSingletonClass α]
    {𝓢 : Type*} [MeasurableSpace 𝓢] {π : Measure 𝓢} [IsProbabilityMeasure π]
    {A : IdentAlg 𝓢 α 𝓨 ℐ} {δ : ℝ} (hA : task.IsSeededDeltaCorrectOnStop π A δ) (θ : Θ) {n q : ℕ}
    (hn : n ≠ 0) (hq : 0 < q) :
    ∃ ρ, task.IsBlockTestLaw θ (q + Fintype.card α) (n ⌈/⌉ q) (ENNReal.ofReal δ) ρ ∧
      ρ Set.univ = histOutputMeasure A (Environment.seededBandit π (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ n} := by
  classical
  obtain ⟨x⟩ : Nonempty 𝓢 := π.nonempty_of_neZero
  have : Nonempty α := nonempty_of_isProbabilityMeasure (A.alg.policyZero x)
  -- a run of `A` on a table of observations, and the class `c` of the design of `n` rounds
  set R := A.alg.seedRule
  have hR (θ' : Θ) := (A.alg.represents_seedRule π).isAlgEnvSeq (task.ν θ')
  obtain ⟨c, hc, hcσ, hcq⟩ := exists_measurable_class R hn hq
  -- the kernel `κ` of the answers given within `n` rounds
  set κ := (A.outputWithin n).comap (R.hist · n) (R.measurable_hist n)
  have hκ (ω) (C : Set ℐ) :
      κ ω C = A.outputWithin n (history R.obs R.action R.feedback n ω) C := by
    rw [Kernel.comap_apply, Bandits.SeedRule.hist_eq_history]
  set ρ₀ := π.prod (volume : Measure unitInterval)
  set P := arrayLaw ρ₀ fun a ↦ task.ν θ a
  have hρ {C : Set ℐ} (hC : MeasurableSet C) (D : Set {r : α → ℕ // r ≠ 0}) :
      (P ⊗ₘ κ).map (fun p ↦ (p.2, c p.1)) (C ×ˢ D) = ∫⁻ ω in c ⁻¹' D, κ ω C ∂P :=
    Measure.map_snd_prodMk_compProd_apply_prod hc hC D.to_countable.measurableSet
  refine ⟨(P ⊗ₘ κ).map fun p ↦ (p.2, c p.1), ⟨fun C hC r hr ↦ ?_, fun Λ C hC hCΛ r ↦ ?_⟩, ?_⟩
  · have hempty : c ⁻¹' {r} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
      hr.not_ge (Set.mem_singleton_iff.1 hω ▸ hcq ω)
    rw [hρ hC, hempty, setLIntegral_empty]
  · -- the answers of `C` are wrong at the models of `Λ`: `κ · C` is a test of level `δ`
    have hV : IsTest (κ · C) (arrayLaw ρ₀ '' ((fun θ' a ↦ task.ν θ' a) '' Λ))
        (ENNReal.ofReal δ) := by
      refine ⟨κ.measurable_coe hC, fun ω ↦ A.outputWithin_apply_le_one _ C, ?_⟩
      rintro _ ⟨_, ⟨θ', hθ', rfl⟩, rfl⟩
      simp_rw [hκ]
      exact hA.lintegral_outputWithin_history_le (hR θ') n hC fun i hi ↦ hCΛ i hi hθ'
    have hVσ : DependsOnBelow (R.stoppedShape (fun _ ↦ n) n) (κ · C) :=
      Bandits.SeedRule.dependsOnBelow_of_measurable_runFiltration <|
        ((A.outputWithin n).measurable_coe hC).comp (R.measurable_hist_runFiltration le_rfl)
    obtain ⟨φ, hφ, hφμ⟩ := exists_isTest_forall_lintegral_pi_designLaw_eq ρ₀
      (task.isProbabilityMeasure_of_mem_image Λ) (R.measurable_stoppedShape measurable_const n)
      ((isStoppingTime_const R.runFiltration n).dependsOnBelow_stoppedShape n) hVσ hV
      (r := r.val) (m := n ⌈/⌉ q) (C := {s | s.2 ⌈/⌉ (n ⌈/⌉ q) = r.val})
      fun s hs ↦ hs ▸ le_smul_ceilDiv (ceilDiv_ne_zero hq hn).bot_lt
    have hr : c ⁻¹' {r} = {ω | R.stoppedShape (fun _ ↦ n) n ω ∈
        {s | s.2 ⌈/⌉ (n ⌈/⌉ q) = r.val}} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, hcσ, Set.mem_ofPred_eq]
    exact ⟨φ, hφ, (hρ hC _).trans (hr ▸ (hφμ _ inferInstance).symm)⟩
  · simp_rw [← Set.univ_prod_univ, hρ .univ, Set.preimage_univ, setLIntegral_univ, hκ]
    rw [IdentAlg.lintegral_outputWithin_history_eq_histOutputMeasure (hR θ) n .univ]
    simp only [Set.mem_univ, and_true]

/-- **The average over many scales has no dangerous set** [EVR26, Note 59, proof of Theorem 18].
Let `K s < s''` with `s ≥ 0`, and let `e > 0`. Suppose that for arbitrarily large `j` there is a
measure of mass between `e` and `1`, carried by the designs with at most `K` observations, which
comes from tests of level `exp (-s'' j)` on `j` blocks. Then `ω(θ, s) = 0`. -/
private lemma dangerProb_eq_zero_of_frequently {s s'' : ℝ} {K : ℕ} (hs : 0 ≤ s)
    (hs'' : K * s < s'') {e : ℝ≥0∞} (he : e ≠ 0)
    (h : ∃ᶠ j : ℕ in atTop, ∃ ρ,
      task.IsBlockTestLaw θ K j (ENNReal.ofReal (Real.exp (-(s'' * j)))) ρ ∧
      e ≤ ρ Set.univ ∧ ρ Set.univ ≤ 1) :
    task.dangerProb θ s = 0 := by
  refine dangerProb_eq_zero_iff.2 fun η hη ↦ ?_
  -- the finite set `F` of the designs that matter
  set F : Finset {r : α → ℕ // r ≠ 0} :=
    ((Fintype.finite_setOf_sum_le K).preimage Subtype.val_injective.injOn).toFinset
  have hε : 0 < η * e / F.card :=
    ENNReal.div_pos (mul_ne_zero hη.ne' he) (ENNReal.natCast_ne_top _)
  -- the sum `S` of the measures along a sparse sequence of scales
  obtain ⟨N, κ, hκ, hN⟩ := exists_forall_sum_lintegral_isTest_le hs'' hε
  obtain ⟨m, hm, h0, hsparse⟩ := h.exists_seq_natCast_le_mul hκ
  choose ρ hρ hρe hρ1 using hm
  have (k : ℕ) : IsFiniteMeasure (ρ k) := ⟨(hρ1 k).trans_lt ENNReal.one_lt_top⟩
  set T := N + 1
  set S := ∑ k ∈ Finset.range T, ρ k
  have hSe : T * e ≤ S Set.univ := by
    simpa [S] using Finset.card_nsmul_le_sum (Finset.range T) _ e fun k _ ↦ hρe k
  have hS0 : S Set.univ ≠ 0 := ((ENNReal.mul_pos (by simp [T]) he).trans_le hSe).ne'
  have : NeZero S := ⟨fun h ↦ hS0 (by simp [h])⟩
  refine ⟨(S Set.univ)⁻¹ • S, inferInstance, fun Λ _ C hC hCΛ ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hS0 (measure_ne_top _ _)]
  calc S (C ×ˢ task.slowDesigns θ s Λ)
  _ ≤ F.card * (T * (η * e / F.card)) := by
    refine Measure.apply_prod_le_card_mul (fun r hr ↦ ?_) fun r hrF hrs ↦ ?_
    · rw [sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ (hρ k).eq_zero C hC r (by simpa [F] using hr)
    -- the mass of a dangerous design, from the strong converse
    choose φ hφ hφρ using fun k ↦ (hρ k).exists_isTest Λ C hC hCΛ r
    simp only [S, sum_apply, hφρ]
    refine hN _ _ _ (task.designLaw_univ_le_one_of_mem_image Λ r.val) ?_ m h0 hsparse φ hφ T
      N.le_succ
    refine (task.blockRate_def θ r.val Λ).symm.trans_le
      ((task.mem_slowDesigns_iff.1 hrs).le.trans (EReal.coe_le_coe_iff.2 ?_))
    rw [mul_comm]
    gcongr
    simpa [F] using hrF
  _ ≤ T * (η * e) := by
    rw [mul_left_comm]
    gcongr (T : ℝ≥0∞) * ?_
    exact ENNReal.mul_div_le
  _ ≤ S Set.univ * η := by
    rw [mul_left_comm, mul_comm]
    gcongr

/-- **A `δ`-correct algorithm does not stop early, for every set of answers**
[EVR26, Note 59, Theorem 18]. Let `c < 1 / D_rand(θ)`. The probability at `θ` of stopping after at
most `⌈c log (1 / δ)⌉` rounds tends to `0` as `δ → 0`, uniformly over the algorithms with seeds that
are `δ`-correct when they stop, over the spaces of seeds and over the laws of the seeds: for every
`η ≠ 0`, it is at most `η` for all these algorithms when `δ` is small enough. The space of answers
is any measurable space, and the model `θ` need not be admissible. -/
theorem eventually_forall_histOutputMeasure_stop_le_le [MeasurableSingletonClass α] {c : ℝ≥0}
    (hc : c < (task.randRate θ)⁻¹) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ (𝓢 : Type w) [MeasurableSpace 𝓢] (π : Measure 𝓢) [IsProbabilityMeasure π]
      (A : IdentAlg 𝓢 α 𝓨 ℐ), task.IsSeededDeltaCorrectOnStop π A δ →
      histOutputMeasure A (Environment.seededBandit π (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c * Real.log (1 / δ)⌉₊} ≤ η := by
  -- choose `c < c' < 1 / s₂ < 1 / s₁` with `D_rand(θ) < s₁`
  obtain ⟨c', hcc', hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  replace hcc' : (c : ℝ) < c' := mod_cast ENNReal.coe_lt_coe.1 hcc'
  have hc'0 : (0 : ℝ) < c' := c.coe_nonneg.trans_lt hcc'
  obtain ⟨s₁, hs₁, hs₁r, hs₁c⟩ :=
    ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.lt_inv_iff_lt_inv.1 hc')
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos hc'0,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs₁] at hs₁c
  obtain ⟨s₂, hs₁₂, hs₂c⟩ := exists_between hs₁c
  rw [lt_inv_comm₀ (hs₁.trans_lt hs₁₂) hc'0] at hs₂c
  obtain ⟨q, s'', hq, hs'', hlevel⟩ :=
    exists_add_mul_lt_and_eventually_mul_ceilDiv_le hs₁ hs₁₂ (Fintype.card α)
  have hL := Real.tendsto_log_one_div_nhdsGT_zero
  have hn : Tendsto (fun δ ↦ ⌈c' * Real.log (1 / δ)⌉₊) (𝓝[>] 0) atTop :=
    tendsto_nat_ceil_atTop.comp (hL.const_mul_atTop hc'0)
  have hnL : ∀ᶠ δ in 𝓝[>] 0, s₂ * ⌈c' * Real.log (1 / δ)⌉₊ ≤ Real.log (1 / δ) := by
    filter_upwards [hL.eventually (Real.eventually_atTop_natCeil_mul_le_mul hc'0.le hs₂c)]
      with δ hδ
    exact (le_inv_mul_iff₀ (hs₁.trans_lt hs₁₂)).1 hδ
  -- otherwise, for arbitrarily small `δ`, some algorithm stops too early
  by_contra hcon
  refine (dangerProb_pos_of_randRate_lt hs₁r).ne'
    (dangerProb_eq_zero_of_frequently (K := q + Fintype.card α) hs₁ (mod_cast hs'') hη ?_)
  refine ((Nat.tendsto_ceilDiv_atTop hq).comp hn).frequently <|
    ((not_eventually.1 hcon).and_eventually ((hn.eventually hlevel).and <| hnL.and <|
      (hn.eventually_ne_atTop 0).and (Ioo_mem_nhdsGT one_pos))).mono ?_
  rintro δ ⟨hδ, hδ1, hδ2, hδn, hδ0, hδ01⟩
  push Not at hδ
  obtain ⟨𝓢, _, π, _, A, hA, hAη⟩ := hδ
  obtain ⟨ρ, hρ, hρn⟩ := hA.exists_isBlockTestLaw θ hδn hq
  refine ⟨ρ, hρ.mono (ENNReal.ofReal_le_ofReal ?_), ?_, hρn.trans_le prob_le_one⟩
  · rw [← Real.log_le_iff_le_exp hδ0, le_neg, ← Real.log_inv, ← one_div]
    exact hδ1.trans hδ2
  · refine hρn ▸ hAη.le.trans (measure_mono fun p hp ↦ ⟨hp.1, hp.2.trans ?_⟩)
    have := Real.log_nonneg (one_le_one_div hδ0 hδ01.le)
    gcongr

/-- **The lower bound on the sample complexity, for every set of answers**
[EVR26, Note 59, Theorem 18]. Let `c < 1 / D_rand(θ)`. For all small enough `δ > 0`, the sample
complexity `C(θ, δ)` at `θ` is at least `c log (1 / δ)`, for every space of seeds and every law of
the seeds. The space of answers is any measurable space, and the model `θ` need not be
admissible. -/
theorem eventually_forall_mul_ofReal_log_le_sampleComplexity [MeasurableSingletonClass α] {c : ℝ≥0}
    (hc : c < (task.randRate θ)⁻¹) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ (𝓢 : Type w) [MeasurableSpace 𝓢] (π : Measure 𝓢) [IsProbabilityMeasure π],
      c * ENNReal.ofReal (Real.log (1 / δ)) ≤ task.sampleComplexity π θ δ := by
  obtain ⟨c', hcc', hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hκ : 1 - (c : ℝ≥0∞) / c' ≠ 0 :=
    (tsub_pos_of_lt (ENNReal.div_lt_of_lt_mul (by rwa [one_mul]))).ne'
  filter_upwards [eventually_forall_histOutputMeasure_stop_le_le.{w} hc' hκ] with δ hδ 𝓢 _ π _
  exact le_sampleComplexity_iff.2 fun A hA ↦
    mul_ofReal_le_expectedStoppingTime (ENNReal.coe_lt_coe.1 hcc') (hδ 𝓢 π A hA)

variable (task θ) in
/-- **The asymptotic lower bound on the sample complexity, for every set of answers**
[EVR26, Note 59, Theorem 18]: `1 / D_rand(θ) ≤ liminf_{δ → 0} C(θ, δ) / log (1 / δ)` at every model
`θ`, admissible or not, with `1 / 0 = ∞` and `1 / ∞ = 0`. The space of answers is any measurable
space. -/
theorem inv_randRate_le_liminf_sampleComplexity_div_log [MeasurableSingletonClass α]
    {𝓢 : Type*} [MeasurableSpace 𝓢] (π : Measure 𝓢) [IsProbabilityMeasure π] :
    (task.randRate θ)⁻¹ ≤
      liminf (fun δ ↦ task.sampleComplexity π θ δ / ENNReal.ofReal (Real.log (1 / δ)))
        (𝓝[>] 0) :=
  ENNReal.le_liminf_div_ofReal_log_one_div fun _ hc ↦
    (eventually_forall_mul_ofReal_log_le_sampleComplexity hc).mono fun _ hδ ↦ hδ _ π

end LMLExplore.Identification.IdentTask
