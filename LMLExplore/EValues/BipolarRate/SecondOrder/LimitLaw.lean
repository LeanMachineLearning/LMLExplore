/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.PassageScale
public import LMLExplore.EValues.BipolarRate.Numeraire.SequentialTest
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.ENat
import LMLExplore.MeasureTheory.Function.ConvergenceInDistribution
import LMLExplore.Probability.Process.PassageTimeLaw
import TauCeti.Data.ENat.ENNReal

/-!
# The second-order term of the number of observations of sequential tests, in law

Let `S` be a set of probability measures (the null), `Q` a probability measure (the alternative) and
`E* n = seqNumeraire Q S n` the numeraire of the first `n` i.i.d. observations. Let `d > 0`, let `r`
be a normalizing sequence (`Asymptotics.IsNormalizingSequence`), such as `r n = √n`, and let
`ϱ b = Asymptotics.passageScale r d b`, which is `r ⌈b / d⌉ / d`. This file transfers a limit law of
the numeraires, `(n * d - log (E* n)) / r n → V` under the i.i.d. law of `Q`, to the sequential
tests of level `exp (-b)` of the i.i.d. null of `S`, as `b → ∞`. The number of observations of such
a test is at least `b / d + ϱ b * V` in law, asymptotically, and some tests attain this.

**No test is faster.** For all sequential tests `τ i` of the levels `exp (-b i)`, with `b i → ∞`,
`limsup P(τ i ≤ b i / d + y * ϱ (b i)) ≤ P(V ≤ y)` for every real `y`. The tests may read auxiliary
variables independent of the observations. This needs only a lower bound of `n * d - log (E* n)`:
the bounds `limsup P(n * d - y * r n ≤ log (E* n)) ≤ P(V ≤ y)` for every `y`, which hold in
particular if `U n ≤ n * d - log (E* n)` with probability tending to `1`, where `U n / r n`
converges in law to `V`.

**Attainment.** Conversely, from e-variables `X n` of the first `n` observations that are rarely
small, `limsup P(log (X n) ≤ n * d - y * r n) ≤ P(y ≤ V)` for every `y`, one obtains sequential
tests with `limsup P(b / d + y * ϱ b ≤ τ b) ≤ P(y ≤ V)` for every `y`. The test of level `exp (-b)`
looks at the data at the times `⌊b / d + q * ϱ b⌋₊` only, for `q` rational, and rejects at the first
of these times at which the e-variable reaches the inverse of `w q * exp (-b)`, with positive
weights `w q` of sum at most `1`. For the numeraires, the two bounds give the convergence in law of
`(τ b - b / d) / ϱ b` to `V`. No moment of the numeraires is needed.

## Main statements

* `ProbabilityTheory.limsup_measure_toENNReal_le_le_of_isLevelStoppingTime`: the lower bound for the
  tests, from the bounds of the tails of the numeraires, and
  `ProbabilityTheory.limsup_measure_toENNReal_le_le_of_tendstoInDistribution`, from variables `U n`
  as above.
* `ProbabilityTheory.tendstoInDistribution_toNat_sub_div_passageScale_of_limsup_measure_le`: tests
  of the observations of levels `exp (-b i)`, with the bounds
  `limsup P(b i / d + y * ϱ (b i) ≤ τ i) ≤ P(y ≤ V)`, attain the limit law, if the numeraires
  satisfy the bounds of the first statement.
* `ProbabilityTheory.exists_isLevelStoppingTime_limsup_measure_le`: the sequential tests obtained
  from e-variables adapted to a filtration.
* `ProbabilityTheory.exists_isLevelStoppingTime_tendstoInDistribution`: if
  `(n * d - log (E* n)) / r n` converges in law to `V`, then `(τ b - b / d) / ϱ b` converges in law
  to `V` for some sequential tests `τ b` of level `exp (-b)`.

## Implementation notes

The constant `d` is any positive real number in these statements, which do not mention the bipolar
rate. The events on a time `τ` with values in `WithTop ℕ` are stated in `[-∞, ∞]`. The convergence
in law uses the real value of `τ`, which is `0` where `τ = ⊤`.

This file is adapted from `EValuesResearch/Results/SecondOrderRate/Transfer.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι 𝓧 Ω' : Type*} {m𝓧 : MeasurableSpace 𝓧} {mΩ' : MeasurableSpace Ω'}
  {S : Set (Measure 𝓧)} {Q : Measure 𝓧} [IsProbabilityMeasure Q] {μ' : Measure Ω'}
  {V : Ω' → ℝ} {l : Filter ι} {r : ℕ → ℝ} {d : ℝ} {b : ι → ℝ}

/-! ### No test is faster than the numeraires -/

section LowerBound

variable {𝓢 : ι → Type*} {m𝓢 : ∀ i, MeasurableSpace (𝓢 i)} {𝒢 : ∀ i, Filtration ℕ (m𝓢 i)}
  {π : ∀ i, Measure (𝓢 i)} [∀ i, IsProbabilityMeasure (π i)]
  {τ : ∀ i, 𝓢 i × (ℕ → 𝓧) → WithTop ℕ}

/-- **No sequential test is faster than the numeraires, in law.** Let `S` be a set of probability
measures, `Q` a probability measure, `r` a normalizing sequence and `d > 0`. Suppose that, under the
i.i.d. law of `Q`, the numeraires `E* n = seqNumeraire Q S n` satisfy
`limsup P(n * d - y * r n ≤ log (E* n)) ≤ P(V ≤ y)` for every real `y`, where `V` is a real variable
that is almost everywhere measurable for a finite measure. Let `b i → ∞`, and let `τ i` be
sequential tests of the i.i.d. null of `S`, eventually of level `exp (-b i)`, that may read
auxiliary variables independent of the observations. Then, for every real `y`,
`limsup P(τ i ≤ b i / d + y * ϱ (b i)) ≤ P(V ≤ y)`, with `ϱ b = passageScale r d b`. -/
theorem limsup_measure_toENNReal_le_le_of_isLevelStoppingTime [IsFiniteMeasure μ']
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hV : AEMeasurable V μ')
    (hE : ∀ y : ℝ, limsup (fun n : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ Q)
      {x | ((n * d - y * r n : ℝ) : EReal) ≤ ENNReal.log (seqNumeraire Q S n x)}) atTop ≤
        μ' {ω | V ω ≤ y})
    (hb : Tendsto b l atTop)
    (hτ : ∀ᶠ i in l, IsLevelStoppingTime (τ i) ((𝒢 i).prod Filtration.piLT)
      (image2 Measure.prod {π i} (iidNull S)) (ENNReal.ofReal (Real.exp (-b i)))) (y : ℝ) :
    limsup (fun i ↦ (π i).prod (Measure.infinitePi fun _ : ℕ ↦ Q)
      {ω | ((ENat.toENNReal (τ i ω) : ℝ≥0∞) : EReal) ≤
        ((b i / d + y * passageScale r d (b i) : ℝ) : EReal)}) l ≤ μ' {ω | V ω ≤ y} := by
  have hs := hr.tendsto_passageScale hd
  -- Step 1: at the time `n b`, the numeraire is rarely above `exp (b - t b)`.
  let n (b : ℝ) : ℕ := ⌊b / d + y * passageScale r d b⌋₊
  let t (b : ℝ) : ℝ := √(passageScale r d b)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp hs
  have ht' : Tendsto (fun b ↦ t b / passageScale r d b) atTop (𝓝 0) := by
    simpa only [t, Real.sqrt_div_self', one_div, Function.comp_def, Pi.inv_def] using
      ht.inv_tendsto_atTop
  have h1 := hr.limsup_measure_sub_le_le hd hV hE
    (hr.tendsto_natFloor_sub_div_passageScale hd y) ht'
  -- Step 2: the bound of the probability that the test has stopped by this time.
  have h2 (i : ι) (hi : IsLevelStoppingTime (τ i) ((𝒢 i).prod Filtration.piLT)
      (image2 Measure.prod {π i} (iidNull S)) (ENNReal.ofReal (Real.exp (-b i)))) :
      (π i).prod (Measure.infinitePi fun _ : ℕ ↦ Q) {ω | τ i ω ≤ n (b i)} ≤
        ENNReal.ofReal (Real.exp (-t (b i))) + Measure.infinitePi (fun _ : ℕ ↦ Q)
          {x | ((b i - t (b i) : ℝ) : EReal) ≤ ENNReal.log (seqNumeraire Q S (n (b i)) x)} := by
    refine (hi.measure_le_natCast_le_mul_add_measure_seqNumeraire hS (n (b i))
      (c := ENNReal.ofReal (Real.exp (b i - t (b i)))) ENNReal.ofReal_ne_top).trans
        (add_le_add (le_of_eq ?_) (measure_mono fun x hx ↦ ?_))
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    · rw [mem_ofPred_eq, ← ENNReal.log_ofReal_exp]
      exact ENNReal.log_le_log (mem_ofPred_eq.mp hx).le
  -- Step 3: the limit of this bound.
  have h3 : Tendsto (fun b ↦ ENNReal.ofReal (Real.exp (-t b))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
  calc limsup (fun i ↦ (π i).prod (Measure.infinitePi fun _ : ℕ ↦ Q)
      {ω | ((ENat.toENNReal (τ i ω) : ℝ≥0∞) : EReal) ≤
        ((b i / d + y * passageScale r d (b i) : ℝ) : EReal)}) l
  _ ≤ limsup ((fun b ↦ ENNReal.ofReal (Real.exp (-t b)) + Measure.infinitePi (fun _ : ℕ ↦ Q)
      {x | ((b - t b : ℝ) : EReal) ≤ ENNReal.log (seqNumeraire Q S (n b) x)}) ∘ b) l := by
    refine limsup_le_limsup ?_
    filter_upwards [hτ, hb.eventually
      ((hr.tendsto_add_mul_passageScale hd y).eventually_ge_atTop 0)] with i hi hi0
    refine (measure_mono fun ω hω ↦ ?_).trans (h2 i hi)
    exact (ENat.coe_toENNReal_le_coe_iff_le_natFloor hi0).1 hω
  _ ≤ limsup (fun b ↦ ENNReal.ofReal (Real.exp (-t b)) + Measure.infinitePi (fun _ : ℕ ↦ Q)
      {x | ((b - t b : ℝ) : EReal) ≤ ENNReal.log (seqNumeraire Q S (n b) x)}) atTop :=
    hb.limsup_comp_le_limsup
  _ ≤ 0 + μ' {ω | V ω ≤ y} :=
    (ENNReal.limsup_add_le _ _).trans (add_le_add h3.limsup_eq.le h1)
  _ = μ' {ω | V ω ≤ y} := zero_add _

/-- **No sequential test is faster than the numeraires, in law** [EVR26, Note 60, Theorem 1 (A), the
bound in law]. Let `S` be a set of probability measures, `Q` a probability measure, `r` a
normalizing sequence and `d > 0`. Under the i.i.d. law of `Q`, let `U n ≤ n * d - log (E* n)` with
probability tending to `1`, for the numeraires `E* n = seqNumeraire Q S n`, and let `U n / r n`
converge in law to `V`. Let `b i → ∞`, and let `τ i` be sequential tests of the i.i.d. null of `S`,
eventually of level `exp (-b i)`, that may read auxiliary variables independent of the observations.
Then, for every real `y`, `limsup P(τ i ≤ b i / d + y * ϱ (b i)) ≤ P(V ≤ y)`, with
`ϱ b = passageScale r d b`. -/
theorem limsup_measure_toENNReal_le_le_of_tendstoInDistribution [IsProbabilityMeasure μ']
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hr : IsNormalizingSequence r) (hd : 0 < d)
    {U : ℕ → (ℕ → 𝓧) → ℝ}
    (hU : TendstoInDistribution (fun n x ↦ U n x / r n) atTop V
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Q) μ')
    (hUE : Tendsto (fun n : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ Q)
      {x | ((n * d - U n x : ℝ) : EReal) < ENNReal.log (seqNumeraire Q S n x)}) atTop (𝓝 0))
    (hb : Tendsto b l atTop)
    (hτ : ∀ᶠ i in l, IsLevelStoppingTime (τ i) ((𝒢 i).prod Filtration.piLT)
      (image2 Measure.prod {π i} (iidNull S)) (ENNReal.ofReal (Real.exp (-b i)))) (y : ℝ) :
    limsup (fun i ↦ (π i).prod (Measure.infinitePi fun _ : ℕ ↦ Q)
      {ω | ((ENat.toENNReal (τ i ω) : ℝ≥0∞) : EReal) ≤
        ((b i / d + y * passageScale r d (b i) : ℝ) : EReal)}) l ≤ μ' {ω | V ω ≤ y} :=
  limsup_measure_toENNReal_le_le_of_isLevelStoppingTime hS hr hd hU.aemeasurable_limit
    (hU.limsup_measure_sub_mul_le_le ((eventually_ne_atTop 0).mono hr.pos) hUE) hb hτ y

end LowerBound

/-! ### The tests that attain the limit law -/

section Attained

variable {τ : ι → (ℕ → 𝓧) → WithTop ℕ}

/-- **A criterion for tests that attain the limit law.** Let `S` be a set of probability measures,
`Q` a probability measure, `r` a normalizing sequence, `d > 0` and `ϱ b = passageScale r d b`.
Suppose that, under the i.i.d. law of `Q`, the numeraires `E* n = seqNumeraire Q S n` satisfy
`limsup P(n * d - y * r n ≤ log (E* n)) ≤ P(V ≤ y)` for every real `y`, where `V` is a random
variable. Let `b i → ∞` along a countably generated filter, and let `τ i` be sequential tests of
level `exp (-b i)` of the i.i.d. null of `S`. If `limsup P(b i / d + y * ϱ (b i) ≤ τ i) ≤ P(y ≤ V)`
for every real `y`, then `(τ i - b i / d) / ϱ (b i)` converges in law to `V`. -/
theorem tendstoInDistribution_toNat_sub_div_passageScale_of_limsup_measure_le
    [IsProbabilityMeasure μ'] [l.IsCountablyGenerated]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hV : AEMeasurable V μ')
    (hE : ∀ y : ℝ, limsup (fun n : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ Q)
      {x | ((n * d - y * r n : ℝ) : EReal) ≤ ENNReal.log (seqNumeraire Q S n x)}) atTop ≤
        μ' {ω | V ω ≤ y})
    (hb : Tendsto b l atTop)
    (hτ : ∀ i, IsLevelStoppingTime (τ i) Filtration.piLT (iidNull S)
      (ENNReal.ofReal (Real.exp (-b i))))
    (hτV : ∀ y : ℝ, limsup (fun i ↦ Measure.infinitePi (fun _ : ℕ ↦ Q)
      {x | ((b i / d + y * passageScale r d (b i) : ℝ) : EReal) ≤
        ((ENat.toENNReal (τ i x) : ℝ≥0∞) : EReal)}) l ≤ μ' {ω | y ≤ V ω}) :
    TendstoInDistribution
      (fun i x ↦ ((ENat.toNat (τ i x) : ℝ) - b i / d) / passageScale r d (b i)) l V
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Q) μ' := by
  have hτm (i : ι) : Measurable (τ i) := (hτ i).isStoppingTime.measurable'
  have hm (i : ι) : Measurable fun x ↦ ((ENat.toENNReal (τ i x) : ℝ≥0∞) : EReal) := by
    fun_prop
  have h := tendstoInDistribution_toReal_sub_div_of_limsup_measure_le (c := fun i ↦ b i / d)
    (s := fun i ↦ passageScale r d (b i)) (μ := fun _ : ι ↦ Measure.infinitePi fun _ : ℕ ↦ Q)
    (fun i ↦ (hm i).aemeasurable)
    (hb.eventually ((hr.tendsto_passageScale hd).eventually_gt_atTop 0)) hV (fun y ↦ ?_) hτV
  · have h0 (t : WithTop ℕ) : ((ENat.toENNReal t : ℝ≥0∞) : EReal).toReal = ENat.toNat t :=
      EReal.toReal_coe_ennreal.trans (ENat.toReal_toENNReal t)
    simpa only [h0] using h
  -- The lower tails: a test of the observations is a test with a trivial auxiliary variable.
  have hS' (P : Measure (ℕ → 𝓧)) (hP : P ∈ iidNull S) : SFinite P :=
    have := isFiniteMeasure_of_mem_iidNull S P hP
    inferInstance
  refine (limsup_congr (.of_forall fun i ↦ ?_)).trans_le
    (limsup_measure_toENNReal_le_le_of_isLevelStoppingTime (𝓢 := fun _ ↦ Unit)
      (π := fun _ ↦ Measure.dirac ()) (𝒢 := fun _ ↦ ⊤) hS hr hd hV hE hb (.of_forall fun i ↦
        (hτ i).comp_snd (by simp) hS' ⊤) y)
  exact (measurePreserving_snd.measure_preimage
    (measurableSet_le (hm i) measurable_const).nullMeasurableSet).symm

end Attained

/-- **Sequential tests from e-variables at countably many times.** Let `X n` be e-variables for a
set `S₀` of measures, adapted to a filtration `ℱ`, `r` a normalizing sequence, `d > 0` and
`ϱ b = passageScale r d b`. If `limsup P(log (X n) ≤ n * d - y * r n) ≤ P(y ≤ V)` for every real
`y`, then for every `ε ≠ 0` there are sequential tests `τ b` of level `ε * exp (-b)` for `S₀` and
`ℱ` with `limsup P(b / d + y * ϱ b ≤ τ b) ≤ P(y ≤ V)` as `b → ∞`, for every real `y`. -/
theorem exists_isLevelStoppingTime_limsup_measure_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [IsFiniteMeasure μ'] {ℱ : Filtration ℕ mΩ} {S₀ : Set (Measure Ω)} {P : Measure Ω}
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, IsEVar (X n) S₀) (hXℱ : Adapted ℱ X)
    (hr : IsNormalizingSequence r) (hd : 0 < d) (hV : AEMeasurable V μ')
    (hXV : ∀ y : ℝ, limsup (fun n : ℕ ↦
      P {ω | ENNReal.log (X n ω) ≤ ((n * d - y * r n : ℝ) : EReal)}) atTop ≤ μ' {ω | y ≤ V ω})
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ τ : ℝ → Ω → WithTop ℕ,
      (∀ b, IsLevelStoppingTime (τ b) ℱ S₀ (ε * ENNReal.ofReal (Real.exp (-b)))) ∧
      ∀ y : ℝ, limsup (fun b ↦ P {ω | ((b / d + y * passageScale r d b : ℝ) : EReal) ≤
        ((ENat.toENNReal (τ b ω) : ℝ≥0∞) : EReal)}) atTop ≤ μ' {ω | y ≤ V ω} := by
  -- The test looks at the data at the times `n b q`, for `q` rational, with the level `α b q`.
  obtain ⟨w, hw0, hw⟩ := ENNReal.exists_pos_sum_of_countable hε ℚ
  let n (b : ℝ) (q : ℚ) : ℕ := ⌊b / d + q * passageScale r d b⌋₊
  let α (b : ℝ) (q : ℚ) : ℝ≥0∞ := w q * ENNReal.ofReal (Real.exp (-b))
  refine ⟨fun b ω ↦ ⨅ q, if (α b q)⁻¹ ≤ X (n b q) ω then (n b q : WithTop ℕ) else ⊤,
    fun b ↦ ?_, ?_⟩
  · -- the sum of the levels is at most `ε * exp (-b)`
    refine (IsLevelStoppingTime.iInf fun q ↦
      (hX (n b q)).isLevelStoppingTime_ite (hXℱ (n b q)) (α b q)).mono ?_
    rw [ENNReal.tsum_mul_right]
    gcongr
  · -- if the test is after the time `n b q`, the e-variable at this time is less than `(α b q)⁻¹`
    refine hr.limsup_measure_le_toENNReal_le (b := fun b ↦ b) hd hV hXV tendsto_id fun q ↦
      ⟨-Real.log (w q), .of_forall fun b ↦ .of_forall fun ω hω ↦ ?_⟩
    have h : ¬ (α b q)⁻¹ ≤ X (n b q) ω := fun h ↦
      ((iInf_le (fun q ↦ if (α b q)⁻¹ ≤ X (n b q) ω then (n b q : WithTop ℕ) else ⊤) q).trans_eq
        (ite_eq_left h)).not_gt hω
    have hα : α b q = ENNReal.ofReal (Real.exp (-(b + -Real.log (w q)))) := by
      simp only [α]
      rw [neg_add, neg_neg, Real.exp_add, Real.exp_log (NNReal.coe_pos.2 (hw0 q)), mul_comm,
        ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [hα, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv, not_le] at h
    rw [← ENNReal.log_ofReal_exp]
    exact ENNReal.log_le_log h.le

/-- **Some sequential tests attain the limit law of the numeraires** [EVR26, Note 60, Theorem 1 (B),
the convergence in law]. Let `S` be a set of probability measures, `Q` a probability measure, `r` a
normalizing sequence and `d > 0`. If, under the i.i.d. law of `Q`, `(n * d - log (E* n)) / r n`
converges in law to `V`, where an infinite logarithm is replaced by `0`, for the numeraires
`E* n = seqNumeraire Q S n`, then there are sequential tests `τ b` of level `exp (-b)` of the i.i.d.
null of `S` such that `(τ b - b / d) / ϱ b` converges in law to `V` as `b → ∞`, with
`ϱ b = passageScale r d b`. -/
theorem exists_isLevelStoppingTime_tendstoInDistribution [IsProbabilityMeasure μ']
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hE : TendstoInDistribution
      (fun n x ↦ (n * d - (ENNReal.log (seqNumeraire Q S n x)).toReal) / r n) atTop V
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Q) μ') :
    ∃ τ : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ b, IsLevelStoppingTime (τ b) Filtration.piLT (iidNull S)
        (ENNReal.ofReal (Real.exp (-b)))) ∧
      TendstoInDistribution
        (fun b x ↦ ((ENat.toNat (τ b x) : ℝ) - b / d) / passageScale r d b) atTop V
        (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Q) μ' := by
  have hS' (P) (hP : P ∈ S) : P univ ≤ 1 := (hS P hP).measure_univ.le
  have hr0 : ∀ᶠ n in atTop, 0 < r n := (eventually_ne_atTop 0).mono hr.pos
  -- The logarithm of the numeraire is real with probability tending to `1`.
  have hne := hE.tendsto_measure_coe_toReal_ne
    ((hr.tendsto_natCast_div.atTop_mul_const hd).congr fun n ↦ div_mul_eq_mul_div _ _ _)
  have h0 {A : ℕ → Set (ℕ → 𝓧)} (hA : ∀ n x, x ∈ A n →
      ((ENNReal.log (seqNumeraire Q S n x)).toReal : EReal) ≠ ENNReal.log (seqNumeraire Q S n x)) :
      Tendsto (fun n ↦ Measure.infinitePi (fun _ : ℕ ↦ Q) (A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hne (fun _ ↦ zero_le)
      fun n ↦ measure_mono (hA n)
  have hE1 := hE.limsup_measure_sub_mul_le_le hr0 <| h0 fun n x hx ↦ by
    rw [mem_ofPred_eq, sub_sub_cancel] at hx
    exact hx.ne
  have hE2 := hE.limsup_measure_le_sub_mul_le hr0 <| h0 fun n x hx ↦ by
    rw [mem_ofPred_eq, sub_sub_cancel] at hx
    exact hx.ne'
  obtain ⟨τ, hτ, hτV⟩ := exists_isLevelStoppingTime_limsup_measure_le (isEVar_seqNumeraire Q hS')
    (adapted_seqNumeraire Q S) hr hd hE.aemeasurable_limit hE2 one_ne_zero
  simp only [one_mul] at hτ
  exact ⟨τ, hτ, tendstoInDistribution_toNat_sub_div_passageScale_of_limsup_measure_le hS hr hd
    hE.aemeasurable_limit hE1 tendsto_id hτ hτV⟩

end ProbabilityTheory
