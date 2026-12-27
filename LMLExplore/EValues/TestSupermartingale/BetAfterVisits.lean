/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# Bets that start after finitely many visits

Let `N k` be finitely many events of one observation. The process that is `1` until all the `N k`
have been visited by the observations, and is then multiplied by `f x` at each new observation `x`,
is a test supermartingale for the i.i.d. laws of a set `S` as soon as every law `P ∈ S` satisfies
`∫⁻ x, f x ∂P ≤ 1` or gives probability zero to one of the `N k`: under a law of the second kind the
process is almost surely constant. So the laws of the null that give probability zero to an event
that the alternative charges do not constrain `f`.

Under an alternative `Q` that charges all the `N k`, all of them are almost surely visited, on
average before time `∑ k, 1 / Q (N k)`. The process then grows at the rate `L = ∫ᵉ x, log (f x) ∂Q`
of `f`, almost surely and in expectation. If `0 ≤ L`, the visits lower the expected logarithm by at
most `(∑ k, 1 / Q (N k)) L`, at every time.

## Main definitions

* `ProbabilityTheory.visitedAll N n`: the sequences whose first `n` terms visit all the `N k`.
* `ProbabilityTheory.betAfterVisits N f`: the product of the `f x` over the observations that follow
  the visits.

## Main statements

* `ProbabilityTheory.isTestSupermartingale_betAfterVisits`,
  `ProbabilityTheory.isTestMartingale_betAfterVisits`: validity.
* `ProbabilityTheory.sub_sum_inv_le_sum_measureReal_visitedAll`: the expected number of bets before
  time `n` is at least `n - ∑ k, 1 / Q (N k)`.
* `ProbabilityTheory.ae_tendsto_log_betAfterVisits_div`,
  `ProbabilityTheory.tendsto_eintegral_log_betAfterVisits_div`: the rate, almost surely and in
  expectation.
* `ProbabilityTheory.ae_tendsto_betAfterVisits_top`: the process tends to infinity when the rate is
  positive.
* `ProbabilityTheory.eintegral_log_betAfterVisits`: the expected logarithm is the rate times the
  expected number of bets, and `ProbabilityTheory.mul_le_eintegral_log_betAfterVisits_add`: it is at
  least `n` times the rate, up to a constant.

## Implementation notes

The code is adapted from
`EValuesResearch/ForLMLExplore/EValues/TestSupermartingale/BetAfterVisits.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values
  atlas and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026;
  written and refereed by AI agents.
-/

public section

open MeasureTheory Set Function Filter
open TauCeti.Probability (shift_iterate_apply)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 κ : Type*} {m𝓧 : MeasurableSpace 𝓧} {N : κ → Set 𝓧} {f : 𝓧 → ℝ≥0∞}
  {S : Set (Measure 𝓧)} {Q : Measure 𝓧}

/-- The sequences whose first `n` terms visit all the sets `N k`. -/
def visitedAll (N : κ → Set 𝓧) (n : ℕ) : Set (ℕ → 𝓧) := {ω | ∀ k, ∃ j < n, ω j ∈ N k}

/-- Membership in `visitedAll`. -/
lemma mem_visitedAll {n : ℕ} {ω : ℕ → 𝓧} : ω ∈ visitedAll N n ↔ ∀ k, ∃ j < n, ω j ∈ N k := Iff.rfl

/-- The sets `visitedAll N n` increase with `n`. -/
lemma visitedAll_mono : Monotone (visitedAll N) := fun _ _ h _ hω k ↦
  let ⟨j, hj, hjN⟩ := hω k
  ⟨j, hj.trans_le h, hjN⟩

/-- `visitedAll N n` is an event of the first `n` observations. -/
lemma measurableSet_visitedAll [Countable κ] (hN : ∀ k, MeasurableSet (N k)) (n : ℕ) :
    MeasurableSet[Filtration.piLT n] (visitedAll N n) := by
  have : visitedAll N n = ⋂ k, ⋃ j, ⋃ (_ : j < n), (fun ω : ℕ → 𝓧 ↦ ω j) ⁻¹' N k := by
    ext; simp [visitedAll]
  rw [this]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦
    Filtration.measurable_piLT_apply hj (hN k)

open Classical in
/-- The bets `f` on all the observations that follow the visits of the sets `N k`: the process is
`1` until all of them have been visited, and it is then multiplied by `f x` at each observation
`x`. -/
noncomputable def betAfterVisits (N : κ → Set 𝓧) (f : 𝓧 → ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, if ω ∈ visitedAll N i then f (ω i) else 1

open Classical in
/-- The defining formula of `betAfterVisits`. -/
lemma betAfterVisits_apply (N : κ → Set 𝓧) (f : 𝓧 → ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) :
    betAfterVisits N f n ω =
      ∏ i ∈ Finset.range n, if ω ∈ visitedAll N i then f (ω i) else 1 := (rfl)

/-- The process starts at `1`. -/
@[simp]
lemma betAfterVisits_zero : betAfterVisits N f 0 = 1 := by
  ext; simp [betAfterVisits]

/-! ### Validity -/

/-- Under a law that gives probability zero to one of the sets, the visits never occur. -/
lemma ae_notMem_visitedAll {P : Measure 𝓧} [IsProbabilityMeasure P] {k : κ} (hk : P (N k) = 0)
    (n : ℕ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ω ∉ visitedAll N n := by
  have h (j : ℕ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ω j ∉ N k :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) j).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hk)
  filter_upwards [ae_all_iff.2 h] with ω hω hv
  obtain ⟨j, -, hj⟩ := hv k
  exact hω j hj

/-- If the law `P` has the property `p` or gives probability zero to one of the sets, then the next
observation has almost surely a conditional law with the property `p` as soon as all the sets have
been visited. -/
private lemma infinitePi_mem_sequentialNull_visitedAll {P : Measure 𝓧} [IsProbabilityMeasure P]
    {p : Measure 𝓧 → Prop} (h : p P ∨ ∃ k, P (N k) = 0) :
    Measure.infinitePi (fun _ : ℕ ↦ P) ∈ sequentialNull (fun i ω ↦
      {P | IsProbabilityMeasure P ∧ (ω ∈ visitedAll N i → p P)}) (fun i (ω : ℕ → 𝓧) ↦ ω i)
        Filtration.piLT := by
  refine infinitePi_mem_sequentialNull (μ := fun _ ↦ P) fun i ↦ ?_
  rcases h with h | ⟨k, hk⟩
  · exact .of_forall fun ω ↦ ⟨inferInstance, fun _ ↦ h⟩
  · filter_upwards [ae_notMem_visitedAll hk i] with ω hω
    exact ⟨inferInstance, fun h' ↦ absurd h' hω⟩

open Classical in
/-- The factors of `betAfterVisits` are jointly measurable for the past and the new observation. -/
private lemma measurable_uncurry_factor [Countable κ] (hN : ∀ k, MeasurableSet (N k))
    (hf : Measurable f) (i : ℕ) :
    Measurable[(Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) i).prod m𝓧]
      (Function.uncurry fun (ω : ℕ → 𝓧) y ↦ if ω ∈ visitedAll N i then f y else 1) :=
  Measurable.ite (m := (Filtration.piLT i).prod m𝓧)
    (@measurable_fst _ _ (Filtration.piLT i) m𝓧 _ (measurableSet_visitedAll hN i))
    (hf.comp (@measurable_snd _ _ (Filtration.piLT i) m𝓧)) measurable_const

/-- **Bets that start after visits, for supermartingales.** If every law `P ∈ S` satisfies
`∫⁻ x, f x ∂P ≤ 1` or gives probability zero to one of the sets `N k`, then the bets `f` after the
visits of all the `N k` form a test supermartingale for the i.i.d. laws of `S`
[EVR26, e-values atlas]. -/
theorem isTestSupermartingale_betAfterVisits [Countable κ] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hN : ∀ k, MeasurableSet (N k)) (hf : Measurable f)
    (h : ∀ P ∈ S, ∫⁻ x, f x ∂P ≤ 1 ∨ ∃ k, P (N k) = 0) :
    IsTestSupermartingale (betAfterVisits N f) Filtration.piLT (iidNull S) := by
  classical
  refine (isTestSupermartingale_prod_sequentialNull (ℱ := Filtration.piLT)
    (S₁ := fun i ω ↦ {P | IsProbabilityMeasure P ∧ (ω ∈ visitedAll N i → ∫⁻ x, f x ∂P ≤ 1)})
    (X := fun i (ω : ℕ → 𝓧) ↦ ω i) (fun i ↦ Filtration.measurable_piLT_apply (Nat.lt_succ_self i))
    (measurable_uncurry_factor hN hf) fun i ω ↦ ?_).anti_set fun P hP ↦ ?_
  · by_cases hω : ω ∈ visitedAll N i
    · simp only [hω, ite_true, forall_const]
      exact ⟨hf, fun P hP ↦ hP.2⟩
    · simp only [hω, ite_false]
      exact ⟨measurable_const, fun P hP ↦ by have := hP.1; simp⟩
  · obtain ⟨P, hPS, rfl⟩ := mem_iidNull.1 hP
    have := hS P hPS
    exact infinitePi_mem_sequentialNull_visitedAll (h P hPS)

/-- **Bets that start after visits, for martingales.** If every law `P ∈ S` satisfies
`∫⁻ x, f x ∂P = 1` or gives probability zero to one of the sets `N k`, then the bets `f` after the
visits of all the `N k` form a test martingale for the i.i.d. laws of `S`
[EVR26, e-values atlas]. -/
theorem isTestMartingale_betAfterVisits [Countable κ] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hN : ∀ k, MeasurableSet (N k)) (hf : Measurable f)
    (h : ∀ P ∈ S, ∫⁻ x, f x ∂P = 1 ∨ ∃ k, P (N k) = 0) :
    IsTestMartingale (betAfterVisits N f) Filtration.piLT (iidNull S) := by
  classical
  refine (isTestMartingale_prod_sequentialNull (ℱ := Filtration.piLT)
    (S₁ := fun i ω ↦ {P | IsProbabilityMeasure P ∧ (ω ∈ visitedAll N i → ∫⁻ x, f x ∂P = 1)})
    (X := fun i (ω : ℕ → 𝓧) ↦ ω i) (fun i ↦ Filtration.measurable_piLT_apply (Nat.lt_succ_self i))
    (measurable_uncurry_factor hN hf) fun i ω ↦ ?_).anti_set fun P hP ↦ ?_
  · by_cases hω : ω ∈ visitedAll N i
    · simp only [hω, ite_true, forall_const]
      exact .of_lintegral_eq_one hf fun P hP ↦ hP.2
    · simp only [hω, ite_false]
      exact .of_lintegral_eq_one measurable_const fun P hP ↦ by have := hP.1; simp
  · obtain ⟨P, hPS, rfl⟩ := mem_iidNull.1 hP
    have := hS P hPS
    exact infinitePi_mem_sequentialNull_visitedAll (h P hPS)

/-! ### The visits under the alternative -/

/-- The probability that one of the events is not visited by `n` observations decays
geometrically. -/
lemma infinitePi_compl_visitedAll_le [Fintype κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Q) (visitedAll N n)ᶜ ≤ ∑ k, Q (N k)ᶜ ^ n := by
  have hsub : (visitedAll N n)ᶜ ⊆
      ⋃ k ∈ (Finset.univ : Finset κ), Set.pi (Finset.range n) fun _ ↦ (N k)ᶜ := by
    intro ω hω
    simp only [visitedAll, mem_compl_iff, mem_ofPred_eq, not_forall, not_exists, not_and] at hω
    obtain ⟨k, hk⟩ := hω
    exact mem_iUnion₂.2 ⟨k, Finset.mem_univ k, fun j hj ↦ hk j (by simpa using hj)⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun k _ ↦ ?_))
  rw [Measure.infinitePi_pi _ fun _ _ ↦ (hN k).compl]
  simp

/-- Under an alternative that charges all the events, all of them are almost surely visited. -/
lemma ae_exists_mem_visitedAll [Finite κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hQ : ∀ k, Q (N k) ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∃ n, ω ∈ visitedAll N n := by
  have := Fintype.ofFinite κ
  rw [ae_iff]
  have hlt (k : κ) : Q (N k)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub (hN k)]
    exact ENNReal.sub_lt_self (by simp) (by simp) (hQ k)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k, Q (N k)ᶜ ^ n) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset κ) fun k _ ↦
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hlt k)
    simpa using h
  refine le_antisymm (ge_of_tendsto' hlim fun n ↦ (measure_mono fun ω hω ↦ ?_).trans
    (infinitePi_compl_visitedAll_le hN n)) zero_le
  exact fun h ↦ hω ⟨n, h⟩

/-! ### The rate under the alternative -/

/-- After the first time at which all the events have been visited, the process is a product of the
values of `f`. -/
lemma exists_betAfterVisits_add_eq {ω : ℕ → 𝓧} (h : ∃ n, ω ∈ visitedAll N n) :
    ∃ s, ∀ m, betAfterVisits N f (m + s) ω = ∏ i ∈ Finset.range m, f (ω (s + i)) := by
  classical
  refine ⟨Nat.find h, fun m ↦ ?_⟩
  rw [add_comm m, betAfterVisits, Finset.prod_range_add, Finset.prod_eq_one fun i hi ↦
    ite_eq_right (Nat.find_min h (Finset.mem_range.1 hi)), one_mul]
  exact Finset.prod_congr rfl fun i _ ↦
    ite_eq_left (visitedAll_mono (Nat.le_add_right _ _) (Nat.find_spec h))

/-- Almost surely, for every `s`, the product of the values of `f` at the observations that follow
time `s` grows at the rate `∫ᵉ x, log (f x) ∂Q`. -/
private lemma ae_forall_tendsto_log_prod_div [IsProbabilityMeasure Q] (hf : Measurable f)
    (hfQ : EIntegrable (fun x ↦ ENNReal.log (f x)) Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ s : ℕ,
      Tendsto (fun m : ℕ ↦ ENNReal.log (∏ i ∈ Finset.range m, f (ω (s + i))) / (m : EReal)) atTop
        (𝓝 (∫ᵉ x, ENNReal.log (f x) ∂Q)) := by
  have hmp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  have hlog : Measurable fun x ↦ ENNReal.log (f x) := ENNReal.measurable_log.comp hf
  -- the strong law for the sequence itself
  have h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun m : ℕ ↦ ENNReal.log (∏ i ∈ Finset.range m, f (ω i)) / (m : EReal)) atTop
        (𝓝 (∫ᵉ x, ENNReal.log (f x) ∂Q)) := by
    have hint : EIntegrable (fun ω : ℕ → 𝓧 ↦ ENNReal.log (f (ω 0)))
        (Measure.infinitePi fun _ : ℕ ↦ Q) :=
      (eintegrable_map (measurable_pi_apply 0).aemeasurable hlog.aemeasurable).1
        (by rwa [(hmp 0).map_eq])
    have h := ae_tendsto_log_prod_div_eintegral_log
      (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) fun _ ↦ hf).indepFun hij)
      (fun i ↦ IdentDistrib.comp ⟨(measurable_pi_apply i).aemeasurable,
        (measurable_pi_apply 0).aemeasurable, by rw [(hmp i).map_eq, (hmp 0).map_eq]⟩ hf) hint
    rwa [← eintegral_map hlog (measurable_pi_apply 0), (hmp 0).map_eq] at h
  -- the shifts preserve the law of the sequence
  refine ae_all_iff.2 fun s ↦ ?_
  filter_upwards [(measurePreserving_shift_iterate Q s).quasiMeasurePreserving.ae h] with ω hω
  simpa [shift_iterate_apply, add_comm] using hω

/-- **The almost sure rate of bets that start after visits.** Under an alternative `Q` that charges
all the events, `(1/n) log M_n` tends almost surely to the mean of `log f` under `Q`, which may be
infinite. -/
theorem ae_tendsto_log_betAfterVisits_div [Finite κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hQ : ∀ k, Q (N k) ≠ 0) (hf : Measurable f)
    (hfQ : EIntegrable (fun x ↦ ENNReal.log (f x)) Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ENNReal.log (betAfterVisits N f n ω) / (n : EReal)) atTop
        (𝓝 (∫ᵉ x, ENNReal.log (f x) ∂Q)) := by
  filter_upwards [ae_exists_mem_visitedAll hN hQ, ae_forall_tendsto_log_prod_div hf hfQ]
    with ω hω hlim
  obtain ⟨s, hs⟩ := exists_betAfterVisits_add_eq (f := f) hω
  rw [← tendsto_add_atTop_iff_nat s]
  have h1 : Tendsto (fun m : ℕ ↦ (((m : ℝ) / (m + s : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((1 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (tendsto_natCast_div_add_atTop (s : ℝ))
  have h2 := EReal.Tendsto.mul (hlim s) h1 (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    (.inr (by simp)) (.inr (by simp))
  rw [EReal.coe_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hcast : ((m + s : ℕ) : EReal) = (((m : ℝ) + s : ℝ) : EReal) := by push_cast; rfl
  rw [hs, hcast, EReal.div_eq_inv_mul, EReal.div_eq_inv_mul, mul_comm, ← mul_assoc]
  congr 1
  rw [← EReal.coe_natCast, ← EReal.coe_inv, ← EReal.coe_inv, ← EReal.coe_mul]
  congr 1
  field_simp

/-- **Bets that start after visits tend to infinity** almost surely when the mean of `log f` under
the alternative is positive. -/
theorem ae_tendsto_betAfterVisits_top [Finite κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hQ : ∀ k, Q (N k) ≠ 0) (hf : Measurable f)
    (hfQ : 0 < ∫ᵉ x, ENNReal.log (f x) ∂Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n ↦ betAfterVisits N f n ω) atTop (𝓝 ∞) := by
  filter_upwards [ae_tendsto_log_betAfterVisits_div hN hQ hf
    (eintegrable_of_eintegral_ne_bot hfQ.ne_bot)] with ω hω
  exact ENNReal.tendsto_nhds_top_of_liminf_log_div_pos (hω.liminf_eq ▸ hfQ)

/-! ### The expected logarithm -/

open Classical in
/-- The expected logarithm of one factor of `betAfterVisits`. -/
private lemma eintegral_log_factor [IsProbabilityMeasure Q] (hf : Measurable f) {i : ℕ}
    {A : Set (ℕ → 𝓧)} (hA : MeasurableSet[Filtration.piLT i] A) :
    ∫ᵉ ω, ENNReal.log (if ω ∈ A then f (ω i) else 1) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) =
      ((Measure.infinitePi fun _ : ℕ ↦ Q) A : EReal) * ∫ᵉ x, ENNReal.log (f x) ∂Q := by
  have hlog : Measurable fun x ↦ ENNReal.log (f x) := ENNReal.measurable_log.comp hf
  have h1 : ∫⁻ ω : ℕ → 𝓧, (ENNReal.log (if ω ∈ A then f (ω i) else 1)).toENNReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ Q) =
        (Measure.infinitePi fun _ : ℕ ↦ Q) A * ∫⁻ x, (ENNReal.log (f x)).toENNReal ∂Q := by
    rw [← setLIntegral_comp_eval_infinitePi (fun _ ↦ Q) hlog.ereal_toENNReal hA,
      ← lintegral_indicator (Filtration.le _ i _ hA)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  have h2 : ∫⁻ ω : ℕ → 𝓧, (-ENNReal.log (if ω ∈ A then f (ω i) else 1)).toENNReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ Q) =
        (Measure.infinitePi fun _ : ℕ ↦ Q) A * ∫⁻ x, (-ENNReal.log (f x)).toENNReal ∂Q := by
    rw [← setLIntegral_comp_eval_infinitePi (fun _ ↦ Q)
      (f := fun x ↦ (-ENNReal.log (f x)).toENNReal) (measurable_neg.comp hlog).ereal_toENNReal hA,
      ← lintegral_indicator (Filtration.le _ i _ hA)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [eintegral, h1, h2, eintegral, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg _) (by simp)]

/-- **The expected logarithm of bets that start after visits**, when the mean of `log f` under the
alternative is not `-∞`: it is the mean of `log f` times the expected number of bets. -/
lemma eintegral_log_betAfterVisits [Countable κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hf : Measurable f)
    (hfQ : ∫ᵉ x, ENNReal.log (f x) ∂Q ≠ ⊥) (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (betAfterVisits N f n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) =
      ((∑ i ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ Q).real (visitedAll N i) : ℝ) :
        EReal) * ∫ᵉ x, ENNReal.log (f x) ∂Q := by
  classical
  set p : ℕ → ℝ := fun i ↦ (Measure.infinitePi fun _ : ℕ ↦ Q).real (visitedAll N i)
  have hfac (i : ℕ) : ∫ᵉ ω, ENNReal.log (if ω ∈ visitedAll N i then f (ω i) else 1)
      ∂(Measure.infinitePi fun _ : ℕ ↦ Q) = (p i : EReal) * ∫ᵉ x, ENNReal.log (f x) ∂Q := by
    rw [eintegral_log_factor hf (measurableSet_visitedAll hN i),
      ← EReal.coe_ennreal_toReal (measure_ne_top _ _)]
    rfl
  have hmeas (i : ℕ) : Measurable fun ω : ℕ → 𝓧 ↦
      ENNReal.log (if ω ∈ visitedAll N i then f (ω i) else 1) :=
    ENNReal.measurable_log.comp (Measurable.ite
      (Filtration.le _ i _ (measurableSet_visitedAll hN i)) (hf.comp (measurable_pi_apply i))
      measurable_const)
  have hp (i : ℕ) : 0 ≤ p i := measureReal_nonneg
  have hbot (i : ℕ) : (p i : EReal) * ∫ᵉ x, ENNReal.log (f x) ∂Q ≠ ⊥ := by
    induction hL : ∫ᵉ x, ENNReal.log (f x) ∂Q with
    | bot => exact absurd hL hfQ
    | coe L => exact_mod_cast EReal.coe_ne_bot (p i * L)
    | top => exact (EReal.bot_lt_zero.trans_le (mul_nonneg (EReal.coe_nonneg.2 (hp i)) le_top)).ne'
  simp only [betAfterVisits, ENNReal.log_prod]
  rw [eintegral_finsetSum _ (fun i _ ↦ (hmeas i).aemeasurable) fun i _ ↦ by
    rw [hfac]; exact hbot i]
  simp only [hfac]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, EReal.coe_add,
      EReal.right_distrib_of_nonneg (EReal.coe_nonneg.2 (Finset.sum_nonneg fun i _ ↦ hp i))
        (EReal.coe_nonneg.2 (hp n))]

/-- **The mean number of bets.** Under an alternative `Q` that charges all the events, the expected
number of bets before time `n` is at least `n - ∑ k, 1 / Q (N k)`: on average, the events are all
visited before time `∑ k, 1 / Q (N k)`. -/
lemma sub_sum_inv_le_sum_measureReal_visitedAll [Fintype κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hQ : ∀ k, Q (N k) ≠ 0) (n : ℕ) :
    n - ∑ k, (Q.real (N k))⁻¹ ≤
      ∑ i ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ Q).real (visitedAll N i) := by
  have hlt (k : κ) : Q.real (N k)ᶜ < 1 := by
    rw [probReal_compl_eq_one_sub (hN k)]
    have : 0 < Q.real (N k) := ENNReal.toReal_pos (hQ k) (measure_ne_top _ _)
    linarith
  have hcompl (k : κ) : Q.real (N k) = 1 - Q.real (N k)ᶜ := by
    rw [probReal_compl_eq_one_sub (hN k), sub_sub_cancel]
  have h1 (i : ℕ) : 1 - ∑ k, Q.real (N k)ᶜ ^ i ≤
      (Measure.infinitePi fun _ : ℕ ↦ Q).real (visitedAll N i) := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ ↦ by finiteness)
      (infinitePi_compl_visitedAll_le (Q := Q) hN i)
    rw [ENNReal.toReal_sum fun k _ ↦ by finiteness] at h
    simp only [ENNReal.toReal_pow] at h
    have h' := probReal_compl_eq_one_sub (μ := Measure.infinitePi fun _ : ℕ ↦ Q)
      (Filtration.le _ i _ (measurableSet_visitedAll hN i))
    simp only [Measure.real] at h h' ⊢
    linarith
  calc (n : ℝ) - ∑ k, (Q.real (N k))⁻¹
      ≤ n - ∑ k, ∑ i ∈ Finset.range n, Q.real (N k)ᶜ ^ i := by
        gcongr with k
        rw [hcompl k, ← tsum_geometric_of_lt_one measureReal_nonneg (hlt k)]
        exact (summable_geometric_of_lt_one measureReal_nonneg (hlt k)).sum_le_tsum _
          fun i _ ↦ pow_nonneg measureReal_nonneg i
    _ = ∑ i ∈ Finset.range n, (1 - ∑ k, Q.real (N k)ᶜ ^ i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
        simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ h1 i

/-- **The rate in expectation of bets that start after visits.** Under an alternative `Q` that
charges all the events, the expected value of `(1/n) log M_n` tends to the mean of `log f` under
`Q`, when this mean is not `-∞`. -/
theorem tendsto_eintegral_log_betAfterVisits_div [Finite κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hQ : ∀ k, Q (N k) ≠ 0) (hf : Measurable f)
    (hfQ : ∫ᵉ x, ENNReal.log (f x) ∂Q ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (betAfterVisits N f n ω)
        ∂(Measure.infinitePi fun _ : ℕ ↦ Q)) / (n : EReal)) atTop
      (𝓝 (∫ᵉ x, ENNReal.log (f x) ∂Q)) := by
  have := Fintype.ofFinite κ
  set C : ℝ := ∑ k, (Q.real (N k))⁻¹
  set s : ℕ → ℝ := fun n ↦
    ∑ i ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ Q).real (visitedAll N i)
  have hs (n : ℕ) : s n ≤ n := (Finset.sum_le_sum fun i _ ↦ measureReal_le_one).trans (by simp)
  -- the proportion of the observations on which the process bets tends to `1`
  have h1 : Tendsto (fun n : ℕ ↦ s n / n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ ↦ 1 - C / n)
      (h := fun _ ↦ 1) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat C)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by positivity
      rw [le_div_iff₀ this, sub_mul, div_mul_cancel₀ _ this.ne', one_mul]
      exact sub_sum_inv_le_sum_measureReal_visitedAll hN hQ n
    · exact .of_forall fun n ↦ div_le_one_of_le₀ (hs n) (Nat.cast_nonneg n)
  have h2 := EReal.Tendsto.mul_const (b := ∫ᵉ x, ENNReal.log (f x) ∂Q)
    ((continuous_coe_real_ereal.tendsto _).comp h1) (.inl (by simp)) (.inl (by simp))
  rw [EReal.coe_one, one_mul] at h2
  refine h2.congr fun n ↦ ?_
  rw [eintegral_log_betAfterVisits hN hf hfQ, Function.comp_apply, EReal.div_eq_inv_mul,
    ← mul_assoc]
  congr 1
  rw [← EReal.coe_natCast, ← EReal.coe_inv, ← EReal.coe_mul, div_eq_inv_mul]

/-- **The price of the visits.** When the mean `L` of `log f` under the alternative is nonnegative,
the expected logarithm at time `n` of the bets that start after the visits is at least
`(n - ∑ k, 1 / Q (N k)) L`, here without subtraction since `L` can be infinite. So the visits cost
at most the constant `(∑ k, 1 / Q (N k)) L`, since `n L` is the expected logarithm at time `n` of
the process that bets from the first observation [EVR26, e-values atlas]. -/
theorem mul_le_eintegral_log_betAfterVisits_add [Fintype κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hQ : ∀ k, Q (N k) ≠ 0) (hf : Measurable f)
    (hfQ : 0 ≤ ∫ᵉ x, ENNReal.log (f x) ∂Q) (n : ℕ) :
    n * ∫ᵉ x, ENNReal.log (f x) ∂Q ≤
      ∫ᵉ ω, ENNReal.log (betAfterVisits N f n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) +
        ((∑ k, (Q.real (N k))⁻¹ : ℝ) : EReal) * ∫ᵉ x, ENNReal.log (f x) ∂Q := by
  rw [eintegral_log_betAfterVisits hN hf (EReal.bot_lt_zero.trans_le hfQ).ne',
    ← EReal.right_distrib_of_nonneg
      (EReal.coe_nonneg.2 (Finset.sum_nonneg fun i _ ↦ measureReal_nonneg))
      (EReal.coe_nonneg.2 (Finset.sum_nonneg fun k _ ↦ inv_nonneg.2 measureReal_nonneg)),
    ← EReal.coe_add, ← EReal.coe_natCast]
  gcongr
  exact sub_le_iff_le_add.1 (sub_sum_inv_le_sum_measureReal_visitedAll hN hQ n)

end ProbabilityTheory
