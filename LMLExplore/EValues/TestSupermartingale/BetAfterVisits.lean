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
import LMLExplore.Topology.Instances.EReal.Lemmas
import Mathlib.Data.EReal.BigOperators

/-!
# Bets that start after finitely many visits

Let `N k` be finitely many events of one observation. The process that is `1` until all the `N k`
have been visited by the observations, and is then multiplied by `f x` at each new observation `x`,
is a test supermartingale for the i.i.d. laws of a set `S` as soon as every law `P ∈ S` satisfies
`∫⁻ x, f x ∂P ≤ 1` or gives probability zero to one of the `N k`: under a law of the second kind the
process is almost surely constant. So the laws of the null that give probability zero to an event
that the alternative charges do not constrain `f`.

Under an alternative `Q` that charges all the `N k`, all of them are almost surely visited, on
average before time `∑ k, 1 / Q (N k)`. Let `L = ∫ᵉ x, log (f x) ∂Q` be the rate of `f`. The process
then grows at the rate `L`, almost surely if `log f` is `EIntegrable` under `Q` (its positive or its
negative part has a finite mean), and in expectation if `L ≠ -∞`. If `0 ≤ L`, the visits lower the
expected logarithm by at most `(∑ k, 1 / Q (N k)) L`, at every time.

Throughout, the laws are probability measures, and the events `N k` and the function `f` are
measurable.

## Main definitions

* `ProbabilityTheory.visitedAll N n`: the sequences whose first `n` terms visit all the `N k`.
* `ProbabilityTheory.betAfterVisits N f`: the product of the `f x` over the observations that follow
  the visits, with its recursion `ProbabilityTheory.betAfterVisits_succ` and its form
  `ProbabilityTheory.betAfterVisits_add_of_mem` after a time at which all the `N k` have been
  visited.

## Main statements

Here `M_n` is the value of `betAfterVisits N f` at time `n`.

* `ProbabilityTheory.isTestSupermartingale_betAfterVisits`,
  `ProbabilityTheory.isTestMartingale_betAfterVisits`: validity.
* `ProbabilityTheory.sub_sum_inv_le_sum_measureReal_visitedAll`: the expected number of bets before
  time `n` is at least `n - ∑ k, 1 / Q (N k)`, if `Q` charges all the `N k`.
* `ProbabilityTheory.ae_tendsto_log_betAfterVisits_div`: if `Q` charges all the `N k` and `log f` is
  `EIntegrable` under `Q`, then `(1/n) log M_n` tends almost surely to `L`, which may be infinite.
* `ProbabilityTheory.tendsto_eintegral_log_betAfterVisits_div`: if `Q` charges all the `N k` and
  `L ≠ -∞`, then the expected value of `(1/n) log M_n` tends to `L`.
* `ProbabilityTheory.ae_tendsto_betAfterVisits_top`: if `Q` charges all the `N k` and `0 < L`, then
  the process tends almost surely to infinity.
* `ProbabilityTheory.eintegral_log_betAfterVisits`: if `L ≠ -∞`, the expected logarithm at time `n`
  is `L` times the expected number of bets before time `n`.
* `ProbabilityTheory.mul_le_eintegral_log_betAfterVisits_add`: if `Q` charges all the `N k` and
  `0 ≤ L`, the expected logarithm at time `n` is at least `(n - ∑ k, 1 / Q (N k)) L`.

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

open Classical in
/-- The recursion of `betAfterVisits`: the new observation multiplies the process by `f` if all the
sets have been visited before it. -/
@[simp]
lemma betAfterVisits_succ (n : ℕ) (ω : ℕ → 𝓧) :
    betAfterVisits N f (n + 1) ω =
      betAfterVisits N f n ω * if ω ∈ visitedAll N n then f (ω n) else 1 :=
  Finset.prod_range_succ _ n

/-- Once all the sets have been visited, each new observation multiplies the process by `f`. -/
lemma betAfterVisits_succ_of_mem {n : ℕ} {ω : ℕ → 𝓧} (h : ω ∈ visitedAll N n) :
    betAfterVisits N f (n + 1) ω = betAfterVisits N f n ω * f (ω n) := by
  simp [h]

/-- As long as one of the sets has not been visited, the process does not change. -/
lemma betAfterVisits_succ_of_notMem {n : ℕ} {ω : ℕ → 𝓧} (h : ω ∉ visitedAll N n) :
    betAfterVisits N f (n + 1) ω = betAfterVisits N f n ω := by
  simp [h]

/-- The process is `1` up to the first time at which all the sets have been visited, this time
included. -/
lemma betAfterVisits_eq_one {n : ℕ} {ω : ℕ → 𝓧} (h : ∀ i < n, ω ∉ visitedAll N i) :
    betAfterVisits N f n ω = 1 := by
  classical
  exact Finset.prod_eq_one fun i hi ↦ ite_eq_right (h i (Finset.mem_range.1 hi))

/-- The process is `1` as long as one of the sets has not been visited. -/
lemma betAfterVisits_eq_one_of_notMem {n : ℕ} {ω : ℕ → 𝓧} (h : ω ∉ visitedAll N n) :
    betAfterVisits N f n ω = 1 :=
  betAfterVisits_eq_one fun _ hi hω ↦ h (visitedAll_mono hi.le hω)

/-- After a time `s` at which all the sets have been visited, the process is multiplied by the
values of `f` at the observations from time `s` on. -/
lemma betAfterVisits_add_of_mem {s : ℕ} {ω : ℕ → 𝓧} (h : ω ∈ visitedAll N s) (m : ℕ) :
    betAfterVisits N f (s + m) ω =
      betAfterVisits N f s ω * ∏ i ∈ Finset.range m, f (ω (s + i)) := by
  classical
  rw [betAfterVisits_apply, Finset.prod_range_add, ← betAfterVisits_apply]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦
    ite_eq_left (visitedAll_mono (Nat.le_add_right s i) h))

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
      (Function.uncurry fun (ω : ℕ → 𝓧) y ↦ if ω ∈ visitedAll N i then f y else 1) := by
  have hfst : Measurable[(Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) i).prod m𝓧,
      Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) i] (Prod.fst : (ℕ → 𝓧) × 𝓧 → ℕ → 𝓧) := measurable_fst
  have hsnd : Measurable[(Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) i).prod m𝓧]
      (Prod.snd : (ℕ → 𝓧) × 𝓧 → 𝓧) := measurable_snd
  exact Measurable.ite (m := (Filtration.piLT i).prod m𝓧) (hfst (measurableSet_visitedAll hN i))
    (hf.comp hsnd) measurable_const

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

/-- The probability that one of the events is not visited by the first `n` observations is at most
`∑ k, Q (N k)ᶜ ^ n`, which decays geometrically if `Q` charges all the events. -/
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

/-- **The almost sure rate of bets that start after visits.** Under an alternative `Q` that charges
all the events, when `log f` is `EIntegrable` under `Q`, `(1/n) log M_n` tends almost surely to the
mean of `log f` under `Q`, which may be infinite. -/
theorem ae_tendsto_log_betAfterVisits_div [Finite κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hQ : ∀ k, Q (N k) ≠ 0) (hf : Measurable f)
    (hfQ : EIntegrable (fun x ↦ ENNReal.log (f x)) Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ENNReal.log (betAfterVisits N f n ω) / (n : EReal)) atTop
        (𝓝 (∫ᵉ x, ENNReal.log (f x) ∂Q)) := by
  classical
  filter_upwards [ae_exists_mem_visitedAll hN hQ,
    ae_forall_tendsto_log_prod_add_div_infinitePi hf.aemeasurable hfQ] with ω hω hlim
  -- from the first time `s` at which the events have been visited, the process is a product
  set s := Nat.find hω
  have hs (m : ℕ) : betAfterVisits N f (m + s) ω = ∏ i ∈ Finset.range m, f (ω (s + i)) := by
    rw [add_comm, betAfterVisits_add_of_mem (Nat.find_spec hω),
      betAfterVisits_eq_one fun i ↦ Nat.find_min hω, one_mul]
  exact EReal.tendsto_div_natCast_of_tendsto_add s (by simpa only [hs] using hlim s)

/-- **Bets that start after visits tend to infinity** almost surely under an alternative that
charges all the events, when the mean of `log f` under this alternative is positive. -/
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
  -- the factor is the function equal to `f (ω i)` on `A` and to `1` outside `A`
  have h := setEIntegral_log_eq_eintegral_log_piecewise
    (μ := Measure.infinitePi fun _ : ℕ ↦ Q) (Filtration.le _ i _ hA) fun ω ↦ f (ω i)
  simp only [Set.piecewise, Pi.one_apply] at h
  rw [← h]
  exact setEIntegral_comp_eval_infinitePi (fun _ ↦ Q)
    (ENNReal.measurable_log.comp hf).aemeasurable hA

/-- **The expected logarithm of bets that start after visits**, when the mean of `log f` under the
alternative is not `-∞`: it is the mean of `log f` times the expected number of bets. -/
lemma eintegral_log_betAfterVisits [Countable κ] [IsProbabilityMeasure Q]
    (hN : ∀ k, MeasurableSet (N k)) (hf : Measurable f)
    (hfQ : ∫ᵉ x, ENNReal.log (f x) ∂Q ≠ ⊥) (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (betAfterVisits N f n ω) ∂(Measure.infinitePi fun _ : ℕ ↦ Q) =
      ((∑ i ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ Q).real (visitedAll N i) : ℝ) :
        EReal) * ∫ᵉ x, ENNReal.log (f x) ∂Q := by
  classical
  let p (i : ℕ) : ℝ := (Measure.infinitePi fun _ : ℕ ↦ Q).real (visitedAll N i)
  have hfac (i : ℕ) : ∫ᵉ ω, ENNReal.log (if ω ∈ visitedAll N i then f (ω i) else 1)
      ∂(Measure.infinitePi fun _ : ℕ ↦ Q) = (p i : EReal) * ∫ᵉ x, ENNReal.log (f x) ∂Q := by
    simp only [p, measureReal_def]
    rw [eintegral_log_factor hf (measurableSet_visitedAll hN i),
      EReal.coe_ennreal_toReal (measure_ne_top _ _)]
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
  rw [EReal.coe_finsetSum, EReal.sum_mul_of_nonneg fun i _ ↦ EReal.coe_nonneg.2 (hp i)]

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
  rw [eintegral_log_betAfterVisits hN hf hfQ, Function.comp_apply, EReal.coe_div,
    EReal.mul_div_right, EReal.coe_natCast]

/-- **The price of the visits.** Under an alternative `Q` that charges all the events, when the mean
`L` of `log f` is nonnegative, the expected logarithm at time `n` of the bets is at least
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
