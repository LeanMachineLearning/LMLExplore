/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Data.EReal.Inv
import LMLExplore.Data.EReal.Operations
import LMLExplore.Dynamics.BirkhoffSum.Integrable
import LMLExplore.Dynamics.BirkhoffSum.Pointwise
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Integral.Scheffe
import LMLExplore.Topology.Instances.EReal.Lemmas
import LMLExplore.Analysis.Subadditive
import Mathlib.Dynamics.BirkhoffSum.Integrable
import Mathlib.Dynamics.Ergodic.Function
import Statlib.ForMathlib.EReal

/-!
# Kingman's subadditive ergodic theorem

Let `T` be a map that preserves a measure `μ`, and let `g 1, g 2, …` be functions with values in
`[-∞, ∞]` that are subadditive along the orbits of `T`: `g (m + n) x ≤ g m x + g n (T^m x)` for
almost every `x`, for all `m, n ≥ 1`. If the positive part of `g 1` has a finite integral, then
`g n x / n` converges for almost every `x`, in `[-∞, ∞)`, to an invariant function whose integral is
the infimum over `n ≥ 1` of `(∫ g n) / n`. If `μ` is finite and this infimum is not `-∞`, the
convergence also holds in `L¹`. If `T` is ergodic for a probability measure, the limit is this
infimum.

The integrals are Statlib's extended integrals `∫ᵉ x, g n x ∂μ`, with values in `EReal`, since the
functions `g n` need not be integrable: only the positive part of `g 1` is assumed to have a finite
integral. The functions take the value `-∞` in the applications to the logarithms of norms of
products of matrices. For real functions `g n`, the theorems apply to the coercions
`fun n x ↦ (g n x : EReal)`. For the Birkhoff sums `g n = birkhoffSum T f n` of a function, which
satisfy the subadditivity with equality, the convergence is Birkhoff's theorem
(`MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`).

The almost everywhere statement for a map that need not be ergodic asks that the restriction of `μ`
to the invariant sets be σ-finite (`[SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))]`), as
Birkhoff's theorem in `LMLExplore.Dynamics.BirkhoffSum.Pointwise`. This holds for every finite
measure.

## Main statements

* `MeasureTheory.MeasurePreserving.exists_ae_tendsto_div_of_subadditive`: Kingman's theorem
  [Kin68; Ste89], for a map that preserves the measure and need not be ergodic.
* `MeasureTheory.MeasurePreserving.tendsto_eintegral_div_of_subadditive`: the convergence of the
  `(∫ g n) / n` to their infimum, for a map that preserves the measure, with no condition on the
  measure.
* `MeasureTheory.MeasurePreserving.tendsto_eLpNorm_div_sub_of_subadditive`: the convergence in `L¹`,
  for a finite measure, when the infimum of the `(∫ g n) / n` is not `-∞`.
* `Ergodic.ae_tendsto_div_of_subadditive`: Kingman's theorem for a map ergodic for a probability
  measure, with a constant limit.

## Implementation notes

A subadditive process `g` is the difference of the Birkhoff sums of the positive part of `g 1` and
of a superadditive process `k` with values in `[0, ∞]`. Birkhoff's theorem gives the limit of the
first term, and the superadditive case, which needs no condition on the integrals, that of the
second.

The limit of `k n / n` is the supremum `K` over `n ≥ 1` of `μ⁻[k n | invariants T] / n`, with
Mathlib's conditional Lebesgue expectation. That `K` is at most the limit inferior is Birkhoff's
theorem for each `k m`, summed over the residues modulo `m`. That it is at least the limit superior
is the covering argument of Steele [Ste89]. If `k n x ≥ b n` for infinitely many `n` for the points
`x` of an invariant set `s` of finite measure, then for `c < b` almost every point of `s` starts a
block of some length `l` with `k l x ≥ c l`. Such blocks cover most of the times `0, …, n - 1`, and
integrating over `s` gives `c μ(s) ≤ ⨆ n, (∫ₛ k n) / n ≤ ∫ₛ K`, which is impossible for `c` close to
`b` if `K < b` on `s` and `s` is not null. The integral of `K` comes from Fatou's lemma, and the
convergence in `L¹` from Scheffé's lemma.

The covering argument and the ergodic theorem are adapted from
`EValuesResearch/ForLMLExplore/Dynamics/BirkhoffSum/Subadditive.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which proves the theorem for an ergodic map and
integrable functions.

## References

* [Kin68] J. F. C. Kingman, *The ergodic theory of subadditive stochastic processes*, J. Roy.
  Statist. Soc. Ser. B 30 (1968).
* [Ste89] J. M. Steele, *Kingman's subadditive ergodic theorem*, Ann. Inst. H. Poincaré Probab.
  Statist. 25 (1989).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Two inequalities for superadditive arrays

An array `u i n` stands for `k n (T^i x)`: the value of the process on the block of length `n` that
starts at time `i`. -/

section Array

variable {u : ℕ → ℕ → ℝ≥0∞}

/-- For a superadditive array, the sum of the values of the blocks of length `m` that start at the
times `i, …, i + n - 1` is at most `m` times the value of the block of length `n + 2 m` that starts
at `i`. -/
private lemma sum_range_le_mul_of_superadditive
    (hu : ∀ i, ∀ m ≠ 0, ∀ n ≠ 0, u i m + u (i + m) n ≤ u i (m + n)) {m : ℕ} (hm : m ≠ 0)
    (n i : ℕ) : ∑ j ∈ Finset.range n, u (i + j) m ≤ m * u i (n + 2 * m) := by
  -- The blocks that start at `i + j` and at the later times equal to `i + j` modulo `m`, for
  -- `j < m`, are consecutive.
  have key : ∑ j ∈ Finset.range n, u (i + j) m ≤ ∑ j ∈ Finset.range m, u (i + j) (n + m) := by
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      rcases lt_or_ge n m with hn | hn
      · refine (Finset.sum_le_sum_of_subset (Finset.range_mono hn.le)).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [add_comm n m]
          exact le_self_add.trans (hu _ m hm n hn0)
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [Finset.sum_range_add]
        simp only [← add_assoc]
        refine (add_le_add_right (ih n (by omega) (i + m)) _).trans ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [add_right_comm i m j, add_assoc m n m]
        exact hu (i + j) m hm (n + m) (by omega)
  refine key.trans ((Finset.sum_le_card_nsmul _ _ (u i (n + 2 * m)) fun j hj ↦ ?_).trans_eq
    (by simp))
  have hjm := Finset.mem_range.1 hj
  have hstart : u (i + j) (n + m) ≤ u i (j + (n + m)) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · exact le_add_self.trans (hu i j hj0 _ (by omega))
  have hlen : j + (n + m) + (m - j) = n + 2 * m := by omega
  rw [← hlen]
  exact hstart.trans (le_self_add.trans (hu _ _ (by omega) _ (by omega)))

/-- **Covering.** For a superadditive array such that, at each time `i` with `β i ≠ 1`, a block of
length `l ≤ N` that starts at `i` has a value at least `b l`, such blocks cover all the times but
`N` and those with `β i = 1`. -/
private lemma mul_le_add_mul_of_forall_exists_block
    (hu : ∀ i, ∀ m ≠ 0, ∀ n ≠ 0, u i m + u (i + m) n ≤ u i (m + n)) {b : ℝ≥0∞} {N : ℕ}
    (hN : N ≠ 0) {β : ℕ → ℝ≥0∞} (h : ∀ i, β i = 1 ∨ ∃ l ≠ 0, l ≤ N ∧ b * l ≤ u i l) (n i : ℕ) :
    b * n ≤ u i n + b * (N + ∑ j ∈ Finset.range n, β (i + j)) := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rcases le_or_gt n N with hn | hn
    · calc b * n ≤ b * N := by gcongr
        _ ≤ _ := by rw [mul_add]; exact le_self_add.trans le_add_self
    rcases h i with hi | ⟨l, hl0, hlN, hl⟩
    · obtain ⟨n, rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega⟩
      have h1 := ih n (by omega) (i + 1)
      have h2 : u (i + 1) n ≤ u i (1 + n) := le_add_self.trans (hu i 1 one_ne_zero n (by omega))
      rw [Finset.sum_range_add]
      simp only [Finset.sum_range_one, add_zero, hi, ← add_assoc]
      calc b * (1 + n : ℕ) = b + b * n := by push_cast; ring
        _ ≤ b + (u i (1 + n) + b * (N + ∑ j ∈ Finset.range n, β (i + 1 + j))) := by
          gcongr
          exact h1.trans (by gcongr)
        _ = _ := by ring
    · obtain ⟨n, rfl⟩ : ∃ n', n = l + n' := ⟨n - l, by omega⟩
      have h1 := ih n (by omega) (i + l)
      rw [Finset.sum_range_add]
      simp only [← add_assoc]
      calc b * (l + n : ℕ) = b * l + b * n := by push_cast; ring
        _ ≤ u i l + (u (i + l) n + b * (N + ∑ j ∈ Finset.range n, β (i + l + j))) := by gcongr
        _ ≤ u i (l + n) + b * (N + ∑ j ∈ Finset.range n, β (i + l + j)) := by
          rw [← add_assoc]
          gcongr
          exact hu i l hl0 n (by omega)
        _ ≤ _ := by
          gcongr
          exact le_self_add

end Array

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {T : α → α}

namespace MeasurePreserving

/-! ### Superadditive processes with values in `[0, ∞]` -/

section Superadditive

variable {k : ℕ → α → ℝ≥0∞}

/-- The values of a superadditive process along the orbit of almost every point form a superadditive
array. -/
private lemma ae_superadditive_orbit (hT : MeasurePreserving T μ μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) :
    ∀ᵐ x ∂μ, ∀ i, ∀ m ≠ 0, ∀ n ≠ 0,
      k m (T^[i] x) + k n (T^[i + m] x) ≤ k (m + n) (T^[i] x) := by
  simp only [ae_all_iff]
  intro i m hm n hn
  filter_upwards [(hT.iterate i).quasiMeasurePreserving.ae (hsup m hm n hn)] with x hx
  rwa [← Function.iterate_add_apply, add_comm m i] at hx

/-- The covering argument, integrated: if every point outside `B` starts a block of length `l ≤ N`
on which the process is at least `b l`, then
`b μ(univ) ≤ (∫ k n) / n + b (N μ(univ) / n + μ(B))`. -/
private lemma mul_measure_univ_le_lintegral_div_add (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) {b : ℝ≥0} {N : ℕ}
    (hN : N ≠ 0) {B : Set α} (hBm : NullMeasurableSet B μ)
    (hB : ∀ x ∉ B, ∃ l ≠ 0, l ≤ N ∧ b * l ≤ k l x) {n : ℕ} (hn : n ≠ 0) :
    b * μ univ ≤ (∫⁻ x, k n x ∂μ) / n + b * (N * μ univ / n + μ B) := by
  have hβ (j : ℕ) : NullMeasurableSet (T^[j] ⁻¹' B) μ :=
    hBm.preimage (hT.iterate j).quasiMeasurePreserving
  have hβm (j : ℕ) : AEMeasurable ((T^[j] ⁻¹' B).indicator fun _ ↦ (1 : ℝ≥0∞)) μ :=
    aemeasurable_const.indicator₀ (hβ j)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hnt := ENNReal.natCast_ne_top n
  suffices h : b * n * μ univ ≤ ∫⁻ x, k n x ∂μ + b * (N * μ univ + n * μ B) by
    calc b * μ univ = b * n * μ univ / n := by
          rw [mul_right_comm, ENNReal.mul_div_cancel_right hn0 hnt]
      _ ≤ (∫⁻ x, k n x ∂μ + b * (N * μ univ + n * μ B)) / n := by gcongr
      _ = _ := by
          rw [ENNReal.add_div, mul_div_assoc, ENNReal.add_div]
          rw [mul_comm (n : ℝ≥0∞), ENNReal.mul_div_cancel_right hn0 hnt]
  calc b * n * μ univ = ∫⁻ _, b * n ∂μ := (lintegral_const _).symm
    _ ≤ ∫⁻ x, (k n x +
          b * (N + ∑ j ∈ Finset.range n, (T^[j] ⁻¹' B).indicator (fun _ ↦ 1) x)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hT.ae_superadditive_orbit hsup] with x hx
        have h := mul_le_add_mul_of_forall_exists_block (u := fun i n ↦ k n (T^[i] x)) hx hN
          (β := fun j ↦ (T^[j] ⁻¹' B).indicator (fun _ ↦ 1) x) (b := b) (fun j ↦ ?_) n 0
        · simpa using h
        · by_cases hj : T^[j] x ∈ B
          · exact .inl (indicator_of_mem (mem_preimage.2 hj) _)
          · exact .inr (hB _ hj)
    _ = ∫⁻ x, k n x ∂μ + b * (N * μ univ + ∑ j ∈ Finset.range n, μ (T^[j] ⁻¹' B)) := by
        rw [lintegral_add_left' (hk n hn), lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_add_left measurable_const, lintegral_finsetSum' _ fun j _ ↦ hβm j]
        simp only [lintegral_const, lintegral_indicator_const₀ (hβ _), one_mul]
    _ = _ := by simp [(hT.iterate _).measure_preimage hBm]

/-- For a finite measure, if almost every point starts a block of some length `l` on which the
process is at least `b l`, then `b μ(univ)` is at most the supremum of the `(∫ k n) / n`. -/
private lemma mul_measure_univ_le_iSup [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) {b : ℝ≥0}
    (hb : ∀ᵐ x ∂μ, ∃ l ≠ 0, b * l ≤ k l x) :
    b * μ univ ≤ ⨆ n : ℕ, (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ) := by
  set γ := ⨆ n : ℕ, (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ)
  -- `B N` is the set of the points that start no such block of length at most `N`.
  set B : ℕ → Set α := fun N ↦ {x | ∀ l ≠ 0, l ≤ N → k l x < b * l} with hB
  have hBm (N : ℕ) : NullMeasurableSet (B N) μ := by
    simp only [hB, ofPred_forall]
    exact .iInter fun l ↦ .iInter fun hl ↦ .iInter fun _ ↦
      nullMeasurableSet_lt (hk l hl) aemeasurable_const
  have hBnull : μ (⋂ N, B N) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hb)
    simp only [hB, mem_iInter, mem_ofPred_eq] at hx ⊢
    push Not
    exact fun l hl ↦ hx l l hl le_rfl
  have hBlim : Tendsto (fun N ↦ μ (B N)) atTop (𝓝 0) := by
    rw [← hBnull]
    exact tendsto_measure_iInter_atTop hBm
      (fun M N hMN x hx l hl hlM ↦ hx l hl (hlM.trans hMN)) ⟨0, measure_ne_top μ _⟩
  have hcov (N n : ℕ) :
      b * μ univ ≤ γ + b * ((N + 1 : ℕ) * μ univ / (n + 1 : ℕ) + μ (B (N + 1))) := by
    refine (hT.mul_measure_univ_le_lintegral_div_add hk hsup N.succ_ne_zero (hBm (N + 1))
      (fun x hx ↦ by simpa [hB] using hx) n.succ_ne_zero).trans ?_
    gcongr
    exact le_iSup (fun n : ℕ ↦ (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ)) n
  -- Let `n → ∞`, then `N → ∞`.
  have hle (N : ℕ) : b * μ univ ≤ γ + b * μ (B (N + 1)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (N + 1 : ℕ) * μ univ / (n + 1 : ℕ)) atTop (𝓝 0) := by
      have h := (tendsto_add_atTop_iff_nat 1).2 (ENNReal.Tendsto.const_div
        (a := (N + 1 : ℕ) * μ univ) ENNReal.tendsto_nat_nhds_top (.inr (by finiteness)))
      rwa [ENNReal.div_top] at h
    have h := ENNReal.Tendsto.const_mul (hdiv.add_const (μ (B (N + 1))))
      (.inr (ENNReal.coe_ne_top (r := b)))
    rw [zero_add] at h
    exact ge_of_tendsto' (h.const_add γ) (hcov N)
  have h := ENNReal.Tendsto.const_mul ((tendsto_add_atTop_iff_nat 1).2 hBlim)
    (.inr (ENNReal.coe_ne_top (r := b)))
  simpa using ge_of_tendsto' (h.const_add γ) hle

/-- The limit of `k n / n` for a superadditive process `k`: the supremum over `n ≥ 1` of the
conditional expectations of `k n` given the invariant sets, divided by `n`. -/
private noncomputable def superadditiveLimit (T : α → α) (μ : Measure α) (k : ℕ → α → ℝ≥0∞)
    (x : α) : ℝ≥0∞ :=
  ⨆ n : ℕ, μ⁻[k (n + 1) | MeasurableSpace.invariants T] x / (n + 1 : ℕ)

private lemma le_superadditiveLimit (k : ℕ → α → ℝ≥0∞) (n : ℕ) (x : α) :
    μ⁻[k (n + 1) | MeasurableSpace.invariants T] x / (n + 1 : ℕ) ≤ superadditiveLimit T μ k x :=
  le_iSup (fun n : ℕ ↦ μ⁻[k (n + 1) | MeasurableSpace.invariants T] x / (n + 1 : ℕ)) n

private lemma measurable_superadditiveLimit (k : ℕ → α → ℝ≥0∞) :
    Measurable[MeasurableSpace.invariants T] (superadditiveLimit T μ k) :=
  .iSup fun n ↦ (measurable_condLExp _ μ (k (n + 1))).div_const _

private lemma aemeasurable_superadditiveLimit (k : ℕ → α → ℝ≥0∞) :
    AEMeasurable (superadditiveLimit T μ k) μ :=
  ((measurable_superadditiveLimit k).mono (MeasurableSpace.invariants_le T) le_rfl).aemeasurable

/-- The set of the points where `k n x ≥ b n - C` for some `C` and infinitely many `n` is null
measurable. -/
private lemma nullMeasurableSet_frequently_le (hk : ∀ n ≠ 0, AEMeasurable (k n) μ) (b : ℝ≥0) :
    NullMeasurableSet {x | ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, b * n ≤ k n x + C} μ := by
  have : {x | ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, b * n ≤ k n x + C} =
      ⋃ C : ℕ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N < n), {x | b * n ≤ k n x + C} := by
    ext x
    simp [frequently_atTop']
  rw [this]
  exact .iUnion fun C ↦ .iInter fun N ↦ .iUnion fun n ↦ .iUnion fun hn ↦
    nullMeasurableSet_le aemeasurable_const ((hk n (by omega)).add_const _)

/-- The set of the points where `k n x ≥ b n - C` for some `C` and infinitely many `n` contains, up
to a null set, its preimage under the map. -/
private lemma preimage_frequently_le_ae_le (hT : MeasurePreserving T μ μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) (b : ℝ≥0) :
    T ⁻¹' {x | ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, b * n ≤ k n x + C} ≤ᵐ[μ]
      {x | ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, b * n ≤ k n x + C} := by
  filter_upwards [hT.ae_superadditive_orbit hsup] with x hx ⟨C, hC⟩
  refine ⟨C + ⌈b⌉₊, (tendsto_add_atTop_nat 1).frequently ((hC.and_eventually
    (eventually_ne_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ ?_)⟩
  have h1 : k n (T x) ≤ k (n + 1) x := by
    rw [add_comm n 1]
    exact le_add_self.trans (hx 0 1 one_ne_zero n hn0)
  have h2 : (b : ℝ≥0∞) ≤ ⌈b⌉₊ := by exact_mod_cast Nat.le_ceil b
  calc (b : ℝ≥0∞) * (n + 1 : ℕ) = b * n + b := by push_cast; ring
    _ ≤ k (n + 1) x + C + ⌈b⌉₊ := by
      gcongr
      exact hn.trans (by gcongr)
    _ = _ := by push_cast; ring

variable [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))]

/-- If `k n x ≥ b n - C` for some `C` and infinitely many `n`, for almost every point `x` of an
invariant set `s` of finite measure, then `b μ(s)` is at most the integral over `s` of the limit. -/
private lemma mul_measure_le_setLIntegral (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) {s : Set α}
    (hs : MeasurableSet s) (hTs : T ⁻¹' s = s) (hμs : μ s ≠ ∞) {b : ℝ≥0}
    (hb : ∀ᵐ x ∂μ, x ∈ s → ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, b * n ≤ k n x + C) :
    b * μ s ≤ ∫⁻ x in s, superadditiveLimit T μ k x ∂μ := by
  have hT' := hT.restrict_preimage hs
  rw [hTs] at hT'
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs.lt_top⟩
  refine ENNReal.mul_le_of_forall_lt fun c hc d hd ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  have h := hT'.mul_measure_univ_le_iSup (fun n hn ↦ (hk n hn).restrict)
    (fun m hm n hn ↦ ae_restrict_of_ae (hsup m hm n hn)) (b := c) ?_
  · rw [Measure.restrict_apply_univ] at h
    refine (mul_le_mul_right hd.le _).trans (h.trans (iSup_le fun n ↦ ?_))
    rw [← setLIntegral_condLExp (MeasurableSpace.invariants_le T) μ _
      (MeasurableSpace.measurableSet_invariants.2 ⟨hs, hTs⟩), ← lintegral_div_const _ (by simp)]
    exact lintegral_mono fun x ↦ le_superadditiveLimit k n x
  · filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem hs] with x hx hxs
    obtain ⟨C, hC⟩ := hx hxs
    have hcb : (0 : ℝ) < b - c := sub_pos.2 (by exact_mod_cast hc)
    have hlarge : ∀ᶠ n : ℕ in atTop, (C : ℝ) ≤ (b - c) * n :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hcb).eventually_ge_atTop _
    obtain ⟨n, hn, hn1, hn2⟩ := (hC.and_eventually (hlarge.and (eventually_ne_atTop 0))).exists
    refine ⟨n, hn2, ENNReal.le_of_add_le_add_right (ENNReal.natCast_ne_top C) (hn.trans' ?_)⟩
    have : (c * n + C : ℝ) ≤ b * n := by linarith
    exact_mod_cast this

/-- For almost every point `x`, if the limit is below `b` at `x`, then `k n x` is eventually below
`b n`. -/
private lemma ae_eventually_lt_mul (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) (b : ℝ≥0) :
    ∀ᵐ x ∂μ, superadditiveLimit T μ k x < b → ∀ᶠ n : ℕ in atTop, k n x < b * n := by
  have hle := MeasurableSpace.invariants_le T
  set D : Set α := {x | ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, b * n ≤ k n x + C} with hD
  -- The set `D ∩ {superadditiveLimit < b}` has a null intersection with each of the invariant sets
  -- of finite measure `spanningSets _ i`, which cover the space.
  set S : ℕ → Set α := fun i ↦ superadditiveLimit T μ k ⁻¹' Iio b ∩ spanningSets (μ.trim hle) i
  have hSm (i : ℕ) : MeasurableSet (S i) ∧ T ⁻¹' S i = S i :=
    MeasurableSpace.measurableSet_invariants.1
      ((measurable_superadditiveLimit k measurableSet_Iio).inter (measurableSet_spanningSets _ i))
  have hnull (i : ℕ) : μ (D ∩ S i) = 0 := by
    have hfin : μ (D ∩ S i) ≠ ∞ :=
      measure_ne_top_of_subset (inter_subset_right.trans inter_subset_right)
        (measure_spanningSets_trim_lt_top hle μ i).ne
    have hm : NullMeasurableSet (D ∩ S i) μ :=
      (nullMeasurableSet_frequently_le hk b).inter (hSm i).1.nullMeasurableSet
    have hinv : T ⁻¹' (D ∩ S i) =ᵐ[μ] D ∩ S i := by
      refine ae_eq_of_ae_subset_of_measure_ge ?_ (hT.measure_preimage hm).ge
        (hm.preimage hT.quasiMeasurePreserving) hfin
      rw [preimage_inter, (hSm i).2]
      exact (hT.preimage_frequently_le_ae_le hsup b).inter .rfl
    obtain ⟨t, htm, hts, hTt⟩ :=
      hT.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae hT.measurable hm hinv
    rw [← measure_congr hts] at hfin ⊢
    by_contra h0
    -- On the invariant set `t`, of finite positive measure, the limit is below `b`, and its
    -- integral is at least `b μ(t)`.
    have hlt : ∀ᵐ x ∂μ, x ∈ t → superadditiveLimit T μ k x < b :=
      hts.mem_iff.mono fun x hx hxt ↦ (hx.1 hxt).2.1
    have hbt : ∫⁻ x in t, superadditiveLimit T μ k x ∂μ ≤ b * μ t :=
      (setLIntegral_mono_ae' htm (hlt.mono fun x hx hxt ↦ (hx hxt).le)).trans_eq
        (setLIntegral_const _ _)
    have h := setLIntegral_strict_mono htm h0 measurable_const
      (ne_top_of_le_ne_top (by finiteness) hbt) hlt
    rw [setLIntegral_const] at h
    exact h.not_ge (hT.mul_measure_le_setLIntegral hk hsup htm hTt hfin
      (hts.mem_iff.mono fun x hx hxt ↦ (hx.1 hxt).1))
  rw [← measure_iUnion_null_iff, ← inter_iUnion, ← inter_iUnion, iUnion_spanningSets] at hnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxb
  have hxD : x ∉ D := fun h ↦ hx ⟨h, hxb, mem_univ x⟩
  simp only [hD, mem_ofPred_eq, not_exists, not_frequently, not_le] at hxD
  simpa using hxD 0

/-- For `m ≠ 0`, the conditional expectation of `k m` given the invariant sets, divided by `m`, is
almost everywhere at most the limit inferior of `k n / n`. -/
private lemma ae_condLExp_div_le_liminf (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) {m : ℕ}
    (hm : m ≠ 0) :
    ∀ᵐ x ∂μ, μ⁻[k m | MeasurableSpace.invariants T] x / m ≤
      liminf (fun n : ℕ ↦ k n x / n) atTop := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / (n + 2 * m : ℕ)) atTop (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal (tendsto_natCast_div_add_atTop ((2 * m : ℕ) : ℝ))
    rw [ENNReal.ofReal_one] at h
    refine h.congr fun n ↦ ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    norm_cast
  filter_upwards [hT.ae_superadditive_orbit hsup, hT.ae_tendsto_birkhoffAverage_condLExp (hk m hm)]
    with x hx1 hx2
  have h := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul hratio (.inl one_ne_zero) hx2
    (.inr ENNReal.one_ne_top)) (b := (m : ℝ≥0∞)) (.inr (by exact_mod_cast hm))
  rw [one_mul] at h
  rw [← liminf_nat_add _ (2 * m), ← h.liminf_eq]
  refine liminf_le_liminf ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  -- The sum of `k m` over the first `n` points of the orbit is at most `m * k (n + 2 * m) x`.
  have hsum := sum_range_le_mul_of_superadditive (u := fun i n ↦ k n (T^[i] x)) hx1 hm n 0
  simp only [zero_add, Function.iterate_zero, id_eq] at hsum
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  calc (n : ℝ≥0∞) / (n + 2 * m : ℕ) * birkhoffAverage ℝ≥0 T (k m) n x / m
      = (n * (n : ℝ≥0∞)⁻¹) * ((∑ i ∈ Finset.range n, k m (T^[i] x)) / m) /
          (n + 2 * m : ℕ) := by
        rw [birkhoffAverage, ENNReal.smul_def, ENNReal.coe_inv (by exact_mod_cast hn)]
        simp only [birkhoffSum, smul_eq_mul, ENNReal.coe_natCast, div_eq_mul_inv]
        ring
    _ = (∑ i ∈ Finset.range n, k m (T^[i] x)) / m / (n + 2 * m : ℕ) := by
        rw [ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]
    _ ≤ k (n + 2 * m) x / (n + 2 * m : ℕ) := by
        gcongr
        exact ENNReal.div_le_of_le_mul' hsum

/-- Kingman's theorem for a superadditive process with values in `[0, ∞]`. -/
private lemma ae_tendsto_div_of_superadditive (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ k n x / n) atTop (𝓝 (superadditiveLimit T μ k x)) := by
  filter_upwards [ae_all_iff.2 fun q : ℚ ↦ hT.ae_eventually_lt_mul hk hsup (q : ℝ).toNNReal,
    ae_all_iff.2 fun n : ℕ ↦ hT.ae_condLExp_div_le_liminf hk hsup n.succ_ne_zero] with x hx1 hx2
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨n, hn⟩ := lt_iSup_iff.1 hc
    exact eventually_lt_of_lt_liminf (hn.trans_le (hx2 n))
  · obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
    filter_upwards [hx1 q hq1] with n hn
    exact (ENNReal.div_le_of_le_mul hn.le).trans_lt hq2

/-- The integral of the limit is at most the limit inferior of the `(∫ k n) / n`. -/
private lemma lintegral_superadditiveLimit_le_liminf (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) :
    ∫⁻ x, superadditiveLimit T μ k x ∂μ ≤
      liminf (fun n : ℕ ↦ (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ)) atTop := by
  have hn (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  simp only [← lintegral_div_const _ (hn _)]
  refine (lintegral_congr_ae ?_).trans_le
    (lintegral_liminf_le' fun n ↦ (hk _ n.succ_ne_zero).div_const _)
  filter_upwards [hT.ae_tendsto_div_of_superadditive hk hsup] with x hx
  exact ((tendsto_add_atTop_iff_nat 1).2 hx).liminf_eq.symm

/-- For all `n ≥ 1`, `(∫ k n) / n` is at most the integral of the limit. -/
private lemma lintegral_div_le_lintegral_superadditiveLimit (k : ℕ → α → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ) ≤ ∫⁻ x, superadditiveLimit T μ k x ∂μ := by
  rw [← lintegral_condLExp (MeasurableSpace.invariants_le T) μ, ← lintegral_div_const _ (by simp)]
  exact lintegral_mono fun x ↦ le_superadditiveLimit k n x

/-- The integral of the limit is the supremum over `n ≥ 1` of `(∫ k n) / n`. -/
private lemma lintegral_superadditiveLimit (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) :
    ∫⁻ x, superadditiveLimit T μ k x ∂μ = ⨆ n : ℕ, (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ) :=
  le_antisymm ((hT.lintegral_superadditiveLimit_le_liminf hk hsup).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦
      le_iSup (fun n : ℕ ↦ (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ)) n)))
    (iSup_le (lintegral_div_le_lintegral_superadditiveLimit k))

/-- If the integral of the limit is finite, so are the integrals of the `k n / n`. -/
private lemma lintegral_div_natCast_succ_ne_top
    (hfin : ∫⁻ x, superadditiveLimit T μ k x ∂μ ≠ ∞) (n : ℕ) :
    ∫⁻ x, k (n + 1) x / (n + 1 : ℕ) ∂μ ≠ ∞ := by
  rw [lintegral_div_const _ (by simp)]
  exact ne_top_of_le_ne_top hfin (lintegral_div_le_lintegral_superadditiveLimit k n)

/-- If the integral of the limit is finite, the convergence of `k n / n` holds in `L¹`. -/
private lemma tendsto_eLpNorm_div_sub_superadditiveLimit (hT : MeasurePreserving T μ μ)
    (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x)
    (hfin : ∫⁻ x, superadditiveLimit T μ k x ∂μ ≠ ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ (k (n + 1) x / (n + 1 : ℕ)).toReal -
      (superadditiveLimit T μ k x).toReal) 1 μ) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_toReal_sub_toReal_of_tendsto_lintegral
    (fun n ↦ (hk _ n.succ_ne_zero).div_const _) (aemeasurable_superadditiveLimit k) hfin ?_ ?_
  · filter_upwards [hT.ae_tendsto_div_of_superadditive hk hsup] with x hx
    exact (tendsto_add_atTop_iff_nat 1).2 hx
  · simp only [lintegral_div_const _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
    exact tendsto_of_le_liminf_of_limsup_le (hT.lintegral_superadditiveLimit_le_liminf hk hsup)
      (limsup_le_of_le (by isBoundedDefault)
        (.of_forall (lintegral_div_le_lintegral_superadditiveLimit k)))

end Superadditive

/-! ### Subadditive processes -/

section Subadditive

variable {g : ℕ → α → EReal}

/-- A subadditive process whose first function has a positive part of finite integral is almost
everywhere the difference of the Birkhoff sums of an integrable function and of a superadditive
process with values in `[0, ∞]`. -/
private lemma exists_superadditive_of_subadditive (hT : MeasurePreserving T μ μ)
    (hg : ∀ n ≠ 0, AEMeasurable (g n) μ) (hg1 : ∫⁻ x, (g 1 x).toENNReal ∂μ ≠ ∞)
    (hsub : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (T^[m] x)) :
    ∃ (f : α → ℝ) (k : ℕ → α → ℝ≥0∞), Integrable f μ ∧ (∀ n ≠ 0, AEMeasurable (k n) μ) ∧
      (∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x) ∧
      ∀ᵐ x ∂μ, ∀ n ≠ 0, g n x = (birkhoffSum T f n x : ℝ) - (k n x : EReal) := by
  set f : α → ℝ := fun x ↦ (g 1 x).toENNReal.toReal with hf
  have hfm : AEMeasurable (fun x ↦ (g 1 x).toENNReal) μ := (hg 1 one_ne_zero).ereal_toENNReal
  have hfi : Integrable f μ := integrable_toReal_of_lintegral_ne_top hfm hg1
  -- The process is below the Birkhoff sums of the positive part of its first function.
  have hle1 : ∀ᵐ x ∂μ, g 1 x ≤ (f x : ℝ) := by
    filter_upwards [ae_lt_top' hfm hg1] with x hx
    rw [hf, EReal.coe_ennreal_toReal hx.ne, EReal.coe_toENNReal_eq_max]
    exact le_max_right _ _
  have hle : ∀ᵐ x ∂μ, ∀ n ≠ 0, g n x ≤ (birkhoffSum T f n x : ℝ) := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hT.iterate i).quasiMeasurePreserving.ae hle1,
      ae_all_iff.2 fun n : ℕ ↦ hsub (n + 1) n.succ_ne_zero 1 one_ne_zero] with x hx1 hx2 n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    induction n with
    | zero => simpa using hx1 0
    | succ n ih =>
      rw [Nat.succ_eq_add_one, birkhoffSum_succ_apply, EReal.coe_add]
      exact (hx2 n).trans (add_le_add (ih n.succ_ne_zero) (hx1 _))
  have hk : ∀ᵐ x ∂μ, ∀ n ≠ 0, (((birkhoffSum T f n x : ℝ) - g n x).toENNReal : EReal) =
      (birkhoffSum T f n x : ℝ) - g n x := by
    filter_upwards [hle] with x hx n hn
    exact EReal.coe_toENNReal ((EReal.sub_nonneg (.inl (EReal.coe_ne_top _))
      (.inl (EReal.coe_ne_bot _))).2 (hx n hn))
  refine ⟨f, fun n x ↦ ((birkhoffSum T f n x : ℝ) - g n x).toENNReal, hfi, fun n hn ↦ ?_,
    fun m hm n hn ↦ ?_, ?_⟩
  · have hS := (integrable_birkhoffSum (n := n) hT hfi).aemeasurable
    exact (hS.coe_real_ereal.sub (hg n hn)).ereal_toENNReal
  · filter_upwards [hk, (hT.iterate m).quasiMeasurePreserving.ae hk, hsub m hm n hn, hle,
      (hT.iterate m).quasiMeasurePreserving.ae hle] with x hx1 hx2 hx3 hx4 hx5
    have hgm : g m x ≠ ⊤ := ((hx4 m hm).trans_lt (EReal.coe_lt_top _)).ne
    have hgn : g n (T^[m] x) ≠ ⊤ := ((hx5 n hn).trans_lt (EReal.coe_lt_top _)).ne
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add, hx1 m hm, hx2 n hn]
    rw [hx1 (m + n) (by omega), ← EReal.add_sub_add_comm (.inr hgn) (.inl hgm), ← EReal.coe_add,
      ← birkhoffSum_add_right_apply]
    exact EReal.sub_le_sub le_rfl hx3
  · filter_upwards [hk] with x hx n hn
    rw [hx n hn, sub_eq_add_neg _ (g n x), EReal.sub_add_cancel_left, neg_neg]

/-- Division by `n` of the difference of a Birkhoff sum of length `n` and of an element of
`[0, ∞]`. -/
private lemma birkhoffSum_sub_div_natCast (f : α → ℝ) (x : α) (a : ℝ≥0∞) {n : ℕ} (hn : n ≠ 0) :
    ((birkhoffSum T f n x : ℝ) - (a : EReal)) / n =
      (birkhoffAverage ℝ T f n x : ℝ) - ((a / n : ℝ≥0∞) : EReal) := by
  rw [EReal.sub_div_of_nonneg_right (Nat.cast_nonneg' n),
    EReal.coe_ennreal_div (by exact_mod_cast hn), birkhoffAverage, smul_eq_mul]
  rw [inv_mul_eq_div, EReal.coe_div]
  simp

/-- The mean of `g n` divided by `n`, for the difference `g` of the Birkhoff sums of an integrable
function `f` and of functions `k n` with values in `[0, ∞]`. -/
private lemma eintegral_div_eq (hT : MeasurePreserving T μ μ) {f : α → ℝ} {k : ℕ → α → ℝ≥0∞}
    (hf : Integrable f μ) (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hgk : ∀ᵐ x ∂μ, ∀ n ≠ 0, g n x = (birkhoffSum T f n x : ℝ) - (k n x : EReal)) {n : ℕ}
    (hn : n ≠ 0) :
    (∫ᵉ x, g n x ∂μ) / n = (∫ x, f x ∂μ : ℝ) - (((∫⁻ x, k n x ∂μ) / n : ℝ≥0∞) : EReal) := by
  have hint : ∫ᵉ x, g n x ∂μ = (n * ∫ x, f x ∂μ : ℝ) - ((∫⁻ x, k n x ∂μ : ℝ≥0∞) : EReal) := by
    rw [eintegral_congr_ae (hgk.mono fun x hx ↦ hx _ hn),
      eintegral_coe_sub_coe_ennreal (integrable_birkhoffSum hT hf) (hk _ hn),
      hT.integral_birkhoffSum hf, nsmul_eq_mul]
  rw [hint, EReal.sub_div_of_nonneg_right (Nat.cast_nonneg' _),
    EReal.coe_ennreal_div (by exact_mod_cast hn)]
  rw [← EReal.coe_natCast, ← EReal.coe_div]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  simp

/-- The infimum of the `(∫ g n) / n` for the difference `g` of the Birkhoff sums of an integrable
function `f` and of functions `k n` with values in `[0, ∞]`. -/
private lemma iInf_eintegral_div_eq (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    {k : ℕ → α → ℝ≥0∞} (hf : Integrable f μ) (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hgk : ∀ᵐ x ∂μ, ∀ n ≠ 0, g n x = (birkhoffSum T f n x : ℝ) - (k n x : EReal)) :
    ⨅ n : ℕ, (∫ᵉ x, g (n + 1) x ∂μ) / ((n + 1 : ℕ) : EReal) =
      (∫ x, f x ∂μ : ℝ) - ((⨆ n : ℕ, (∫⁻ x, k (n + 1) x ∂μ) / (n + 1 : ℕ) : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_iSup, EReal.coe_sub_iSup]
  exact iInf_congr fun n ↦ hT.eintegral_div_eq hf hk hgk n.succ_ne_zero

/-- **The convergence of the means in Kingman's theorem.** Let `T` preserve a measure `μ`, with no
condition of finiteness, and let `g n`, `n ≥ 1`, be almost everywhere measurable functions with
values in `[-∞, ∞]` such that the positive part of `g 1` has a finite integral and, for all
`m, n ≥ 1`, `g (m + n) x ≤ g m x + g n (T^m x)` for almost every `x`. Then `(∫ g n) / n` converges
to its infimum over `n ≥ 1`. -/
theorem tendsto_eintegral_div_of_subadditive (hT : MeasurePreserving T μ μ)
    (hg : ∀ n ≠ 0, AEMeasurable (g n) μ) (hg1 : ∫⁻ x, (g 1 x).toENNReal ∂μ ≠ ∞)
    (hsub : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (T^[m] x)) :
    Tendsto (fun n : ℕ ↦ (∫ᵉ x, g n x ∂μ) / n) atTop
      (𝓝 (⨅ n : ℕ, (∫ᵉ x, g (n + 1) x ∂μ) / ((n + 1 : ℕ) : EReal))) := by
  obtain ⟨f, k, hf, hk, hsup, hgk⟩ := hT.exists_superadditive_of_subadditive hg hg1 hsub
  have h_add (m : ℕ) (hm : m ≠ 0) (n : ℕ) (hn : n ≠ 0) :
      ∫⁻ x, k m x ∂μ + ∫⁻ x, k n x ∂μ ≤ ∫⁻ x, k (m + n) x ∂μ := by
    rw [← (hT.iterate m).lintegral_comp' (hk n hn), ← lintegral_add_left' (hk m hm)]
    exact lintegral_mono_ae (hsup m hm n hn)
  have h := EReal.Tendsto.add tendsto_const_nhds
    (EReal.tendsto_coe_ennreal.2 (ENNReal.tendsto_div_iSup_of_superadditive h_add)).neg
    (.inl (EReal.coe_ne_top (∫ x, f x ∂μ))) (.inl (EReal.coe_ne_bot _))
  rw [hT.iInf_eintegral_div_eq hf hk hgk, sub_eq_add_neg]
  exact h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
    ((hT.eintegral_div_eq hf hk hgk hn).trans (sub_eq_add_neg _ _)).symm)

section SigmaFinite

variable [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))]

/-- The limit of `g n / n` for the difference `g` of the Birkhoff sums of an integrable function `f`
and of a superadditive process with values in `[0, ∞]`. -/
private lemma ae_tendsto_div_condExp_sub (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    {k : ℕ → α → ℝ≥0∞} (hf : Integrable f μ) (hk : ∀ n ≠ 0, AEMeasurable (k n) μ)
    (hsup : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, k m x + k n (T^[m] x) ≤ k (m + n) x)
    (hgk : ∀ᵐ x ∂μ, ∀ n ≠ 0, g n x = (birkhoffSum T f n x : ℝ) - (k n x : EReal)) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop
      (𝓝 ((μ[f | MeasurableSpace.invariants T] x : EReal) - superadditiveLimit T μ k x)) := by
  filter_upwards [hgk, hT.ae_tendsto_birkhoffAverage_condExp hf,
    hT.ae_tendsto_div_of_superadditive hk hsup] with x hx1 hx2 hx3
  have h := EReal.Tendsto.add (EReal.tendsto_coe.2 hx2) (EReal.tendsto_coe_ennreal.2 hx3).neg
    (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  rw [← sub_eq_add_neg, ← birkhoffSum_sub_div_natCast f x _ hn, ← hx1 n hn]

/-- **Kingman's subadditive ergodic theorem** [Kin68; Ste89]. Let `T` preserve a measure `μ` whose
restriction to the invariant sets is σ-finite, in particular a finite measure, and let `g n`,
`n ≥ 1`, be almost everywhere measurable functions with values in `[-∞, ∞]` such that the positive
part of `g 1` has a finite integral and, for all `m, n ≥ 1`, `g (m + n) x ≤ g m x + g n (T^m x)` for
almost every `x`. Then `g n / n` converges almost everywhere to a function `L` with values in
`[-∞, ∞)`, measurable for the σ-algebra of the invariant sets, whose integral is the infimum over
`n ≥ 1` of `(∫ g n) / n`. This infimum may be `-∞`. -/
theorem exists_ae_tendsto_div_of_subadditive (hT : MeasurePreserving T μ μ)
    (hg : ∀ n ≠ 0, AEMeasurable (g n) μ) (hg1 : ∫⁻ x, (g 1 x).toENNReal ∂μ ≠ ∞)
    (hsub : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (T^[m] x)) :
    ∃ L : α → EReal, Measurable[MeasurableSpace.invariants T] L ∧ (∀ x, L x < ⊤) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop (𝓝 (L x))) ∧
      ∫ᵉ x, L x ∂μ = ⨅ n : ℕ, (∫ᵉ x, g (n + 1) x ∂μ) / ((n + 1 : ℕ) : EReal) := by
  obtain ⟨f, k, hf, hk, hsup, hgk⟩ := hT.exists_superadditive_of_subadditive hg hg1 hsub
  refine ⟨fun x ↦ (μ[f | MeasurableSpace.invariants T] x : EReal) - superadditiveLimit T μ k x,
    stronglyMeasurable_condExp.measurable.coe_real_ereal.sub
      (measurable_superadditiveLimit k).coe_ereal_ennreal, fun x ↦ ?_,
    hT.ae_tendsto_div_condExp_sub hf hk hsup hgk, ?_⟩
  · exact (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans_lt (by simp)
  · rw [hT.iInf_eintegral_div_eq hf hk hgk, ← hT.lintegral_superadditiveLimit hk hsup,
      ← integral_condExp (MeasurableSpace.invariants_le T)]
    exact eintegral_coe_sub_coe_ennreal integrable_condExp (aemeasurable_superadditiveLimit k)

end SigmaFinite

/-- **The convergence in `L¹` in Kingman's theorem** [Kin68; Ste89]. For a finite measure, under the
hypotheses of `exists_ae_tendsto_div_of_subadditive`, if the infimum over `n ≥ 1` of `(∫ g n) / n`
is not `-∞`, then the real values of `g n / n` converge in `L¹` to those of the almost everywhere
limit `L` of `g n / n`. -/
theorem tendsto_eLpNorm_div_sub_of_subadditive [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : ∀ n ≠ 0, AEMeasurable (g n) μ) (hg1 : ∫⁻ x, (g 1 x).toENNReal ∂μ ≠ ∞)
    (hsub : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (T^[m] x))
    (hbot : ⨅ n : ℕ, (∫ᵉ x, g (n + 1) x ∂μ) / ((n + 1 : ℕ) : EReal) ≠ ⊥) {L : α → EReal}
    (hL : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop (𝓝 (L x))) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ (g n x / n).toReal - (L x).toReal) 1 μ) atTop (𝓝 0) := by
  obtain ⟨f, k, hf, hk, hsup, hgk⟩ := hT.exists_superadditive_of_subadditive hg hg1 hsub
  have hfin : ∫⁻ x, superadditiveLimit T μ k x ∂μ ≠ ∞ := by
    intro h
    rw [hT.iInf_eintegral_div_eq hf hk hgk, ← hT.lintegral_superadditiveLimit hk hsup, h] at hbot
    simp at hbot
  have hkfin : ∀ᵐ x ∂μ, ∀ n : ℕ, k (n + 1) x / (n + 1 : ℕ) < ∞ := ae_all_iff.2 fun n ↦
    ae_lt_top' ((hk _ n.succ_ne_zero).div_const _)
      (lintegral_div_natCast_succ_ne_top hfin n)
  have hbirk := hT.tendsto_eLpNorm_birkhoffAverage_sub_condExp le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hf)
  have h := ((tendsto_add_atTop_iff_nat 1).2 hbirk).add
    (hT.tendsto_eLpNorm_div_sub_superadditiveLimit hk hsup hfin)
  rw [add_zero] at h
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun n ↦ zero_le) fun n ↦ ?_)
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_sub_le le_rfl)
  filter_upwards [hgk, hkfin, ae_lt_top' (aemeasurable_superadditiveLimit k) hfin, hL,
    hT.ae_tendsto_div_condExp_sub hf hk hsup hgk] with x hx1 hx2 hx3 hx4 hx5
  rw [tendsto_nhds_unique hx4 hx5, hx1 _ n.succ_ne_zero,
    birkhoffSum_sub_div_natCast f x _ n.succ_ne_zero,
    EReal.toReal_sub (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (by simpa using (hx2 n).ne)
      (by simp)]
  rw [EReal.toReal_sub (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (by simpa using hx3.ne) (by simp)]
  simp only [EReal.toReal_coe, EReal.toReal_coe_ennreal, Pi.sub_apply]
  ring

end Subadditive

end MeasurePreserving

end MeasureTheory

/-! ### Ergodic maps -/

namespace Ergodic

open MeasureTheory

/-- **Kingman's subadditive ergodic theorem for an ergodic map** [Kin68; Ste89]. Let `T` be ergodic
for a probability measure `μ`, and let `g n`, `n ≥ 1`, be almost everywhere measurable functions
with values in `[-∞, ∞]` such that the positive part of `g 1` has a finite integral and, for all
`m, n ≥ 1`, `g (m + n) x ≤ g m x + g n (T^m x)` for almost every `x`. Then `g n / n` converges
almost everywhere to the infimum over `n ≥ 1` of `(∫ g n) / n`, a constant of `[-∞, ∞)`. -/
theorem ae_tendsto_div_of_subadditive {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsProbabilityMeasure μ] {T : α → α} (hT : Ergodic T μ) {g : ℕ → α → EReal}
    (hg : ∀ n ≠ 0, AEMeasurable (g n) μ) (hg1 : ∫⁻ x, (g 1 x).toENNReal ∂μ ≠ ∞)
    (hsub : ∀ m ≠ 0, ∀ n ≠ 0, ∀ᵐ x ∂μ, g (m + n) x ≤ g m x + g n (T^[m] x)) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x / n) atTop
      (𝓝 (⨅ n : ℕ, (∫ᵉ y, g (n + 1) y ∂μ) / ((n + 1 : ℕ) : EReal))) := by
  obtain ⟨L, hLm, -, hL, hint⟩ :=
    hT.toMeasurePreserving.exists_ae_tendsto_div_of_subadditive hg hg1 hsub
  obtain ⟨c, hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (hLm.mono (MeasurableSpace.invariants_le T) le_rfl)
    (MeasurableSpace.comp_eq_of_measurable_invariants hLm)
  have hcL : ∫ᵉ x, L x ∂μ = c := by
    rw [eintegral_congr_ae hc]
    simp
  filter_upwards [hL, hc] with x hx hxc
  rwa [hxc, Function.const_apply, ← hcL, hint] at hx

end Ergodic
