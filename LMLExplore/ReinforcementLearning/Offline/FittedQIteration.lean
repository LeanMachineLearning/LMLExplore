/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.ValueIteration.Approximate
public import Mathlib.Probability.HasLaw
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.Moments.LeastSquares
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Fitted Q-iteration

In offline reinforcement learning, the learner does not interact with the MDP `M`: it receives a
dataset of `n` independent transitions `((s, a), r, s')`, with `(s, a)` drawn from a law `ν`, the
reward `r` from `M.R (s, a)` and the next state `s'` from `M.P (s, a)`. *Fitted Q-iteration* is
approximate value iteration in a finite class of functions `f i : 𝓢 × 𝓐 → ℝ`: the next iterate is a
least-squares fit, over the class, of the targets `r + γ ⨆ a', g (s', a')` for the current iterate
`g`. The output is a policy greedy for the last iterate.

The target has conditional mean `T g (s, a)`, for the optimality operator
`T g = r + γ P (s ↦ ⨆ a, g (s, a))` on action values. By the fast rate of least squares over a
finite class, all the fits therefore have small errors in `L²(ν)` with high probability, up to the
approximation error of the class, its inherent Bellman error
`ε_approx = M.inherentBellmanError γ ν f`. The error propagation of approximate value iteration
turns these errors into the suboptimality of the output, at the cost of the concentrability
coefficient `C_conc = M.concentrability μ ν`. For rewards in `[0, 1]`, functions `f i` with values
in `[0, 1 / (1 - γ)]` and a first iterate at most `b`, with probability at least `1 - δ`, for all
`K` at once, the policy greedy for the iterate `K` is suboptimal from `μ` by at most
`(√(120 C_conc log (|ι| ^ 2 / δ) / ((1 - γ) ^ 2 n)) + √(12 C_conc ε_approx)) / (1 - γ) ^ 2
  + γ ^ K (1 / (1 - γ) + b) / (1 - γ)`.

## Main definitions

* `LMLExplore.ReinforcementLearning.fittedQLoss γ D g h`: the squared loss of `h` on the dataset `D`
  for the targets built from `g`.
* `LMLExplore.ReinforcementLearning.IsFittedQIteration γ D f k`: the indices `k 0, k 1, …` are a run
  of fitted Q-iteration in the class `f` on the dataset `D`.

## Main statements

* `LMLExplore.ReinforcementLearning.exists_isFittedQIteration`: for a finite class, there is a run
  from every initial index.
* `LMLExplore.ReinforcementLearning.measureReal_exists_lt_integral_optValue_sub_integral_value_le`:
  the guarantee of fitted Q-iteration, a variant of [AJKS, Theorem 4.3].

## Implementation notes

The guarantee is stated for every run, whatever the choice among several least-squares fits. The
union bound is over the target functions `f j` of the class, for the event that *some* fit for the
target `f j` has a large error, and not over the iterations. This is why it holds for all `K` at
once, with `log (|ι| ^ 2 / δ)` where a union bound over `K` iterations gives `log (|ι| ^ 2 K / δ)`.

The term `γ ^ K (1 / (1 - γ) + b) / (1 - γ)` is `γ ^ K / (1 - γ) ^ 2` when the first iterate is `0`,
and at most twice that in general, as `b = 1 / (1 - γ)` is a bound for every function of the class.

The concentrability coefficient bounds the laws of single rounds [CJ19, Assumption 1]; see
`LMLExplore.MarkovDecisionProcess.Concentrability`.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Assumptions 4.1–4.2, Theorem 4.3.
* [CJ19] J. Chen and N. Jiang, *Information-theoretic considerations in batch reinforcement
  learning*, ICML 2019, arXiv:1905.00360v1, Assumption 1.
-/

public section

open MeasureTheory ProbabilityTheory Learning Set Finset LMLExplore
open scoped NNReal ENNReal

namespace LMLExplore.ReinforcementLearning

variable {𝓢 𝓐 ι τ : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}

/-! ### The algorithm -/

section Algorithm

variable [Fintype τ] {γ : ℝ≥0} {f : ι → 𝓢 × 𝓐 → ℝ} {D : τ → (𝓢 × 𝓐) × ℝ × 𝓢} {k : ℕ → ι}

/-- The squared loss on the dataset `D` of transitions `((s, a), r, s')` of the function `h`, for
the targets `r + γ ⨆ a', g (s', a')` built from the function `g`:
`∑ t, (h (s, a) - (r + γ ⨆ a', g (s', a'))) ^ 2`. -/
noncomputable def fittedQLoss (γ : ℝ≥0) (D : τ → (𝓢 × 𝓐) × ℝ × 𝓢) (g h : 𝓢 × 𝓐 → ℝ) : ℝ :=
  ∑ t, (h (D t).1 - ((D t).2.1 + γ * ⨆ a, g ((D t).2.2, a))) ^ 2

lemma fittedQLoss_def (γ : ℝ≥0) (D : τ → (𝓢 × 𝓐) × ℝ × 𝓢) (g h : 𝓢 × 𝓐 → ℝ) :
    fittedQLoss γ D g h = ∑ t, (h (D t).1 - ((D t).2.1 + γ * ⨆ a, g ((D t).2.2, a))) ^ 2 :=
  (rfl)

/-- The indices `k 0, k 1, …` are a run of **fitted Q-iteration** in the class of functions `f i` on
the dataset `D`: each iterate `f (k (m + 1))` is a least-squares fit, over the class, of the targets
built from the previous iterate `f (k m)`. The first iterate is arbitrary. -/
def IsFittedQIteration (γ : ℝ≥0) (D : τ → (𝓢 × 𝓐) × ℝ × 𝓢) (f : ι → 𝓢 × 𝓐 → ℝ) (k : ℕ → ι) :
    Prop :=
  ∀ m i, fittedQLoss γ D (f (k m)) (f (k (m + 1))) ≤ fittedQLoss γ D (f (k m)) (f i)

lemma isFittedQIteration_iff :
    IsFittedQIteration γ D f k ↔
      ∀ m i, fittedQLoss γ D (f (k m)) (f (k (m + 1))) ≤ fittedQLoss γ D (f (k m)) (f i) :=
  Iff.rfl

variable (γ D f) in
/-- For a finite class, there is a run of fitted Q-iteration from every initial index. -/
theorem exists_isFittedQIteration [Finite ι] (i₀ : ι) :
    ∃ k, k 0 = i₀ ∧ IsFittedQIteration γ D f k := by
  have : Nonempty ι := ⟨i₀⟩
  choose F hF using fun j ↦ Finite.exists_min fun i ↦ fittedQLoss γ D (f j) (f i)
  refine ⟨fun m ↦ F^[m] i₀, rfl, isFittedQIteration_iff.2 fun m i ↦ ?_⟩
  rw [Function.iterate_succ_apply']
  exact hF _ i

end Algorithm

/-! ### The guarantee -/

section Guarantee

variable [Fintype ι] [Fintype τ] [Finite 𝓐] [Nonempty 𝓐] {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0}
  {ν : Measure (𝓢 × 𝓐)} [IsProbabilityMeasure ν] {f : ι → 𝓢 × 𝓐 → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {D : τ → Ω → (𝓢 × 𝓐) × ℝ × 𝓢} {δ : ℝ}

omit [Finite 𝓐] [Nonempty 𝓐] [IsProbabilityMeasure ν] in
/-- For a transition `Z = ((s, a), r, s')` with law `ν ⊗ₘ (R × P)` and rewards in `[0, 1]`, and `v`
with values in `[0, 1 / (1 - γ)]`, the target `r + γ v(s')` lies in `[0, 1 / (1 - γ)]`. -/
private lemma ae_add_mul_mem_Icc {Z : Ω → (𝓢 × 𝓐) × ℝ × 𝓢} [SFinite ν] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), x ∈ Set.Icc 0 1) (hZ : HasLaw Z (ν ⊗ₘ (M.R ×ₖ M.P)) P)
    {v : 𝓢 → ℝ} (hv : Measurable v) (hvB : ∀ s, v s ∈ Set.Icc 0 (1 / (1 - γ : ℝ))) :
    ∀ᵐ ω ∂P, (Z ω).2.1 + γ * v (Z ω).2.2 ∈ Set.Icc 0 (1 / (1 - γ : ℝ)) := by
  have h1γ : (0 : ℝ) < 1 - γ := MDP.one_sub_coe_pos hγ
  refine hZ.hasCondDistrib_of_compProd.ae_mem
    (t := {z | z.1 + γ * v z.2 ∈ Set.Icc 0 (1 / (1 - γ : ℝ))})
    ((by fun_prop : Measurable fun z : ℝ × 𝓢 ↦ z.1 + γ * v z.2) measurableSet_Icc)
    (ae_of_all _ fun ω ↦ ?_)
  have h : ∀ᵐ z ∂((M.R ×ₖ M.P) (Z ω).1), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Kernel.prod_apply]
    exact Measure.quasiMeasurePreserving_fst.ae (hR _)
  filter_upwards [h] with z hz
  have hB : 1 + γ * (1 / (1 - γ : ℝ)) = 1 / (1 - γ) := by field_simp; ring
  have hγv := mul_le_mul_of_nonneg_left (hvB z.2).2 γ.coe_nonneg
  exact ⟨add_nonneg hz.1 (mul_nonneg γ.coe_nonneg (hvB z.2).1), by linarith [hz.2]⟩

omit [Finite 𝓐] [Nonempty 𝓐] [IsProbabilityMeasure ν] in
/-- For a transition `Z = ((s, a), r, s')` with law `ν ⊗ₘ (R × P)` and rewards in `[0, 1]`, the
target `r + γ v(s')` has regression function `M.lookahead γ v` on the pair `(s, a)`. -/
private lemma condExp_add_mul_ae_eq_lookahead [IsFiniteMeasure P] {Z : Ω → (𝓢 × 𝓐) × ℝ × 𝓢}
    [SFinite ν] (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), x ∈ Set.Icc 0 1) (hZm : Measurable Z)
    (hZ : HasLaw Z (ν ⊗ₘ (M.R ×ₖ M.P)) P) {v : 𝓢 → ℝ} (hv : Measurable v)
    (hvB : ∀ s, v s ∈ Set.Icc 0 (1 / (1 - γ : ℝ))) :
    P[fun ω ↦ (Z ω).2.1 + γ * v (Z ω).2.2 | MeasurableSpace.comap (fun ω ↦ (Z ω).1) inferInstance]
      =ᵐ[P] M.lookahead γ v ∘ fun ω ↦ (Z ω).1 := by
  have hcd := hZ.hasCondDistrib_of_compProd
  have hg : Measurable fun z : (𝓢 × 𝓐) × ℝ × 𝓢 ↦ z.2.1 + γ * v z.2.2 := by fun_prop
  have hint := (hcd.integrable_comp_prodMk_iff hg.aestronglyMeasurable).1
    (.of_mem_Icc 0 _ (hg.comp hZm).aemeasurable (ae_add_mul_mem_Icc hγ hR hZ hv hvB))
  refine (hcd.condExp_prod_ae_eq_integral hZm.fst hint).trans (ae_of_all _ fun ω ↦ ?_)
  simp only [Kernel.prod_apply, Function.comp_apply]
  exact MDP.integral_add_mul_prod
    (.of_mem_Icc 0 1 aemeasurable_id (hR _)) (.of_mem_Icc 0 _ hv.aemeasurable (ae_of_all _ hvB))

/-- **One step of fitted Q-iteration**: for `n` independent transitions of law `ν ⊗ₘ (R × P)`,
rewards in `[0, 1]`, a finite class of functions with values in `[0, 1 / (1 - γ)]` and `0 < δ ≤ 1`,
the probability that some least-squares fit `f l` of the targets built from `f j` has
`‖f l - T (f j)‖²_{2, ν}` larger than
`3 ε_approx + 30 (1 - γ) ^ (-2) log (|ι| ^ 2 / δ) / n` is at most `δ / |ι|`. -/
private lemma measureReal_exists_lt_integral_sq_sub_lookahead_le [Nonempty ι] [Nonempty τ]
    (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), x ∈ Set.Icc 0 1) (hf : ∀ i, Measurable (f i))
    (hfB : ∀ i p, f i p ∈ Set.Icc 0 (1 / (1 - γ : ℝ))) (hD : ∀ t, Measurable (D t))
    (hD_indep : iIndepFun D P) (hD_law : ∀ t, HasLaw (D t) (ν ⊗ₘ (M.R ×ₖ M.P)) P)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (j : ι) :
    P.real {ω | ∃ l, (∀ i, fittedQLoss γ (D · ω) (f j) (f l) ≤ fittedQLoss γ (D · ω) (f j) (f i)) ∧
        3 * M.inherentBellmanError γ ν f +
          30 * (1 / (1 - γ : ℝ)) ^ 2 * Real.log (Fintype.card ι ^ 2 / δ) / Fintype.card τ <
          ∫ p, (f l p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν} ≤
      δ / Fintype.card ι := by
  classical
  have : IsProbabilityMeasure P := hD_indep.isProbabilityMeasure
  set B : ℝ := 1 / (1 - γ)
  set v : 𝓢 → ℝ := fun s ↦ ⨆ a, f j (s, a)
  set c : ℝ := 3 * M.inherentBellmanError γ ν f +
    30 * B ^ 2 * Real.log (Fintype.card ι ^ 2 / δ) / Fintype.card τ with hc
  set S := {ω | ∃ l, (∀ i, fittedQLoss γ (D · ω) (f j) (f l) ≤
    fittedQLoss γ (D · ω) (f j) (f i)) ∧ c < ∫ p, (f l p - M.lookahead γ v p) ^ 2 ∂ν}
  have hv : Measurable v := .iSup fun _ ↦ (hf j).comp measurable_prodMk_right
  have hvB (s : 𝓢) : v s ∈ Set.Icc 0 B :=
    ⟨Real.iSup_nonneg fun a ↦ (hfB j (s, a)).1, ciSup_le fun a ↦ (hfB j (s, a)).2⟩
  have hn : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hι : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- Step 1: a least-squares fit, chosen among the bad ones if there are any
  have h_fit (ω : Ω) : ∃ l, (∀ i, fittedQLoss γ (D · ω) (f j) (f l) ≤
      fittedQLoss γ (D · ω) (f j) (f i)) ∧
      (ω ∈ S → c < ∫ p, (f l p - M.lookahead γ v p) ^ 2 ∂ν) := by
    by_cases hω : ω ∈ S
    · obtain ⟨l, hl, hl'⟩ := hω
      exact ⟨l, hl, fun _ ↦ hl'⟩
    · obtain ⟨l, hl⟩ := Finite.exists_min fun i ↦ fittedQLoss γ (D · ω) (f j) (f i)
      exact ⟨l, hl, fun h ↦ absurd h hω⟩
  choose k hk hkS using h_fit
  -- Step 2: the fast rate of least squares, for the responses `r + γ v(s')`
  have h_ls := iIndepFun.measureReal_exists_three_mul_integral_sq_sub_add_lt_le
    (s := Finset.univ) (k := k) (δ := δ / Fintype.card ι)
    (hD_indep.comp (fun _ z ↦ (z.1, z.2.1 + γ * v z.2.2)) fun _ ↦ by fun_prop)
    (fun t _ ↦ (hD t).fst) (fun t _ ↦ (hD_law t).fst_of_compProd.map_eq)
    (fun t _ ↦ by fun_prop) (fun t _ ↦ ae_add_mul_mem_Icc hγ hR (hD_law t) hv hvB)
    (MDP.measurable_lookahead (M := M) (γ := γ) hv)
    (fun t _ ↦ condExp_add_mul_ae_eq_lookahead hγ hR (hD t) (hD_law t) hv hvB) hf hfB
    (fun ω i ↦ by simpa only [fittedQLoss_def] using hk ω i) Finset.univ_nonempty (by positivity)
  refine (measureReal_mono fun ω hω ↦ ?_).trans h_ls
  -- Step 3: compare its error with that of the best approximant `f i` in the class
  obtain ⟨i, hi⟩ := MDP.exists_integral_sq_sub_lookahead_le_inherentBellmanError (M := M)
    (γ := γ) (ν := ν) (f := f) j
  refine ⟨i, lt_of_le_of_lt ?_ (hkS ω hω)⟩
  rcases subsingleton_or_nontrivial ι with h1 | h1
  · -- a class of one function has no bad fit
    have h_nonneg := MDP.inherentBellmanError_nonneg (M := M) (γ := γ) (ν := ν) (f := f)
    have h_log : 0 ≤ Real.log (Fintype.card ι ^ 2 / δ) :=
      Real.log_nonneg ((one_le_div hδ).2 (hδ1.trans (one_le_pow₀ hι)))
    have h_bad := hkS ω hω
    rw [Subsingleton.elim (k ω) i] at h_bad
    have : 0 ≤ 30 * B ^ 2 * Real.log (Fintype.card ι ^ 2 / δ) / Fintype.card τ := by positivity
    linarith
  · have hι2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    -- `log (2 x) ≤ (3 / 2) log x` for `x = |ι| ^ 2 / δ ≥ 2 ^ 2`
    have h_two := Real.log_le_log (by norm_num)
      ((le_div_iff₀ hδ).2 (by nlinarith) : (2 : ℝ) ^ 2 ≤ Fintype.card ι ^ 2 / δ)
    have h_log : Real.log (2 * (Fintype.card ι ^ 2 / δ)) ≤
        3 / 2 * Real.log (Fintype.card ι ^ 2 / δ) := by
      rw [Real.log_pow, Nat.cast_ofNat] at h_two
      rw [Real.log_mul two_ne_zero (by positivity)]
      linarith
    rw [Finset.card_univ, show 2 * (Fintype.card ι : ℝ) / (δ / Fintype.card ι) =
      2 * (Fintype.card ι ^ 2 / δ) by field_simp, hc]
    have h_div := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_log (by positivity : 0 ≤ 20 * B ^ 2)) hn.le
    refine (add_le_add (mul_le_mul_of_nonneg_left hi zero_le_three) h_div).trans_eq ?_
    ring

/-- **The guarantee of fitted Q-iteration**, a variant of [AJKS, Theorem 4.3] with the
concentrability coefficient of [CJ19, Assumption 1]. Let `M` have rewards in `[0, 1]` and finitely
many actions, `γ < 1`, and let `D t`, for `t` in a nonempty finite type `τ`, be independent
transitions `((s, a), r, s')` of law `ν ⊗ₘ (M.R ×ₖ M.P)`, for a probability measure `ν` on the
state-action pairs with finite concentrability coefficient `C_conc` from the probability measure
`μ`. Let `f i`, for `i` in a finite type `ι`, be measurable functions with values in
`[0, 1 / (1 - γ)]` and inherent Bellman error `ε_approx`, `f (k 0), f (k 1), …` a run of fitted
Q-iteration on the dataset with `f (k 0) ≤ b`, and `d i` a measurable policy greedy for `f i`. Then
for `δ > 0`, the event that for some `K` the suboptimality `∫ v* dμ - ∫ v^{d (k K)} dμ` exceeds
`√(120 C_conc log (|ι| ^ 2 / δ) / ((1 - γ) ^ 2 |τ|)) / (1 - γ) ^ 2
  + √(12 C_conc ε_approx) / (1 - γ) ^ 2 + γ ^ K (1 / (1 - γ) + b) / (1 - γ)`
has probability at most `δ`. -/
theorem measureReal_exists_lt_integral_optValue_sub_integral_value_le [Nonempty 𝓢] [Nonempty τ]
    {μ : Measure 𝓢} [IsProbabilityMeasure μ] {k : ℕ → Ω → ι} {d : ι → 𝓢 → 𝓐} {b : ℝ}
    (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), x ∈ Set.Icc 0 1)
    (hc : M.concentrability μ ν ≠ ∞) (hf : ∀ i, Measurable (f i))
    (hfB : ∀ i p, f i p ∈ Set.Icc 0 (1 / (1 - γ : ℝ))) (hD : ∀ t, Measurable (D t))
    (hD_indep : iIndepFun D P) (hD_law : ∀ t, HasLaw (D t) (ν ⊗ₘ (M.R ×ₖ M.P)) P)
    (hk : ∀ ω, IsFittedQIteration γ (D · ω) f (k · ω)) (hb : ∀ ω p, f (k 0 ω) p ≤ b)
    (hd : ∀ i, Measurable (d i)) (hdf : ∀ i s a, f i (s, a) ≤ f i (s, d i s)) (hδ : 0 < δ) :
    P.real {ω | ∃ K,
        √(120 * (M.concentrability μ ν).toReal * Real.log (Fintype.card ι ^ 2 / δ) /
          ((1 - γ) ^ 2 * Fintype.card τ)) / (1 - γ) ^ 2 +
        √(12 * (M.concentrability μ ν).toReal * M.inherentBellmanError γ ν f) / (1 - γ) ^ 2 +
        γ ^ K * (1 / (1 - γ) + b) / (1 - γ) <
      ∫ s, M.optValue γ s ∂μ -
        ∫ s, M.value γ (Kernel.deterministic (d (k K ω)) (hd _)) s ∂μ} ≤ δ := by
  have : IsProbabilityMeasure P := hD_indep.isProbabilityMeasure
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty ι := ⟨k 0 ω₀⟩
  have h1γ : (0 : ℝ) < 1 - γ := MDP.one_sub_coe_pos hγ
  have hn : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hRa (p : 𝓢 × 𝓐) := MDP.ae_abs_le_of_ae_mem_Icc (hR p)
  set Cc := (M.concentrability μ ν).toReal
  set L := Real.log (Fintype.card ι ^ 2 / δ)
  set ε := 3 * M.inherentBellmanError γ ν f + 30 * (1 / (1 - γ : ℝ)) ^ 2 * L / Fintype.card τ
  -- Step 1: the event that some least-squares fit for some target has a large Bellman error
  set S : ι → Set Ω := fun j ↦ {ω | ∃ l, (∀ i, fittedQLoss γ (D · ω) (f j) (f l) ≤
    fittedQLoss γ (D · ω) (f j) (f i)) ∧
      ε < ∫ p, (f l p - M.lookahead γ (fun s ↦ ⨆ a, f j (s, a)) p) ^ 2 ∂ν}
  have hS (j : ι) : P.real (S j) ≤ δ / Fintype.card ι :=
    measureReal_exists_lt_integral_sq_sub_lookahead_le hγ hR hf hfB hD hD_indep hD_law hδ hδ1.le j
  calc _ ≤ P.real (⋃ j, S j) := measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    _ ≤ ∑ j, P.real (S j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : ι, δ / Fintype.card ι := Finset.sum_le_sum fun j _ ↦ hS j
    _ = δ := by simp [field]
  -- Step 2: outside of this event, all the iterates have Bellman errors at most `ε`
  by_contra hωS
  obtain ⟨K, hK⟩ := hω
  have hε (j : ℕ) : ∫ p, (f (k (j + 1) ω) p -
      M.lookahead γ (fun s ↦ ⨆ a, f (k j ω) (s, a)) p) ^ 2 ∂ν ≤ ε := by
    by_contra! h
    exact hωS (Set.mem_iUnion.2 ⟨k j ω, k (j + 1) ω, isFittedQIteration_iff.1 (hk ω) j, h⟩)
  -- Step 3: propagate these errors to the value of the greedy policy
  have hr (p : 𝓢 × 𝓐) : 0 ≤ MDP.meanReward M.R p := (MDP.meanReward_mem_Icc_of_ae_mem_Icc (hR p)).1
  have h := MDP.integral_optValue_sub_integral_value_le_of_integral_sq_le (μ := μ) (K := K)
    (f := fun j ↦ f (k j ω)) (B := 1 / (1 - γ)) (b₁ := 1 / (1 - γ)) (b₂ := b) hγ hRa hc
    (fun j ↦ hf _) (fun j p ↦ abs_le.2 ⟨by linarith [(hfB (k j ω) p).1, (hfB (k j ω) p).2],
      (hfB (k j ω) p).2⟩) (fun j _ ↦ hε j)
    (fun p ↦ by linarith [(abs_le.1 (MDP.abs_optQValue_le hγ hRa p)).2, (hfB (k 0 ω) p).1])
    (fun p ↦ by linarith [hb ω p, MDP.optQValue_nonneg hγ hRa hr p]) (hd (k K ω)) (hdf (k K ω))
  refine hK.not_ge (h.trans ?_)
  have h_sqrt : 2 * √(Cc * ε) ≤ √(120 * Cc * L / ((1 - γ) ^ 2 * Fintype.card τ)) +
      √(12 * Cc * M.inherentBellmanError γ ν f) := by
    calc 2 * √(Cc * ε) = √(2 ^ 2 * (Cc * ε)) := by
          rw [Real.sqrt_mul (sq_nonneg 2) (Cc * ε), Real.sqrt_sq zero_le_two]
      _ = √(120 * Cc * L / ((1 - γ) ^ 2 * Fintype.card τ) +
            12 * Cc * M.inherentBellmanError γ ν f) := by
          congr 1
          simp only [ε]
          field_simp
          ring
      _ ≤ _ := Real.sqrt_add_le_add_sqrt _ _
  rw [← add_div]
  gcongr

end Guarantee

end LMLExplore.ReinforcementLearning
